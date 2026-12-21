/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedStage
import JFlat.MatchedPair

/-! Boundary Euler residues for every registered presentation.
The checks on disk paths and the four interface lists extend to any
finite sequence of insertions and strip attachments in either direction. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open Sewn Roots Parity
variable {w : Web} {V : View w} {b : Bool} {e : Expression} {D : Body V}
  {a : Input} {j i : ℕ} {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!}

def Body.Residues (D : Body V) : Prop :=
  ∀ i < (enumerate w).size, ∀ x ∈ D.entries i,
    aligns x.tag (boundary w (enumerate w)[i]!) = true

theorem disk_residues (P : Supported w b e) (u : Supported.Index e) :
    (P.exhibit V u).Residues := by
  intro i hi x hx
  have hc : (enumerate w)[i]! ∈ (enumerate w).toList := by
    rw [getElem!_pos (enumerate w) i hi]
    exact Array.getElem_mem_toList hi
  have hp := P.paths _ u.property
  rw [P.records_eq,Supported.summand,dite_eq_left hi,Aligned.cellsOf_eq] at hx
  change x ∈ P.tableOf u i at hx
  rw [P.table_entry u hi,(Cells.cell_formula P.marked hp hc).2,
    ← ((all_supports P.marked hp).2.2 _ hc).1] at hx
  have h := term_parity (parity_at pairs_replay P.marked hp hc) hx
  simpa only [congruent,aligns,Term.tag,Bool.and_eq_true,beq_iff_eq,and_assoc] using h

theorem Body.Track.residues (R : Body.Track D) (h : D.Traced) (r : D.Residues) :
    R.add.Residues := by
  intro i hi x hx
  obtain ⟨l,p,q⟩ := R.cards h i
  rw [q] at hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact r i hi a.plain (p.symm ▸ List.mem_map.mpr ⟨a,ha,rfl⟩)

def ChangeOK (a : Input) (j : ℕ) :=
  Parity.edge a j (Parity.table a j) (Parity.table a ((j+1)%4)) = true

theorem table_at {k : ℕ} (h : a.colors[j]! = enumerate a.web[j]!)
    (hi : k < (enumerate a.web[j]!).size) :
    (Parity.table a j)[k]! = boundary a.web[j]! (enumerate a.web[j]!)[k]! := by
  rw [Parity.table,h,getElem!_pos _ _ (by simpa using hi),Array.getElem_map,
    getElem!_pos (enumerate a.web[j]!) k hi]

theorem reverse {x : Term} {u v : Tag} {f : Interface.Link}
    (hx : aligns x.tag v = true) (hy : aligns (delta f u) v = true) :
    aligns ((elbow f).attach x).tag u = true := by
  simp only [aligns,delta,Term.tag,Term.attach,elbow,Bool.and_eq_true,beq_iff_eq] at *
  omega

theorem Sewn.Strip.residues (P : Strip a j X Y) (o : Bool)
    (B : Body (diagram (a:=a) (j:=j) X Y o)) (h : B.Traced) (ready : Ready a j)
    (ok : ChangeOK a j) (r : B.Residues) : (P.attach o B h).Residues := by
  intro i hi x hx
  have mem := (P.records o B h ready hi).mem_iff.mp hx
  obtain ⟨f,hf,l⟩ := List.mem_flatMap.mp mem
  split at l
  · rename_i eq
    subst i
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp l
    have c := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok f hf)).2
    have ac : a.colors[j]! = enumerate a.web[j]! := ready.labels false
    have bc : a.colors[(j+1)%4]! = enumerate a.web[(j+1)%4]! := ready.labels true
    have i0 : f.src < (enumerate a.web[j]!).size := ready.bounds _ hf false
    have i1 : f.dst < (enumerate a.web[(j+1)%4]!).size := ready.bounds _ hf true
    rw [table_at ac i0,table_at bc i1] at c
    have hz' := r _ (ready.bounds _ hf o) z hz
    cases o
    · exact aligns_change hz' c
    · exact reverse hz' c
  · contradiction

variable {S : Sources}

structure Sources.ParityOK (S : Sources) : Prop where
  initial : ∀ {w : Web} {V : View w} (B : Body.Markable V), S.initial B → B.val.Residues
  links : ∀ {a : Input} {j : ℕ} {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!}
      (P : Strip a j X Y), S.allowed P → ChangeOK a j

theorem Registered.residues (ok : S.ParityOK) (m : Registered S D) : D.Residues := by
  induction m with
  | initial D h => exact ok.initial D h
  | disk P u => exact disk_residues P u
  | mark m R ih => exact R.residues m.properties.1 ih
  | join P use r o m h _ ih => exact P.residues o _ h r (ok.links P use) ih

theorem Sources.ParityOK.even (ok : S.ParityOK) {hw : (w,b) ∈ Disk.marked}
    (p q : (S.family V hw).Generator) (v : Term)
    (hv : v ∈ (S.family V hw).observed p q) : v.even := by
  rw [Family.observed,Stack.observed_eq _ _ _ _ _ (S.family V hw).double] at hv
  obtain ⟨i,hi,x⟩ := List.mem_flatMap.mp hv
  obtain ⟨l,hl,y⟩ := List.mem_flatMap.mp x
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp y
  exact aligns_even (Registered.residues ok p.property i (List.mem_range.mp hi) l hl)
    (Registered.residues ok q.property i (List.mem_range.mp hi) r hr)

end
end JFlat.Disk.Spherical.Fixed.Ordinary

namespace JFlat.Disk.MarkedInput
open Spherical.Fixed Spherical.Fixed.Ordinary
variable {t : Frame} {G : Geometry t.input} {T : Testers}

def Compatible (T : Testers) :=
  ∀ {w : Web} {V : View w} (B : Body.Markable V), T B → B.val.Residues

theorem Geometry.parity (G : Geometry t.input) (ok : Compatible T) (h : Parity.squareOK t = true) :
    (G.sources T).ParityOK := by
  have good (j : ℕ) (hj : j < 4) : ChangeOK t.input j :=
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))).2
  refine ⟨ok,?_⟩
  intro _ _ _ _ P m
  change Uses G P at m
  cases m
  · exact good 0 (by decide)
  · exact good 1 (by decide)
  · exact good 2 (by decide)
  · exact good 3 (by decide)

end JFlat.Disk.MarkedInput
