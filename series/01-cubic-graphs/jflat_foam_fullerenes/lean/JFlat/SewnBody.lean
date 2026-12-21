/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnCarrier

/-! Retained cells for both directions of the middle tile and the
    actual incoming body obtained after adding the saddle. The dots
    stay on their old sites. Classify colors by restrictions to the
    incoming body and the boundary of the middle piece. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
noncomputable section
open Set Rays Radial Roots Interface

def outgoingBars : Nat → List Nat
  | 0 => [4]
  | 1 => [0,1]
  | 2 => [0,0]
  | _ => [2]

def outgoing (j : Nat) (p : Paint) (k : Nat) : Int :=
  let m : Int := Middle.retained j p k
  let b : Int := (outgoingBars j).countP fun i => hue p i != k
  if j = 0 ∨ j = 3 then (m + 2) - (m + b) else m - b

def change (j : Nat) (o : Bool) (p : Paint) (k : Nat) : Int :=
  (Middle.tile j).chi p k - (if o then outgoing j p k else Middle.incoming j p k)

set_option maxHeartbeats 1200000 in
theorem reflected : [0,1,2,3].all (fun j => permutations3.all (fun u =>
    [0,1,2].all (fun k => outgoing j (Middle.color j u) k ==
      Middle.incoming j (Middle.color j u) k))) = true := by decide +kernel

theorem change_eq {j k : Nat} (hj : j < 4) (o : Bool) {p : Paint}
    (h : Middle.valid j p = true) (hk : k < 3) : change j o p k = Middle.change j p k := by
  cases o
  · rfl
  obtain ⟨u,hu,rfl⟩ := Middle.classified hj h
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp reflected j
    (by simp; omega)) u hu) k (by simp; omega)
  simp [change,Middle.change,eq_of_beq e]

variable {a : Input} {j : Nat} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}

namespace Strip
variable (P : Strip a j V W) (o : Bool) (D : Body (diagram (a:=a) (j:=j) V W o))

theorem equal_at {c d : Paint} {F : Components P.regular → Nat}
    (lo : P.reads o c F) (hi : P.reads (!o) d F) :
    signature a j o c = signature a j (!o) d := by
  cases o
  · exact P.equal lo hi
  · exact (P.equal hi lo).symm

theorem extended {c d : Paint} (h : signature a j o c = signature a j (!o) d) :
    ∃ F, P.reads o c F ∧ P.reads (!o) d F := by
  cases o
  · exact P.extend h
  · obtain ⟨F,l,r⟩ := P.extend h.symm
    exact ⟨F,r,l⟩

theorem determined {c d : Paint} {F G : Components P.regular → Nat}
    (lo : P.reads o c F) (hi : P.reads (!o) d F)
    (lo' : P.reads o c G) (hi' : P.reads (!o) d G) : F = G := by
  cases o
  · exact P.readings lo hi lo' hi'
  · exact P.readings hi lo hi' lo'

/-- The first trace is forced by agreement of the two pieces on the
incoming web, independently of the legality conditions on the strip. -/
theorem forced (h : D.Traced) {c : Paint} {F : P.PaintAll o D}
    (l : D.legal c (P.base o D F)) : P.reads o c (P.strip o D F) := by
  intro e he
  obtain ⟨u,v⟩ := h.nonempty _ he
  have hx := (h.top u).mpr ⟨e,he,v⟩
  have hy := (P.openEdge o u 0 le_rfl zero_le_one).mpr ⟨e,he,v⟩
  have hw : D.lid u ∈ P.upper o D := ⟨_,hy,at_floor D o u⟩
  have eq := h.agrees ⟨_,l⟩ e he _ v hx
  change P.base o D F (atom hx) = _ at eq
  rw [strip,Function.comp_apply,← P.contact o e he u v hy,P.moved_at o D hy hw (at_floor D o u)]
  simp only [base,Function.comp_apply,push_atom] at eq ⊢
  exact eq

def legal (d : Paint) (F : P.PaintAll o D) :=
  d ∈ (enumerate (graph a j (!o))).toList ∧ P.reads (!o) d (P.strip o D F) ∧
    ∃ c : Stack.Label (graph a j o), D.legal c.val (P.base o D F) ∧ P.reads o c.val (P.strip o D F)

abbrev Color (d : Paint) := {F // P.legal o D d F}

def restrict {d : Paint} (F : P.Color o D d) :
    Σ c : Stack.Label (graph a j o), D.Color c.val :=
  ⟨F.property.2.2.choose,⟨P.base o D F.val,F.property.2.2.choose_spec.1⟩⟩

theorem restrict_injective {d : Paint} (h : D.Traced) :
    Function.Injective (P.restrict o D (d:=d)) := by
  intro F G q
  have l : P.base o D F.val = P.base o D G.val :=
    congrArg (fun s : Σ c : Stack.Label (graph a j o), D.Color c.val => s.2.val) q
  apply Subtype.ext
  apply P.ext o D h l
  have m := F.property.2.2.choose_spec.1
  exact P.determined o F.property.2.2.choose_spec.2 F.property.2.1
    (P.forced o D h (l ▸ m)) G.property.2.1

def enumerateColors (h : D.Traced) (d : Paint) :
    Σ n : Nat, Fin n ≃ P.Color o D d := by
  classical
  let _ : ∀ c : Stack.Label (graph a j o), Finite (D.Color c.val) :=
    fun c => Finite.of_surjective _ (D.labels _ c.property).2.surjective
  let _ := Finite.of_injective _ (P.restrict_injective o D (d:=d) h)
  let _ := Fintype.ofFinite (P.Color o D d)
  exact ⟨_,(Fintype.equivFin _).symm⟩

def fill (d : Paint) := Middle.fill j (signature a j (!o) d).1

def count (d : Paint) (F : P.Color o D d) (k : Nat) :=
  change j o (fill (a:=a) (j:=j) o d) k + D.count _ (P.restrict o D F).2 k

def site (x : ↥D.regular) : ↥(P.smooth o D) := ⟨x.val,Or.inl x.property⟩

def attach (h : D.Traced) : Body (diagram (a:=a) (j:=j) V W (!o)) where
  height := D.height + 3
  positive := by linarith [D.positive]
  support := P.whole o D
  compact := P.compact_whole o D
  polyhedral := P.flat o D
  limits := fun _ => P.limits o D
  product := P.product o D
  regular := P.smooth o D
  subset := union_subset_union D.subset (image_mono P.subset)
  finite := P.finite_whole o D
  marks := D.marks.map (P.site o D)
  distinct := D.distinct.map (fun _ _ k =>
    Subtype.ext (congrArg (fun z : ↥(P.smooth o D) => z.val) k))
  interior := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    change PL.up p.val < _
    linarith [D.interior p hp]
  groups := fun F => D.groups (P.base o D F)
  grouped := by
    intro F
    rw [List.map_map,← D.grouped]
    apply List.map_congr_left
    intro p _
    simp only [base,Function.comp_apply,push_atom]
    rfl
  legal := P.legal o D
  count := P.count o D
  labels := fun d _ => P.enumerateColors o D h d
  degree := D.degree + JFlat.shift[j]!

theorem degree (h : D.Traced) :
    (P.attach o D h).degree = D.degree + JFlat.shift[j]! := rfl

theorem traced (h : D.Traced) (atEdge : ∀ e ∈ edges (graph a j (!o)),
    ∃ u, rim (diagram (a:=a) (j:=j) V W (!o)) e u)
    (ok : Exhaust.Exact (graph a j (!o)) (enumerate (graph a j (!o))).toList) :
    (P.attach o D h).Traced := by
  refine ⟨P.top o D,atEdge,?_,?_⟩
  · intro c F e he u hu m
    change P.Color o D c at F
    have hy := (P.openEdge (!o) u 0 le_rfl zero_le_one).mpr ⟨e,he,hu⟩
    have q : dock D o (PL.atLevel u (level (!o) 0)) = (P.attach o D h).lid u := by
      rw [at_roof,Body.lid,show (P.attach o D h).height = D.height + 3 from rfl]
      ring_nf
    have hw : (P.attach o D h).lid u ∈ P.upper o D := ⟨_,hy,q⟩
    have l : P.strip o D F.val (P.face (!o,e)) = hue c e := F.property.2.1 e he
    rw [strip,Function.comp_apply,← P.contact (!o) e he u hu hy,P.moved_at o D hy hw q] at l
    simp only [Function.comp_apply,push_atom] at l
    exact l
  · intro c F i
    change P.Color o D c at F
    change Components (P.smooth o D) at i
    obtain ⟨_,x,hx,rfl⟩ := i
    obtain ⟨b,hb,hc⟩ := F.property.2.2
    rcases (show x ∈ P.smooth o D from hx) with l|l
    · have k : P.base o D F.val (atom l) < 3 := h.three ⟨_,hb⟩ _
      simp only [base,Function.comp_apply,push_atom] at k
      exact k
    obtain ⟨y,hy,eq⟩ := show x ∈ dock D o '' P.regular from l
    obtain ⟨⟨v,e⟩,he,s⟩ := P.meets (atom hy)
    have m : P.strip o D F.val (P.face (v,e)) < 3 := by
      rcases (show v = o ∨ v = !o by cases o <;> cases v <;> simp) with rfl|rfl
      · rw [hc _ he]
        have lt := h.three ⟨_,hb⟩
        obtain ⟨u,hu⟩ := h.nonempty e he
        rw [← h.agrees ⟨_,hb⟩ e he u hu ((h.top u).mpr ⟨e,he,hu⟩)]
        exact lt _
      · rw [F.property.2.1 _ he]
        exact bounded_edge (ok.sound c F.property.1) he
    rw [s,strip,Function.comp_apply,P.moved_at o D hy l eq] at m
    simp only [Function.comp_apply,push_atom] at m
    exact m

end Strip
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
