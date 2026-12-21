/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnRegion

/-! A passage across an edge of the triangulation uses its midpoint.
    The integer checks require all pages containing that edge to
    belong to one of the two incident ribbons. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
open Rays

def pair (B : Cell) (p q : Node) := (nodes B).contains p && (nodes B).contains q

def gate (S : List Cell) (A B : Cell) :=
  (nodes A).any fun p => (nodes A).any fun q => p != q && pair B p q &&
    S.all fun C => !(pair C p q) || C.owner == A.owner || C.owner == B.owner

def chain (S : List Cell) : List Cell → Bool
  | [] => true
  | [_] => true
  | A :: B :: rest =>
    (B :: rest).any (gate S A) && chain S (B :: rest)

def joined (a : Input) (j : Nat) :=
  let S := scene a j
  let U := slots a j
  !U.isEmpty &&
  (legs a j false).length == (legs a j true).length &&
  (U.all fun s => chain S (ribbon a j s).reverse && (ribbon a j s).all fun A => A.owner == s) &&
  (routes a j).all fun e =>
    U.contains (false,e.1) && U.contains (true,e.2) &&
    (ribbon a j (false,e.1)).any fun A => (ribbon a j (true,e.2)).any (gate S A)

variable {a : Input} {j : Nat} {A B : Cell} {S L : List Cell} {s : Slot}

theorem through (ok : test S = true) (ha : A ∈ S) (hb : B ∈ S)
    (g : gate S A B = true) (u : Related a j A.owner B.owner) :
    piece a j ok ha = piece a j ok hb := by
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp g
  obtain ⟨q,hq,e⟩ := List.any_eq_true.mp e
  have b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).2
  simp only [pair,Bool.and_eq_true,List.contains_iff_mem] at b
  let x := mix p.point q.point (1/2)
  have pos : (0:ℝ) < 1/2 := by norm_num
  have lo : (1:ℝ)/2 < 1 := by norm_num
  have xa : x ∈ Closed A := closed_mix _ _ _ (atNode hp) (atNode hq) pos.le lo.le
  have xb : x ∈ Closed B := closed_mix _ _ _ (atNode b.1) (atNode b.2) pos.le lo.le
  have hx : x ∈ regular a j S := by
    apply regular_at ha xa
    intro C hc xc
    by_cases v : A.owner = C.owner
    · rw [v]
      exact .refl _
    obtain ⟨m,n⟩ := edge_line ok ha hc hp hq pos lo xc v
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp e).2 C hc
    have r : C.owner = B.owner := by
      simpa [pair,m,n,Ne.symm v] using h
    rwa [r]
  exact (toward ok ha xa hx).symm.trans (toward ok hb xb hx)

theorem chained (a : Input) (j : Nat) (ok : test S = true)
    (g : chain S L = true) (sub : L ⊆ S) (own : ∀ C ∈ L, C.owner = s) :
    ∀ A, ∀ ha : A ∈ L, ∀ B, ∀ hb : B ∈ L,
      piece a j ok (sub ha) = piece a j ok (sub hb) := by
  induction L with
  | nil => simp
  | cons A L ih =>
    cases L with
    | nil =>
      intro X hx Y hy
      obtain rfl := List.mem_singleton.mp hx
      obtain rfl := List.mem_singleton.mp hy
      rfl
    | cons B L =>
      obtain ⟨g,h⟩ := Bool.and_eq_true_iff.mp g
      obtain ⟨C,hc,k⟩ := List.any_eq_true.mp g
      have upl : B :: L ⊆ A :: B :: L := List.subset_cons_of_subset A (List.Subset.refl _)
      have eq := ih h (fun _ m => sub (upl m)) (fun x p => own x (upl p))
      have r : Related a j A.owner C.owner := by
        rw [own A List.mem_cons_self,own C (upl hc)]
        exact .refl _
      have v := through ok (sub List.mem_cons_self) (sub (upl hc)) k r
      have w (X : Cell) (hx : X ∈ A :: B :: L) :
          piece a j ok (sub hx) = piece a j ok (sub (upl hc)) := by
        rcases List.mem_cons.mp hx with rfl|p
        · exact v
        · exact eq X p C hc
      exact fun X hx Y hy => (w X hx).trans (w Y hy).symm

theorem slot_iff : s ∈ slots a j ↔ Present a j s := by
  obtain ⟨o,e⟩ := s
  cases o <;> simp [slots,Present]

theorem inside (hs : Present a j s) : ribbon a j s ⊆ scene a j :=
  fun _ h => List.mem_flatMap.mpr ⟨_,slot_iff.mpr hs,h⟩

theorem head_in (a : Input) (j : Nat) (s : Slot) : (ribbon a j s).head! ∈ ribbon a j s := by
  unfold ribbon
  dsimp only
  exact List.mem_cons_self

theorem owned (h : joined a j = true) (hs : Present a j s) (m : A ∈ ribbon a j s) :
    A.owner = s := by
  have g := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have l := List.all_eq_true.mp g _ (slot_iff.mpr hs)
  exact eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp l).2 _ m)

noncomputable section

def atEnd (ok : test (scene a j) = true) (hs : Present a j s) :=
  piece a j ok (inside hs (head_in _ _ _))

theorem arrival (ok : test (scene a j) = true) (h : joined a j = true)
    (hs : Present a j s) (m : A ∈ ribbon a j s) :
    piece a j ok (inside hs m) = atEnd ok hs := by
  have g := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have l := List.all_eq_true.mp g _ (slot_iff.mpr hs)
  exact chained a j ok (Bool.and_eq_true_iff.mp l).1
    (fun _ r => inside hs (List.mem_reverse.mp r))
    (fun _ r => owned h hs (List.mem_reverse.mp r)) _ (List.mem_reverse.mpr m)
    _ (List.mem_reverse.mpr (head_in _ _ _))

theorem has_slot (h : joined a j = true) : ∃ s, Present a j s := by
  have g := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  have ne : slots a j ≠ [] := by simpa using g
  obtain ⟨s,u⟩ := List.exists_mem_of_ne_nil _ ne
  exact ⟨s,slot_iff.mp u⟩

def face (ok : test (scene a j) = true) (h : joined a j = true) (s : Slot) :
    Components (regular a j (scene a j)) := by
  classical
  exact if hs : Present a j s then atEnd ok hs else atEnd ok (has_slot h).choose_spec

theorem on_ribbon (ok : test (scene a j) = true) (h : joined a j = true)
    (hs : Present a j s) (m : A ∈ ribbon a j s) :
    piece a j ok (inside hs m) = face ok h s := by
  rw [face,dite_eq_left hs]
  exact arrival ok h hs m

theorem meets (ok : test (scene a j) = true) (h : joined a j = true)
    (C : Components (regular a j (scene a j))) : ∃ s, Present a j s ∧ face ok h s = C := by
  obtain ⟨_,x,hx,rfl⟩ := C
  obtain ⟨A,ha,u⟩ := hx.1
  obtain ⟨s,hs,r⟩ := List.mem_flatMap.mp ha
  exact ⟨s,slot_iff.mp hs,(on_ribbon ok h (slot_iff.mp hs) r).symm.trans (toward ok ha u hx).symm⟩

theorem only (ok : test (scene a j) = true) (h : joined a j = true)
    (s t : Slot) (hs : Present a j s) (ht : Present a j t)
    (e : face ok h s = face ok h t) : Related a j s t := by
  have k := (on_ribbon ok h hs (head_in _ _ _)).trans
    (e.trans (on_ribbon ok h ht (head_in _ _ _)).symm)
  simpa only [owned h hs (head_in _ _ _),owned h ht (head_in _ _ _)] using separate ok _ _ k

theorem crossing (ok : test (scene a j) = true) (h : joined a j = true)
    (e f : Nat) (hf : (e,f) ∈ routes a j) :
    Present a j (false,e) ∧ Present a j (true,f) ∧ face ok h (false,e) = face ok h (true,f) := by
  have l := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ hf
  obtain ⟨m,n⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp l).1
  have u : Present a j (false,e) := slot_iff.mp (List.contains_iff_mem.mp m)
  have v : Present a j (true,f) := slot_iff.mp (List.contains_iff_mem.mp n)
  obtain ⟨A,ha,r⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp l).2
  obtain ⟨B,hb,g⟩ := List.any_eq_true.mp r
  have c : Related a j A.owner B.owner := by
    rw [owned h u ha,owned h v hb]
    exact .rel _ _ (.thru _ _ hf)
  exact ⟨u,v,(on_ribbon ok h u ha).symm.trans
    ((through ok (inside u ha) (inside v hb) g c).trans (on_ribbon ok h v hb))⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
