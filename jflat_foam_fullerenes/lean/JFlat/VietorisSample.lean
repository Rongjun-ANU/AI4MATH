/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.VietorisTrace

/-! Count the simplices of the sampled space by inclusion-exclusion.
A single sample in each inhabited intersection suffices. -/

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
noncomputable section
open Set Topology Rays
open scoped Classical

variable {L : List Piece} {q w v : Word} {T S U : Piece}

def Together (L : List Piece) (w : Word) := ∃ S ∈ L, InSet w S

def base (q : Word) (L : List Piece) : Base :=
  q.sublists'.toFinset.filter fun w => w = [] ∨ Together L w

theorem simplex : w ∈ base q L ↔ w.Sublist q ∧ (w = [] ∨ Together L w) := by
  simp [base,List.mem_sublists']

theorem base_face (h : w ∈ base q L) (i : v.Sublist w) : v ∈ base q L := by
  obtain ⟨a,e|⟨P,p,b⟩⟩ := simplex.mp h
  · subst w
    simp only [List.sublist_nil] at i
    simp [simplex,i]
  exact simplex.mpr ⟨i.trans a,.inr ⟨P,p,b.sub i⟩⟩

theorem maps_d (q : Word) (L : List Piece) : Maps d (base q L) (base q L) :=
  fun _ h _ k => base_face h (face k).1

def Hits (q : Word) (T : Piece) (L : List Piece) :=
  ∀ M : List Piece, M.Sublist L → M ≠ [] → (Nerve.meet T M).Nonempty →
    ∃ x ∈ q, x ∈ Nerve.meet T M

def alt (P : Word → Prop) (w : Word) : ℤ :=
  if P w then (-1:ℤ)^w.length else 0

theorem simplex_sum (T : Piece) (q : Word) :
    (q.sublists'.map (alt (fun w => InSet w T))).sum =
    if ∃ x ∈ q, x ∈ T then 0 else 1 := by
  induction q with
  | nil => simp [alt,InSet]
  | cons x q ih =>
    let f := alt (fun w => InSet w T)
    have e : f ∘ List.cons x = fun w => if x ∈ T then -f w else 0 := by
      funext w
      have u : InSet (x::w) T ↔ x ∈ T ∧ InSet w T := by simp [InSet]
      by_cases h : x ∈ T <;> simp [f,alt,u,h,pow_succ]
      split <;> simp
    change ((x::q).sublists'.map f).sum = _
    rw [List.sublists'_cons,List.map_append,List.sum_append,List.map_map,e]
    by_cases h : x ∈ T
    · have n (l : List Word) : (l.map (fun w => -f w)).sum = -(l.map f).sum := by
        induction l with
        | nil => simp
        | cons _ _ r => simp [r,add_comm]
      simp only [h,ite_true,n,add_neg_cancel]
      simp [h]
    have n (l : List Word) : (l.map (fun _ => (0:ℤ))).sum = 0 := by
      induction l <;> simp_all only [List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,zero_add]
    simp only [h,ite_false,n,add_zero]
    simpa [h,f] using ih

def sectionIn (L : List Piece) (T : Piece) (w : Word) :=
  w = [] ∨ (InSet w T ∧ Together L w)

theorem add_sample (S T : Piece) (L : List Piece) (w : Word) :
    alt (sectionIn (S::L) T) w =
      alt (fun w => InSet w (S ∩ T)) w +
        alt (sectionIn L T) w - alt (sectionIn L (S ∩ T)) w := by
  have a : InSet w (S ∩ T) ↔ InSet w S ∧ InSet w T :=
    ⟨fun h => ⟨fun x i => (h x i).1,fun x i => (h x i).2⟩,
      fun h x i => ⟨h.1 x i,h.2 x i⟩⟩
  have b : Together (S::L) w ↔ InSet w S ∨ Together L w := by simp [Together]
  by_cases k : w = []
  · simp [k,alt,sectionIn,InSet]
  by_cases u : InSet w S <;> by_cases t : InSet w T <;> by_cases p : Together L w <;>
    simp [alt,sectionIn,k,a,b,u,t,p]

theorem sample_count (j : q.Nodup) (h : Hits q T L) :
    ∑ w ∈ q.sublists'.toFinset, alt (sectionIn L T) w = 1 - Nerve.count T L := by
  induction L generalizing T with
  | nil =>
    have e (w : Word) : alt (sectionIn [] T) w = if w = [] then 1 else 0 := by
      by_cases k : w = [] <;> simp [alt,sectionIn,k,Together]
    simp [e,Nerve.count,Nerve.sign,Nerve.meet,List.mem_sublists']
  | cons S L ih =>
    have r : Hits q T L := fun M p => h M (p.cons S)
    have t : Hits q (S ∩ T) L := fun M p _ => h (S::M) (p.cons_cons S) (by simp)
    have m : (∃ x ∈ q, x ∈ S ∩ T) ↔ (S ∩ T).Nonempty :=
      ⟨fun ⟨x,_,i⟩ => ⟨x,i⟩,h [S] ((List.nil_sublist L).cons_cons S) (by simp)⟩
    simp only [add_sample,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [ih r,ih t,List.sum_toFinset _ (List.nodup_sublists'.mpr j),
      simplex_sum,Nerve.cons,Nerve.hit]
    simp only [m]
    split <;> ring

theorem euler_trace (j : q.Nodup) (h : Hits q univ L) (a : ∀ P ∈ L, Block P) :
    tr (base q L) LinearMap.id = 1 - Sweep.euler (Nerve.total L) := by
  rw [tr_id,base,Finset.sum_filter,Nerve.formula a,← sample_count j h]
  apply Finset.sum_congr rfl
  intro w _
  have r : InSet w univ := fun _ _ => trivial
  simp [alt,sectionIn,r]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
