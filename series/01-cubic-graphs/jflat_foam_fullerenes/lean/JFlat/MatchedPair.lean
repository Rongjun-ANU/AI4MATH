/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.HalfColors
import JFlat.PairCheck

/-! The evaluation obtained by matching the two sets of actual half
colorings over a common boundary. The classification of all colorings
of the closed ordinary foam is a separate question. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Roots Radial

variable {w : Web} {p q : Path} {b : Bool} {c : Paint}
  {A : Atlas w p} {B : Atlas w q} {K : Type} [Field K]

def physical (h : Aligned A) (o : Bool) (hc : c ∈ (enumerate w).toList) (ds : List ℕ) :=
  List.ofFn fun i => h.cellTerm o c ds ((h.terms o hc ds) i).val

theorem physical_eq (h : Aligned A) (o : Bool) (hc : c ∈ (enumerate w).toList)
    (ds : List ℕ) : physical h o hc ds = record ds (sewn p c) := by
  unfold physical
  simp_rw [← h.indexed o hc ds]
  have u : ∀ t : List Term, List.ofFn t.get = t := fun _ => List.ofFn_getElem
  rw [u,A.checked.agrees c hc]

def paired (h : Aligned A) (g : Aligned B) (hc : c ∈ (enumerate w).toList)
    (ds es : List ℕ) :=
  (physical h false hc ds).flatMap fun x => (physical g true hc es).map x.attach

def congruent (x : Term) (v : Parity.Tag) :=
  (x.c0-v.1)%2 = 0 ∧ (x.c1-v.2.1)%2 = 0 ∧ (x.c2-v.2.2)%2 = 0

theorem term_parity {v : Parity.Tag} (k : fitsBoundary c v p = true)
    {x : Term} {ds : List ℕ} (hx : x ∈ record ds (sewn p c)) : congruent x v := by
  unfold fitsBoundary at k
  cases e : sewn p c with
  | none => simp [e,record] at hx
  | some z =>
    obtain ⟨d,s⟩ := z
    rw [e] at k
    simp only [record,e,List.mem_singleton] at hx
    subst x
    simpa only [congruent,Parity.aligns,Parity.faces,Bool.and_eq_true,beq_iff_eq,and_assoc] using k

theorem parity_at (h : allPairs = true) (hw : (w,b) ∈ marked) (hp : p ∈ paths w b)
    (hc : c ∈ (enumerate w).toList) : fitsBoundary c (Parity.boundary w c) p = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ hw) c hc) p hp

theorem paired_even (ok : allPairs = true) (hw : (w,b) ∈ marked)
    (hp : p ∈ paths w b) (hq : q ∈ paths w b) (h : Aligned A) (g : Aligned B)
    (hc : c ∈ (enumerate w).toList) (ds es : List ℕ) :
    ∀ x ∈ paired h g hc ds es, x.even := by
  rw [paired,physical_eq,physical_eq]
  intro x hx
  obtain ⟨y,hy,k⟩ := List.mem_flatMap.mp hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp k
  obtain ⟨a,d,e⟩ := term_parity (parity_at ok hw hp hc) hy
  obtain ⟨r,s,t⟩ := term_parity (parity_at ok hw hq hc) hz
  simp only [Term.even,Term.attach]
  omega

theorem product (r : Roots K) (ok : allPairs = true) (hw : (w,b) ∈ marked)
    (hp : p ∈ paths w b) (hq : q ∈ paths w b)
    (h : Aligned A) (g : Aligned B) (hc : c ∈ (enumerate w).toList) (ds es : List ℕ) :
    ((paired h g hc ds es).map r.closedTerm).sum =
      r.val ((Word.mk p ds).value c) * r.val ((Word.mk q es).value c) := by
  have k := List.map_congr_left (l:=paired h g hc ds es) (fun x hx =>
    r.closed_formula x (paired_even ok hw hp hq h g hc ds es x hx))
  rw [k]
  change r.total ((physical h false hc ds).flatMap fun x =>
    (physical g true hc es).map x.attach) = _
  rw [r.rectangle,physical_eq,physical_eq,← A.checked.agrees c hc,← B.checked.agrees c hc,
    A.evaluation r ds hc,B.evaluation r es hc]

theorem marked_dot (r : Roots K) (hw : (w,b) ∈ marked)
    (hp : p ∈ paths w b) (hq : q ∈ paths w b) :
    ∃ (A : Atlas w p) (B : Atlas w q) (h : Aligned A) (g : Aligned B),
      (h.common.glued g.common).flat ∧ ∀ ds es : List ℕ,
      (((enumerate w).toList.attach.flatMap fun c =>
        (paired h g c.property ds es).map r.closedTerm)).sum =
      ((enumerate w).toList.map fun c =>
        r.val ((Word.mk p ds).value c) * r.val ((Word.mk q es).value c)).sum := by
  obtain ⟨A,h⟩ := marked_aligned hw hp
  obtain ⟨B,g⟩ := marked_aligned hw hq
  refine ⟨A,B,h,g,(h.common.closed_pair g.common).2.1,fun ds es => ?_⟩
  have expand {α : Type} (xs : List α) (v : α → List K) :
      (xs.flatMap v).sum = (xs.map (fun x => (v x).sum)).sum := by
    induction xs with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons,List.sum_append,ih,List.map_cons,List.sum_cons]
  rw [expand]
  simp_rw [product r pairs_replay hw hp hq h g]
  simp

end
end JFlat.Disk.Spherical.Fixed
