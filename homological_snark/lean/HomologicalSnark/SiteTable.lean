import HomologicalSnark.PetersenModel

/-! Finite matching plans for one or two expanded Petersen sites.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

noncomputable section
namespace HomologicalSnark.ActiveEdmonds

def fee (a b : Site) : ℤ := if a.1 = false ∧ b.1 = false ∧ a ≠ b then 1 else 0

def sites (L : List (Site × Site)) := L.flatMap fun x => [x.1,x.2]

def total (L : List (Site × Site)) := (L.map fun x => fee x.1 x.2).sum

def Board (tips : List Site) (L : List (Site × Site)) :=
  (∀ x ∈ L, fiveAdj x.1 x.2) ∧ (tips ++ sites L).Nodup ∧ (tips ++ sites L).length = 10

def Separate (a b : Site) (both : Bool) (n : ℤ) :=
  ∃ (p q r s : Site) (L : List (Site × Site)),
    fiveAdj a p ∧ fiveAdj a q ∧ (both = true → fiveAdj b r ∧ fiveAdj b s) ∧
    Board ([a,b,p,q] ++ (if both then [r,s] else [])) L ∧
    n = (fee a p + fee a q) + (if both then fee b r + fee b s else 0) + total L

def Coupled (a b p q : Site) (n : ℤ) :=
  ∃ L, Board [a,b,p,q] L ∧ n = (fee a p + fee b q + fee a b) + total L

theorem two_other_neighbours (a b : Site) (adj : fiveAdj a b) :
    ∃ p q, fiveAdj a p ∧ fiveAdj a q ∧ p ≠ b ∧ q ≠ b ∧ p ≠ q := by
  revert a b
  decide +kernel

namespace SiteTable

/- Number from the first site, reversing the two layers and doubling the
step if the first site lies on the inner ring. These numbers are only used
to propose witnesses. All conditions are checked on the original sites. -/
private def site (a : Site) (k : ℕ) : Site :=
  (if k < 5 then a.1 else !a.1, a.2 + (if a.1 then 2 else 1) * ⟨k % 5,Nat.mod_lt _ (by decide)⟩)

private def index (a x : Site) : ℕ :=
  (if x.1 = a.1 then 0 else 5) + ((if a.1 then 3 else 1) * (x.2 - a.2)).val

private def split (alt : Bool) : ℕ → Bool → ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)
  | 1, false => if alt then (4,5,0,0,[(2,7),(3,8),(6,9)]) else (4,5,0,0,[(2,3),(6,8),(7,9)])
  | 1, true => (4,5,2,6,[(3,8),(7,9)])
  | 2, false => if alt then (4,5,0,0,[(1,6),(3,8),(7,9)]) else (1,4,0,0,[(3,8),(5,7),(6,9)])
  | 2, true => if alt then (1,5,3,7,[(4,9),(6,8)]) else (1,4,3,7,[(5,8),(6,9)])
  | 3, false => if alt then (1,5,0,0,[(2,7),(4,9),(6,8)]) else (1,4,0,0,[(2,7),(5,8),(6,9)])
  | 3, true => if alt then (1,5,4,8,[(2,7),(6,9)]) else (1,4,2,8,[(5,7),(6,9)])
  | 4, false => if alt then (1,5,0,0,[(2,7),(3,8),(6,9)]) else (1,5,0,0,[(2,3),(6,8),(7,9)])
  | 4, true => (1,5,3,9,[(2,7),(6,8)])
  | 5, false => if alt then (1,4,0,0,[(2,7),(3,8),(6,9)]) else (1,4,0,0,[(2,3),(6,8),(7,9)])
  | 5, true => (1,4,7,8,[(2,3),(6,9)])
  | 6, false => if alt then (4,5,0,0,[(1,2),(3,8),(7,9)]) else (1,4,0,0,[(2,3),(5,8),(7,9)])
  | 6, true => if alt then (1,5,8,9,[(2,7),(3,4)]) else (1,4,8,9,[(2,3),(5,7)])
  | 7, false => if alt then (1,5,0,0,[(2,3),(4,9),(6,8)]) else (1,4,0,0,[(2,3),(5,8),(6,9)])
  | 7, true => if alt then (1,4,5,9,[(2,3),(6,8)]) else (1,4,2,5,[(3,8),(6,9)])
  | 8, false => if alt then (1,5,0,0,[(2,7),(3,4),(6,9)]) else (1,4,0,0,[(2,3),(5,7),(6,9)])
  | 8, true => if alt then (1,4,5,6,[(2,3),(7,9)]) else (1,4,3,5,[(2,7),(6,9)])
  | 9, false => if alt then (1,5,0,0,[(2,7),(3,4),(6,8)]) else (1,4,0,0,[(2,3),(5,7),(6,8)])
  | 9, true => if alt then (1,5,4,7,[(2,3),(6,8)]) else (1,4,6,7,[(2,3),(5,8)])
  | _, _ => (0,0,0,0,[])

private def common : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 1, 4, 2 => [(3,8),(5,7),(6,9)]
  | 1, 4, 6 => [(2,3),(5,8),(7,9)]
  | 1, 5, 2 => [(3,4),(6,8),(7,9)]
  | 1, 5, 6 => [(2,7),(3,8),(4,9)]
  | 4, 1, 3 => [(2,7),(5,8),(6,9)]
  | 4, 1, 9 => [(2,3),(5,7),(6,8)]
  | 4, 5, 3 => [(1,2),(6,8),(7,9)]
  | 4, 5, 9 => [(1,6),(2,7),(3,8)]
  | 5, 1, 7 => [(2,3),(4,9),(6,8)]
  | 5, 1, 8 => [(2,7),(3,4),(6,9)]
  | 5, 4, 7 => [(1,2),(3,8),(6,9)]
  | 5, 4, 8 => [(1,6),(2,3),(7,9)]
  | _, _, _ => []

private def decode (a : Site) (L : List (ℕ × ℕ)) :=
  L.map fun t => (site a t.1, site a t.2)

private structure Plan where
  p : Site
  q : Site
  r : Site
  s : Site
  L : List (Site × Site)

private def plan (a b : Site) (both alt : Bool) : Plan :=
  let (p,q,r,s,L) := split alt (index a b) both
  ⟨site a p,site a q,site a r,site a s,decode a L⟩

private def other (a b p q : Site) :=
  decode a (common (index a b) (index a p) (index a q))

private def valid (a b : Site) (both : Bool) (w : Plan) :=
  fiveAdj a w.p ∧ fiveAdj a w.q ∧ (both = true → fiveAdj b w.r ∧ fiveAdj b w.s) ∧
    Board ([a,b,w.p,w.q] ++ (if both then [w.r,w.s] else [])) w.L

private def cost (a b : Site) (both : Bool) (w : Plan) :=
  (fee a w.p + fee a w.q) + (if both then fee b w.r + fee b w.s else 0) + total w.L

private def jointCost (a b p q : Site) := (fee a p + fee b q + fee a b) + total (other a b p q)

private instance (tips L) : Decidable (Board tips L) := by unfold Board; infer_instance
private instance (a b both w) : Decidable (valid a b both w) := by unfold valid; infer_instance

private def near (a : Site) : Fin 3 → Site :=
  ![(a.1,a.2 + if a.1 then 2 else 1),(a.1,a.2 + if a.1 then 3 else 4),(!a.1,a.2)]

private theorem covers : ∀ a b, fiveAdj a b → ∃ i, near a i = b := by decide +kernel

private def options (a b : Site) (both : Bool) :=
  valid a b both (plan a b both false) ∧
    ((valid a b both (plan a b both true) ∧
      Odd (cost a b both (plan a b both false) - cost a b both (plan a b both true))) ∨
    (both = true ∧ fiveAdj a b ∧ ∀ i j, near a i ≠ b → near b j ≠ a →
      Board [a,b,near a i,near b j] (other a b (near a i) (near b j)) ∧
      Odd (cost a b both (plan a b both false) - jointCost a b (near a i) (near b j))))

private instance (a b both) : Decidable (options a b both) := by unfold options; infer_instance

set_option maxHeartbeats 4000000 in
private theorem check (a b : Site) : a ≠ b → ∀ both, options a b both := by
  obtain ⟨s,i⟩ := a
  obtain ⟨t,j⟩ := b
  cases s <;> cases t <;> fin_cases i <;> fin_cases j <;> decide +kernel

private theorem separate_of_valid {a b both w} (h : valid a b both w) :
    Separate a b both (cost a b both w) :=
  ⟨w.p,w.q,w.r,w.s,w.L,h.1,h.2.1,h.2.2.1,h.2.2.2,rfl⟩

end SiteTable

open SiteTable

/-- Opposite outer parities are attained separately unless the two
expanded sites are adjacent. In that case any permitted choice of the
ordinary pair of exits extends to a coupled plan of the opposite parity. -/
theorem site_plans (a b : Site) (ne : a ≠ b) (both : Bool) :
    (∃ n m, Separate a b both n ∧ Separate a b both m ∧ Odd (n-m)) ∨
    (both = true ∧ fiveAdj a b ∧ ∀ p q, fiveAdj a p → p ≠ b → fiveAdj b q → q ≠ a →
      ∃ n m, Separate a b both n ∧ Coupled a b p q m ∧ Odd (n-m)) := by
  obtain ⟨start,alt⟩ := check a b ne both
  rcases alt with ⟨w,diff⟩|⟨t,adj,c⟩
  · exact .inl ⟨_,_,separate_of_valid start,separate_of_valid w,diff⟩
  refine .inr ⟨t,adj,fun p q ap pb bq qa => ?_⟩
  obtain ⟨i,rfl⟩ := covers a p ap
  obtain ⟨j,rfl⟩ := covers b q bq
  obtain ⟨board,diff⟩ := c i j pb qa
  exact ⟨_,_,separate_of_valid start,⟨_,board,rfl⟩,diff⟩

end HomologicalSnark.ActiveEdmonds
end
