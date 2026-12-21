import HomologicalSnark.Outlets
import HomologicalSnark.SiteTable
import HomologicalSnark.Puncture

/-! Gluing disjoint partial matchings while recording their outer pentagon sums.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

def Fill (π : V → Site) (X : Finset V) (n : ℤ) :=
  ∃ M, Matches H X M ∧ (∑ e ∈ M, fee (π (H.left e)) (π (H.right e))) = n

def area (π : V → Site) (l : List Site) := Finset.univ.filter fun v => π v ∈ l

@[simp] theorem in_area (π : V → Site) (l : List Site) (v : V) :
    v ∈ area π l ↔ π v ∈ l := by simp [area]

theorem fee_flip (a b) : fee a b = fee b a := by
  simp only [fee,ne_eq]
  split_ifs <;> grind

theorem fee_total (π : V → Site) (M : H.Matching) :
    fiveSum H π (imatch H M) = ∑ e ∈ M.val, fee (π (H.left e)) (π (H.right e)) := by
  rw [fiveSum_apply,← Finset.univ_inter M.val,← Finset.sum_ite_mem]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e ∈ M.val <;> simp [imatch,h,fee]

variable {H : LooplessGraph V E} {π : V → Site} {X Y : Finset V} {n m : ℤ}

theorem Fill.join (h : Fill H π X n) (k : Fill H π Y m) (dis : Disjoint X Y) :
    Fill H π (X ∪ Y) (n+m) := by
  obtain ⟨A,ha,ea⟩ := h
  obtain ⟨B,hb,eb⟩ := k
  have d : Disjoint A B := Finset.disjoint_left.mpr fun e a b =>
    Finset.disjoint_left.mp dis (ha.1 e a).1 (hb.1 e b).1
  exact ⟨A ∪ B,ha.union hb dis,by rw [Finset.sum_union d,ea,eb]⟩

theorem fill_link {v w} (hit : linked H v w) :
    Fill H π {v,w} (fee (π v) (π w)) := by
  obtain ⟨d,hd⟩ := linked_ends H hit
  have eq : ∀ u, H.Incident u d ↔ u ∈ ({v,w} : Finset V) := by
    intro u
    unfold EndsOf at hd
    simp only [Incident,Finset.mem_insert,Finset.mem_singleton]
    grind
  refine ⟨{d},⟨?_,?_⟩,?_⟩
  · intro e he
    obtain rfl := Finset.mem_singleton.mp he
    exact ⟨(eq _).mp (.inl rfl),(eq _).mp (.inr rfl)⟩
  · exact fun u hu => ⟨d,⟨Finset.mem_singleton_self _,(eq u).mpr hu⟩,
      fun _ he => Finset.mem_singleton.mp he.1⟩
  · rw [Finset.sum_singleton]
    rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact fee_flip ..

theorem fill_empty : Fill H π ∅ 0 := by
  refine ⟨∅,?_,by simp⟩
  simp [Matches]

theorem fill_inside {M : Finset E} (ok : Matches H X M) {a} (sub : X ⊆ bag π a) :
    Fill H π X 0 := by
  refine ⟨M,ok,Finset.sum_eq_zero fun e he => ?_⟩
  obtain ⟨l,r⟩ := ok.1 e he
  simp [fee,(in_bag ..).mp (sub l),(in_bag ..).mp (sub r)]

theorem Fill.finish {x y e} (h : Fill H π (Finset.univ \ {x,y}) n)
    (ends : EndsOf H e x y) :
    ∃ M : H.Matching, e ∈ M.val ∧ fiveSum H π (imatch H M) = n + fee (π x) (π y) := by
  obtain ⟨A,ha,eq⟩ := h
  have uv : Matches H {x,y} {e} := by
    have eq : ∀ u, H.Incident u e ↔ u ∈ ({x,y} : Finset V) := by
      intro u
      unfold EndsOf at ends
      simp only [Incident,Finset.mem_insert,Finset.mem_singleton]
      grind
    refine ⟨?_,fun u hu => ⟨e,⟨Finset.mem_singleton_self _,(eq u).mpr hu⟩,
      fun _ he => Finset.mem_singleton.mp he.1⟩⟩
    intro d hd
    obtain rfl := Finset.mem_singleton.mp hd
    exact ⟨(eq _).mp (.inl rfl),(eq _).mp (.inr rfl)⟩
  have dis : Disjoint (Finset.univ \ {x,y}) ({x,y} : Finset V) := by simp
  have mat := ha.union uv dis
  rw [Finset.sdiff_union_of_subset (Finset.subset_univ _)] at mat
  have de : Disjoint A {e} := Finset.disjoint_left.mpr fun d a b =>
    Finset.disjoint_left.mp dis (ha.1 d a).1 (uv.1 d b).1
  refine ⟨⟨_,fun v => mat.2 v (Finset.mem_univ v)⟩,Finset.mem_union_right _ (Finset.mem_singleton_self _),?_⟩
  rw [fee_total]
  change ∑ d ∈ A ∪ {e}, fee (π (H.left d)) (π (H.right d)) = _
  rw [Finset.sum_union de,eq,Finset.sum_singleton]
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · rw [fee_flip]

namespace DeletedExpansion
variable {H : LooplessGraph V E} {e : E} {π : V → Site} {s : V → ℤ}
  (c : DeletedExpansion H e π s)
include c

theorem fill_ports {x y} (ends : EndsOf H e x y) (diff : π x ≠ π y) (neg : s x = -1)
    {m n} (hm : m ∈ plus π s (π x)) (hn : n ∈ plus π s (π x)) (ne : m ≠ n) :
    Fill H π (bag π (π x) \ {x,m,n}) 0 := by
  obtain ⟨dis,eq,sz⟩ := c.split_site (π x)
  obtain ⟨M,h⟩ := bag_matching H c.no dis sz
    (by rw [eq]; have := at_least_nine c.base.onto (π x); omega)
    (show x ∈ minus π s (π x) by simp [neg]) hm hn ne (c.neg_neighbour ends diff)
  rw [eq] at h
  exact fill_inside h Finset.sdiff_subset

end DeletedExpansion

end HomologicalSnark.ActiveEdmonds
end

/-! Matching and counting the singleton sites left after selecting boundary edges.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

theorem board_all {tips L} (h : Board tips L) (v : Site) : v ∈ tips ∨ v ∈ sites L := by
  have eq : (tips ++ sites L).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup h.2.1,h.2.2]
    decide
  have hv := Finset.mem_univ v
  rw [← eq,List.mem_toFinset,List.mem_append] at hv
  exact hv

def Lone (π : V → Site) (p : Site) := ∀ v w, π v = p → π w = p → v = w

theorem ordinary_area {π : V → Site} {p} (h : Lone π p) {v} (hv : π v = p) :
    bag π p = {v} := by
  ext w
  rw [in_bag,Finset.mem_singleton]
  exact ⟨fun hw => h w v hw hv,fun he => he.symm ▸ hv⟩

namespace DeletedExpansion
variable {H : LooplessGraph V E} {e : E} {π : V → Site} {s : V → ℤ}
  (c : DeletedExpansion H e π s)
include c

theorem ordinary (L : List (Site × Site)) (adj : ∀ x ∈ L, fiveAdj x.1 x.2)
    (nd : (sites L).Nodup) (single : ∀ p ∈ sites L, Lone π p) :
    Fill H π (area π (sites L)) (total L) := by
  induction L with
  | nil => simpa [area,sites,total] using (fill_empty (H:=H) (π:=π))
  | cons x L ih =>
    obtain ⟨p,q⟩ := x
    have eq : sites ((p,q)::L) = p :: q :: sites L := by simp [sites]
    rw [eq] at nd single ⊢
    rw [List.nodup_cons,List.nodup_cons] at nd
    obtain ⟨v,w,hv,hw,link⟩ := c.link_pair (adj _ List.mem_cons_self)
    have vp := ((plus_iff ..).mp hv).1
    have wq := ((plus_iff ..).mp hw).1
    have one := ordinary_area (single p (by simp)) vp
    have two := ordinary_area (single q (by simp)) wq
    have rest := ih (fun x hx => adj x (List.mem_cons_of_mem _ hx)) nd.2.2
      (fun r hr => single r (by simp [hr]))
    have piece : Fill H π {v,w} (fee p q) := by simpa [vp,wq] using (fill_link (π:=π) link)
    have dis : Disjoint ({v,w} : Finset V) (area π (sites L)) := by
      simp only [List.mem_cons,not_or] at nd
      simp [Finset.disjoint_left,vp,wq,nd]
    have setEq : area π (p :: q :: sites L) = ({v,w} : Finset V) ∪ area π (sites L) := by
      rw [show ({v,w} : Finset V) = {v} ∪ {w} by simp,← one,← two]
      ext u
      simp [or_assoc]
    rw [setEq]
    exact piece.join rest dis

theorem board_finish {x y} (ends : EndsOf H e x y) {tips L n} (board : Board tips L)
    (hx : π x ∈ tips) (hy : π y ∈ tips)
    (part : Fill H π (area π tips \ {x,y}) n) :
    ∃ M : H.Matching, e ∈ M.val ∧ fiveSum H π (imatch H M) = n + total L + fee (π x) (π y) := by
  have nd := List.nodup_append.mp board.2.1
  have dv {r} (h : r ∈ tips) (k : r ∈ sites L) : False := nd.2.2 _ h _ k rfl
  have lone (p) (h : p ∈ sites L) : Lone π p := by
    have l : p ≠ π x := by rintro rfl; exact dv hx h
    have r : p ≠ π y := by rintro rfl; exact dv hy h
    unfold EndsOf at ends
    exact c.away p (by grind) (by grind)
  have rest := c.ordinary L board.1 nd.2.1 lone
  have dis : Disjoint (area π tips \ {x,y}) (area π (sites L)) := by
    exact Finset.disjoint_left.mpr fun v hv hw =>
      dv ((in_area ..).mp (Finset.mem_sdiff.mp hv).1) ((in_area ..).mp hw)
  have eq : (area π tips \ {x,y}) ∪ area π (sites L) = Finset.univ \ {x,y} := by
    ext v
    have all := board_all board (π v)
    have no : π v ∈ tips → π v ∉ sites L := fun t => dv t
    simp only [Finset.mem_union,Finset.mem_sdiff,in_area,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton]
    grind
  have joined := part.join rest dis
  rw [eq] at joined
  exact joined.finish ends

theorem other_lone {x y} (ends : EndsOf H e x y) {p} (a : p ≠ π x) (b : p ≠ π y) :
    Lone π p := by
  unfold EndsOf at ends
  exact c.away p (by grind) (by grind)

theorem positive_lone {x y} (ends : EndsOf H e x y) (diff : π x ≠ π y)
    (pos : s x = 1) : Lone π (π x) := by
  unfold EndsOf at ends
  exact c.single (by grind) (by grind) (by grind)

end DeletedExpansion

end HomologicalSnark.ActiveEdmonds
end

/-! Matching one expanded vertex or two adjacent expanded vertices.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

namespace DeletedExpansion
variable {H : LooplessGraph V E} {e : E} {π : V → Site} {s : V → ℤ}
  (c : DeletedExpansion H e π s)
include c

theorem half {x y} (ends : EndsOf H e x y) (diff : π x ≠ π y) (neg : s x = -1)
    {p} (pa : p ≠ π x) (pb : p ≠ π y)
    {v w} (tv : Tip H π s (π x) p v) (hw : w ∈ plus π s (π x)) (vw : v ≠ w) :
    Fill H π ((bag π (π x) ∪ bag π p) \ {x,w}) (fee (π x) p) := by
  obtain ⟨hv,z,hz,l⟩ := tv
  have core := c.fill_ports ends diff neg hv hw vw
  obtain ⟨a,sv⟩ := (plus_iff ..).mp hv
  have lone := ordinary_area (c.other_lone ends pa pb) hz
  have edge : Fill H π {v,z} (fee (π x) p) := by simpa [a,hz] using fill_link (π:=π) l
  have dis : Disjoint (bag π (π x) \ {x,v,w}) ({v,z} : Finset V) := by
    simp only [Finset.disjoint_left,Finset.mem_sdiff,in_bag,Finset.mem_insert,Finset.mem_singleton]
    grind
  have joined := core.join edge dis
  rw [zero_add] at joined
  have setEq : (bag π (π x) \ {x,v,w}) ∪ {v,z} = (bag π (π x) ∪ bag π p) \ {x,w} := by
    have b := ((plus_iff ..).mp hw).1
    rw [lone]
    ext u
    simp only [Finset.mem_sdiff,in_bag,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    grind
  rwa [setEq] at joined

theorem full_pair {x y} (ends : EndsOf H e x y) (diff : π x ≠ π y) (neg : s x = -1)
    {p q} (ap : fiveAdj (π x) p) (aq : fiveAdj (π x) q) (pq : p ≠ q)
    (pb : p ≠ π y) (qb : q ≠ π y) :
    Fill H π (area π [π x,p,q] \ {x}) (fee (π x) p + fee (π x) q) := by
  obtain ⟨v,w,tv,⟨hw,z,hz,l⟩,vw⟩ := c.two_tips ends diff neg ap aq pq
  have pa := (five_ne _ _ ap).symm
  have qa := (five_ne _ _ aq).symm
  have half := c.half ends diff neg pa pb tv hw vw
  obtain ⟨a,sw⟩ := (plus_iff ..).mp hw
  have lone := ordinary_area (c.other_lone ends qa qb) hz
  have edge : Fill H π {w,z} (fee (π x) q) := by simpa [a,hz] using fill_link (π:=π) l
  have dis : Disjoint ((bag π (π x) ∪ bag π p) \ {x,w}) ({w,z} : Finset V) := by
    simp only [Finset.disjoint_left,Finset.mem_sdiff,in_bag,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_union]
    grind
  have joined := half.join edge dis
  have setEq : ((bag π (π x) ∪ bag π p) \ {x,w}) ∪ {w,z} = area π [π x,p,q] \ {x} := by
    have eq (u) : π u = q ↔ u = z := by rw [← in_bag,lone,Finset.mem_singleton]
    ext u
    simp only [Finset.mem_sdiff,in_bag,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      in_area,List.mem_cons,List.not_mem_nil,or_false,eq]
    grind
  rwa [setEq] at joined

theorem reserve {x y} (ends : EndsOf H e x y) (diff : π x ≠ π y) (neg : s x = -1)
    (adj : fiveAdj (π x) (π y)) {w} (hw : w ∈ plus π s (π x)) :
    ∃ p, fiveAdj (π x) p ∧ p ≠ π y ∧
      Fill H π ((bag π (π x) ∪ bag π p) \ {x,w}) (fee (π x) p) := by
  obtain ⟨p,q,ap,aq,pb,qb,pq⟩ := two_other_neighbours _ _ adj
  obtain ⟨u,v,tu,tv,ne⟩ := c.two_tips ends diff neg ap aq pq
  by_cases uw : u = w
  · subst u
    exact ⟨q,aq,qb,c.half ends diff neg (five_ne _ _ aq).symm qb tv hw ne.symm⟩
  exact ⟨p,ap,pb,c.half ends diff neg (five_ne _ _ ap).symm pb tu hw uw⟩

theorem common_pair {x y} (ends : EndsOf H e x y) (diff : π x ≠ π y)
    (neg : s x = -1) (other : s y = -1) (adj : fiveAdj (π x) (π y)) :
    ∃ p q, fiveAdj (π x) p ∧ p ≠ π y ∧ fiveAdj (π y) q ∧ q ≠ π x ∧
      (p ≠ q → Fill H π (area π [π x,π y,p,q] \ {x,y})
        (fee (π x) p + fee (π y) q + fee (π x) (π y))) := by
  obtain ⟨u,v,hu,hv,link⟩ := c.link_pair adj
  obtain ⟨p,ap,pb,l⟩ := c.reserve ends diff neg adj hu
  obtain ⟨q,bq,qa,r⟩ := c.reserve ends.flip diff.symm other (five_rev _ _ adj) hv
  refine ⟨p,q,ap,pb,bq,qa,fun pq => ?_⟩
  have pa := (five_ne _ _ ap).symm
  have qb := (five_ne _ _ bq).symm
  obtain ⟨a,su⟩ := (plus_iff ..).mp hu
  obtain ⟨b,sv⟩ := (plus_iff ..).mp hv
  have edge : Fill H π {u,v} (fee (π x) (π y)) := by simpa [a,b] using fill_link (π:=π) link
  let U := (bag π (π x) ∪ bag π p) \ {x,u}
  let W := (bag π (π y) ∪ bag π q) \ {y,v}
  have dis : Disjoint U W := by
    simp only [Finset.disjoint_left,U,W,Finset.mem_sdiff,in_bag,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_union]
    grind
  have dis' : Disjoint (U ∪ W) ({u,v} : Finset V) := by
    simp only [Finset.disjoint_left,U,W,Finset.mem_sdiff,in_bag,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_union]
    grind
  have eq : (U ∪ W) ∪ {u,v} = area π [π x,π y,p,q] \ {x,y} := by
    ext t
    simp only [U,W,Finset.mem_sdiff,in_bag,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      in_area,List.mem_cons,List.not_mem_nil,or_false]
    grind
  rw [← eq]
  exact (l.join r dis).join edge dis'

end DeletedExpansion

end HomologicalSnark.ActiveEdmonds
end

/-! Opposite parities through the same new label. The two witnesses cancel that label.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

def Through (e : E) (π : V → Site) (n : ℤ) :=
  ∃ M : H.Matching, e ∈ M.val ∧ fiveSum H π (imatch H M) = n

def Plans := ∀ (a b : Site), a ≠ b → ∀ both : Bool,
    (∃ n m, Separate a b both n ∧ Separate a b both m ∧ Odd (n-m)) ∨
    (both = true ∧ fiveAdj a b ∧ ∀ p q, fiveAdj a p → p ≠ b → fiveAdj b q → q ≠ a →
      ∃ n m, Separate a b both n ∧ Coupled a b p q m ∧ Odd (n-m))

namespace DeletedExpansion
variable {H : LooplessGraph V E} {e : E} {π : V → Site} {s : V → ℤ}
  (c : DeletedExpansion H e π s)
include c

theorem separate {x y} (ends : EndsOf H e x y) (diff : π x ≠ π y)
    (neg : s x = -1) {both n} (status : both = true ↔ s y = -1)
    (u : Separate (π x) (π y) both n) :
    Through H e π (n + fee (π x) (π y)) := by
  obtain ⟨p,q,r,t,L,ap,aq,b,board,rfl⟩ := u
  have nd := (List.nodup_append.mp board.2.1).1
  have base := (List.nodup_append.mp nd).1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at base
  have first := c.full_pair ends diff neg ap aq (q:=q) (by tauto) (by grind) (by grind)
  apply c.board_finish ends board (by simp) (by simp)
  cases both with
  | false =>
    have pos := (c.base.unit y).resolve_right fun h => by simp [h] at status
    have lone := c.positive_lone ends.flip diff.symm pos
    have eq : area π ([π x,π y,p,q] ++ (if false then [r,t] else [])) \ {x,y} =
        area π [π x,p,q] \ {x} := by
      have iff (v) : π v = π y ↔ v = y := ⟨fun h => lone _ _ h rfl,by rintro rfl; rfl⟩
      ext v
      simp only [Bool.false_eq_true,↓reduceIte,List.append_nil,Finset.mem_sdiff,
        Finset.mem_insert,Finset.mem_singleton,in_area,List.mem_cons,List.not_mem_nil,or_false,iff]
      grind
    rw [eq,if_neg (by decide),add_zero]
    exact first
  | true =>
    obtain ⟨br,bt⟩ := b rfl
    simp only [↓reduceIte,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,
      List.not_mem_nil,not_or] at nd
    have second := c.full_pair ends.flip diff.symm (status.mp rfl) br bt
      (by grind) (by grind) (by grind)
    have dis : Disjoint (area π [π x,p,q] \ {x}) (area π [π y,r,t] \ {y}) := by
      simp only [Finset.disjoint_left,Finset.mem_sdiff,in_area,List.mem_cons,Finset.mem_singleton,
        List.not_mem_nil,or_false]
      grind
    have eq : area π ([π x,π y,p,q] ++ (if true then [r,t] else [])) \ {x,y} =
        (area π [π x,p,q] \ {x}) ∪ (area π [π y,r,t] \ {y}) := by
      ext v
      simp only [↓reduceIte,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        in_area,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
      grind
    rw [eq]
    exact first.join second dis

theorem through_pair (plan : Plans) {x y} (ends : EndsOf H e x y) (diff : π x ≠ π y)
    (neg : s x = -1) :
    ∃ n m, Through H e π n ∧ Through H e π m ∧ Odd (n-m) := by
  let both := decide (s y = -1)
  have status : both = true ↔ s y = -1 := decide_eq_true_iff
  rcases plan (π x) (π y) diff both with ⟨n,m,u,v,h⟩|⟨b,adj,f⟩
  · exact ⟨_,_,c.separate ends diff neg status u,c.separate ends diff neg status v,
      by rwa [add_sub_add_right_eq_sub]⟩
  obtain ⟨p,q,ap,pb,bq,qa,work⟩ := c.common_pair ends diff neg (status.mp b) adj
  obtain ⟨n,m,u,⟨L,board,cost⟩,odd⟩ := f p q ap pb bq qa
  have pq : p ≠ q := by
    have nd := (List.nodup_append.mp board.2.1).1
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
    tauto
  have v : Through H e π (m + fee (π x) (π y)) := by
    rw [cost]
    exact c.board_finish ends board (by simp) (by simp) (work pq)
  exact ⟨_,_,c.separate ends diff neg status u,v,by rwa [add_sub_add_right_eq_sub]⟩

theorem cannot_expand (plan : Plans) (fail : Failure H) (coord : Coordinate H e)
    (test : ParityTest (deletion H e) π) {x y} (ends : EndsOf H e x y) (diff : π x ≠ π y)
    (neg : s x = -1) : False := by
  obtain ⟨n,m,⟨M,hm,eq⟩,⟨N,hn,er⟩,odd⟩ := c.through_pair plan ends diff neg
  have h : imatch H M - imatch H N ∈ integralSpace H :=
    Submodule.sub_mem _ (Submodule.subset_span ⟨M,rfl⟩) (Submodule.subset_span ⟨N,rfl⟩)
  have ev := even_off H fail coord test h (by simp [imatch,hm,hn])
  rw [map_sub,eq,er] at ev
  exact (Int.not_even_iff_odd.mpr odd) ev

end DeletedExpansion

theorem coordinate_excluded (plan : Plans) (swap : NineExchange H)
    (fail : Failure H) (no : ∀ S, ¬ InternalTight H S) (large : 12 ≤ Fintype.card V)
    {e} (coord : Coordinate H e) (defect : PetersenDefect (deletion H e)) : False := by
  obtain ⟨π,s,h,test⟩ := defect
  have c := deleted_expansion H fail no large coord h
  by_cases same : π (H.left e) = π (H.right e)
  · obtain ⟨w,mem,odd,off,_⟩ := c.same_exchange swap same
    exact (Int.not_even_iff_odd.mpr odd) (even_off H fail coord test mem (off e (.inl rfl)))
  have ends : EndsOf H e (H.left e) (H.right e) := .inl ⟨rfl,rfl⟩
  have l := (h.unit _).resolve_right (c.cannot_expand plan fail coord test ends same)
  have r := (h.unit _).resolve_right (c.cannot_expand plan fail coord test ends.flip (Ne.symm same))
  have inj : Function.Injective π := by
    intro v w eq
    by_cases a : π w = π (H.left e)
    · exact c.positive_lone ends same l _ _ (eq.trans a) a
    by_cases b : π w = π (H.right e)
    · exact c.positive_lone ends.flip (Ne.symm same) r _ _ (eq.trans b) b
    exact c.away _ a b v w eq rfl
  have size := Fintype.card_le_of_injective π inj
  have ten : Fintype.card Site = 10 := by decide
  omega

end HomologicalSnark.ActiveEdmonds
end
