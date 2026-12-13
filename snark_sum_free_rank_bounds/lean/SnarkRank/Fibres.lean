import SnarkRank.Census
/-! If the allowed differences contain no punctured three-space,
each fibre of a sum-free map has at most four elements.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Census
open HomologicalSnark Presentation
variable {m : Nat}
abbrev V (m : Nat) := BitVec m

def span : List (V m) → List (V m)
  | [] => [0]
  | v::vs => let s := span vs; s ++ s.map (· ^^^ v)

theorem closed (bs : List (V m)) {a b} (ha : a ∈ span bs) (hb : b ∈ span bs) :
    a ^^^ b ∈ span bs := by
  induction bs generalizing a b with
  | nil => simp [span] at *; simp [ha,hb]
  | cons x xs ih =>
    simp only [span,List.mem_append,List.mem_map] at ha hb ⊢
    rcases ha with ha|⟨i,hi,rfl⟩ <;> rcases hb with hb|⟨j,hj,rfl⟩
    · exact .inl (ih ha hb)
    · exact .inr ⟨_,ih ha hj,by ac_rfl⟩
    · exact .inr ⟨_,ih hi hb,by ac_rfl⟩
    · rw [show i ^^^ x ^^^ (j ^^^ x) = i ^^^ j ^^^ (x ^^^ x) by ac_rfl,
        BitVec.xor_self,BitVec.xor_zero]
      exact .inl (ih hi hj)

def neighbours (holes : List (V m)) (x : V m) :=
  holes.filter fun y => holes.contains (x ^^^ y)

def thin (holes : List (V m)) : Bool :=
  holes.all fun x =>
    let ns := neighbours holes x
    ns.all fun y => ns.all fun z => !ns.contains (y ^^^ z)

private theorem absent {a : V m} {xs : List (V m)} : xs.contains a = false ↔ a ∉ xs := by
  rw [← List.contains_iff_mem]
  cases xs.contains a <;> decide

theorem noCube {holes : List (V m)} (t : thin holes) (a b c : V m)
    (ha : a ∈ holes) (hb : b ∈ holes) (hc : c ∈ holes)
    (ab : a ^^^ b ∈ holes) (ac : a ^^^ c ∈ holes) (bc : b ^^^ c ∈ holes)
    (abc : a ^^^ (b ^^^ c) ∈ holes) : False := by
  simp only [thin,List.all_eq_true,Bool.not_eq_true',absent] at t
  exact t a ha b (List.mem_filter.mpr ⟨hb,List.contains_iff_mem.mpr ab⟩)
    c (List.mem_filter.mpr ⟨hc,List.contains_iff_mem.mpr ac⟩)
    (List.mem_filter.mpr ⟨bc,List.contains_iff_mem.mpr abc⟩)

private theorem cancel (x y z : V m) : (x ^^^ y) ^^^ (x ^^^ z) = y ^^^ z := by
  rw [show x ^^^ y ^^^ (x ^^^ z) = x ^^^ x ^^^ (y ^^^ z) by ac_rfl,BitVec.xor_self,
    BitVec.zero_xor]

private theorem four {holes : List (V m)} (t : thin holes) (vs : List (V m)) (nd : vs.Nodup)
    (diff : ∀ a ∈ vs, ∀ b ∈ vs, a ≠ b → a ^^^ b ∈ holes)
    (triple : ∀ a ∈ vs, ∀ b ∈ vs, ∀ c ∈ vs, ∀ d ∈ vs,
      a ^^^ b ^^^ c ≠ d → a ^^^ b ^^^ (c ^^^ d) ∈ holes) : vs.length ≤ 4 := by
  match vs with
  | [] | [_] | [_,_] => simp
  | a::b::c::ds =>
    have neq := nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at neq
    let xs := a::b::c::ds
    have ha : a ∈ xs := by simp [xs]
    have hb : b ∈ xs := by simp [xs]
    have hc : c ∈ xs := by simp [xs]
    have sub : xs ⊆ [a,b,c,a ^^^ b ^^^ c] := by
      intro d hd
      by_cases eq : d = a ∨ d = b ∨ d = c ∨ d = a ^^^ b ^^^ c
      · simpa using eq
      simp only [not_or] at eq
      exfalso
      apply noCube t (a ^^^ b) (a ^^^ c) (a ^^^ d)
      · exact diff a ha b hb neq.1.1
      · exact diff a ha c hc neq.1.2.1
      · exact diff a ha d hd (Ne.symm eq.1)
      · rw [cancel]; exact diff b hb c hc neq.2.1.1
      · rw [cancel]; exact diff b hb d hd (Ne.symm eq.2.1)
      · rw [cancel]; exact diff c hc d hd (Ne.symm eq.2.2.1)
      · rw [cancel a c d]
        exact triple a ha b hb c hc d hd (Ne.symm eq.2.2.2)
    exact nd.length_le_of_subset sub

private theorem sizeBound {α β : Type} (xs : List α) (f : α → List β)
    (h : ∀ i, (f i).length ≤ 4) : (xs.flatMap f).length ≤ xs.length * 4 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons]; have := h x; omega

theorem fibreBound (G : Presentation m) (bs holes : List (V m)) (t : thin holes)
    (nd : (span bs).Nodup) (cy : ∀ x ∈ span bs, G.IsCycle x)
    (sat : ∀ x ∈ span bs, x ≠ 0 → x ∉ holes → G.Forbidden x)
    (L : G.CycleMap r) (sf : L.SumFreeImage) : (span bs).length ≤ 2^r * 4 := by
  let target := List.ofFn fun i : Fin (2^r) => BitVec.ofFin i
  let fibre := fun y => (span bs).filter (fun x => L.read x == y)
  have sub : span bs ⊆ target.flatMap fibre := by
    intro x hx
    exact List.mem_flatMap.mpr ⟨L.read x,List.mem_ofFn.mpr ⟨(L.read x).toFin,rfl⟩,
      List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr rfl⟩⟩
  have zero (a b : V m) (ha : a ∈ span bs) (hb : b ∈ span bs) (eq : L.read a = L.read b) :
      L.read (a ^^^ b) = 0 := by
    rw [L.read_xor (cy _ ha) (cy _ hb),eq,BitVec.xor_self]
    rfl
  have hole (a b : V m) (ha : a ∈ span bs) (hb : b ∈ span bs)
      (eq : L.read a = L.read b) (ne : a ≠ b) : a ^^^ b ∈ holes := by
    apply Classical.byContradiction
    intro hn
    apply (sumFree_iff_kernel_avoids L).mp sf _ (sat _ (closed bs ha hb)
      (fun e => ne (BitVec.xor_eq_zero_iff.mp e)) hn)
    exact zero a b ha hb eq
  have bound (i) : (fibre i).length ≤ 4 := by
    apply four t _ (List.Pairwise.filter _ nd)
    · simp only [List.mem_filter,beq_iff_eq]
      rintro a ⟨ha,ea⟩ b ⟨hb,eb⟩
      exact hole _ _ ha hb (ea.trans eb.symm)
    · simp only [List.mem_filter,beq_iff_eq]
      rintro a ⟨ha,ea⟩ b ⟨hb,eb⟩ c ⟨hc,ec⟩ d ⟨hd,ed⟩ ne
      apply hole _ _ (closed bs ha hb) (closed bs hc hd)
      · rw [zero _ _ ha hb (ea.trans eb.symm),zero _ _ hc hd (ec.trans ed.symm)]
      · intro e
        apply ne
        rw [e,BitVec.xor_comm c d,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  simpa [target] using Nat.le_trans (nd.length_le_of_subset sub) (sizeBound target fibre bound)

def cert (G : Presentation m) (bs holes : List (V m)) (rows : List (List (Fin m))) :=
  let fs := enumerateFactors G.stars
  let im := (fs.map (linearForms rows)).eraseDups
  let vs := span bs
  factorsOK G && thin holes && decide vs.Nodup &&
    vs.all (fun x => G.stars.all fun s => (0::s.pairs).contains (x &&& s.mask)) &&
    vs.all (fun x => x == 0 || holes.contains x ||
      fs.any (fun a => fs.any fun b => fs.contains (x ^^^ a ^^^ b))) &&
    im.all (fun a => im.all fun b => !im.contains (a ^^^ b)) &&
    decide (0 < rows.length) && decide (2^(rows.length-1)*4 < vs.length)

theorem certified (G : Presentation m) (bs holes : List (V m)) (rows : List (List (Fin m)))
    (h : cert G bs holes rows) : G.HasRank rows.length := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,
    List.contains_iff_mem,Bool.not_eq_true',absent,Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ok,t⟩,nd⟩,cy⟩,sat⟩,sf⟩,pos⟩,big⟩ := h
  have exactF := (exactEnumeration G ok).2
  refine ⟨pos,⟨G.formMap rows,forms_give_upper_bound rows (fun x => (exactF x).mpr) ?_⟩,?_⟩
  · intro a ha b hb c hc h0
    simp only [List.mem_eraseDups] at sf
    apply sf _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)
    rw [BitVec.xor_eq_zero_iff.mp h0]
    exact List.mem_map_of_mem hc
  · rintro r _ ⟨L,hL⟩
    have bound := fibreBound G bs holes t nd cy (by
      intro x hx ne nh
      exact tripleFrom_forbidden (fun i => (exactF i).mp)
        ((sat x hx).resolve_left (fun a => a.elim ne nh))) L hL
    by_cases hlt : r < rows.length
    · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ rows.length-1 by omega)
      omega
    · omega

end SnarkRank.Census
