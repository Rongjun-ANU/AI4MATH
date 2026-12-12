import HomologicalSnark.MatchingReduction
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A contracted label has either two ends or none. Both shores of every
chosen split have odd order at least three.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CutDecomposition

def TwoEnds (G : Presentation m) := ∀ e : Fin m,
  (G.stars.flatMap starList).count e = 0 ∨ (G.stars.flatMap starList).count e = 2

theorem two_ends (I : EdgeIncidence G) : TwoEnds G := by
  intro e
  right
  have restore : ((List.finRange G.stars.length).map (fun v => G.stars[v.val])) = G.stars := by
    apply List.ext_getElem <;> simp
  have perm := I.flags.map Prod.fst
  have flags : ((List.finRange _).flatMap fun a => [a,a]).Perm (G.stars.flatMap starList) := by
    conv_rhs => rw [← restore,List.flatMap_map]
    simpa [List.map_flatMap,List.map_map,Function.comp_def] using perm
  have twice (xs : List (Fin _)) : (xs.flatMap fun a => [a,a]).count e = 2 * xs.count e := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      by_cases h : a = e <;> simp [ih,h]
      omega
  rw [← flags.count_eq,twice,List.nodup_iff_count_of_mem.mp (List.nodup_finRange _) e (List.mem_finRange _)]

private theorem incident_pos (ss : List (Star m)) (e : Fin m) :
    incident ss e ↔ 0 < (ss.flatMap starList).count e := by
  rw [List.count_pos_iff]
  simp [incident,List.mem_flatMap,starList,touches]

theorem Split.children_two_ends {G : Presentation m} (D : Split G) (valid : TwoEnds G) :
    TwoEnds D.leftGraph ∧ TwoEnds D.rightGraph := by
  have counts (e : Fin m) := (D.vertices.flatMap_right (f := starList)).count_eq e
  have nd : (starList D.cut).Nodup := by simpa [starList,and_assoc] using D.distinct
  have bound (e : Fin m) :
      ((D.leftGraph.stars.flatMap starList).count e = 0 ∨ (D.leftGraph.stars.flatMap starList).count e = 2) ∧
      ((D.rightGraph.stars.flatMap starList).count e = 0 ∨ (D.rightGraph.stars.flatMap starList).count e = 2) := by
    have sum := counts e
    simp only [List.flatMap_append,List.count_append] at sum
    have shared := D.shared e
    rw [incident_pos,incident_pos] at shared
    have mem : e ∈ starList D.cut ↔ touches D.cut e := by simp [starList,touches]
    have both := valid e
    simp only [Split.leftGraph,Split.rightGraph,List.flatMap_cons,List.count_append]
    by_cases h : touches D.cut e
    · have pos := shared.mpr h
      have cut := List.nodup_iff_count_of_mem.mp nd e (mem.mpr h)
      omega
    · have absent : ¬ (0 < (D.left.flatMap starList).count e ∧ 0 < (D.right.flatMap starList).count e) :=
        fun pos => h (shared.mp pos)
      have cut := List.count_eq_zero_of_not_mem (fun he => h (mem.mp he))
      rw [cut]
      simp only [Nat.zero_add]
      by_cases l : (D.left.flatMap starList).count e = 0
      · omega
      · have r : (D.right.flatMap starList).count e = 0 := by
          by_contra ne
          exact absent ⟨Nat.pos_of_ne_zero l,Nat.pos_of_ne_zero ne⟩
        omega
  exact ⟨fun e => (bound e).1,fun e => (bound e).2⟩

theorem even_vertices {G : Presentation m} (h : TwoEnds G) : Even G.stars.length := by
  let xs := G.stars.flatMap starList
  have total (ys : List (Fin m)) : ∑ e : Fin m, ys.count e = ys.length := by
    induction ys with
    | nil => simp
    | cons a ys ih => simp [List.count_cons,Finset.sum_add_distrib,ih,beq_iff_eq]
  have even : 2 ∣ ∑ e : Fin m, xs.count e := Finset.dvd_sum (fun e _ => by
    rcases h e with q|q <;> change 2 ∣ (G.stars.flatMap starList).count e <;> simp [q])
  have len (ss : List (Star m)) : (ss.flatMap starList).length = 3*ss.length := by
    induction ss with
    | nil => rfl
    | cons s ss ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,ih]; change 3 + _ = _; omega
  rw [total,show xs.length = _ from len G.stars] at even
  exact Nat.even_iff.mpr (by omega)

theorem Split.shore_orders {G : Presentation m} (D : Split G) (h : TwoEnds G) :
    Odd D.left.length ∧ 3 ≤ D.left.length ∧ Odd D.right.length ∧ 3 ≤ D.right.length := by
  obtain ⟨l,r⟩ := D.children_two_ends h
  have hl := Nat.even_iff.mp (even_vertices l)
  have hr := Nat.even_iff.mp (even_vertices r)
  change (D.left.length + 1) % 2 = 0 at hl
  change (D.right.length + 1) % 2 = 0 at hr
  have lowL := D.left_size
  have lowR := D.right_size
  exact ⟨Nat.odd_iff.mpr (by omega),by omega,Nat.odd_iff.mpr (by omega),by omega⟩

def ProperShores : {G : Presentation m} → Tree G → Prop
  | _, .leaf _ => True
  | _, .branch d l r => 3 ≤ d.left.length ∧ 3 ≤ d.right.length ∧ ProperShores l ∧ ProperShores r

theorem proper_shores {G : Presentation m} (t : Tree G) (h : TwoEnds G) : ProperShores t := by
  induction t with
  | leaf => trivial
  | branch d _ _ l r =>
    have p := d.shore_orders h
    exact ⟨p.2.1,p.2.2.2,l (d.children_two_ends h).1,r (d.children_two_ends h).2⟩

end HomologicalSnark.CutDecomposition
