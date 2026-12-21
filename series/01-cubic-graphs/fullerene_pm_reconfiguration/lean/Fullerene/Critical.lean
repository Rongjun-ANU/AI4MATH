-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Refine
namespace Fullerene.Sign
set_option maxHeartbeats 0
set_option maxRecDepth 32768
variable {p q n m B : Nat} {u v : Word}

def bottom (w : Word) := (w.head?,node w.tail)

def criticalB (p q m B : Nat) :=
  let odd := byBit p q m true
  let even := byBit p q m false
  !odd.isEmpty && odd.all fun x =>
    (odd.all fun y => x == y || 8 < dist x y) &&
    (even.any fun y => bottom x == bottom y && dist x y == B)

structure Case (p q m B : Nat) : Prop where
  width : Width p
  pos : 1 ≤ m
  large : 8 < B
  short : B < 8*(m+1)
  gap : Barrier p q B
  test : criticalB p q m B = true
  early : ∀ {t}, 1 ≤ t → t < m → Joined (Sec p t q) 8
  even : Whole p m q false
  late : ∀ {t}, m < t → ∀ s, Whole p t q s

theorem signed_mem {s : Bool} (hp : Width p) :
    u ∈ byBit p q n s ↔ Sec p n q u ∧ seam u = s := by
  simp only [byBit,List.mem_filter,mem_words hp,beq_iff_eq]

theorem out (C : Case p q m B) (a : Sec p m q u) (s : seam u = true) :
    (∀ v, Sec p m q v → seam v = true → u = v ∨ 8 < dist u v) ∧
    ∃ v, Sec p m q v ∧ seam v = false ∧ bottom u = bottom v ∧ dist u v = B := by
  have x := (signed_mem C.width).mpr ⟨a,s⟩
  have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp C.test).2 u x
  obtain ⟨d,e⟩ := (Bool.and_eq_true _ _).mp h
  constructor
  · intro v b t
    have z := List.all_eq_true.mp d v ((signed_mem C.width).mpr ⟨b,t⟩)
    simpa only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] using z
  · obtain ⟨v,hv,h⟩ := List.any_eq_true.mp e
    have b := (signed_mem C.width).mp hv
    obtain ⟨i,j⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨v,b.1,b.2,eq_of_beq i,eq_of_beq j⟩

theorem single (C : Case p q m B) (le : m ≤ n) (x : Sec p n q u)
    (y : Sec p n q v) (e : seam u ≠ seam v) (d : dist u v = B) : Cycle p n u v := by
  refine (single_iff C.width x.1 y.1).mpr ⟨fun f => e (congrArg seam f),?_⟩
  intro w hw mid
  have sw : Sec p n q w := by
    refine ⟨hw,?_⟩
    by_cases z : holes w = q
    · exact z
    have a := crossing_gap C.width x.1 hw (x.2 ▸ Ne.symm z)
    have b := crossing_gap C.width hw y.1 (y.2 ▸ z)
    have lt := C.short
    omega
  by_cases same : seam u = seam w
  · have z := C.gap sw y (fun f => e (same.trans f))
    exact .inl (dist_zero.mp (show dist u w = 0 by omega)).symm
  · have z := C.gap x sw same
    exact .inr (dist_zero.mp (show dist w v = 0 by omega))

theorem onset (C : Case p q m B) (x : Sec p m q u) (s : seam u = true) :
    ∃ v, Sec p m q v ∧ seam v = false ∧ bottom u = bottom v ∧
    dist u v = B ∧ Cycle p m u v := by
  obtain ⟨y,t,b,e,d⟩ := (out C x s).2
  exact ⟨y,t,b,e,d,single C (Nat.le_refl _) x t (by simp [s,b]) d⟩

theorem pad_same (x : Sec p n q u) (y : Sec p n q v) (e : bottom u = bottom v) :
    bottom (pad u) = bottom (pad v) ∧ dist (pad u) (pad v) = dist u v := by
  obtain ⟨⟨g,a,rfl,_⟩,_⟩ := x
  obtain ⟨⟨f,b,rfl,_⟩,_⟩ := y
  simp only [bottom,List.head?_cons,List.tail_cons,Prod.mk.injEq,Option.some.injEq] at e
  simp only [bottom,pad,List.head?_cons,List.tail_cons,dist,e.1,e.2,cost_self,Nat.zero_add]
  exact ⟨rfl,trivial⟩

theorem bridge (C : Case p q m B) (le : m ≤ n) :
    ∃ x y, Sec p n q x ∧ Sec p n q y ∧ seam x = true ∧ seam y = false ∧
      bottom x = bottom y ∧ dist x y = B ∧ Cycle p n x y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction j with
  | zero =>
    have h : (byBit p q m true).isEmpty = false := by
      have a := ((Bool.and_eq_true _ _).mp C.test).1
      simpa using a
    have non : ∃ x, x ∈ byBit p q m true := by
      cases e : byBit p q m true with
      | nil => simp [e] at h
      | cons x xs => exact ⟨x,by simp⟩
    obtain ⟨x,hx⟩ := non
    obtain ⟨x₁,x₂⟩ := (signed_mem C.width).mp hx
    obtain ⟨y,t,b,e,d,g⟩ := onset C x₁ x₂
    exact ⟨x,y,x₁,t,x₂,b,e,d,g⟩
  | succ j ih =>
    obtain ⟨x,y,hx,hy,a,b,e,d,_⟩ := ih
    obtain ⟨z,f⟩ := pad_same hx hy e
    have sx := pad_mem C.width hx
    have sy := pad_mem C.width hy
    have x' := (pad_seam x).trans a
    have y' := (pad_seam y).trans b
    exact ⟨_,_,sx,sy,x',y',z,f.trans d,single C (by omega) sx sy
      (by simp [x',y']) (f.trans d)⟩

theorem rigid (C : Case p q m B) (x : Sec p m q u) (s : seam u = true)
    (h : Walk (PM p m) (Sec p m q) 8 u v) : u = v := by
  have aux (a b : Word) (ha : Sec p m q a) (hb : Sec p m q b)
      (d : dist a b ≤ 8) : (a = u) = (b = u) := by
    apply propext
    constructor
    · rintro rfl
      exact ((out C x s).1 _ hb ((stable C.gap C.large ha hb d).symm.trans s)).resolve_right
        (by omega) |>.symm
    · rintro rfl
      exact ((out C x s).1 _ ha ((stable C.gap C.large ha hb d).trans s)).resolve_right
        (by rw [dist_symm]; omega) |>.symm
  exact (Eq.mp (h.invariant (fun a => a = u) aux) rfl).symm

/-- Complete classification at bound eight in the three split sectors. -/
theorem classify (C : Case p q m B) (hn : 1 ≤ n) (x : Sec p n q u) (y : Sec p n q v) :
    Route p n (fun w => holes w = q) 8 u v ↔
    seam u = seam v ∧ (n = m → seam u = true → u = v) := by
  rw [route_iff (S := Sec p n q) C.width (fun _ => Iff.rfl)]
  constructor
  · intro h
    refine ⟨h.invariant seam (fun _ _ => stable C.gap C.large),?_⟩
    rintro rfl s
    exact rigid C x s h
  · rintro ⟨eq,fix⟩
    apply induced_walk C.width (by omega)
    by_cases less : n < m
    · exact C.early hn less x y
    by_cases same : n = m
    · subst n
      cases z : seam u with
      | false => exact C.even x y z (eq.symm.trans z)
      | true =>
        have ee := fix rfl z
        rw [ee]; exact .refl y
    exact C.late (by omega) _ x y eq rfl

end Fullerene.Sign
