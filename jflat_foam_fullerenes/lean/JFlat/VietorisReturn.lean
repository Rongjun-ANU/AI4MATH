/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.VietorisAnchors
import JFlat.VietorisOrder

/-! Map all sufficiently small words to the sample. On a common
piece this map preserves membership exactly. Its precision on
still smaller words is independent of the number of subdivisions. -/

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
noncomputable section
open Set Topology Rays
open scoped Classical

variable {x y z : XYZ} {r t δ ε R : ℝ} {S T : Piece} {v w q : Word} {L : List Piece}
variable {p : Word → XYZ} {n : ℕ} {A B : Op}
open Nerve (total)

def sample (q : Word) (p : Word → XYZ) := (order q).comp (fan p)

theorem carried
    (h : fan p (pt w) v ≠ 0) :
    ∀ x ∈ v, ∃ u : Word, u.Sublist w ∧ u ≠ [] ∧ p u = x := by
  exact fan_image (S:={x | ∃ u : Word, u.Sublist w ∧ u ≠ [] ∧ p u = x})
    (fun t i n => ⟨t,i,n,rfl⟩) h

theorem Choice.chain (k : Choice L r t δ q p) (a : Small (total L) r w)
    (h : fan p (pt w) v ≠ 0) (n : w ≠ []) :
    ∃ x ∈ w, ∃ P ∈ L, x ∈ P ∧ InSet v P := by
  suffices ∀ u, Small (total L) r u → ∀ l, fan p (pt u) l ≠ 0 → u ≠ [] →
      ∃ x ∈ u, ∃ P ∈ L, x ∈ P ∧ InSet l P from this w a v h n
  apply by_faces
  intro u ih b l e m
  obtain ⟨w',v',i,j,rfl⟩ := fan_face m e
  have g := (face i).1
  obtain ⟨x,d,P,o,f,z⟩ : ∃ x ∈ u, ∃ P ∈ L, x ∈ P ∧ InSet v' P := by
    by_cases y : w' = []
    · rw [y,fan_nil] at j
      obtain ⟨P,t,h⟩ := Intrinsic.total_iff.mp (b.1 _ (List.head_mem m))
      exact ⟨_,List.head_mem m,P,t,h,by simp [atom j,InSet]⟩
    obtain ⟨x,d,P,o,f,z⟩ := ih w' i (b.sub g) v' j y
    exact ⟨x,g.subset d,P,o,f,z⟩
  refine ⟨x,d,P,o,f,?_⟩
  intro y t
  rcases List.mem_cons.mp t with rfl|t
  · exact (k.covers _ b m).2 x d P o f
  exact z y t

theorem Choice.vertices (k : Choice L r t δ q p) (a : Small (total L) r w)
    (h : sample q p (pt w) v ≠ 0) : v ∈ base q L ∧
      ∀ x ∈ v, ∃ u : Word, u.Sublist w ∧ u ≠ [] ∧ p u = x := by
  obtain ⟨z,g,b⟩ := spread (order q) (c:=fan p (pt w)) h
  have f := carried g
  have sub : z ⊆ q := by
    intro x i
    obtain ⟨u,j,n,rfl⟩ := f x i
    exact (k.covers _ (a.sub j) n).1
  have i := order_sub sub b
  have m : v ⊆ z := fun _ e => (member.mp (i.subset e)).2
  refine ⟨simplex.mpr ⟨i.trans List.filter_sublist,?_⟩,fun x e => f x (m e)⟩
  by_cases n : w = []
  · rw [n,fan_nil] at g
    have r := atom g
    subst z
    exact .inl (by simpa using m)
  obtain ⟨_,_,P,t,_,u⟩ := k.chain a g n
  exact .inr ⟨P,t,fun x j => u x (m j)⟩

theorem Choice.same_piece (k : Choice L r t δ q p) (a : Small (total L) r w)
    (i : S ∈ L) (s : InSet w S) (h : sample q p (pt w) v ≠ 0) : InSet v S := by
  intro x m
  obtain ⟨u,g,n,rfl⟩ := (k.vertices a h).2 x m
  exact (k.covers _ (a.sub g) n).2 _ (List.head_mem n) S i (s _ (g.subset (List.head_mem n)))

theorem Choice.nearby (k : Choice L r t δ q p) (d : δ ≤ r) (b : ε ≤ δ)
    (a : Small (total L) ε w)
    (h : sample q p (pt w) v ≠ 0) (m : x ∈ w) : InSet v (Metric.closedBall x (t+ε)) := by
  intro y i
  obtain ⟨u,g,n,rfl⟩ := (k.vertices (a.mono (b.trans d)) h).2 y i
  have j := List.head_mem n
  exact (dist_triangle _ (u.head n) _).trans
    (add_le_add (k.close u ((a.sub g).mono b) _ j) (a.2 _ (g.subset j) _ m))

structure Model (L : List Piece) (q : Word) (r t δ ε : ℝ) (A B : Op) : Prop where
  uniq : q.Nodup
  count : tr (base q L) LinearMap.id = 1 - Sweep.euler (total L)
  out : Graded A
  back : Graded B
  out_d : Commutes A
  back_d : Commutes B
  out_nil : A (pt []) = pt []
  back_nil : B (pt []) = pt []
  small : ∀ w ∈ base q L, ∀ v, A (pt w) v ≠ 0 → Small (total L) ε v
  target : ∀ w, Small (total L) r w → ∀ v, B (pt w) v ≠ 0 → v ∈ base q L
  precise : ∀ w, Small (total L) δ w → ∀ v, A (B (pt w)) v ≠ 0 →
    InSet v (total L) ∧ ∀ x ∈ w, InSet v (Metric.closedBall x t)
  stays : ∀ w ∈ base q L, ∀ S ∈ L, InSet w S →
    ∀ v, B (A (pt w)) v ≠ 0 → InSet v S

theorem whole (i : S ∈ L) : S ⊆ total L :=
  fun _ h => Intrinsic.total_iff.mpr ⟨S,i,h⟩

theorem model (b : Blocks L) : ∃ r > 0, ∀ t > 0, ∃ δ > 0, δ ≤ r ∧ δ ≤ t ∧
    ∀ ε > 0, ε ≤ r → ∃ q A B, Model L q r t δ ε A B := by
  obtain ⟨r,a,f⟩ := choose_radius b
  refine ⟨r,a,?_⟩
  intro t e
  obtain ⟨u,h,j,q,p,k⟩ := f (t/2) (by linarith)
  let δ := min u (t/2)
  have c : δ ≤ u := min_le_left ..
  have y : δ ≤ t/2 := min_le_right ..
  refine ⟨δ,lt_min h (by linarith),c.trans j,by linarith,?_⟩
  intro ε e₀ er
  obtain ⟨n,m⟩ := fine (compact_total b) q.length e₀
  have out (w) (o : w ∈ base q L) (v) (l : refineMesh n (pt w) v ≠ 0) :
      Small (total L) ε v := by
    obtain ⟨i,z⟩ := simplex.mp o
    refine ⟨?_,m w (k.inside.sub i) i.length_le v l⟩
    rcases z with rfl|⟨P,g,s⟩
    · rw [refine_nil] at l
      simp [atom l,InSet]
    exact fun _ z => whole g (refine_inside n (b P g).2 s l _ z)
  refine ⟨q,refineMesh n,sample q p,k.uniq,euler_trace k.uniq (k.hits a) b,
    refine_grade _,(order_grade _).comp (fan_grade _),refine_map _,
    (order_map k.uniq).comp (fan_map _),refine_nil _,by simp [sample],out,
    fun _ w _ g => (k.vertices w g).1,?_,?_⟩
  · intro w o v l
    obtain ⟨z,m,g⟩ := spread (refineMesh n) l
    refine ⟨(out z (k.vertices ((o.mono c).mono j) m).1 v g).1,?_⟩
    intro x i
    have d : InSet z (Metric.closedBall x t) := by
      intro z' e'
      exact (show dist z' x ≤ t/2 + δ from k.nearby j c o m i _ e').trans (by linarith)
    exact refine_inside n (ball _ _) d g
  intro w o S i j v l
  obtain ⟨z,m,g⟩ := spread (sample q p) l
  have g' := out w o z m
  exact k.same_piece (g'.mono er) i (refine_inside n (b _ i).2 j m) g

theorem Model.trace_id (m : Model L q r t δ ε A B) (e : ε ≤ r) :
    tr (base q L) (B.comp A) = tr (base q L) LinearMap.id := by
  let C := B.comp A
  let H := (order q).comp (hom C)
  have f : Maps C (base q L) (base q L) := by
    intro w j v h
    obtain ⟨u,g,b⟩ := spread B (c:=A (pt w)) h
    exact m.target _ ((m.small _ j _ g).mono e) _ b
  have o (w) (j : w ∈ base q L) : order q (pt w) = pt w :=
    order_fixed m.uniq (simplex.mp j).1
  have z : Commutes C := m.back_d.comp m.out_d
  have g : C (pt []) = pt [] := by simp [C,m.out_nil,m.back_nil]
  apply trace_homotopy (maps_d q L) (C:=H)
  · intro w j v h
    obtain ⟨u,a,b⟩ := spread (order q) (c:=hom C (pt w)) h
    have d : InSet u {x | x ∈ q} := hom_image (S:={x | x ∈ q})
      (fun _ k => (simplex.mp j).1.subset k)
      (fun _ i _ t _ k => (simplex.mp (f _ (base_face j i) _ t)).1.subset k) a
    have y := order_sub (fun _ h => d _ h) b
    refine simplex.mpr ⟨y.trans List.filter_sublist,?_⟩
    rcases (simplex.mp j).2 with i|⟨P,l,i⟩
    · simp [i] at a
    have p := hom_image i (fun _ k => m.stays _ (base_face j k) _ l (i.sub k)) a
    exact .inr ⟨P,l,fun _ t => p _ (member.mp (y.subset t)).2⟩
  intro w j
  have b := agree (A:=order q) (B:=LinearMap.id) (C (pt w)) (fun _ h => o _ (f w j _ h))
  change d (order q (hom C (pt w))) = C (pt w) - pt w - order q (hom C (d (pt w)))
  rw [order_map m.uniq,hom_eq z g,map_sub,map_sub,b,LinearMap.id_apply,o w j]


def Close (C : Op) (S : Piece) (ε r : ℝ) :=
  ∀ w, Small S ε w → ∀ v, C (pt w) v ≠ 0 → InSet v S ∧
    ∀ x ∈ w, InSet v (Metric.closedBall x (r/4))

theorem Model.trace_loop {C : Op} (m : Model L q r t δ ε A B) (e : ε ≤ r/4)
    (e' : ε ≤ r) (a : Commutes C) (g : C (pt []) = pt [])
    (u : Close C (total L) ε r) :
    tr (base q L) (B.comp (C.comp A)) = 1 - Sweep.euler (total L) := by
  have k (w) (b : Small (total L) ε w) (v) (p : hom C (pt w) v ≠ 0) :
      Small (total L) r v := by
    by_cases z : w = []
    · simp [z] at p
    have j := List.head_mem z
    have f : InSet v (total L) := hom_image b.1 (fun _ i _ h => (u _ (b.sub i) _ h).1) p
    have i : InSet v (Metric.closedBall (w.head z) (r/2)) := by
      apply hom_image (w:=w) (A:=C) _ _ p
      · exact fun _ m => (b.2 _ m _ j).trans (by linarith)
      intro s l t h
      by_cases n : s = []
      · rw [n,g] at h
        simp [atom h,InSet]
      obtain ⟨y,y'⟩ := List.exists_mem_of_ne_nil _ n
      have b' := b.sub l
      intro x m'
      have p' := Metric.mem_closedBall.mp ((u _ b' _ h).2 _ y' _ m')
      exact (dist_triangle x y _).trans
        ((add_le_add p' (b.2 y (l.subset y') _ j)).trans (by linarith))
    refine ⟨f,fun x l y n => (dist_triangle_right x y (w.head z)).trans ?_⟩
    have h := add_le_add (Metric.mem_closedBall.mp (i _ l)) (Metric.mem_closedBall.mp (i _ n))
    exact h.trans (by linarith)
  rw [← m.count,← m.trace_id e']
  apply trace_homotopy (maps_d q L) (C:=B.comp ((hom C).comp A))
  · intro w i v h
    obtain ⟨z,f,j⟩ := spread B (c:=hom C (A (pt w))) h
    obtain ⟨w',l,o⟩ := spread (hom C) f
    exact m.target _ (k _ (m.small _ i _ l) _ o) _ j
  intro w _
  simp only [LinearMap.comp_apply]
  rw [m.back_d,hom_eq a g,map_sub B,map_sub B,m.out_d]


end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
