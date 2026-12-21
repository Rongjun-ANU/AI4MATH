/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.VietorisReturn

/-! Compare the traces in two different spaces. The point maps are
required to be continuous only on the compact unions they connect. -/

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
noncomputable section
open Set Topology Rays
open scoped Classical

variable {x y z : XYZ} {r t δ ε R : ℝ} {S T : Piece} {v w q : Word} {L : List Piece}
variable {p : Word → XYZ} {n : ℕ} {A B : Op}
open Nerve (total)

variable {f g : XYZ → XYZ} {M : List Piece} {u : Word} {C D : Op}
  {ρ θ σ η : ℝ}

def push (f : XYZ → XYZ) := extend fun w => pt (w.map f)

@[simp] theorem push_pt (f : XYZ → XYZ) (w : Word) : push f (pt w) = pt (w.map f) :=
  run _ _

theorem push_grade (f : XYZ → XYZ) : Graded (push f) := by
  intro w v i
  rw [push_pt] at i
  rw [atom i,List.length_map]

theorem push_map (f : XYZ → XYZ) : Commutes (push f) := by
  have p (x : XYZ) (c) : push f (cone x c) = cone (f x) (push f c) := by
    apply agree (A:=(push f).comp (cone x)) (B:=(cone (f x)).comp (push f))
    intro w _
    simp
  apply commutes
  intro w
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [remove,map_sub,p,← ih,push_pt,push_pt,List.map_cons,remove]

def Bound (S : Piece) (f : XYZ → XYZ) (ε δ : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ ε → dist (f x) (f y) ≤ δ

theorem radius (s : IsCompact S) (a : ContinuousOn f S) (e : 0 < δ) :
    ∃ ε > 0, Bound S f ε δ := by
  obtain ⟨r,h,j⟩ := Metric.uniformContinuousOn_iff.mp
    (s.uniformContinuousOn_of_continuous a) δ e
  exact ⟨r/2,by linarith,fun x i y k u => (j _ i _ k (u.trans_lt (by linarith))).le⟩

theorem Bound.shrink (k : Bound S f r δ) (e : ε ≤ r) : Bound S f ε δ :=
  fun x i y j d => k x i y j (d.trans e)

theorem image_small (s : MapsTo f S T) (a : Bound S f ε δ) (b : Small S ε w) :
    Small T δ (w.map f) := by
  constructor
  · intro y m
    obtain ⟨x,i,rfl⟩ := List.mem_map.mp m
    exact s (b.1 _ i)
  intro x i y j
  obtain ⟨u,l,rfl⟩ := List.mem_map.mp i
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp j
  exact a u (b.1 _ l) v (b.1 _ k) (b.2 u l v k)

def across (A : Op) (f : XYZ → XYZ) (D : Op) := D.comp ((push f).comp A)

theorem cross_maps (a : Model L q r t δ ε A B) (b : Model M u ρ θ σ η C D)
    (s : MapsTo f (total L) (total M)) (k : Bound (total L) f ε σ) (i : σ ≤ ρ) :
    Maps (across A f D) (base q L) (base u M) := by
  intro w h v m
  obtain ⟨z,e,l⟩ := spread (D.comp (push f)) (c:=A (pt w)) m
  rw [LinearMap.comp_apply,push_pt] at l
  exact b.target _ ((image_small s k (a.small _ h _ e)).mono i) _ l

def roundTrip (f g : XYZ → XYZ) (C D : Op) :=
  (push g).comp (C.comp (D.comp (push f)))

theorem trip_close (b : Model M u ρ θ σ η C D)
    (s : MapsTo f S (total M)) (a : MapsTo g (total M) S) (e : LeftInvOn g f S)
    (k : Bound S f ε σ) (l : Bound (total M) g θ (r/4)) :
    Close (roundTrip f g C D) S ε r := by
  intro w h v m
  simp only [roundTrip,LinearMap.comp_apply,push_pt] at m
  obtain ⟨z,i,j⟩ := spread (push g) m
  rw [push_pt] at j
  rw [atom j]
  obtain ⟨y,p⟩ := b.precise _ (image_small s k h) _ i
  constructor
  · intro _ o
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp o
    exact a (y x m)
  intro x o _ m
  obtain ⟨z',h',rfl⟩ := List.mem_map.mp m
  have d := l z' (y _ h') (f x) (s (h.1 x o)) (p _ (List.mem_map_of_mem o) z' h')
  rw [e (h.1 x o)] at d
  exact d

theorem cross_trace (a : Model L q r t δ ε A B) (b : Model M u ρ θ σ η C D)
    (s : MapsTo f (total L) (total M)) (h : MapsTo g (total M) (total L))
    (e : LeftInvOn g f (total L)) (i : ε ≤ r/4) (j : ε ≤ r)
    (k : Bound (total L) f ε σ) (l : Bound (total M) g θ (r/4)) :
    tr (base q L) ((across C g B).comp (across A f D)) = 1 - Sweep.euler (total L) := by
  have w : Commutes (roundTrip f g C D) :=
    (push_map g).comp (b.out_d.comp (b.back_d.comp (push_map f)))
  have n : roundTrip f g C D (pt []) = pt [] := by
    simp [roundTrip,b.back_nil,b.out_nil]
  exact a.trace_loop i j w n (trip_close b s h e k l)

theorem compare (a : Blocks L) (b : Blocks M)
    (s : MapsTo f (total L) (total M)) (h : MapsTo g (total M) (total L))
    (e : LeftInvOn g f (total L)) (i : LeftInvOn f g (total M))
    (j : ContinuousOn f (total L)) (k : ContinuousOn g (total M)) :
    Sweep.euler (total L) = Sweep.euler (total M) := by
  obtain ⟨r,r₀,P⟩ := model a
  obtain ⟨ρ,ρ₀,Q⟩ := model b
  obtain ⟨t,t₀,l⟩ := radius (compact_total a) j (show 0 < ρ/4 by linarith)
  obtain ⟨θ,θ₀,m⟩ := radius (compact_total b) k (show 0 < r/4 by linarith)
  obtain ⟨δ,δ₀,δr,_,p⟩ := P t t₀
  obtain ⟨σ,σ₀,σρ,_,q⟩ := Q θ θ₀
  obtain ⟨v,v₀,F⟩ := radius (compact_total a) j σ₀
  obtain ⟨w,w₀,G⟩ := radius (compact_total b) k δ₀
  let ε := min v (r/4)
  let η := min w (ρ/4)
  have d : ε ≤ r/4 := min_le_right ..
  have o : η ≤ ρ/4 := min_le_right ..
  have x : ε ≤ r := by linarith
  have y : η ≤ ρ := by linarith
  obtain ⟨u,A,B,z⟩ := p ε (lt_min v₀ (by linarith)) x
  obtain ⟨u',C,D,z'⟩ := q η (lt_min w₀ (by linarith)) y
  have f' : Bound (total L) f ε σ := F.shrink (min_le_left ..)
  have g' : Bound (total M) g η δ := G.shrink (min_le_left ..)
  have t := trace_swap (cross_maps z z' s f' σρ) (cross_maps z' z h g' δr)
    (z'.back.comp ((push_grade f).comp z.out))
  rw [cross_trace z z' s h e d x f' m,cross_trace z' z h s i o y g' l] at t
  exact sub_right_inj.mp t

def act (a : S ≃ₜ T) (x : XYZ) : XYZ := if i : x ∈ S then a ⟨x,i⟩ else 0

theorem act_mem (a : S ≃ₜ T) : MapsTo (act a) S T := by
  intro x i
  rw [act,dite_eq_left i]
  exact Subtype.property _

theorem act_left (a : S ≃ₜ T) : LeftInvOn (act a.symm) (act a) S := by
  intro x i
  simp [act,i]

theorem act_cont (a : S ≃ₜ T) : ContinuousOn (act a) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have e : S.domRestrict (act a) = fun x => (a x).val := by
    funext x
    change act a x.val = _
    rw [act,dite_eq_left x.property]
  rw [e]
  exact continuous_subtype_val.comp a.continuous

/-- Invariance for arbitrary homeomorphisms of finite unions of
compact convex sets, including empty unions and lower-dimensional pieces. -/
theorem homeomorphic (a : Covered S) (b : Covered T) (e : S ≃ₜ T) :
    Sweep.euler S = Sweep.euler T := by
  obtain ⟨L,l,rfl⟩ := Nerve.exists_cover a
  obtain ⟨M,m,rfl⟩ := Nerve.exists_cover b
  exact compare l m (act_mem e) (act_mem e.symm) (act_left e) (act_left e.symm)
    (act_cont e) (act_cont e.symm)


end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
