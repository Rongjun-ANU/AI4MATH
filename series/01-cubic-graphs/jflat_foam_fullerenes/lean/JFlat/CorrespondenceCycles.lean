/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Correspondence
import JFlat.StateCycle

/-! A change of presentations of two consecutive saddles induces an
isomorphism of the homology quotients, respecting homogeneous cycle
representatives. There are no finiteness conditions on the test sets. -/
namespace JFlat.Disk.Correspondence
noncomputable section
open StateDegree Module Submodule

variable {A B C U V W : Boundary} {P : Correspondence A U}
  {Q : Correspondence B V} {R : Correspondence C W}
  {f : Saddle A B} {g : Saddle B C} {i : Saddle U V} {j : Saddle V W}
  {a : StateDegree B} {b : StateDegree V}

theorem apply_match (h : P.Matches Q f i) (v : A.State) :
    i.induced (P.equiv v) = Q.equiv (f.induced v) :=
  LinearMap.congr_fun (P.commute Q h) v

theorem range (h : P.Matches Q f i) (v : B.State) :
    Q.equiv v ∈ LinearMap.range i.induced ↔ v ∈ LinearMap.range f.induced := by
  constructor
  · rintro ⟨u,e⟩
    obtain ⟨x,rfl⟩ := P.equiv.surjective u
    rw [apply_match h] at e
    exact ⟨x,Q.equiv.injective e⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,apply_match h x⟩

theorem image_iff {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    (e : X ≃ₗ[F] Y) (p : Submodule F X) (v : X) :
    e v ∈ p.map e.toLinearMap ↔ v ∈ p := by
  constructor
  · rintro ⟨u,m,k⟩
    exact e.injective k ▸ m
  · exact fun m => ⟨v,m,rfl⟩

theorem kernel (h : Q.Matches R g j) :
    (LinearMap.ker g.induced).map Q.equiv.toLinearMap = LinearMap.ker j.induced := by
  ext v
  obtain ⟨x,rfl⟩ := Q.equiv.surjective v
  rw [image_iff,LinearMap.mem_ker,LinearMap.mem_ker,apply_match h]
  exact ⟨fun eq => by rw [eq,map_zero],fun eq => R.equiv.injective (eq.trans (map_zero _).symm)⟩

def cycles (h : Q.Matches R g j) :=
  Q.equiv.ofSubmodules _ _ (kernel h)

theorem edges_map (h : P.Matches Q f i) (k : Q.Matches R g j) :
    (StateDegree.edges f g).map (cycles k).toLinearMap = StateDegree.edges i j := by
  ext v
  obtain ⟨x,rfl⟩ := (cycles k).surjective v
  rw [image_iff]
  exact (range h x.val).symm

def homology (h : P.Matches Q f i) (k : Q.Matches R g j) :=
  Submodule.Quotient.equiv _ _ _ (edges_map h k)

theorem corner (h : P.Matches Q f i) (k : Q.Matches R g j)
    {n r s t : ℕ} (e : StateCorner f.induced g.induced n r s t) :
    StateCorner i.induced j.induced n r s t := by
  refine ⟨Q.equiv.finrank_eq.symm.trans e.1,
    (transported_rank P.equiv.surjective Q.equiv.bijective (P.commute Q h)).trans e.2.1,
    (transported_rank Q.equiv.surjective R.equiv.bijective (Q.commute R k)).trans e.2.2.1,
    ?_,(homology h k).finrank_eq.symm.trans e.2.2.2.2⟩
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := P.equiv.surjective v
  rw [LinearMap.comp_apply,apply_match h,apply_match k,← LinearMap.comp_apply,
      e.2.2.2.1,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

theorem graded_cycles (h : P.Matches Q f i) (k : Q.Matches R g j)
    (m : Q.Graded a b) {ds : Array ℤ} (e : Cycles a f g ds) : Cycles b i j ds := by
  obtain ⟨l,hl,t⟩ := e
  refine ⟨(cycles k).toLinearMap.comp l,(homology h k).bijective.comp hl,?_⟩
  intro u
  rw [← Q.pieces m]
  exact ⟨_,t u,rfl⟩

theorem exact_at (h : P.Matches Q f i) (k : Q.Matches R g j)
    (m : Q.Graded a b) {d : ℤ}
    (e : ∀ v ∈ a.piece d, g.induced v = 0 → v ∈ LinearMap.range f.induced) :
    ∀ v ∈ b.piece d, j.induced v = 0 → v ∈ LinearMap.range i.induced := by
  rw [← Q.pieces m]
  rintro _ ⟨v,hv,rfl⟩ z
  exact (range h v).mpr (e v hv (R.equiv.injective ((apply_match k v).symm.trans
    (z.trans (map_zero R.equiv).symm))))

end
end JFlat.Disk.Correspondence
