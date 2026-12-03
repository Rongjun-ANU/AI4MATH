import Toroidal.FaceCorners

namespace Toroidal.HexagonalFaces
open Dir Rays HoneycombEuler FaceCorners
variable {a b : ℤ} (c : Labels a b) (hc : Proper c)

private def Touch (z : Region c) (u : Vertex (X a b)) := ∃ d, corner c u d=z

/-- At a nonbranching vertex the changed support is an arc. Either sector of
the arc is incident to both changed arms. At an unused vertex all sectors coincide. -/
private def flags (p : Bool × Bool × Bool) : Dir → Bool | flat => p.1 | left => p.2.1 | up => p.2.2

set_option synthInstance.maxSize 4096 in
private theorem sectors (f : Dir → Dir) (bit : Dir → Bool) : Function.Bijective f →
    (∃ j, f j=j) → (∀ j, f j=j → bit j=bit (rotate j)) → ∀ d,
    ((∀ j, f j=j) ∨ f d≠d) → (∃ j, bit j=true) → bit d=true ∨ bit (rotate d)=true := by
  have tab : ∀ (g : Dir → Dir) (p : Bool × Bool × Bool), Function.Bijective g →
      (∃ j, g j=j) → (∀ j, g j=j → flags p j=flags p (rotate j)) → ∀ d,
      ((∀ j, g j=j) ∨ g d≠d) → (∃ j, flags p j=true) → flags p d=true ∨ flags p (rotate d)=true := by decide
  have e : flags (bit flat,bit left,bit up)=bit := by funext d; cases d <;> rfl
  simpa only [e] using tab f (bit flat,bit left,bit up)

include hc in
private theorem incident (z : Region c) (u : Vertex (X a b)) (d : Dir)
    (nonbr : ¬branch c u) (hit : Touch c z u) (used : (∀ j, frameAt c u j=j) ∨ frameAt c u d≠d) :
    Touch c z (neighbor u d) := by
  classical
  let bit := fun j => decide (corner c u j=z)
  have glue j (hj : frameAt c u j=j) : bit j=bit (rotate j) := by
    simp only [bit,omitted c u j hj]
  have seen : ∃ j,bit j=true := hit.imp fun _ h => decide_eq_true h
  have someFixed : ∃ j, frameAt c u j=j := by simpa [branch] using nonbr
  rcases sectors _ bit (frame_good c hc u) someFixed glue d used seen with h|h
  · exact ⟨_,(across c u d).symm.trans (of_decide_eq_true h)⟩
  · have opposite := across c (neighbor u d) d
    rw [back] at opposite
    exact ⟨d,opposite.trans (of_decide_eq_true h)⟩

private theorem frame_across (u : Vertex (X a b)) (d) :
    frameAt c (neighbor u d) d=frameAt c u d := by
  obtain ⟨s,x⟩ := u; cases s <;> simp [neighbor,frameAt,atB]

private theorem all_ports : ∀ s r f, Function.Bijective f → (∀ d, f d≠d) →
    positive s r (sign flat (f flat)) → ∀ d, port s r f (other d (f d)) d := by
  unfold port positive; decide

variable [Fintype (X a b)]
private theorem branch_dart (u : Vertex (X a b)) (bu : branch c u) (d : Dir) :
    ∃ p : End c × Dir, mark c hc p=corner c u d := by
  classical
  have existsEnd : ∃ w : End c, vertex c w=u := by
    by_cases h : positive u.1 false (sign flat (frameAt c u flat))
    · exact ⟨.inl ⟨u,bu,h⟩,rfl⟩
    · exact ⟨.inr ⟨u,bu,(complementary _ _ (frame_good c hc u) bu).2 h⟩,rfl⟩
  obtain ⟨w,rfl⟩ := existsEnd
  let k := other d (frameAt c (vertex c w) d)
  have p : port (vertex c w).1 (side w) (frameAt c (vertex c w)) k d := by
    cases w with
    | inl w => exact all_ports _ _ _ (frame_good c hc _) w.2.1 w.2.2 d
    | inr w => exact all_ports _ _ _ (frame_good c hc _) w.2.1 w.2.2 d
  exact ⟨(w,k),congrArg (corner c _) (unique_port _ _ _ (frame_good c hc _) _ _ _ (direction_port c hc _ _) p)⟩

/-- Every merged ambient region contains a corner at a branch. Crossing a
changed edge preserves incidence with the region until a branch is reached. -/
theorem region_surjective (cop : IsCoprime a b) (br : ∃ u, branch c u) :
    Function.Surjective (regionOfBoundary c hc) := by
  classical
  intro z
  by_contra miss
  have noBranch (u) (hit : Touch c z u) : ¬branch c u := by
    intro bu
    obtain ⟨d,hd⟩ := hit
    obtain ⟨p,hp⟩ := branch_dart c hc u bu d
    exact miss ⟨Quot.mk _ p,hp.trans hd⟩
  have along (u d) (hu : Touch c z u) (hd : frameAt c u d≠d) : Touch c z (neighbor u d) :=
    incident c hc z u d (noBranch u hu) hu (.inr hd)
  have seed : ∃ x d, c x d≠d ∧ Touch c z (false,x) := by
    by_contra! none
    have fixed (u) (hu : Touch c z u) : ∀ d, frameAt c u d=d := by
      intro d; by_contra hd
      obtain ⟨s,x⟩ := u; cases s
      · exact none x d hd hu
      · have hit := along (true,x) d hu hd
        exact none _ d hd hit
    have travel (u d) (hu : Touch c z u) := incident c hc z u d (noBranch u hu) hu (.inl (fixed u hu))
    have edge (x d) : Touch c z (false,x) ↔ Touch c z (true,x+project a b (offset d)) := by
      constructor
      · exact travel (false,x) d
      · intro h; simpa [neighbor] using travel _ d h
    obtain ⟨x,rfl⟩ := Quot.exists_rep z
    have start : Touch c (region c x) (false,x) := ⟨left,rfl⟩
    obtain ⟨u,bu⟩ := br
    exact noBranch u ((bicolored_connected cop flat left (by decide) _ (fun x i _ => edge x i) _ u).mp start) bu
  obtain ⟨x,d,hd,hx⟩ := seed
  have stepActive {u w} (e : ActiveEdge c u w) (hu : Touch c z u) : Touch c z w := by
    obtain ⟨y,i,hy,e|e⟩ := e
    · obtain ⟨rfl,rfl⟩ := e; exact along _ i hu hy
    · obtain ⟨rfl,rfl⟩ := e
      have hy' : frameAt c (true,y+project a b (offset i)) i≠i := by simpa [frameAt,atB] using hy
      simpa [neighbor] using along _ i hu hy'
  have allA (y i) (hy : c y i≠i) : Touch c z (false,y) := by
    have path := Support.connected cop c hc x y d i hd hy
    have travel {u w} (p : Relation.ReflTransGen (ActiveEdge c) u w) : Touch c z u → Touch c z w := by
      induction p with
      | refl => exact id
      | tail _ e ih => exact fun h => stepActive e (ih h)
    exact travel path hx
  obtain ⟨⟨s,y⟩,byc⟩ := br
  have zero : project a b (offset flat)=0 := map_zero _
  cases s
  · exact noBranch _ (allA y flat (byc flat)) byc
  · have hy : c y flat≠flat := by simpa [frameAt,atB,zero] using byc flat
    have path := along (false,y) flat (allA y flat hy) hy
    exact noBranch _ (by simpa [neighbor,zero] using path) byc

/-- For the actual finite torus, each boundary orbit corresponds to exactly one
merged face region. Each closes after exactly the six darts of the base face. -/
theorem hexagons (cop : IsCoprime a b) (pos : 0<nBranch c) :
    Function.Bijective (regionOfBoundary c hc) ∧
    Nat.card (Boundary c hc)=Nat.card (BranchOn c false) ∧
    Function.Bijective (record c hc) ∧ ∀ dart, (face c hc)^[6] dart=dart := by
  classical
  have counts := branch_counts c hc
  have br : Nonempty (BranchOn c false) := by
    exact (Nat.card_pos_iff.mp (show 0<Nat.card (BranchOn c false) by omega)).1
  obtain ⟨u⟩ := br
  have changed : ∃ x d, c x d≠d := by
    obtain ⟨⟨s,x⟩,hu⟩ := u
    cases s
    · exact ⟨x,flat,hu.1 flat⟩
    · exact ⟨x-project a b (offset flat),flat,hu.1 flat⟩
  have onto := region_surjective c hc cop ⟨u.1,u.2.1⟩
  have low := regions_lower cop c hc changed
  have mid := Nat.card_le_card_of_surjective _ onto
  have upper := boundary_count c hc
  have eq : Nat.card (Boundary c hc)=Nat.card (BranchOn c false) := by omega
  have same : Nat.card (Boundary c hc)=Nat.card (Region c) := by omega
  have src : Finite (End c × Dir) := by unfold End; infer_instance
  have cardDir : Nat.card Dir=3 := by rw [Nat.card_eq_fintype_card]; decide
  have cardBool : Nat.card Bool=2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  have cards : Nat.card (End c × Dir)=Nat.card (Boundary c hc × (Bool × Dir)) := by
    simp only [End,Nat.card_prod,Nat.card_sum,cardDir,cardBool,eq,←counts.1]; omega
  have recBij := (Nat.bijective_iff_surjective_and_card _).2 ⟨boundary_surjective c hc,cards⟩
  refine ⟨(Nat.bijective_iff_surjective_and_card _).2 ⟨onto,same⟩,eq,recBij,fun dart => recBij.1 ?_⟩
  apply Prod.ext
  · have orbit (n : ℕ) : (Quot.mk _ ((face c hc)^[n] dart) : Boundary c hc)=Quot.mk _ dart := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (Quot.sound (r := fun x y => face c hc x=y) rfl).symm.trans ih
    exact orbit 6
  · have six : ∀ x, baseFace^[6] x=x := by decide
    exact ((cover_dart c hc).iterate_right 6 dart).trans (six _)

include hc in
/-- In the dual cellular cochain complex of the actual complement, every closed
rational 1-cochain is a gradient. This is the equality case of the Euler bound. -/
theorem complement_exact [DecidableEq (X a b)] (cop : IsCoprime a b) (pos : 0<nBranch c) :
    ((mesh a b).grad (keep c)).range=((mesh a b).incidence (keep c)).ker := by
  have faces := hexagons c hc cop pos
  have counts := (branch_counts c hc).2.1
  have card := (Nat.card_eq_of_bijective _ faces.1).symm.trans faces.2.1
  have br := (Nat.card_pos_iff.mp (show 0<Nat.card (BranchOn c false) by omega)).1
  obtain ⟨⟨⟨side,x⟩,bu⟩⟩ := br
  have used : ∃ e : Edge a b, keep c e=true := by
    cases side
    · exact ⟨(x,flat),decide_eq_true (bu.1 flat)⟩
    · exact ⟨(x-project a b (offset flat),flat),decide_eq_true (bu.1 flat)⟩
  apply ((mesh a b).region_calculation (keep c)
    (fun P hp => bicolored_connected cop flat left (by decide) P (fun x i _ => hp (x,i))) used closed_sum).2
  have e := euler_count c hc
  change Nat.card (X a b)+Nat.card ((mesh a b).EmptyVertex (keep c)) =
    Nat.card (Region c)+Nat.card (RegionEuler.Mesh.Omitted (keep c))
  rw [card]
  omega

end Toroidal.HexagonalFaces
