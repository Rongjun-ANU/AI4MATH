import HomologicalSnark.PetersenPolygon

/-! The genus-two counts concern the labelled Petersen rotations and their
actual singular graph classes. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open Equiv Equiv.Perm
noncomputable section
namespace HomologicalSnark.PetersenCensus
open Singular Singular.OrientedPolygons NamedExamples BinarySubspaces
open RotationGenus (Orbits faceTurn)

theorem same_face_cycle {F : Type} (S : SideLists (Fin 15) F) (x y)
    (eq : Singular.OrientedPolygons.label S x = Singular.OrientedPolygons.label S y) : (successor S).SameCycle x y := by
  have go (f) (i j : Fin (S.length f)) :
      (successor S).SameCycle (S.side ⟨f,i⟩) (S.side ⟨f,j⟩) := by
    have h (k : Fin (S.length f)) :
        (successor S).SameCycle (S.side ⟨f,⟨0,Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩⟩)
          (S.side ⟨f,k⟩) := by
      obtain ⟨n,hn⟩ := k
      induction n with
      | zero => exact SameCycle.rfl
      | succ n ih =>
        let v : Fin (S.length f) := ⟨n,by omega⟩
        have step : successor S (S.side ⟨f,v⟩) = S.side ⟨f,⟨n+1,hn⟩⟩ := by
          have a : finRotate _ v = ⟨n+1,hn⟩ := by
            apply Fin.ext
            let _ := v.neZero
            rw [finRotate_apply]
            simp [v,Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt hn]
          simp [successor,a]
        rw [← step]
        exact sameCycle_apply_right.mpr (ih v.isLt)
    exact (h i).symm.trans (h j)
  obtain ⟨⟨f,i⟩,rfl⟩ := S.side.surjective x
  obtain ⟨⟨g,j⟩,rfl⟩ := S.side.surjective y
  simp only [Singular.OrientedPolygons.label,Equiv.symm_apply_apply] at eq
  subst g
  exact go _ i j

variable (w : Rotations.Rotation) (h : w.Traces petersenEdges)

def turns : Perm Flag := successor (polygons w h) * reverseDart (Fin 15)

theorem face_count : Fintype.card (Orbits (faceTurn (turns w h))) = w.faces.length := by
  let S := polygons w h
  have eq : faceTurn (turns w h) = successor S := by
    ext s : 1
    change successor S (Fan.rev (Fan.rev s)) = successor S s
    rw [Fan.rev_rev]
  rw [eq]
  refine Eq.trans ?_ (Fintype.card_fin w.faces.length)
  apply TraceGenus.count _ (OrientedPolygons.label S) _ (same_face S) (same_face_cycle S)
  intro i
  exact ⟨S.side ⟨i,⟨0,polygons_pos w h i⟩⟩,by simp [OrientedPolygons.label]⟩

abbrev origin (s : Flag) : Vertex := Fan.start graph.ends s

theorem follows (s : Flag) : origin (turns w h s) = origin s := by
  have eq (t : Flag) : Fan.rev t = (t.1,1 - t.2) := by
    obtain ⟨e,i⟩ := t
    fin_cases i <;> rfl
  have same : origin (turns w h s) = origin (Fan.rev (Fan.rev s)) := by
    rw [eq (Fan.rev s)]
    exact corners w h (Fan.rev s)
  rwa [Fan.rev_rev] at same

theorem same_vertex (x y : Flag) (eq : origin x = origin y) :
    (turns w h).SameCycle x y := by
  obtain ⟨a⟩ := stars w h (origin x)
  obtain ⟨i,hi⟩ := a.covers x rfl
  obtain ⟨j,hj⟩ := a.covers y eq.symm
  have go (k : Fin 3) : (turns w h).SameCycle (a.dart 0) (a.dart k) := by
    have step (i : Fin 3) : turns w h (a.dart i) = a.dart (finRotate 3 i) := a.turn i
    have one : turns w h (a.dart 0) = a.dart 1 := step 0
    have two : turns w h (a.dart 1) = a.dart 2 := step 1
    fin_cases k
    · exact SameCycle.rfl
    · change (turns w h).SameCycle (a.dart 0) (a.dart 1)
      exact one ▸ sameCycle_apply_right.mpr SameCycle.rfl
    · change (turns w h).SameCycle (a.dart 0) (a.dart 2)
      have prev : (turns w h).SameCycle (a.dart 0) (a.dart 1) :=
        one ▸ sameCycle_apply_right.mpr SameCycle.rfl
      exact two ▸ sameCycle_apply_right.mpr prev
  exact hi ▸ hj ▸ (go i).symm.trans (go j)

theorem turns_connected : RotationGenus.Connected (turns w h) := by
  intro u ht hr x y
  let rep (v : Vertex) : Flag := (stars w h v).some.dart 0
  have loc (v : Vertex) : origin (rep v) = v := (stars w h v).some.begins 0
  have same (s : Flag) : u s = u (rep (origin s)) :=
    TraceGenus.invariant ht (same_vertex w h s _ (loc _).symm)
  have along (e : Fin 15) : u (rep (graph.ends e 0)) = u (rep (graph.ends e 1)) :=
    (same (e,0)).symm.trans ((hr (e,0)).symm.trans (same (e,1)))
  exact (same x).trans ((graph_connected (fun v => u (rep v)) along _ _).trans (same y).symm)

theorem turn_genus : RotationGenus.genus (turns w h) = genus w := by
  have onto : Function.Surjective origin := by
    intro v
    obtain ⟨a⟩ := stars w h v
    exact ⟨a.dart 0,a.begins 0⟩
  have vertices := TraceGenus.count _ _ onto (follows w h) (same_vertex w h)
  have eq := (RotationGenus.genus_count _ (turns_connected w h)).2
  rw [vertices,face_count,Fintype.card_fin,Fintype.card_fin] at eq
  change RotationGenus.genus (turns w h) = (2 + 15 - 10 - w.faces.length) / 2
  omega

theorem ambient_rank :
    Module.finrank F₂ (H₁ (Fan.surface graph.ends (polygons w h))) =
      2 * RotationGenus.genus (turns w h) := by
  obtain ⟨_,_,e⟩ := ambient w h
  have g := (RotationGenus.genus_count _ (turns_connected w h)).2
  have onto : Function.Surjective origin := by
    intro v
    obtain ⟨a⟩ := stars w h v
    exact ⟨a.dart 0,a.begins 0⟩
  have vertices := TraceGenus.count _ _ onto (follows w h) (same_vertex w h)
  rw [vertices,face_count,Fintype.card_fin,Fintype.card_fin] at g
  omega

/-- The full row, counting normalized labelled rotations, with genus
derived from their turn permutations and the sum-free condition in
singular first homology of their polygon surfaces. -/
def GenusTwoCensus (valid : ∀ b, (trace b).Traces petersenEdges) :=
  Count (fun b => RotationGenus.genus (turns (trace b) (valid b)) = 2) 332 ∧
  Count (fun b => RotationGenus.genus (turns (trace b) (valid b)) = 2 ∧
    SumFree graph (trace b) rfl (valid b)) 120

theorem transfer (valid : ∀ b, (trace b).Traces petersenEdges)
    (total : Count (fun b => genus (trace b) = 2) 332)
    (sf : Count (fun b => genus (trace b) = 2 ∧
      SumFreeClasses petersen (boundaries (trace b))) 120) :
    GenusTwoCensus valid := by
  unfold GenusTwoCensus
  have bridge (b : Bits) :
      SumFree graph (trace b) rfl (valid b) ↔ SumFreeClasses petersen (boundaries (trace b)) :=
    sum_free_iff graph (trace b) (show petersenEdges.length = 15 from rfl) (valid b)
  simp only [turn_genus,bridge]
  exact ⟨total,sf⟩

theorem singular_census : GenusTwoCensus (fun b => (traces b).1) :=
  transfer _ genus_two_count sum_free_count

end HomologicalSnark.PetersenCensus
end
