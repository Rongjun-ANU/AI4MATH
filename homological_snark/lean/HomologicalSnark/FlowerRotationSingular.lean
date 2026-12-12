import HomologicalSnark.FacePermutation
import HomologicalSnark.FlowerFaceCount
import HomologicalSnark.FlowerRotationCells
import HomologicalSnark.CellularBetti

/-! The explicit two-face Flower rotation has sum-free two-factor classes in
the singular homology of its polygon realization for every odd k at least five.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerRotation
open FlowerCells FlowerCells.Cellular FlowerSingular Singular Singular.OrientedPolygons Port

abbrev SiteDart (n : Nat) := Edge (n+1) × Fin 2

private def startPort (b : Bool) (j : Fin 3) : Port :=
  if b then (if j = 0 then sD else if j = 1 then sC else sB)
  else if j = 0 then oD else if j = 1 then oC else oB

private def readPort : Port → Option (Bool × Fin 3)
  | sD => some (true,0) | sC => some (true,1) | sB => some (true,2)
  | oD => some (false,0) | oC => some (false,1) | oB => some (false,2)
  | _ => none

private def primary (e : Edge (n+1)) : Dart n := (e.1,startPort e.2.1 e.2.2)
private def fromSite (s : SiteDart n) : Dart n := if s.2 = 0 then primary s.1 else mate (primary s.1)
private def toSite (d : Dart n) : SiteDart n :=
  match readPort d.2 with
  | some j => ((d.1,j),0)
  | none => (((mate d).1,(readPort (mate d).2).getD (false,0)),1)

private theorem read_start (e : Edge (n+1)) : readPort (primary e).2 = some e.2 := by
  obtain ⟨i,b,j⟩ := e
  cases b <;> fin_cases j <;> rfl

private theorem other (e : Edge (n+1)) : readPort (mate (primary e)).2 = none := by
  obtain ⟨i,b,j⟩ := e
  cases b <;> fin_cases j <;> by_cases last : i.val = n <;> simp [primary,startPort,mate,readPort,last]

private theorem recover {t : Port} {j : Bool × Fin 3} (h : readPort t = some j) :
    startPort j.1 j.2 = t := by
  cases t <;> simp [readPort] at h <;> subst j <;> rfl

def darts (n : Nat) : SiteDart n ≃ Dart n where
  toFun := fromSite
  invFun := toSite
  left_inv := by
    rintro ⟨e,j⟩
    fin_cases j
    · change toSite (primary e) = (e,0)
      simp only [toSite,read_start]
      rfl
    · change toSite (mate (primary e)) = (e,1)
      simp only [toSite,other,(edge_pairing _).1,read_start,
        Option.getD_some]
      rfl
  right_inv := by
    rintro ⟨i,t⟩
    cases h : readPort t with
    | some j => simp [toSite,h,fromSite,primary,recover h]
    | none =>
      have paired : ∃ j, readPort (mate (i,t)).2 = some j := by
        cases t <;> by_cases z : i.val = 0 <;> simp_all [readPort,mate]
      obtain ⟨j,hj⟩ := paired
      have primary_eq : primary ((mate (i,t)).1,j) = mate (i,t) :=
        Prod.ext rfl (recover hj)
      simpa [toSite,h,hj,fromSite,primary_eq] using (edge_pairing (i,t)).1

private def nativeStep (n : Nat) : Equiv.Perm (Dart n) :=
  (⟨mate,mate,fun d => (edge_pairing d).1,fun d => (edge_pairing d).1⟩ : Equiv.Perm (Dart n)).trans
    ⟨fun d => (d.1,turn d.2),fun d => (d.1,turn (turn d.2)),
      fun _ => Prod.ext rfl (vertex_rotation _).1,fun _ => Prod.ext rfl (vertex_rotation _).1⟩

def rotationStep (n : Nat) : Equiv.Perm (SiteDart n) := (darts n).trans ((nativeStep n).trans (darts n).symm)

theorem dart_step (s : SiteDart n) :
    darts n (rotationStep n s) = faceStep (darts n s) := (darts n).apply_symm_apply _

theorem dart_reverse (s : SiteDart n) :
    darts n (reverseDart (Edge (n+1)) s) = mate (darts n s) := by
  obtain ⟨e,i⟩ := s
  fin_cases i
  · rfl
  · exact (edge_pairing _).1.symm

theorem rotation_vertex_order (n : Nat) :
    (rotationStep n * reverseDart (Edge (n+1)))^3 = 1 := by
  let v := rotationStep n * reverseDart (Edge (n+1))
  let localTurn (d : Dart n) : Dart n := (d.1,turn d.2)
  have one (s : SiteDart n) : darts n (v s) = localTurn (darts n s) := by
    change darts n (rotationStep n (reverseDart _ s)) = _
    exact (dart_step _).trans (congrArg localTurn
      ((congrArg mate (dart_reverse s)).trans (edge_pairing _).1))
  change v^3 = 1
  apply Equiv.ext
  intro s
  simp only [pow_succ,pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
  apply (darts n).injective
  simp only [one]
  exact Prod.ext rfl (vertex_rotation _).1

def atVertex (d : Dart n) : Vertex (n+1) :=
  (d.1,match d.2 with
    | aB | aC | aD => none
    | sB | iB | oB => some 2
    | sC | iC | oC => some 1
    | sD | iD | oD => some 0)

theorem vertex_source (s : SiteDart n) : atVertex (darts n s) = ends (n+1) s.1 s.2 := by
  obtain ⟨⟨i,b,j⟩,side⟩ := s
  by_cases last : i.val = n
  · cases b <;> fin_cases j <;> fin_cases side <;>
      simp [darts,fromSite,primary,startPort,atVertex,mate,next,ends,last] <;> rfl
  · have limit : i.val+1 < n+1 := by have := i.isLt; omega
    cases b <;> fin_cases j <;> fin_cases side <;>
      simp [darts,fromSite,primary,startPort,atVertex,mate,next,ends,last,limit]

/-- The terminal vertex of each polygon side is the initial graph vertex of
its successor, including the two exchanged strands at the seam. -/
theorem rotation_corners (s : SiteDart n) :
    ends (n+1) (rotationStep n s).1 (rotationStep n s).2 = ends (n+1) s.1 (1-s.2) := by
  have flip : mate (darts n s) = darts n (s.1,1-s.2) := by
    obtain ⟨e,i⟩ := s
    fin_cases i
    · rfl
    · exact (edge_pairing _).1
  have stay (i : Petal n) (t : Port) : atVertex (i,turn t) = atVertex (i,t) := by cases t <;> rfl
  rw [← vertex_source (rotationStep n s),dart_step]
  exact (stay _ _).trans ((congrArg atVertex flip).trans (vertex_source _))

private def faceAt (d : Dart n) := face d.1 d.2
private def faceBit (s : SiteDart n) := onB (faceAt (darts n s))

private theorem faceBit_step (s : SiteDart n) : faceBit (rotationStep n s) = faceBit s := by
  unfold faceBit
  rw [dart_step]
  exact congrArg onB (Quot.sound (r := fun a b : Dart n => faceStep a = b) rfl).symm

private theorem faces_onto (n : Nat) : Function.Surjective (@faceBit n) := by
  intro b
  let e := darts n
  cases b
  · exact ⟨e.symm (0,aB),by simp [faceBit,e,faceAt,onB,face]⟩
  · exact ⟨e.symm (0,oB),by simp [faceBit,e,faceAt,onB,face]⟩

private theorem faces_orbits (a b : SiteDart n) : (rotationStep n).SameCycle a b ↔ faceBit a = faceBit b := by
  let p := rotationStep n
  constructor
  · intro same
    by_cases fixed : p a = a
    · exact congrArg faceBit (same.eq_of_left fixed)
    · obtain ⟨k,_,hk⟩ := same.exists_pow_eq_of_mem_support (Equiv.Perm.mem_support.mpr fixed)
      have iter (j : Nat) : faceBit ((p^j) a) = faceBit a := by
        induction j with
        | zero => rfl
        | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,faceBit_step,ih]
      exact hk ▸ (iter k).symm
  · intro eq
    let q (d : Dart n) : Quotient (Equiv.Perm.SameCycle.setoid p) := Quotient.mk _ ((darts n).symm d)
    let read : Face n → Quotient (Equiv.Perm.SameCycle.setoid p) := Quot.lift q (by
      rintro d _ rfl
      apply Quotient.sound
      exact ⟨1,by simp [p,rotationStep]; rfl⟩)
    have same := (same_face_iff_onB _ _).mpr eq
    have lifted := congrArg read same
    apply Quotient.exact (s := Equiv.Perm.SameCycle.setoid p)
    simpa [read,q,faceAt,face] using lifted

noncomputable def polygons (n : Nat) : SideLists (Edge (n+1)) Bool :=
  ofPermutation (rotationStep n) faceBit (faces_onto n) faces_orbits

theorem polygon_successor (n : Nat) : successor (polygons n) = rotationStep n :=
  successor_ofPermutation ..

private theorem labels (s : SiteDart n) : label (polygons n) s = faceLabel (twoFaceMap n) s := by
  rw [polygons,label_ofPermutation]
  obtain ⟨⟨i,b,j⟩,d⟩ := s
  unfold faceLabel edgeSides
  rw [twoFaceMap_incidence i]
  cases b <;> fin_cases j <;> fin_cases d <;> rfl

/-- A uniform two-face witness in Mathlib's singular homology functor. -/
theorem two_face_singular_sum_free (n : Nat) (large : 5 ≤ n+1) (odd : (n+1)%2 = 1) :
    let g := Polygon.graphMap (interval (ends (n+1))) (rotationStep n) forward
    ∀ a b c : Space (n+1), Factor a.val → Factor b.val → Factor c.val →
      flowerClass g a + flowerClass g b ≠ flowerClass g c := by
  rw [← polygon_successor]
  exact (flower_sum_free_iff_polygon _ _ labels).mpr (two_face_sum_free n large odd)

/-- The actual signed cellular boundary data of the uniform two-face rotation. -/
noncomputable def twoFaceWalks (n : Nat) : CellularBetti.Walks (Vertex (n+1)) (Edge (n+1)) Bool where
  ends := ends (n+1)
  face := faceBit
  start := Prod.snd
  next := rotationStep n
  same := faceBit_step
  follows := rotation_corners

private theorem graph_connected (n : Nat) : CellularBetti.ConnectedEnds
    (fun e => ends (n+1) e 0) (fun e => ends (n+1) e 1) := by
  intro u across
  have spoke (i : Fin (n+1)) (j : Fin 3) : u (i,some j) = u (i,none) := by
    simpa [ends] using across (i,true,j)
  have nextCenter (i : Fin n) : u (i.castSucc,none) = u (i.succ,none) := by
    have step : u (i.castSucc,some (2 : Fin 3)) = u (i.succ,some 2) := by
      obtain ⟨j,hj⟩ := i
      simpa [ends,Fin.succ,show j+1 < n+1 by omega] using across ((⟨j,hj⟩ : Fin n).castSucc,false,2)
    exact (spoke _ 2).symm.trans (step.trans (spoke _ 2))
  have center (i : Fin (n+1)) : u (i,none) = u (0,none) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (nextCenter i).symm.trans ih
  have same (v : Vertex (n+1)) : u v = u (0,none) := by
    obtain ⟨i,(_|j)⟩ := v
    · exact center i
    · exact (spoke i j).trans (center i)
  exact fun a b => (same a).trans (same b).symm

/-- For k petals the two-face witness has binary cellular first Betti
number 2k and the corresponding orientable cellular genus k. -/
theorem two_face_betti_genus (n : Nat) :
    Module.finrank CellularBetti.K (twoFaceWalks n).H₁ = 2*(n+1) ∧
    Module.finrank CellularBetti.K (twoFaceWalks n).H₁ / 2 = n+1 := by
  have dual : CellularBetti.ConnectedEnds (fun e => faceBit (e,0)) (fun e => @faceBit n (e,1)) := by
    intro u across a b
    have ab : u true = u false := across ((0 : Fin (n+1)),false,2)
    cases a <;> cases b <;> simp_all
  have count := (twoFaceWalks n).betti_count (graph_connected n) dual
  simp [Vertex,Edge,Fintype.card_prod,Fintype.card_option] at count
  omega

end HomologicalSnark.FlowerRotation
