import Tait.NanotubeConnectivity

namespace Tait.Nanotube.GraphRows
open Tait.Nanotube Tait.Nanotube.Connectivity

/-- A circuit has one spoke and two cyclic edges at each vertex. The input
edge of the first vertex is identified with the output edge of the last. -/
inductive Walk : Word → Color → Word → Color → Prop
  | nil (i : Color) : Walk [] i [] i
  | cons {s i j last : Color} {spokes edges : Word}
      (proper : s ≠ i ∧ i ≠ j ∧ j ≠ s) (tail : Walk spokes j edges last) :
      Walk (s::spokes) i (j::edges) last

def ProperCircuit (spokes edges : Word) : Prop :=
  ∃ seed, Walk spokes seed edges seed

theorem Walk.length_eq {a e : Word} {i last : Color} (h : Walk a i e last) :
    a.length=e.length := by induction h <;> simp_all

theorem Walk.edges_eq {a e : Word} {i last : Color} (h : Walk a i e last) :
    edgesFrom a i=e := by
  induction h with
  | nil => rfl
  | cons proper _ ih => simp [edgesFrom,(third_eq_some_iff _ _ _).mpr proper,ih]

theorem Walk.last_edge {a e : Word} {i last : Color} (h : Walk a i e last) :
    (i::e).getLast? = some last := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa using ih

theorem Walk.seed_unique {a e : Word} {i j : Color} (ha : a ≠ [])
    (hi : Walk a i e i) (hj : Walk a j e j) : i=j := by
  cases e with
  | nil => have H := hi.length_eq; simp at H; contradiction
  | cons c cs =>
    have x := hi.last_edge
    have y := hj.last_edge
    simp only [List.getLast?_cons_cons] at x y
    exact Option.some.inj (x.symm.trans y)

private theorem pole_walk {north : Bool} {v : Word} {i last : Color} {r : Residue}
    (h : PoleWalk north v i last r) : Walk v i (edgesFrom v i) last := by
  induction h with
  | nil => exact .nil _
  | cons hp _ ih => simp only [edgesFrom,(third_eq_some_iff _ _ _).mpr hp]; exact .cons hp ih

private theorem pole_residue (north : Bool) {v e : Word} {i last : Color} (h : Walk v i e last) :
    ∃ r, PoleWalk north v i last r := by
  induction h with
  | nil => exact ⟨0,.nil _⟩
  | cons hp _ ih => obtain ⟨r,tail⟩ := ih; exact ⟨_,.cons hp tail⟩

private theorem belt_walk {f : Bool} {low up : Word} {i last : Color} {r : Residue}
    (h : BeltWalk f low i last up r) :
    Walk (Connectivity.weave up low) i (edgesFrom (Connectivity.weave up low) i) last := by
  induction h with
  | nil => exact .nil _
  | @cons rest up lo u i j k last r hp hq _ ih =>
    have hp' : u ≠ i ∧ i ≠ j ∧ j ≠ u := ⟨hp.2.2,hp.1,hp.2.1⟩
    simp only [Connectivity.weave,edgesFrom,(third_eq_some_iff _ _ _).mpr hp',
       (third_eq_some_iff _ _ _).mpr hq]
    exact .cons hp' (.cons hq ih)

private theorem belt_residue (f : Bool) (low up : Word) (equal : up.length=low.length)
    {i last : Color} {e : Word} (h : Walk (Connectivity.weave up low) i e last) :
    ∃ r, BeltWalk f low i last up r := by
  induction low generalizing up i last e with
  | nil =>
    cases up with
    | nil => cases h; exact ⟨0,.nil _⟩
    | cons => simp at equal
  | cons lo ls ih =>
    cases up with
    | nil => simp at equal
    | cons u us =>
      simp only [List.length_cons,Nat.succ.injEq] at equal
      cases h with
      | cons hp rest =>
        cases rest with
        | cons hq tail =>
          obtain ⟨r,hw⟩ := ih us equal tail
          exact ⟨_,.cons ⟨hp.2.1,hp.2.2,hp.1⟩ hq hw⟩

private theorem belt_functional {f : Bool} {low up : Word} {i l1 l2 : Color} {a b : Residue}
    (h : BeltWalk f low i l1 up a) (z : BeltWalk f low i l2 up b) : l1=l2 ∧ a=b := by
  induction h generalizing l2 b with
  | nil => cases z; exact ⟨rfl,rfl⟩
  | @cons rest up lo u i j k last r hp hq tail ih =>
    cases z with
    | @cons _ _ _ _ _ j' k' last' r' hp' hq' tail' =>
      have hj : j=j' := Option.some.inj
        (((third_eq_some_iff u i j).mpr ⟨hp.2.2,hp.1,hp.2.1⟩).symm.trans
          ((third_eq_some_iff u i j').mpr ⟨hp'.2.2,hp'.1,hp'.2.1⟩))
      subst j'
      have hk : k=k' := Option.some.inj
        (((third_eq_some_iff _ _ _).mpr hq).symm.trans ((third_eq_some_iff _ _ _).mpr hq'))
      subst k'
      obtain ⟨hl,hr⟩ := ih tail'
      exact ⟨hl,by rw [hr]⟩

/-- The spokes encountered on a belt cycle starting at the upper index zero.
Upper and lower positions alternate. -/
def stripSpokes (forward : Bool) (u v : Word) : Word :=
  Connectivity.weave (orient forward u) (rotate (orient forward v))

theorem weave_length (a b : Word) (h : a.length=b.length) :
    (Connectivity.weave a b).length=a.length+b.length := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [Connectivity.weave]
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs => simp at h; simp [Connectivity.weave,ih _ h]; omega

theorem stripSpokes_length (f : Bool) (a b : Word) (h : a.length=b.length) :
    (stripSpokes f a b).length=a.length+b.length := by
  unfold stripSpokes
  rw [weave_length _ _ (by simpa using h),orient_length,rotate_length,orient_length]

def ringEdges (prefixLength : Nat) (p : Tile) : Word := p.edgeColors.drop prefixLength

private theorem pole_form {n : Bool} {v : Word} {p : Tile} (h : p∈poleTiles n v) :
    p.upper=v ∧ polePath n v p.seed=some (p.seed,p.offset) ∧
    p=tile v p.seed p.offset (v++edgesFrom v p.seed) := by
  obtain ⟨seed,_,out⟩ := List.mem_filterMap.mp h
  cases R : polePath n v seed with
  | none => simp [R] at out
  | some z =>
    obtain ⟨last,r⟩ := z
    by_cases he : last=seed
    · simp [R,he] at out; subst p; subst last
      exact ⟨rfl,R,rfl⟩
    · simp [R,he] at out

private theorem belt_form {f : Bool} {v : Word} {p : Tile} (h : p∈beltTiles f v) :
    BeltWalk f (rotate (orient f v)) p.seed p.seed (orient f p.upper) p.offset ∧
      p=tile p.upper p.seed p.offset (p.upper++v++edgesFrom (stripSpokes f p.upper v) p.seed) := by
  obtain ⟨seed,_,hs⟩ := List.mem_flatMap.mp h
  obtain ⟨t,ht,out⟩ := List.mem_filterMap.mp hs
  by_cases H : t.last=seed
  · simp [H] at out
    subst p
    have W := (beltPaths_spec _ _ _ _).mp ht
    rw [H] at W
    exact ⟨by simpa [tile] using W, by simp [stripSpokes,tile]⟩
  · simp [H] at out

theorem pole_local {n : Bool} {v : Word} {p : Tile} (h : p∈poleTiles n v) :
    p.upper=v ∧ Walk v p.seed (ringEdges v.length p) p.seed := by
  obtain ⟨hu,run,rep⟩ := pole_form h
  have e : ringEdges v.length p = edgesFrom v p.seed := by
    change List.drop v.length p.edgeColors=_
    exact (congrArg (fun q : Tile => List.drop v.length q.edgeColors) rep).trans (by simp [tile])
  exact ⟨hu,e ▸ pole_walk ((polePath_spec _ _ _ _ _).mp run)⟩

theorem belt_local {f : Bool} {v : Word} {p : Tile} (h : p∈beltTiles f v) :
    p.upper.length=v.length ∧ Walk (stripSpokes f p.upper v) p.seed
      (ringEdges (p.upper.length+v.length) p) p.seed := by
  obtain ⟨hw,rep⟩ := belt_form h
  have e : ringEdges (p.upper.length+v.length) p = edgesFrom (stripSpokes f p.upper v) p.seed := by
    have d := congrArg (fun q : Tile => List.drop (p.upper.length+v.length) q.edgeColors) rep
    have drop : p.upper.drop (p.upper.length+v.length)=[] := List.drop_eq_nil_of_le (by omega)
    simpa [ringEdges,tile,List.drop_append,drop] using d
  exact ⟨(tile_belt _ _ _ h).length_eq,e ▸ belt_walk hw⟩

theorem encode_pole (north : Bool) {v e : Word} (h : ProperCircuit v e) :
    ∃ p∈poleTiles north v, p.upper=v ∧ ringEdges v.length p=e := by
  obtain ⟨s,walk⟩ := h
  obtain ⟨r,hr⟩ := pole_residue north walk
  let p := tile v s r (v++edgesFrom v s)
  have mem : p∈poleTiles north v := by
    apply List.mem_filterMap.mpr
    exact ⟨s,mem_colors _,by simp [((polePath_spec _ _ _ _ _).mpr hr),p]⟩
  exact ⟨p,mem,rfl,by simp [p,ringEdges,tile,walk.edges_eq]⟩

theorem encode_belt (f : Bool) {u v e : Word} (width : u.length=v.length)
    (h : ProperCircuit (stripSpokes f u v) e) :
    ∃ p∈beltTiles f v, p.upper=u ∧ ringEdges (u.length+v.length) p=e := by
  obtain ⟨s,walk⟩ := h
  obtain ⟨r,hr⟩ := belt_residue f (rotate (orient f v)) (orient f u)
    (by simpa using width) walk
  let p := tile u s r (u++v++edgesFrom (stripSpokes f u v) s)
  have mem : p∈beltTiles f v := by
    apply List.mem_flatMap.mpr
    refine ⟨s,mem_colors _,List.mem_filterMap.mpr
      ⟨⟨s,orient f u,r⟩,(beltPaths_spec _ _ _ _).mpr hr,?_⟩⟩
    simp [p,stripSpokes]
  exact ⟨p,mem,rfl,by simp [p,ringEdges,tile,List.drop_append,walk.edges_eq]⟩

theorem pole_unique {n : Bool} {v e : Word} {p q : Tile} (hne : v ≠ [])
    (hp : p∈poleTiles n v) (hq : q∈poleTiles n v)
    (pe : ringEdges v.length p=e) (qe : ringEdges v.length q=e) : p=q := by
  have ps := (pole_local hp).2
  have qs := (pole_local hq).2
  rw [pe] at ps; rw [qe] at qs
  have hs := Walk.seed_unique hne ps qs
  obtain ⟨_,pr,pform⟩ := pole_form hp
  obtain ⟨_,qr,qform⟩ := pole_form hq
  rw [hs] at pr
  have rr : p.offset=q.offset := congrArg Prod.snd (Option.some.inj (pr.symm.trans qr))
  exact pform.trans ((by rw [hs,rr] : tile v p.seed p.offset (v++edgesFrom v p.seed) =
    tile v q.seed q.offset (v++edgesFrom v q.seed)).trans qform.symm)

theorem belt_unique {f : Bool} {v e : Word} {p q : Tile} (hne : v ≠ [])
    (hp : p∈beltTiles f v) (hq : q∈beltTiles f v) (up : p.upper=q.upper)
    (pe : ringEdges (p.upper.length+v.length) p=e)
    (qe : ringEdges (q.upper.length+v.length) q=e) : p=q := by
  obtain ⟨len,ps⟩ := belt_local hp
  have qs := (belt_local hq).2
  rw [pe,up] at ps; rw [qe] at qs
  have nz : stripSpokes f q.upper v ≠ [] := by
    intro H
    have hh := stripSpokes_length f q.upper v (up ▸ len)
    have pos : 0<v.length := List.length_pos_iff.mpr hne
    rw [H] at hh; simp at hh; omega
  have hs := Walk.seed_unique nz ps qs
  obtain ⟨pr,pform⟩ := belt_form hp
  obtain ⟨qr,qform⟩ := belt_form hq
  rw [up,hs] at pr
  have rr := (belt_functional pr qr).2
  exact pform.trans ((by rw [up,hs,rr] : tile p.upper p.seed p.offset
    (p.upper++v++edgesFrom (stripSpokes f p.upper v) p.seed) = tile q.upper q.seed q.offset
    (q.upper++v++edgesFrom (stripSpokes f q.upper v) q.seed)).trans qform.symm)

end Tait.Nanotube.GraphRows
