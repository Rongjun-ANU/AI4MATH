/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.SiteLinks
import JFlat.BicolorLinks
import JFlat.Exhaust

/-! A link direction records the polygons meeting along a line. Horizontal
directions use the floor-edge lines. The upper pole uses the vertex line of
the current floor and the lower pole the vertex line of the next floor.
All references are to the original ordered Soup.lines records. -/

namespace JFlat.Disk.Spherical.SiteColor
open Site Germ.Bicolor

variable {m : Mesh} {i : Nat} {h : Floor} {v : Vertex} {p : Path}
  {s : Soup} {w : Web} {c : Paint} {F : Nat → Nat} {cs : Corners}

private theorem split_ok {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (e : (x >>= f) = some y) : ∃ z, x = some z ∧ f z = some y := by
  cases x with
  | none => contradiction
  | some z => exact ⟨z,rfl,e⟩

private theorem join_ok {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    {z : α} (h : x = some z) (e : f z = some y) : (x >>= f) = some y := by
  rw [h]
  exact e

private theorem guarded {b : Bool} {u : Unit} (h : (guard b : Option Unit) = some u) :
    b = true := by
  cases b
  · contradiction
  · rfl

def through (j : Nat) (cs : Corners) : Ring :=
  (cs.filter fun z => Germ.hasEnd j z.1).map Prod.snd

theorem thru_append (j : Nat) (a b : Corners) :
    through j (a ++ b) = through j a ++ through j b := by
  simp [through]

theorem around_eq (j : Nat) :
    around cs F j = (through j cs).map F := by
  simp [around,through,Function.comp_def]

theorem length_eq (ok : Germ.proper (cs.map Prod.fst)) (j : Nat) :
    (through j cs).length = degree (cs.map Prod.fst) j := by
  rw [count_touched j ok,List.countP_map,List.countP_eq_length_filter,through,List.length_map]
  rfl

def LineLaw (s : Soup) (F : Nat → Nat) :=
  (∀ a b, [a,b] ∈ s.lines → F a = F b ∧ F a < 3) ∧
  ∀ a b c, [a,b,c] ∈ s.lines → [F a,F b,F c].Perm [0,1,2]

theorem to_perm {x y z : Nat} (h : (x,y,z) ∈ permutations3) :
    [x,y,z].Perm [0,1,2] := by
  simp only [permutations3,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

theorem boundary_range (t : Exhaust.Tait w (hue c)) {e} (he : e ∈ edges w) :
    hue c e < 3 := by
  have mem : e ∈ w.flatMap labels := List.mem_eraseDups.mp
    ((List.mergeSort_perm (w.flatMap labels).eraseDups (· ≤ ·)).mem_iff.mp he)
  obtain ⟨v,hv,q⟩ := List.mem_flatMap.mp mem
  have a := t v hv
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at q
  rcases q with rfl|rfl|rfl
  · exact a.1
  · exact a.2.1
  · exact a.2.2.1

/-- The global sheet law follows from the quotient at a bond and the
seam test at a three-page line. Every sheet reaches an active top edge. -/
theorem sheet_law (data : Matched w p s) (t : Exhaust.Tait w (hue c))
    {f : Region s → Nat} (e : Extends s c f) : LineLaw s (paint s c f) := by
  constructor
  · intro a b mem
    have bond : (a,b) ∈ s.bonds := List.mem_filterMap.mpr ⟨[a,b],mem,rfl⟩
    obtain ⟨ha,hb,eq⟩ := data.physical (a,b) bond
    rw [determined data e.1,paint_extend]
    change hue c (along s a) = hue c (along s b) ∧ hue c (along s a) < 3
    exact ⟨congrArg (fun j => hue c (j-64)) eq,boundary_range t (data.reach a ha).1⟩
  · intro a b d mem
    have seam : (a,b,d) ∈ s.seams := List.mem_filterMap.mpr ⟨[a,b,d],mem,rfl⟩
    exact to_perm (List.contains_iff_mem.mp (List.all_eq_true.mp e.2 _ seam))

def IsLine (ls : List Ring) (r : Ring) := r = [] ∨ ∃ u ∈ ls, r.Perm u

theorem local_law (ok : Germ.proper (cs.map Prod.fst)) (law : LineLaw s F)
    (found : ∀ j, IsLine s.lines (through j cs)) : Legal cs F := by
  intro j
  have len := length_eq ok j
  rw [around_eq,← len]
  rcases found j with empty|⟨l,mem,ord⟩
  · simp [empty]
  rw [ord.length_eq]
  constructor
  · intro n
    obtain ⟨a,b,rfl⟩ : ∃ a b, l = [a,b] := by
      match l with
      | [a,b] => exact ⟨a,b,rfl⟩
      | [] | [_] | _::_::_::_ => simp at n
    obtain ⟨eq,u⟩ := law.1 a b mem
    have mapped := ord.map F
    simp only [List.map_cons,List.map_nil,← eq] at mapped
    exact ⟨F a,u,List.perm_replicate.mp (show ((through j cs).map F).Perm
      (List.replicate 2 (F a)) from mapped)⟩
  · intro n
    obtain ⟨a,b,d,rfl⟩ : ∃ a b d, l = [a,b,d] := by
      match l with
      | [a,b,d] => exact ⟨a,b,d,rfl⟩
      | [] | [_] | [_,_] | _::_::_::_::_ => simp at n
    exact (ord.map F).trans (law.2 a b d mem)

def Covered (ls : List Ring) (r : Ring) := r = [] ∨ r ∈ ls

theorem Covered.mono {a b : List Ring} {r : Ring} (h : Covered a r) (sub : a ⊆ b) :
    Covered b r := h.imp_right (fun t => sub t)

theorem Covered.line {a : List Ring} {r t : Ring} (h : Covered a r) (ord : t.Perm r) :
    IsLine a t := by
  rcases h with rfl|m
  · exact .inl (List.perm_nil.mp ord)
  · exact .inr ⟨_,m,ord⟩

def onPanels (e : Nat) (ps : List Site.Face) :=
  ps.filterMap fun (r,k) => if r.contains e then some k else none

def across (m : Mesh) (i : Nat) (h : Floor) (e : Nat) :=
  walls i h.before [e] ++ walls (i+1) h.after [e] ++ onPanels e (panels m i h)

def Vertical (m : Mesh) (ls : List Ring) (i : Nat) (tags : Tags) :=
  ∀ v ∈ m.web, Covered ls (walls i tags (labels v))

def Horizontal (m : Mesh) (ls : List Ring) (i : Nat) (h : Floor) :=
  ∀ e ∈ edges m.web, Covered ls (across m i h e)

def Complete (m : Mesh) (ls : List Ring) (i : Nat) (h : Floor) :=
  Vertical m ls i h.before ∧ Vertical m ls (i+1) h.after ∧ Horizontal m ls i h


theorem top_line (a : Site.State) {z : ForInStep Site.State}
    (e : Site.step m i h v a = some z) :
    ∃ b : Site.State, z = .yield b ∧ a.1 ⊆ b.1 ∧
      Covered b.1 (walls i h.before (labels v)) := by
  unfold Site.step at e
  obtain ⟨u,hb,rest⟩ := split_ok e
  dsimp only at rest
  split at rest
  · have eq := (committed _ _ _ _ (valid hb) rest).2
    exact ⟨_,eq,fun _ m => List.mem_cons_of_mem _ m,.inr (List.mem_cons_self ..)⟩
  · rename_i no
    have eq := (committed _ _ _ _ (valid hb) rest).2
    exact ⟨_,eq,fun _ m => m,.inl (by simpa using no)⟩

theorem vertex_lines (vs : Web) (a : Site.State) {z : Site.State}
    (run : forIn vs a (Site.step m i h) = some z) :
    a.1 ⊆ z.1 ∧ ∀ v ∈ vs, Covered z.1 (walls i h.before (labels v)) := by
  induction vs generalizing a with
  | nil =>
    rw [List.forIn_nil] at run
    obtain rfl := Option.some.inj run
    exact ⟨fun _ m => m,by simp⟩
  | cons v vs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨u,e,r⟩ := split_ok run
    obtain ⟨b,rfl,sub,mem⟩ := top_line a e
    obtain ⟨le,more⟩ := ih b r
    exact ⟨fun _ m => le (sub m),List.forall_mem_cons.mpr ⟨mem.mono le,more⟩⟩

def edgeStep (m : Mesh) (i : Nat) (h : Floor) (e : Nat) (ls : List Ring) :
    Option (ForInStep (List Ring)) := do
  let meet := across m i h e
  if !meet.isEmpty then
    guard (meet.length == 2 || meet.length == 3)
    return .yield (meet::ls)
  return .yield ls

theorem edge_line (e : Nat) (ls : List Ring) {z : ForInStep (List Ring)}
    (test : edgeStep m i h e ls = some z) :
    ∃ ls', z = .yield ls' ∧ ls ⊆ ls' ∧ Covered ls' (across m i h e) := by
  unfold edgeStep at test
  dsimp only at test
  split at test
  · obtain ⟨_,_,out⟩ := split_ok test
    exact ⟨_,(Option.some.inj out).symm,fun _ h => List.mem_cons_of_mem _ h,
      .inr (List.mem_cons_self ..)⟩
  · rename_i no
    exact ⟨ls,(Option.some.inj test).symm,fun _ h => h,.inl (by simpa using no)⟩

theorem edge_lines (es : Ring) (ls : List Ring) {z : List Ring}
    (run : forIn es ls (edgeStep m i h) = some z) :
    ls ⊆ z ∧ ∀ e ∈ es, Covered z (across m i h e) := by
  induction es generalizing ls with
  | nil =>
    rw [List.forIn_nil] at run
    obtain rfl := Option.some.inj run
    exact ⟨fun _ h => h,by simp⟩
  | cons e es ih =>
    rw [List.forIn_cons] at run
    obtain ⟨u,h,r⟩ := split_ok run
    obtain ⟨b,rfl,sub,mem⟩ := edge_line e ls h
    obtain ⟨le,more⟩ := ih b r
    exact ⟨fun _ m => le (sub m),List.forall_mem_cons.mpr ⟨mem.mono le,more⟩⟩

theorem floor_lines {a b : Soup} (test : addFloor m i h a = some b) :
    a.lines ⊆ b.lines ∧ Vertical m b.lines i h.before ∧ Horizontal m b.lines i h := by
  rw [addFloor] at test
  obtain ⟨_,_,r⟩ := split_ok test
  obtain ⟨z,hz,lines⟩ := split_ok r
  change forIn m.web (a.lines,a.sites,a.singular) (Site.step m i h) = some z at hz
  obtain ⟨ls,hl,out⟩ := split_ok lines
  change forIn (edges m.web) z.1 (edgeStep m i h) = some ls at hl
  obtain rfl := Option.some.inj out
  obtain ⟨u,above⟩ := vertex_lines _ _ hz
  obtain ⟨z',across⟩ := edge_lines _ _ hl
  exact ⟨fun _ e => z' (u e),fun v hv => (above v hv).mono z',across⟩

theorem dead {t : Tags} (e : (live t).isEmpty = true) (i : Nat) (es : Ring) :
    walls i t es = [] := by
  have z : live t = [] := by simpa using e
  have zero (a : Nat) : t[a]! = 0 := by
    by_cases b : a < t.size
    · by_cases q : t[a]! = 0
      · exact q
      · have m : a ∈ live t := List.mem_filter.mpr ⟨List.mem_range.mpr b,bne_iff_ne.mpr q⟩
        rw [z] at m
        contradiction
    · rw [getElem!_neg t a b]
      rfl
  induction es with
  | nil => rfl
  | cons a es ih =>
    unfold walls at *
    simp only [List.filterMap_cons,zero a,beq_self_eq_true,↓reduceIte,ih]

/-- The lower wall line is the next upper wall line, with matching
tags forced by the schedule. At the final cap there are no lower walls. -/
theorem schedule_lines (fs : List Floor) (i : Nat) (a : Soup) (t : Tags) (xs : Ring)
    (size : fs.length+i = p.length+1)
    (test : Schedule.finish m p fs i a t xs = some s) :
    a.lines ⊆ s.lines ∧ (fs ≠ [] → Vertical m s.lines i t) ∧
    ∀ y ∈ fs.zipIdx i, Complete m s.lines y.2 y.1 := by
  induction fs generalizing i a t xs with
  | nil =>
    have eq : {a with marks := xs.reverse} = s := Option.some.inj test
    subst s
    exact ⟨fun _ h => h,by simp,by simp⟩
  | cons l fs ih =>
    rw [List.length_cons] at size
    rw [Schedule.finish,List.zipIdx_cons,List.forIn_cons] at test
    obtain ⟨finalState,run,out⟩ := split_ok test
    obtain ⟨z,first,rest⟩ := split_ok run
    obtain ⟨_,compare,guardedRun⟩ := split_ok first
    have eq : l.before = t := eq_of_beq (guarded compare)
    obtain ⟨b,hb,after⟩ := split_ok guardedRun
    have nxt : ∃ ys : Ring, z = .yield (b,l.after,ys) ∧
        (fs = [] → (live l.after).isEmpty = true) := by
      dsimp only at after
      split at after
      · obtain ⟨_,test',e⟩ := split_ok after
        have passed := guarded test'
        simp only [Bool.and_eq_true] at passed
        exact ⟨_,(Option.some.inj e).symm,fun _ => passed.1.2⟩
      · rename_i notLast
        have ne : fs ≠ [] := by
          rintro rfl
          simp only [List.length_nil] at size
          exact notLast (beq_iff_eq.mpr (by omega))
        obtain ⟨_,_,e⟩ := split_ok after
        split at e
        · cases r : atoms l.before p[i]!.r.head! with
          | nil => rw [r] at e; contradiction
          | cons f es =>
            rw [r] at e
            exact ⟨_,(Option.some.inj e).symm,fun t => False.elim (ne t)⟩
        · exact ⟨_,(Option.some.inj e).symm,fun t => False.elim (ne t)⟩
    obtain ⟨ys,rfl,final⟩ := nxt
    have tail : Schedule.finish m p fs (i+1) b l.after ys = some s := by
      rw [Schedule.finish]
      exact join_ok rest out
    obtain ⟨sub,up,side⟩ := floor_lines hb
    obtain ⟨sub',next,more⟩ := ih (i+1) b l.after ys (by omega) tail
    have lower : Vertical m s.lines (i+1) l.after := by
      by_cases empty : fs = []
      · exact fun _ _ => .inl (dead (final empty) _ _)
      · exact next empty
    have upper : Vertical m s.lines i l.before := fun v hv => (up v hv).mono sub'
    refine ⟨fun _ mem => sub' (sub mem),fun _ => eq ▸ upper,?_⟩
    exact List.forall_mem_cons.mpr
      ⟨⟨upper,lower,fun e he => (side e he).mono sub'⟩,more⟩

theorem populated_lines {g : Globe} (test : populate g p = some s) :
    ∀ y ∈ g.floors.zipIdx, Complete g.net s.lines y.2 y.1 := by
  obtain ⟨m,ls⟩ := g
  cases ls with
  | nil => simp [populate] at test
  | cons h fs =>
    rw [populate] at test
    obtain ⟨_,guardRun,rest⟩ := split_ok test
    have size : (h::fs).length = p.length+1 := eq_of_beq (guarded guardRun)
    exact (schedule_lines (m := m) (p := p) (h::fs) 0 (base m h.before)
      h.before [] size rest).2.2

theorem atlas_lines (A : Atlas w p) :
    ∀ y ∈ A.globe.floors.zipIdx, Complete A.globe.net A.sheets.lines y.2 y.1 := by
  have k := A.checked.made
  cases h : populate A.globe p with
  | none => simp [construct,A.rendered,h] at k
  | some s =>
    simp [construct,A.rendered,h] at k
    rw [← k]
    exact populated_lines h



/-! Project the actual incidence list to a direction. -/

def project (j : Nat) : Option Site.Incidence → Option Nat
  | none => none
  | some (e,k) => if Germ.hasEnd j e then some k else none

theorem thru_map {X : Type} (j : Nat) (xs : List X) (f : X → Option Site.Incidence) :
    through j (xs.filterMap f) = xs.filterMap (fun x => project j (f x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filterMap_cons,List.filterMap_cons]
    cases h : f a with
    | none => exact ih
    | some e =>
      obtain ⟨e,k⟩ := e
      unfold through at *
      cases u : Germ.hasEnd j e <;> simp only [project,List.filter_cons,u,
        Bool.false_eq_true,↓reduceIte,List.map_cons,ih]

theorem filter_same {X : Type} {xs : List X} {f g : X → Option Nat}
    (eq : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filterMap_cons,List.filterMap_cons,eq a (by simp),
      ih (fun x hx => eq x (List.mem_cons_of_mem _ hx))]

theorem only_one {xs : List Pair} {a : Pair} (mem : a ∈ xs)
    (nd : (xs.map Prod.snd).Nodup) (f : Pair → Option Nat)
    (miss : ∀ b, b.2 ≠ a.2 → f b = none) : xs.filterMap f = [a].filterMap f := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl|m
    · have none : xs.filterMap f = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro z hz
        exact miss z fun eq => nd.1 (List.mem_map.mpr ⟨z,hz,eq⟩)
      rw [List.filterMap_cons,none,List.filterMap_cons]
      rfl
    · have ne : b.2 ≠ a.2 := fun eq => nd.1 (List.mem_map.mpr ⟨a,m,eq.symm⟩)
      rw [List.filterMap_cons,miss b ne]
      exact ih m nd.2

theorem wall_side {es : Ring} {e j pole : Nat} (mem : (e,j) ∈ es.zipIdx)
    (ne : pole ≠ j) (i : Nat) (t : Tags) :
    through j (wallPairs pole i t es) = walls i t [e] := by
  have nd : (es.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  rw [wallPairs,thru_map,only_one mem nd]
  · cases z : (t[e]! == 0) <;>
      simp only [walls,List.filterMap_cons,z,Bool.false_eq_true,↓reduceIte,project,
        Germ.hasEnd,beq_self_eq_true,Bool.or_true] <;> rfl
  · rintro ⟨b,k⟩ nk
    change k ≠ j at nk
    cases z : (t[b]! == 0) <;>
      simp only [z,Bool.false_eq_true,↓reduceIte,project,Germ.hasEnd,
        beq_eq_false_iff_ne.mpr ne,beq_eq_false_iff_ne.mpr nk,Bool.or_self]

theorem wall_pole (pole i : Nat) (t : Tags) (v : Vertex) {j : Nat} (high : 3 ≤ j) :
    through j (wallPairs pole i t (labels v)) =
      if pole = j then walls i t (labels v) else [] := by
  have ends (u : Site.Incidence) (mem : u ∈ wallPairs pole i t (labels v)) :
      u.1.1 = pole ∧ u.1.2 < 3 := by
    obtain ⟨⟨e,k⟩,m,eq⟩ := List.mem_filterMap.mp mem
    change (if t[e]! == 0 then none else some ((pole,k),wall i e)) = some u at eq
    split at eq
    · contradiction
    · rw [← Option.some.inj eq]
      exact ⟨rfl,List.snd_lt_of_mem_zipIdx m⟩
  unfold through
  split
  · rename_i eq
    rw [List.filter_eq_self.mpr (fun z hz => by simp [Germ.hasEnd,(ends z hz).1,eq])]
    rw [← wall_zip,List.map_snd_zip (Nat.le_of_eq (lengths _ _ _ _).symm)]
  · rename_i ne
    have miss : ∀ z ∈ wallPairs pole i t (labels v), ¬ Germ.hasEnd j z.1 := by
      intro z hz
      have b := ends z hz
      simp [Germ.hasEnd,b.1,ne,show z.1.2 ≠ j by omega]
    rw [List.filter_eq_nil_iff.mpr miss]
    rfl

theorem position_iff {es : Ring} {e j : Nat} (mem : (e,j) ∈ es.zipIdx) (r : Ring) :
    j ∈ Site.positions es r ↔ r.contains e = true := by
  constructor
  · intro hj
    obtain ⟨⟨f,k⟩,m,eq⟩ := List.mem_filterMap.mp hj
    change (if r.contains f then some k else none) = some j at eq
    split at eq
    · rename_i yes
      obtain rfl := Option.some.inj eq
      have same := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp m).symm.trans
        (List.mk_mem_zipIdx_iff_getElem?.mp mem))
      exact same ▸ yes
    · contradiction
  · intro hr
    exact List.mem_filterMap.mpr ⟨(e,j),mem,ite_eq_left hr⟩

def ValidPanel (es : Ring) (a : Site.Face) :=
  Site.positions es a.1 = [] ∨ ∃ x y, Site.positions es a.1 = [x,y]

theorem traced_panels {es : Ring} (size : es.length = 3) (ps : List Site.Face)
    {u z : Site.Corner} (ok : Site.Valid u)
    (test : forIn ps u (touch es) = some z) : ∀ a ∈ ps, ValidPanel es a := by
  induction ps generalizing u with
  | nil => simp
  | cons a ps ih =>
    rw [List.forIn_cons] at test
    obtain ⟨r,first,rest⟩ := split_ok test
    obtain ⟨next,rfl,good⟩ := touch_ok size a u ok first
    refine List.forall_mem_cons.mpr ⟨?_,ih good rest⟩
    obtain ⟨rim,k⟩ := a
    unfold touch at first
    change Site.positions es rim = [] ∨ ∃ x y, Site.positions es rim = [x,y]
    cases b : Site.positions es rim with
    | nil => exact .inl rfl
    | cons x xs =>
      cases xs with
      | nil => simp only [b] at first; contradiction
      | cons y ys =>
        cases ys with
        | nil => exact .inr ⟨_,_,rfl⟩
        | cons _ _ => simp only [b] at first; contradiction

theorem panel_side {es : Ring} {e j : Nat} (mem : (e,j) ∈ es.zipIdx)
    {ps : List Site.Face} (admitPair : ∀ a ∈ ps, ValidPanel es a) :
    through j (ps.reverse.filterMap (panelPair es)) = (onPanels e ps).reverse := by
  rw [thru_map,List.filterMap_reverse]
  apply congrArg List.reverse
  apply filter_same
  rintro ⟨r,k⟩ ha
  have eq := position_iff mem r
  have sizes : Site.positions es r = [] ∨ ∃ x y, Site.positions es r = [x,y] :=
    admitPair _ ha
  rcases sizes with z|⟨x,y,z⟩
  · rw [z] at eq
    have miss : ¬ r.contains e := fun h => List.not_mem_nil (eq.mpr h)
    simp only [project,panelPair,z,ite_eq_right miss]
  · rw [z] at eq
    have same : Germ.hasEnd j (x,y) = r.contains e := by
      apply Bool.eq_iff_iff.mpr
      rw [← eq]
      simp only [Germ.hasEnd,Bool.or_eq_true,beq_iff_eq,List.mem_cons,
        List.not_mem_nil,or_false]
      exact or_congr eq_comm eq_comm
    simp only [panelPair,z,project,same]

theorem panel_pole {v : Vertex} (ps : List Site.Face) {j : Nat} (high : 3 ≤ j) :
    through j (ps.reverse.filterMap (panelPair (labels v))) = [] := by
  rw [thru_map]
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨r,k⟩ _
  unfold panelPair
  dsimp only
  split
  · rename_i x y eq
    obtain ⟨a,b,_⟩ := two_positions (es := labels v) rfl eq
    simp [project,Germ.hasEnd,show x ≠ j by omega,show y ≠ j by omega]
  · rfl



theorem directions {ls : List Ring} (complete : Complete m ls i h)
    (hv : v ∈ m.web) (site : Certified m i h v) :
    ∀ j, IsLine ls (through j (incidences m i h v)) := by
  obtain ⟨u,hb,_⟩ := site
  have clear := traced_panels (es := labels v) rfl (panels m i h) (Site.initial i h v) hb
  intro j
  rw [incidences,thru_append,thru_append]
  by_cases small : j < 3
  · have lt : j < (labels v).length := small
    let e := (labels v)[j]
    have mem : (e,j) ∈ (labels v).zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt)
    have he : e ∈ edges m.web :=
      (List.mergeSort_perm (m.web.flatMap labels).eraseDups (· ≤ ·)).mem_iff.mpr
        (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨v,hv,List.fst_mem_of_mem_zipIdx mem⟩))
    rw [panel_side mem clear,wall_side mem (show 3 ≠ j by omega),
      wall_side mem (show 4 ≠ j by omega)]
    apply (complete.2.2 e he).line
    exact ((List.reverse_perm _).append_right _).trans List.perm_append_comm
  · have high : 3 ≤ j := by omega
    rw [panel_pole _ high,wall_pole _ _ _ _ high,wall_pole _ _ _ _ high,List.nil_append]
    by_cases a : j = 3
    · subst j
      simp only [↓reduceIte,show ¬(4 : Nat) = 3 by decide,List.append_nil]
      exact (complete.1 v hv).line .rfl
    · by_cases b : j = 4
      · subst j
        simp only [↓reduceIte,show ¬(3 : Nat) = 4 by decide,List.nil_append]
        exact (complete.2.1 v hv).line .rfl
      · rw [ite_eq_right (Ne.symm a),ite_eq_right (Ne.symm b)]
        exact .inl rfl

/-- Only global incidence and coloring hypotheses. Empty sites are allowed. -/
theorem legal_of_lines (complete : Complete m s.lines i h) (hv : v ∈ m.web)
    (site : Certified m i h v) (law : LineLaw s F) :
    Legal (incidences m i h v) F := by
  have found := directions complete hv site
  obtain ⟨u,hb,ok,_⟩ := site
  apply local_law _ law found
  rw [(projections hb).1]
  exact ok.proper

theorem atlas_legal (A : Atlas w p) {y : Floor × Nat}
    (hy : y ∈ A.globe.floors.zipIdx) (hv : v ∈ A.globe.net.web)
    (t : Exhaust.Tait w (hue c)) {f : Region A.sheets → Nat}
    (e : Extends A.sheets c f) :
    Legal (incidences A.globe.net y.2 y.1 v) (paint A.sheets c f) := by
  obtain ⟨_,_,_,r⟩ := Site.atlas A
  exact legal_of_lines (atlas_lines A y hy) hv (r.certified y hy v hv)
    (sheet_law A.checked.components t e)

/-- Each nonempty interior site of a checked atlas, under a global
extension of a Tait coloring, has an empty or circular two-color link.
The link is always circular at a seam or a tetrahedral point. -/
theorem atlas_bicolored (A : Atlas w p) {y : Floor × Nat}
    (hy : y ∈ A.globe.floors.zipIdx) (hv : v ∈ A.globe.net.web)
    (ne : incidences A.globe.net y.2 y.1 v ≠ [])
    (t : Exhaust.Tait w (hue c)) {f : Region A.sheets → Nat}
    (e : Extends A.sheets c f) {a b : Fin 3} (distinct : a ≠ b) :
    let corners := incidences A.globe.net y.2 y.1 v
    let sub := selected corners (paint A.sheets c f) a b
    (corners.map Prod.snd) ∈ A.sheets.sites ∧
    ∃ l, link (corners.map Prod.fst) = some l ∧ Germ.proper sub ∧
      (sub = [] ∨ Germ.Model sub .regular) ∧ (l ≠ .regular → Germ.Model sub .regular) := by
  obtain ⟨_,met,ok,_,_,l,test,model⟩ := Site.atlas_incidence A hy hv ne
  exact ⟨met,l,test,bicolored ok model (atlas_legal A hy hv t e) distinct⟩



/-! The site summand of the KR Euler characteristic. For omitted color k
the other two colors are k+1 and k+2 modulo three. -/

def two (F : Nat → Nat) (k : Fin 3) (cs : Corners) :=
  selected cs F (k+1) (k+2)

def survives (F : Nat → Nat) (k : Fin 3) (cs : Corners) :=
  !(two F k cs).isEmpty

theorem complement : ∀ k x : Fin 3,
    (x.val != k.val) = Germ.Bicolor.keep (k+1) (k+2) x.val := by decide

theorem kept {k : Fin 3} (range : ∀ x ∈ cs.map Prod.snd, F x < 3) :
    Spherical.keep F k.val (cs.map Prod.snd) = survives F k cs := by
  apply Bool.eq_iff_iff.mpr
  have color (a : Site.Incidence) (ha : a ∈ cs) :
      (F a.2 != k.val) = Germ.Bicolor.keep (k+1) (k+2) (F a.2) :=
    complement k ⟨_,range _ (List.mem_map_of_mem ha)⟩
  have eq : survives F k cs = true ↔ two F k cs ≠ [] := by simp [survives]
  rw [eq,Spherical.keep,List.any_eq_true]
  constructor
  · rintro ⟨x,hx,yes⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rw [color a ha] at yes
    have h : a.1 ∈ two F k cs := List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,yes⟩,rfl⟩
    intro bad
    rw [bad] at h
    contradiction
  · intro nonempty
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨a,ha,_⟩ := List.mem_map.mp hx
    obtain ⟨m,yes⟩ := List.mem_filter.mp ha
    exact ⟨a.2,List.mem_map_of_mem m,(color a m).trans yes⟩

theorem site_range (A : Atlas w p) (t : Exhaust.Tait w (hue c))
    {f : Region A.sheets → Nat} (e : Extends A.sheets c f)
    {met : Ring} (hm : met ∈ A.sheets.sites) :
    ∀ x ∈ met, paint A.sheets c f x < 3 := by
  intro x hx
  have dom := A.checked.domain
  simp only [active,Bool.and_eq_true] at dom
  have flag := List.all_eq_true.mp (List.all_eq_true.mp dom.1.1.2 met hm) x hx
  have member : x ∈ A.sheets.faces :=
    (Graph.flag A.sheets.faces _ x flag).resolve_right (by simp [Array.getD])
  rw [determined A.checked.components e.1,paint_extend]
  exact boundary_range t (A.checked.components.reach x member).1

theorem circle_nonempty {g : Germ.Graph} (h : Germ.Model g .regular) : g ≠ [] := by
  obtain ⟨base,term,s⟩ := h
  obtain ⟨x,rfl⟩ := term
  cases s with
  | same => simp
  | insert _ _ _ _ ord =>
    intro empty
    have n := ord.length_eq
    rw [empty] at n
    simp at n

theorem keep_circle (A : Atlas w p) {y : Floor × Nat}
    (hy : y ∈ A.globe.floors.zipIdx) (hv : v ∈ A.globe.net.web)
    (t : Exhaust.Tait w (hue c)) {f : Region A.sheets → Nat}
    (e : Extends A.sheets c f) (k : Fin 3) :
    let cs := incidences A.globe.net y.2 y.1 v
    let F := paint A.sheets c f
    Spherical.keep F k.val (cs.map Prod.snd) = survives F k cs ∧
      (survives F k cs = true ↔ Germ.Model (two F k cs) .regular) := by
  dsimp only
  by_cases ne : incidences A.globe.net y.2 y.1 v = []
  · rw [ne]
    refine ⟨rfl,⟨by intro h; contradiction,fun h => False.elim (circle_nonempty h rfl)⟩⟩
  have distinct : ∀ j : Fin 3, j+1 ≠ j+2 := by decide
  obtain ⟨met,_,_,_,shape,_⟩ := atlas_bicolored A hy hv ne t e (distinct k)
  refine ⟨kept (site_range A t e met),?_⟩
  simp [survives]
  exact ⟨fun hn => shape.resolve_left hn,circle_nonempty⟩



/-- Count the surviving interior circles by indexed floors and mesh
vertices. No deduplication is performed, including for equal site lists. -/
def circles (g : Globe) (F : Nat → Nat) (k : Fin 3) :=
  (g.floors.zipIdx.reverse.map fun y =>
    (g.net.web.reverse.map fun v =>
      if survives F k (incidences g.net y.2 y.1 v) then 1 else 0).sum).sum

def topSites (g : Globe) := (base g.net g.floors.head!.before).sites

theorem count_entry (A : Atlas w p) {y : Floor × Nat}
    (hy : y ∈ A.globe.floors.zipIdx) (hv : v ∈ A.globe.net.web)
    (t : Exhaust.Tait w (hue c)) {f : Region A.sheets → Nat}
    (e : Extends A.sheets c f) (k : Fin 3) :
    let F := paint A.sheets c f
    (entry A.globe.net y.2 y.1 v).countP (Spherical.keep F k.val) =
      if survives F k (incidences A.globe.net y.2 y.1 v) then 1 else 0 := by
  obtain ⟨_,_,_,r⟩ := Site.atlas A
  obtain ⟨u,hb,_⟩ := r.certified y hy v hv
  dsimp only
  rw [← (keep_circle A hy hv t e k).1,(projections hb).2,entry,hb]
  cases h : u.2 with
  | nil =>
    simp [recordAt,h,Spherical.keep]
  | cons a l =>
    simp only [recordAt,h,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.countP_cons,
      List.countP_nil,Nat.zero_add]

theorem site_count (A : Atlas w p) (t : Exhaust.Tait w (hue c))
    {f : Region A.sheets → Nat} (e : Extends A.sheets c f) (k : Fin 3) :
    let F := paint A.sheets c f
    A.sheets.sites.countP (Spherical.keep F k.val) =
      circles A.globe F k + (topSites A.globe).countP (Spherical.keep F k.val) := by
  obtain ⟨h,fs,eq,r⟩ := Site.atlas A
  have top : topSites A.globe = (base A.globe.net h.before).sites := by
    unfold topSites
    rw [eq]
    rfl
  dsimp only
  rw [r.sites,List.countP_append,top]
  apply congrArg (· + _)
  rw [levels,List.countP_flatMap,circles]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  dsimp only [Function.comp_apply]
  rw [additions,List.countP_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  exact count_entry A (List.mem_reverse.mp hy) (List.mem_reverse.mp hv) t e k

/-- In chi the retained-site term is exactly the interior circle count
plus the retained top boundary sites. The line and face terms are unchanged. -/
theorem chi_sites (A : Atlas w p) (t : Exhaust.Tait w (hue c))
    {f : Region A.sheets → Nat} (e : Extends A.sheets c f) (k : Fin 3) :
    let F := paint A.sheets c f
    chi A.sheets F k.val =
      (↑(circles A.globe F k + (topSites A.globe).countP (Spherical.keep F k.val)) : Int) -
        (A.sheets.lines.countP (Spherical.keep F k.val) : Int) +
        (A.sheets.faces.countP (fun a => F a != k.val) : Int) := by
  dsimp only
  rw [chi,site_count A t e k]


end JFlat.Disk.Spherical.SiteColor
