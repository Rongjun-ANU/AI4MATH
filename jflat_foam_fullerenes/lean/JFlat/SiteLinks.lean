/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.LinkShapes
import JFlat.MarkCount

/-! Local links of the actual horizontal and vertical polygon corners in
Walls.addFloor. The panel loop uses positions in the three cyclic labels.
Consequently equal edge names cannot identify two positions in a corner. -/

namespace JFlat.Disk.Spherical.Site
open Germ

abbrev Face := Ring × Nat
abbrev Corner := Germ.Graph × Ring
abbrev State := List Ring × List Ring × Nat

def positions (es r : Ring) :=
  es.zipIdx.filterMap fun (e,j) => if r.contains e then some j else none

theorem position {es r : Ring} {i : Nat} (h : i ∈ positions es r) : i < es.length := by
  obtain ⟨⟨e,k⟩,mem,yes⟩ := List.mem_filterMap.mp h
  change (if r.contains e then some k else none) = some i at yes
  split at yes
  · have eq := Option.some.inj yes
    subst i
    exact List.snd_lt_of_mem_zipIdx mem
  · contradiction

theorem distinct_positions (es r : Ring) : (positions es r).Nodup := by
  have nd : (es.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  apply List.pairwise_filterMap.mpr
  apply (List.pairwise_map.mp nd).imp
  rintro ⟨e,i⟩ ⟨f,j⟩ ne x hx y hy
  change (if r.contains e then some i else none) = some x at hx
  change (if r.contains f then some j else none) = some y at hy
  split at hx <;> try contradiction
  split at hy <;> try contradiction
  rw [← Option.some.inj hx,← Option.some.inj hy]
  exact ne

theorem two_positions {es r : Ring} {x y : Nat} (size : es.length = 3)
    (h : positions es r = [x,y]) : x < 3 ∧ y < 3 ∧ x ≠ y := by
  have nd := distinct_positions es r
  rw [h,List.nodup_cons] at nd
  rw [← size]
  exact ⟨position (r := r) (by simp [h]),position (r := r) (by simp [h]),
    fun e => nd.1 (by simp [e])⟩

/-- Horizontal directions have indices 0 through 2. The upper and lower
wall germs start in directions 3 and 4. -/
structure Valid (u : Corner) : Prop where
  proper : Germ.proper u.1
  bound : ∀ e ∈ u.1, e.1 < 5 ∧ e.2 < 3
  size : u.1.length = u.2.length

theorem wall_directions {t : Tags} {es : Ring} {pole : Nat} (n : es.length = 3)
    (p : pole = 3 ∨ pole = 4) {e : Pair} (m : e ∈ germs pole t es) :
    e.1 ≠ e.2 ∧ e.1 < 5 ∧ e.2 < 3 := by
  obtain ⟨⟨f,j⟩,mem,yes⟩ := List.mem_filterMap.mp m
  have b : j < es.length := List.snd_lt_of_mem_zipIdx mem
  change (if t[f]! == 0 then none else some (pole,j)) = some e at yes
  split at yes
  · contradiction
  · rw [← Option.some.inj yes]
    simp only
    omega

theorem lengths (pole i : Nat) (t : Tags) (v : Vertex) :
    (germs pole t (labels v)).length = (walls i t (labels v)).length := by
  have gen (es : Ring) (j : Nat) :
      ((es.zipIdx j).filterMap fun (e,k) =>
        if t[e]! == 0 then none else some (pole,k)).length = (walls i t es).length := by
    induction es generalizing j with
    | nil => rfl
    | cons e es ih =>
      unfold walls at *
      cases a : (t[e]! == 0) <;>
        simp only [List.zipIdx_cons,List.filterMap_cons,a,Bool.false_eq_true,
          ↓reduceIte,List.length_cons,ih]
  exact gen _ 0

def seed (i : Nat) (h : Floor) (v : Vertex) : Corner :=
  (germs 3 h.before (labels v) ++ germs 4 h.after (labels v),
    walls i h.before (labels v) ++ walls (i+1) h.after (labels v))

theorem initial (i : Nat) (h : Floor) (v : Vertex) : Valid (seed i h v) := by
  have both : ∀ e ∈ (seed i h v).1, e.1 ≠ e.2 ∧ e.1 < 5 ∧ e.2 < 3 := by
    intro e he
    rcases List.mem_append.mp he with m|m
    · exact wall_directions rfl (.inl rfl) m
    · exact wall_directions rfl (.inr rfl) m
  refine ⟨fun e he => (both e he).1, fun e he => (both e he).2, ?_⟩
  simp only [seed,List.length_append]
  rw [lengths 3 i,lengths 4 (i+1)]

def panels (m : Mesh) (i : Nat) (h : Floor) : List Face :=
  h.panels.zipIdx.map fun (r,k) => (r.rim.map m.id,panel i k)

/-- One iteration of the inner loop in addFloor. -/
def touch (es : Ring) (entry : Face) (u : Corner) : Option (ForInStep Corner) := do
  let (r,k) := entry
  let atSite := positions es r
  if atSite.isEmpty then return .yield u
  let [x,y] := atSite | none
  return .yield ((x,y)::u.1,k::u.2)

theorem touch_ok {es : Ring} (n : es.length = 3) (a : Face) (u : Corner)
    (ok : Valid u) {s : ForInStep Corner} (test : touch es a u = some s) :
    ∃ z, s = .yield z ∧ Valid z := by
  obtain ⟨r,k⟩ := a
  unfold touch at test
  cases h : positions es r with
  | nil =>
    simp only [h] at test
    exact ⟨u,(Option.some.inj test).symm,ok⟩
  | cons x xs =>
    cases xs with
    | nil => simp only [h] at test; contradiction
    | cons y ys =>
      cases ys with
      | cons z zs => simp only [h] at test; contradiction
      | nil =>
        obtain ⟨a,b,c⟩ := two_positions n h
        simp only [h] at test
        refine ⟨((x,y)::u.1,k::u.2),(Option.some.inj test).symm,?_,?_,?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl|mem
          · exact c
          · exact ok.proper e mem
        · intro e he
          rcases List.mem_cons.mp he with rfl|mem
          · exact ⟨by change x < 5; omega,b⟩
          · exact ok.bound e mem
        · exact congrArg Nat.succ ok.size

private theorem bind_ok {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (e : (x >>= f) = some y) : ∃ z, x = some z ∧ f z = some y := by
  cases x with
  | none => contradiction
  | some z => exact ⟨z,rfl,e⟩

theorem pieces {es : Ring} (n : es.length = 3) (xs : List Face) (u : Corner)
    (ok : Valid u) {w : Corner} (test : forIn xs u (touch es) = some w) : Valid w := by
  induction xs generalizing u with
  | nil =>
    rw [List.forIn_nil] at test
    exact Option.some.inj test ▸ ok
  | cons a xs ih =>
    rw [List.forIn_cons] at test
    obtain ⟨s,h,k⟩ := bind_ok test
    obtain ⟨z,rfl,v⟩ := touch_ok n a u ok h
    exact ih z v k

def build (m : Mesh) (i : Nat) (h : Floor) (v : Vertex) : Option Corner :=
  forIn (panels m i h) (seed i h v) (touch (labels v))

theorem valid {m : Mesh} {i : Nat} {h : Floor} {v : Vertex} {u : Corner}
    (test : build m i h v = some u) : Valid u :=
  pieces (es := labels v) rfl _ _ (initial i h v) test


variable {m : Mesh} {i : Nat} {h : Floor} {v : Vertex} {u : Corner}

def Tested (u : Corner) := u.2 ≠ [] → ∃ l, link u.1 = some l ∧ Model u.1 l

def Certified (m : Mesh) (i : Nat) (h : Floor) (v : Vertex) :=
  ∃ u, build m i h v = some u ∧ Valid u ∧ Tested u

def recordAt (u : Corner) : List Ring := if u.2.isEmpty then [] else [u.2]

def increment (u : Corner) : Nat :=
  if u.2.isEmpty then 0 else
    match link u.1 with
    | some .tetra => 1
    | _ => 0

def entry (m : Mesh) (i : Nat) (h : Floor) (v : Vertex) :=
  match build m i h v with
  | none => []
  | some z => recordAt z

def δ (m : Mesh) (i : Nat) (h : Floor) (v : Vertex) :=
  match build m i h v with
  | none => 0
  | some z => increment z

def commit (u : Corner) (lines sites : List Ring) (n : Nat) :
    Option (ForInStep State) :=
  if u.2.isEmpty then some (.yield (lines,sites,n))
  else link u.1 >>= fun l =>
    if l == .tetra then some (.yield (lines,u.2::sites,n+1))
    else some (.yield (lines,u.2::sites,n))

def step (m : Mesh) (i : Nat) (h : Floor) (v : Vertex) (s : State) :
    Option (ForInStep State) := do
  let u ← build m i h v
  let top := walls i h.before (labels v)
  if !top.isEmpty then commit u (top::s.1) s.2.1 s.2.2
  else commit u s.1 s.2.1 s.2.2

theorem committed (u : Corner) (ls ss : List Ring) (n : Nat) (ok : Valid u)
    {z : ForInStep State} (test : commit u ls ss n = some z) :
    Tested u ∧ z = .yield (ls,recordAt u ++ ss,n + increment u) := by
  obtain ⟨g,r⟩ := u
  cases r with
  | nil =>
    refine ⟨fun h => False.elim (h rfl),?_⟩
    exact (Option.some.inj test).symm
  | cons x xs =>
    change (link g >>= fun l =>
      if l == .tetra then some (.yield (ls,(x::xs)::ss,n+1))
      else some (.yield (ls,(x::xs)::ss,n))) = some z at test
    obtain ⟨l,eq,r⟩ := bind_ok test
    refine ⟨fun _ => ⟨l,eq,Germ.sound ok.proper eq⟩,?_⟩
    cases l <;> simp only [increment,eq,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte] <;>
      exact (Option.some.inj r).symm

theorem one (s : State) {z : ForInStep State} (test : step m i h v s = some z) :
    ∃ s' : State, z = .yield s' ∧ Certified m i h v ∧
      s'.2.1 = entry m i h v ++ s.2.1 ∧ s'.2.2 = s.2.2 + δ m i h v := by
  unfold step at test
  obtain ⟨u,hb,rest⟩ := bind_ok test
  have good := valid hb
  simp only [entry,δ,hb]
  dsimp only at rest
  split at rest
  · obtain ⟨shape,eq⟩ := committed _ _ _ _ good rest
    exact ⟨_,eq,⟨_,hb,good,shape⟩,rfl,rfl⟩
  · obtain ⟨shape,eq⟩ := committed _ _ _ _ good rest
    exact ⟨_,eq,⟨_,hb,good,shape⟩,rfl,rfl⟩

theorem vertices (vs : Web) (s : State) {z : State}
    (run : forIn vs s (step m i h) = some z) :
    (∀ v ∈ vs, Certified m i h v) ∧
    z.2.1 = (vs.reverse.flatMap (entry m i h)) ++ s.2.1 ∧
    z.2.2 = s.2.2 + (vs.map (δ m i h)).sum := by
  induction vs generalizing s with
  | nil =>
    rw [List.forIn_nil] at run
    obtain rfl := Option.some.inj run
    simp
  | cons v vs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨u,e,r⟩ := bind_ok run
    obtain ⟨s',rfl,c,eq,eq'⟩ := one s e
    obtain ⟨more,out,count⟩ := ih s' r
    refine ⟨List.forall_mem_cons.mpr ⟨c,more⟩,?_,?_⟩
    · rw [out,eq]
      simp [List.flatMap_append]
    · rw [count,eq',List.map_cons,List.sum_cons,Nat.add_assoc]

def additions (m : Mesh) (i : Nat) (h : Floor) :=
  m.web.reverse.flatMap (entry m i h)

def number (m : Mesh) (i : Nat) (h : Floor) :=
  (m.web.map (δ m i h)).sum

/-- A successful addFloor tests each nonempty site. Both the site list
and the tetrahedral count are preserved with their original multiplicities. -/
theorem floor {a b : Soup} (test : addFloor m i h a = some b) :
    (∀ v ∈ m.web, Certified m i h v) ∧
    b.sites = additions m i h ++ a.sites ∧
    b.singular = a.singular + number m i h := by
  rw [addFloor] at test
  obtain ⟨_,_,r⟩ := bind_ok test
  obtain ⟨z,hz,lines⟩ := bind_ok r
  change forIn m.web (a.lines,a.sites,a.singular) (step m i h) = some z at hz
  obtain ⟨_,_,out⟩ := bind_ok lines
  obtain rfl := Option.some.inj out
  exact vertices m.web _ hz



/-- A recorded site carries this actual graph and a successful model.
The equality of lengths keeps the multiplicities of the incident polygons. -/
def Realized (m : Mesh) (i : Nat) (h : Floor) (v : Vertex) (met : Ring) :=
  met ≠ [] ∧ ∃ g : Germ.Graph, ∃ l : Link,
    build m i h v = some (g,met) ∧ Germ.proper g ∧ (∀ e ∈ g, e.1 < 5 ∧ e.2 < 3) ∧
    g.length = met.length ∧ link g = some l ∧ Model g l

theorem occurrence (c : Certified m i h v) (met : Ring) :
    met ∈ entry m i h v ↔ Realized m i h v met := by
  constructor
  · obtain ⟨⟨g,r⟩,eq,ok,k⟩ := c
    cases r with
    | nil => simp [entry,eq,recordAt]
    | cons x xs =>
      simp only [entry,eq,recordAt,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,
        List.mem_singleton]
      rintro rfl
      obtain ⟨l,test,model⟩ := k (by simp)
      exact ⟨by simp,g,l,eq,ok.proper,ok.bound,ok.size,test,model⟩
  · rintro ⟨ne,g,l,eq,_⟩
    simp [entry,eq,recordAt,ne]

theorem tetra_iff (c : Certified m i h v) :
    δ m i h v = 1 ↔ ∃ u, build m i h v = some u ∧ u.2 ≠ [] ∧
      link u.1 = some .tetra ∧ Model u.1 .tetra := by
  obtain ⟨⟨g,r⟩,eq,ok,k⟩ := c
  cases r with
  | nil => simp [δ,eq,increment]
  | cons x xs =>
    obtain ⟨l,test,model⟩ := k (by simp)
    change link g = some l at test
    change Model g l at model
    cases l <;> simp [δ,eq,increment,test,model]

variable {p : Path} {s : Soup}

def levels (m : Mesh) (fs : List (Floor × Nat)) :=
  fs.reverse.flatMap fun f => additions m f.2 f.1

def total (m : Mesh) (fs : List (Floor × Nat)) :=
  (fs.map fun f => number m f.2 f.1).sum

structure Report (m : Mesh) (fs : List (Floor × Nat)) (a s : Soup) : Prop where
  certified : ∀ f ∈ fs, ∀ v ∈ m.web, Certified m f.2 f.1 v
  sites : s.sites = levels m fs ++ a.sites
  tetra : s.singular = a.singular + total m fs

private theorem join_ok {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    {z : α} (h : x = some z) (e : f z = some y) : (x >>= f) = some y := by
  rw [h]
  exact e

/-- Lift the per-floor facts through the actual schedule, including the
last cap and both cases of the mark update. -/
theorem schedule (fs : List Floor) (i : Nat) (a : Soup) (t : Tags) (xs : Ring)
    (test : Schedule.finish m p fs i a t xs = some s) :
    Report m (fs.zipIdx i) a s := by
  induction fs generalizing i a t xs with
  | nil =>
    have eq : {a with marks := xs.reverse} = s := Option.some.inj test
    subst s
    exact ⟨by simp,rfl,rfl⟩
  | cons l fs ih =>
    rw [Schedule.finish,List.zipIdx_cons,List.forIn_cons] at test
    obtain ⟨finalState,run,out⟩ := bind_ok test
    obtain ⟨z,first,rest⟩ := bind_ok run
    obtain ⟨_,_,guarded⟩ := bind_ok first
    obtain ⟨b,hb,after⟩ := bind_ok guarded
    have nxt : ∃ ys : Ring, z = .yield (b,l.after,ys) := by
      dsimp only at after
      split at after
      · obtain ⟨_,_,e⟩ := bind_ok after
        exact ⟨_,(Option.some.inj e).symm⟩
      · obtain ⟨_,_,e⟩ := bind_ok after
        split at e
        · cases r : atoms l.before p[i]!.r.head! with
          | nil => rw [r] at e; contradiction
          | cons f es => rw [r] at e; exact ⟨_,(Option.some.inj e).symm⟩
        · exact ⟨_,(Option.some.inj e).symm⟩
    obtain ⟨ys,rfl⟩ := nxt
    have tail : Schedule.finish m p fs (i+1) b l.after ys = some s := by
      rw [Schedule.finish]
      exact join_ok rest out
    obtain ⟨c,layout,num⟩ := floor hb
    obtain ⟨d,layout',num'⟩ := ih (i+1) b l.after ys tail
    refine ⟨List.forall_mem_cons.mpr ⟨c,d⟩,?_,?_⟩
    · rw [layout',layout]
      simp [levels,List.flatMap_append]
    · rw [num',num]
      simp [total,Nat.add_assoc]

/-- The initial top boundary sites are retained separately. All sites
introduced by the movie itself come from a tested nonempty corner. -/
def Movie (g : Globe) (s : Soup) :=
  ∃ h fs, g.floors = h::fs ∧ Report g.net g.floors.zipIdx (base g.net h.before) s

theorem populated {g : Globe} (test : populate g p = some s) : Movie g s := by
  obtain ⟨m,ls⟩ := g
  cases ls with
  | nil => simp [populate] at test
  | cons h fs =>
    rw [populate] at test
    obtain ⟨_,_,rest⟩ := bind_ok test
    exact ⟨h,fs,rfl,schedule (p := p) (h::fs) 0 (base m h.before) h.before [] rest⟩

theorem atlas {w : Web} (A : Atlas w p) : Movie A.globe A.sheets := by
  have k := A.checked.made
  cases h : populate A.globe p with
  | none => simp [construct,A.rendered,h] at k
  | some s =>
    simp [construct,A.rendered,h] at k
    rw [← k]
    exact populated h



/-- Every listed site is accounted for. The top boundary is the only
source of sites outside the nonempty links introduced by addFloor. -/
theorem Report.membership {fs : List (Floor × Nat)} {a : Soup}
    (r : Report m fs a s) (met : Ring) :
    met ∈ s.sites ↔ met ∈ a.sites ∨
      ∃ f ∈ fs, ∃ v ∈ m.web, Realized m f.2 f.1 v met := by
  rw [r.sites,List.mem_append,or_comm]
  apply or_congr Iff.rfl
  constructor
  · intro hm
    obtain ⟨f,hf,more⟩ := List.mem_flatMap.mp hm
    obtain ⟨v,hv,here⟩ := List.mem_flatMap.mp more
    have mem := List.mem_reverse.mp hf
    have mem' := List.mem_reverse.mp hv
    exact ⟨f,mem,v,mem',(occurrence (r.certified f mem v mem') _).mp here⟩
  · rintro ⟨f,hf,v,hv,c⟩
    exact List.mem_flatMap.mpr ⟨f,List.mem_reverse.mpr hf,
      List.mem_flatMap.mpr ⟨v,List.mem_reverse.mpr hv,
        (occurrence (r.certified f hf v hv) _).mpr c⟩⟩

theorem atlas_links {w : Web} (A : Atlas w p) {f : Floor × Nat}
    (hf : f ∈ A.globe.floors.zipIdx) (hv : v ∈ A.globe.net.web)
    (hb : build A.globe.net f.2 f.1 v = some u) (nonempty : u.2 ≠ []) :
    u.2 ∈ A.sheets.sites ∧ Germ.proper u.1 ∧
    (∀ e ∈ u.1, e.1 < 5 ∧ e.2 < 3) ∧ u.1.length = u.2.length ∧
    ∃ l, link u.1 = some l ∧ Model u.1 l := by
  obtain ⟨_,_,_,r⟩ := atlas A
  obtain ⟨z,hz,ok,test⟩ := r.certified f hf v hv
  obtain rfl := Option.some.inj (hz.symm.trans hb)
  obtain ⟨l,e,model⟩ := test nonempty
  exact ⟨(r.membership _).mpr (.inr ⟨f,hf,v,hv,nonempty,_,l,hz,ok.proper,ok.bound,
    ok.size,e,model⟩),ok.proper,ok.bound,ok.size,l,e,model⟩



/-! An ordered list of incident polygon corners, computed directly from
the tagged mesh and the panel rims. The first projection is the actual
link graph. The second is the list of face IDs recorded in the soup.
Each occurrence is retained, even if face IDs coincide. -/

abbrev Incidence := Pair × Nat

def wallPairs (pole i : Nat) (t : Tags) (es : Ring) : List Incidence :=
  es.zipIdx.filterMap fun (e,j) =>
    if t[e]! == 0 then none else some ((pole,j),wall i e)

def panelPair (es : Ring) (a : Face) : Option Incidence :=
  match positions es a.1 with
  | [x,y] => some ((x,y),a.2)
  | _ => none

def incidences (m : Mesh) (i : Nat) (h : Floor) (v : Vertex) : List Incidence :=
  (panels m i h).reverse.filterMap (panelPair (labels v)) ++
  (wallPairs 3 i h.before (labels v) ++ wallPairs 4 (i+1) h.after (labels v))

theorem wall_zip (pole i : Nat) (t : Tags) (es : Ring) :
    (germs pole t es).zip (walls i t es) = wallPairs pole i t es := by
  have gen (l : Ring) (j : Nat) :
      ((l.zipIdx j).filterMap fun (e,k) =>
        if t[e]! == 0 then none else some (pole,k)).zip (walls i t l) =
      (l.zipIdx j).filterMap fun (e,k) =>
        if t[e]! == 0 then none else some ((pole,k),wall i e) := by
    induction l generalizing j with
    | nil => rfl
    | cons e l ih =>
      unfold walls at *
      cases a : (t[e]! == 0) <;>
        simp only [List.zipIdx_cons,List.filterMap_cons,a,Bool.false_eq_true,
          ↓reduceIte,List.zip_cons_cons,ih]
  exact gen es 0

theorem panel_zip (es : Ring) (a : Face) (u : Corner) {s : ForInStep Corner}
    (test : touch es a u = some s) :
    ∃ z : Corner, s = .yield z ∧
      z.1.zip z.2 = [a].filterMap (panelPair es) ++ u.1.zip u.2 := by
  obtain ⟨r,k⟩ := a
  unfold touch at test
  cases h : positions es r with
  | nil =>
    simp only [h] at test
    refine ⟨u,(Option.some.inj test).symm,?_⟩
    simp [panelPair,h]
  | cons x xs =>
    cases xs with
    | nil => simp only [h] at test; contradiction
    | cons y ys =>
      cases ys with
      | cons z zs => simp only [h] at test; contradiction
      | nil =>
        simp only [h] at test
        refine ⟨((x,y)::u.1,k::u.2),(Option.some.inj test).symm,?_⟩
        simp [panelPair,h]

theorem all_pairs (es : Ring) (xs : List Face) (u : Corner)
    {w : Corner} (test : forIn xs u (touch es) = some w) :
    w.1.zip w.2 = xs.reverse.filterMap (panelPair es) ++ u.1.zip u.2 := by
  induction xs generalizing u with
  | nil =>
    rw [List.forIn_nil] at test
    obtain rfl := Option.some.inj test
    rfl
  | cons a xs ih =>
    rw [List.forIn_cons] at test
    obtain ⟨s,h,k⟩ := bind_ok test
    obtain ⟨z,rfl,e⟩ := panel_zip es a u h
    rw [ih z k,e,List.reverse_cons,List.filterMap_append,List.append_assoc]

theorem paired (test : build m i h v = some u) :
    u.1.zip u.2 = incidences m i h v := by
  rw [all_pairs (labels v) (panels m i h) (seed i h v) test]
  simp only [seed,incidences]
  rw [List.zip_append (lengths 3 i _ _),wall_zip,wall_zip]

theorem projections (test : build m i h v = some u) :
    (incidences m i h v).map Prod.fst = u.1 ∧
    (incidences m i h v).map Prod.snd = u.2 := by
  have eq := List.unzip_zip (valid test).size
  rwa [paired test,List.unzip_eq_map,Prod.mk.injEq] at eq

/-- No graph or site-list hypothesis is needed beyond the chosen
atlas, the indexed floor, the mesh vertex and nonempty incidence. -/
theorem atlas_incidence {w : Web} (A : Atlas w p) {f : Floor × Nat}
    (hf : f ∈ A.globe.floors.zipIdx) (hv : v ∈ A.globe.net.web)
    (ne : incidences A.globe.net f.2 f.1 v ≠ []) :
    let pairs := incidences A.globe.net f.2 f.1 v
    let g := pairs.map Prod.fst
    let met := pairs.map Prod.snd
    build A.globe.net f.2 f.1 v = some (g,met) ∧ met ∈ A.sheets.sites ∧
    Germ.proper g ∧ (∀ e ∈ g, e.1 < 5 ∧ e.2 < 3) ∧ g.length = met.length ∧
    ∃ l, link g = some l ∧ Model g l := by
  obtain ⟨_,_,_,r⟩ := atlas A
  obtain ⟨z,hz,_,_⟩ := r.certified f hf v hv
  obtain ⟨eg,em⟩ := projections hz
  have hm : z.2 ≠ [] := by
    rw [← em]
    exact fun h => ne (List.map_eq_nil_iff.mp h)
  dsimp only
  rw [eg,em]
  exact ⟨hz,atlas_links A hf hv hz hm⟩


end JFlat.Disk.Spherical.Site
