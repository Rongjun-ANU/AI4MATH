/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.HistoryState

/-! A boundary point belongs only to its prescribed edges. The
regular part of each of these edges is one open interval. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Film Film.Boundary
open PL (xy atLevel)
variable {s : ℤ} {r : Spherical.Ring}

structure Visible (V : View w) : Prop where
  drawn : ∃ s r, Boundary.Drawing V s r
  arc : ∀ e ∈ edges w, IsPreconnected {u | rim V e u}
  only : ∀ i < w.length, ∀ e ∈ edges w, Boundary.site V i ∈ stroke V e → e ∈ labels w[i]!
  out : ∀ i < w.length, ¬ ∃ e ∈ edges w, rim V e (Boundary.site V i)

namespace Visibility
open FilmCount
variable {j : ℕ} {h : sighted a.web[j]! = true} {e i : ℕ}
  (ok : test (scene a j) = true) (b : rails a j = true)
  (d : Boundary.Drawing (chart _ h) s r)

include ok b in
theorem interval (p : e ∈ edges a.web[j]!) :
    {u | rim (chart _ h) e u} = (rail a j (false,e)).along '' Ioo (0:ℝ) 1 := by
  have m : Present a j (false,e) := p
  ext x
  constructor
  · intro g
    have u := at_rim (o:=false) ok b h p g
    obtain ⟨z,v,_,rfl⟩ := g
    obtain ⟨t,l,r,y⟩ := (covers_edge (o:=false) ok h p).mpr
      (show ∃ z' ∈ line (endpoints a.web[j]! e), draw (chart _ h) z' = draw (chart _ h) z from
        ⟨z,v,rfl⟩)
    change atLevel (draw (chart _ h) z) _ ∈ _ at u
    rw [← y] at u
    refine ⟨t,⟨l.lt_of_ne ?_,r.lt_of_ne ?_⟩,y⟩
    · intro t
      exact left_out b m (by simpa [← t,Rail.along,blend] using u)
    · intro t
      exact right_out b m (by simpa [t,Rail.along,blend] using u)
  · rintro ⟨t,⟨l,r⟩,rfl⟩
    obtain ⟨z,p,q⟩ := (covers_edge (o:=false) ok h p).mp ⟨t,l.le,r.le,rfl⟩
    exact ⟨z,p,no_knots (o:=false) b h (by rw [q]; exact atInterior ok b m l r),q⟩

include d in
theorem endpoint (p : e ∈ edges a.web[j]!) :
    e ∈ labels (a.web[j]!)[(sorted a.web[j]! e).1]! ∧
    e ∈ labels (a.web[j]!)[(sorted a.web[j]! e).2]! := by
  have g := (d.edges_drawn e p).1.2.2.2.2
  unfold sorted
  cases hv : ends ((mesh a.web[j]!).getD default) e with
  | mk u v =>
    rw [hv] at g
    rcases le_total u v with k|k <;>
      simp only [min_eq_left k,max_eq_right k,min_eq_right k,max_eq_left k]
    all_goals first | exact g | exact g.symm

theorem point (h : sighted w = true) (i : ℕ) :
    (vertex w i).point = atLevel (Boundary.site (chart w h) i) (level false 0) := by
  rw [Boundary.site,← node_xy h _ 0 false]
  simp [vertex,PL.atLevel,xy,level,Node.point,node,Film.projected,Film.band]

variable (st : stars a j = true)
include ok st d in
theorem site_in (v : i < a.web[j]!.length) (p : e ∈ edges a.web[j]!)
    (m : Boundary.site (chart _ h) i ∈ stroke (chart _ h) e) :
    i = (sorted a.web[j]! e).1 ∨ i = (sorted a.web[j]! e).2 := by
  let w := a.web[j]!
  let z := rail a j (false,e)
  obtain ⟨t,l,r,q⟩ := (covers_edge (o:=false) ok h p).mpr m
  have jx : mix z.u.point z.v.point t = (vertex w i).point := by
    rw [Rail.bottom,point h]
    exact congrArg (fun u => atLevel u _) q
  have y := vert_mem (a:=a) (j:=j) d v
  have p1 : Part.pt (vertex w i) ∈ parts (scene a j) := mem_pt.mpr y
  have p2 : Part.bar (edge w e) ∈ parts (scene a j) := mem_bar.mpr (rail_mem p)
  have u : vertex w i = z.u ∨ vertex w i = z.v := by
    obtain ⟨l',r'⟩ := ends_in_pool (rail_mem (a:=a) (j:=j) p)
    have k : z.u ∈ pool (scene a j) ∧ z.v ∈ pool (scene a j) := by
      change (spoke z.u z.v).1 ∈ _ at l'
      change (spoke z.u z.v).2 ∈ _ at r'
      unfold spoke at l' r'
      split at l' <;> split at r' <;> simp only at l' r' <;> grind
    rcases l.eq_or_lt with zt|lt
    · have a : z.u.point = (vertex w i).point := by simpa [← zt,mix] using jx
      exact .inl (Part.pt.inj (Part.unique ok (stars_named st) p1 (mem_pt.mpr k.1)
        (x:=(vertex w i).point) rfl a.symm))
    rcases r.eq_or_lt with zt|rt
    · have a : z.v.point = (vertex w i).point := by simpa [zt,mix] using jx
      exact .inr (Part.pt.inj (Part.unique ok (stars_named st) p1 (mem_pt.mpr k.2)
        (x:=(vertex w i).point) rfl a.symm))
    have a : (vertex w i).point ∈ (Part.bar (edge w e)).region := by
      rw [open_bar]
      exact ⟨t,lt,rt,jx.symm⟩
    cases Part.unique ok (stars_named st) p1 p2 (x:=(vertex w i).point) rfl a
  exact u.imp (fun t => congrArg Node.id t) (fun t => congrArg Node.id t)

end Visibility
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic

/-! Incidence and connected open edges on all eight marked diagrams. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Film Film.Boundary
open PL (xy atLevel)
variable {s : ℤ} {r : Spherical.Ring}

namespace Visibility
open FilmCount
variable {j : ℕ} {h : sighted a.web[j]! = true}
    {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!} {P : Strip a j X Y}

theorem show_view (B : Film.Triangulated P)
    (d : Boundary.Drawing (chart _ h) s r) : Visible (chart _ h) := by
  let w := a.web[j]!
  refine ⟨⟨s,r,d⟩,fun e p => ?_,fun i l e p m => ?_,?_⟩
  · rw [interval B.embedded B.product p]
    exact isPreconnected_Ioo.image _ (by unfold Rail.along blend; fun_prop)
  · have q := endpoint d p
    rcases site_in B.embedded d B.links l p m with rfl|rfl
    · exact q.1
    exact q.2
  · rintro i l ⟨e,p,m⟩
    have v := at_rim (o:=false) B.embedded B.product h p m
    have u : Boundary.site (chart _ h) i ∈ stroke (chart _ h) e := by
      obtain ⟨z,b,_,a⟩ := m
      exact ⟨z,b,a⟩
    rw [← point h] at v
    have b : Present a j (false,e) := p
    let z := rail a j (false,e)
    rcases site_in B.embedded d B.links l p u with rfl|rfl
    · change z.u.point ∈ _ at v
      rw [Rail.u_eq] at v
      exact left_out B.product b v
    · change z.v.point ∈ _ at v
      rw [Rail.v_eq] at v
      exact right_out B.product b v

end Visibility

structure Views (G : Geometry a) : Prop where
  x : Visible G.x
  y : Visible G.y
  z : Visible G.z
  w : Visible G.w

theorem film_views (p : Film.verifyFour a = true)
    (g : Realized (Film.square p)) (d : Drawings (Film.square p) s r) :
    Views (Film.square p) := by
  have h (i : ℕ) (m : i < 4) : Film.sighted a.web[i]! = true :=
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp p i (List.mem_range.mpr m))).1
  exact ⟨Visibility.show_view (h := h 0 (by decide)) g.ih d.x,
    Visibility.show_view (h := h 1 (by decide)) g.unzip d.y,
    Visibility.show_view (h := h 2 (by decide)) g.saddle d.z,
    Visibility.show_view (h := h 3 (by decide)) g.zip d.w⟩

theorem Views.along (u : Views G) {p : Input} {j : ℕ}
    {X : View p.web[j]!} {Y : View p.web[(j+1)%4]!} {P : Strip p j X Y}
    (k : Uses G P) (o : Bool) : Visible (Sewn.diagram (a:=p) (j:=j) X Y o) := by
  cases k with
  | ih => cases o; exact u.x; exact u.y
  | unzip => cases o; exact u.y; exact u.z
  | saddle => cases o; exact u.z; exact u.w
  | zip => cases o; exact u.w; exact u.x

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic

/-! Recover the boundary label as a theorem about the regular
components and the colors approaching the singular points. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Film Film.Boundary
open PL (xy atLevel)
variable {s : ℤ} {r : Spherical.Ring}

def Full {U : Piece} (S : Piece) (f : Components U → ℕ) :=
  ∀ x ∈ S \ U, ∀ k < 3, x ∈ nearColor f k

namespace Visible
variable (v : Visible V) (l : D.Collared) (t : D.Traced)
    (f : Components D.regular → ℕ)

include v t in
theorem edge_label :
    ∃ g : ℕ → ℕ, ∀ e ∈ edges w, ∀ u, rim V e u → ∀ m : D.lid u ∈ D.regular,
      f (atom m) = g e := by
  choose u h using t.nonempty
  have m (e : ℕ) (q : e ∈ edges w) := (t.top _).mpr ⟨e,q,h e q⟩
  refine ⟨fun e => if q : e ∈ edges w then f (atom (m e q)) else 0,?_⟩
  intro e q x r a
  simp only [dite_eq_left q]
  have c : Continuous D.lid := by unfold Body.lid atLevel; fun_prop
  have sub : D.lid '' {y | rim V e y} ⊆ D.regular := by
    rintro _ ⟨y,k,rfl⟩
    exact (t.top y).mpr ⟨e,q,k⟩
  have z : D.lid (u e q) ∈ connectedComponentIn D.regular (D.lid x) :=
    ((v.arc e q).image _ c.continuousOn).subset_connectedComponentIn ⟨_,r,rfl⟩ sub
      ⟨_,h e q,rfl⟩
  exact congrArg f (Subtype.ext (connectedComponentIn_eq z))

include v l in
theorem hits (n : Full D.support f) {i : ℕ} (a : i < w.length)
    (g : ℕ → ℕ) (r : ∀ e ∈ edges w, ∀ u, rim V e u → ∀ m : D.lid u ∈ D.regular,
      f (atom m) = g e) (k : ℕ) (hk : k < 3) :
    ∃ e ∈ labels w[i]!, g e = k := by
  obtain ⟨s,b,j⟩ := v.drawn
  let z := Boundary.site V i
  let L := {e | e ∈ edges w ∧ g e = k}
  let U := ⋃ e ∈ L, stroke V e
  have fin : L.Finite := (edges w).finite_toSet.subset fun _ m => m.1
  have cl := (fin.isCompact_biUnion fun e m => FilmCount.compact_edge j m.1).isClosed
  have atz : z ∈ V.diagram := by
    obtain ⟨p,_,t⟩ := j.star i a w[i]!.1 (by simp [labels])
    exact (j.trace z).mpr ⟨_,p,by rw [t]; exact left_mem⟩
  have y : D.lid z ∈ D.support \ D.regular := by
    refine ⟨(D.product _ _ (by linarith) le_rfl).mpr atz,fun p => v.out i a ?_⟩
    exact (l _ _ (by linarith) le_rfl).mp p
  have op : IsOpen {x : XYZ | D.height < PL.up x} :=
    isOpen_lt continuous_const (by unfold PL.up; fun_prop)
  have m : MapsTo xy ({x : XYZ | D.height < PL.up x} ∩
      {x | ∃ h : x ∈ D.regular, f (atom h) = k}) U := by
    rintro x ⟨o,h,c⟩
    obtain ⟨q,e⟩ := D.vertical l h o
    obtain ⟨d,hp,u⟩ := (l _ _ (by linarith) le_rfl).mp q
    have t := (r d hp _ u q).symm.trans ((congrArg f e.symm).trans c)
    obtain ⟨z,m,_,u⟩ := u
    exact mem_iUnion₂.mpr ⟨d,⟨hp,t⟩,z,m,u⟩
  have t : xy (D.lid z) ∈ closure U := m.closure (by unfold xy; fun_prop)
    (op.inter_closure ⟨show D.height < D.height+1 by linarith,n _ y k hk⟩)
  rw [show closure U = U from cl.closure_eq] at t
  obtain ⟨e,p,y⟩ := mem_iUnion₂.mp t
  exact ⟨e,v.only i a e p.1 y,p.2⟩

include v t l in
theorem recover (o : AtRim V) (q : LocalRule D)
    (bound : ∀ i, f i < 3) (n : Full D.support f) : Stack.valid D f := by
  obtain ⟨g,r⟩ := v.edge_label t f
  have u : Exhaust.Tait w g := by
    intro y m
    obtain ⟨i,p,rfl⟩ := List.mem_iff_getElem.mp m
    have a := v.hits l f n p g r 0 (by decide)
    have b := v.hits l f n p g r 1 (by decide)
    have c := v.hits l f n p g r 2 (by decide)
    simp [labels,getElem!_pos w i p] at a b c
    dsimp
    omega
  obtain ⟨c,m,s⟩ := o.2.2.complete g u
  exact ⟨⟨c,m⟩,(q c m f).mpr ⟨bound,n,fun e h u x k => (r _ h u x k).trans (s _ h).symm⟩⟩

end Visible

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic

/-! Read off the color condition below a cut in either orientation.
On the cut itself approximate the seam by the open collar just below it. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Film Film.Boundary
open PL (xy atLevel)

variable {S U R T : Piece} {F : Components U → ℕ} {f : Components R → ℕ}

structure Carries (e : XYZ ≃ₜ XYZ) (f : Components R → ℕ) (F : Components U → ℕ) : Prop where
  inside : MapsTo e R U
  color : ∀ x, ∀ m : x ∈ R, ∀ n : e x ∈ U, f (atom m) = F (atom n)

namespace Carries
variable {e : XYZ ≃ₜ XYZ} (r : Carries e f F)
include r

theorem sends {x : XYZ} (m : x ∈ R) : e x ∈ U := r.inside m

theorem lift {x : XYZ} {k : ℕ} (m : x ∈ nearColor f k) : e x ∈ nearColor F k := by
  have g : MapsTo e {x | ∃ h : x ∈ R, f (atom h) = k} {x | ∃ h : x ∈ U, F (atom h) = k} := by
    rintro y ⟨u,t⟩
    exact ⟨r.inside u,(r.color _ u _).symm.trans t⟩
  exact g.closure e.continuous m

theorem bring (m : Full S f) {x : XYZ} (h : x ∈ S) (n : e x ∉ U) :
    ∀ k < 3, e x ∈ nearColor F k :=
  fun k a => r.lift (m x ⟨h,fun t => n (r.inside t)⟩ k a)

theorem below (n : Full T F) (sub : MapsTo e S T) {O : Piece} (op : IsOpen O)
    (reflect : ∀ x ∈ O, e x ∈ U → x ∈ R) {x : XYZ} (m : x ∈ S \ R)
    (a : x ∈ O) (k : ℕ) (b : k < 3) : x ∈ nearColor f k := by
  have g : MapsTo e.symm (e.symm ⁻¹' O ∩ {x | ∃ h : x ∈ U, F (atom h) = k})
      {x | ∃ h : x ∈ R, f (atom h) = k} := by
    rintro y ⟨p,u,t⟩
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [mem_preimage,e.symm_apply_apply] at p
    rw [e.symm_apply_apply]
    exact ⟨reflect _ p u,(r.color _ _ u).trans t⟩
  have z := n _ ⟨sub m.1,fun v => m.2 (reflect _ a v)⟩ k b
  have q : e x ∈ e.symm ⁻¹' O := by rwa [mem_preimage,e.symm_apply_apply]
  simpa only [Homeomorph.symm_apply_apply,nearColor] using
    g.closure e.symm.continuous ((op.preimage e.symm.continuous).inter_closure ⟨q,z⟩)

end Carries

theorem restrict_colors {e : XYZ ≃ₜ XYZ} {g : Components D.regular → ℕ}
    (l : D.Collared) (r : Carries e g F) (n : Full T F) (sub : MapsTo e D.support T)
    (reflect : ∀ x, PL.up x < D.height+1 → e x ∈ U → x ∈ D.regular) :
    Full D.support g := by
  have p : IsOpen {x : XYZ | PL.up x < D.height+1} :=
    isOpen_lt (by unfold PL.up; fun_prop) continuous_const
  intro x m k b
  have t := (D.limits _ m.1).2
  rcases t.lt_or_eq with h|h
  · exact r.below n sub p reflect m h k b
  let q := atLevel (xy x)
  have a := (D.product (xy x) _ (by linarith) t).mp m.1
  have z : MapsTo q (Ioo D.height (D.height+1)) (nearColor g k) := by
    intro y v
    have d := (D.product (xy x) _ v.1.le v.2.le).mpr a
    have c : q y ∉ D.regular := by
      intro u
      exact m.2 ((l (xy x) _ (by linarith) t).mpr ((l (xy x) _ v.1 v.2.le).mp u))
    exact r.below n sub p reflect ⟨d,c⟩ v.2 k b
  have z' : PL.up x ∈ closure (Ioo D.height (D.height+1)) := by
    rw [closure_Ioo (by linarith : D.height ≠ D.height+1)]
    exact ⟨by linarith,t⟩
  have w := z.closure (by unfold q atLevel; fun_prop) z'
  exact closure_minimal (Subset.refl _) isClosed_closure w

theorem ident_carries (s : R ⊆ U) (F : Components U → ℕ) :
    Carries (Homeomorph.refl _) (F ∘ push s) F :=
  ⟨s,by intro x m n; simp only [Function.comp_apply,push_atom]; rfl⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
