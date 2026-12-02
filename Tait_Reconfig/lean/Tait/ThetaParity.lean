import Tait.SphereParity

/-! A finite linear-algebra certificate for the general theta-move in Theorem 3.1.
Each dual vertex has a pair of four-colour potentials. A pair of directed dual
edges therefore has one of finitely many types. The following cochain kills all
unbranched triangle pairs. Its values on up to two branched triangles cannot
compensate an odd change in the signed tetrahedron degree. -/
namespace Tait.Sphere.Theta
open Tait.Sphere

private def target : Nat := 1054722
private def palette : List Nat := [0x12012,0x120c9,0x1214c,0x121a1,0x24024,0x2414c,0x241a1,0x24609,0x41081,0x41b2a,0x88208,0x88360,0x885a0,0x88810,0x88826,0x889a3,0x113208,0x113413,0x113826,0x113e0b,0x125208,0x125413,0x125810,0x1258cb,0x140240,0x140480,0x140505,0x140858,0x140906,0x140930,0x18917a,0x189c27]
private def table : Array Nat := #[
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x1,0x2,0x4,0x8,0x0,0x10,0x20,0x40,0x80,0x0,0x100,0x200,0x400,0x800,0x0,
  0x0,0x1000,0x2000,0x4000,0x8000,0x0,0x10000,0x20000,0x8120,0x40000,0x0,0x20048,0x80000,0x100000,0x103c03,0x0,
  0x0,0x200000,0x400000,0x800000,0x1000000,0x0,0x525802,0x913802,0x1140810,0x301906,0x0,0x901883,0x1000810,0x389826,0x525a0a,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x100200,0x10008,0x20008,0x81a0,0x0,0x2001,0x4001,0x80800,0x1002,0x0,0x121812,0x8020,0x141902,0x2004,0x0,
  0x0,0x301946,0x52580a,0x91380a,0x1000c10,0x0,0x400001,0x800001,0x1000010,0x288824,0x0,0x800002,0x1140910,0x200004,0x424020,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x309826,0x52d802,0x9099a3,0x1100810,0x0,0x524208,0x801000,0x1103413,0x202000,0x0,0x802000,0x1020000,0x22014c,0x404000,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]

private def directed (a b p q : K) : Nat := table[64*a.val + 16*b.val + 4*p.val + q.val]?.getD 0
private def undirected (a b p q : K) := directed a b p q ^^^ directed b a q p
private def observation (z : Int) := if z%2=0 then 0 else target

private def coBoundary (u v : Triple K) :=
  undirected u.a u.b v.a v.b ^^^ undirected u.b u.c v.b v.c ^^^ undirected u.c u.a v.c v.a
private def fullValue (u v : Triple K) := coBoundary u v ^^^ observation (weight 0 u - weight 0 v)
private def isBranch (u v : Triple K) := xor u.a u.b != xor v.a v.b && xor u.b u.c != xor v.b v.c && xor u.c u.a != xor v.c v.a

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

private def properTriangle (u : Triple K) : Bool := u.a != u.b && u.b != u.c && u.c != u.a

private def configurations : List (Triple K) := [
  ⟨0,1,2⟩, ⟨0,1,3⟩, ⟨0,2,1⟩, ⟨0,2,3⟩, ⟨0,3,1⟩, ⟨0,3,2⟩,
  ⟨1,0,2⟩, ⟨1,0,3⟩, ⟨1,2,0⟩, ⟨1,2,3⟩, ⟨1,3,0⟩, ⟨1,3,2⟩,
  ⟨2,0,1⟩, ⟨2,0,3⟩, ⟨2,1,0⟩, ⟨2,1,3⟩, ⟨2,3,0⟩, ⟨2,3,1⟩,
  ⟨3,0,1⟩, ⟨3,0,2⟩, ⟨3,1,0⟩, ⟨3,1,2⟩, ⟨3,2,0⟩, ⟨3,2,1⟩]

private theorem belongs : ∀ a b c : K, properTriangle ⟨a,b,c⟩ = true →
    (⟨a,b,c⟩ : Triple K) ∈ configurations := by decide +kernel

private def localOK (u v : Triple K) : Bool :=
  if isBranch u v then palette.contains (fullValue u v) else fullValue u v == 0

private def rowOK (u : Triple K) : Bool := configurations.all (localOK u)

-- Check each of the 24 possible first triangles in a separate kernel reduction.
private theorem row012 : rowOK ⟨0,1,2⟩ = true := by decide +kernel
private theorem row013 : rowOK ⟨0,1,3⟩ = true := by decide +kernel
private theorem row021 : rowOK ⟨0,2,1⟩ = true := by decide +kernel
private theorem row023 : rowOK ⟨0,2,3⟩ = true := by decide +kernel
private theorem row031 : rowOK ⟨0,3,1⟩ = true := by decide +kernel
private theorem row032 : rowOK ⟨0,3,2⟩ = true := by decide +kernel
private theorem row102 : rowOK ⟨1,0,2⟩ = true := by decide +kernel
private theorem row103 : rowOK ⟨1,0,3⟩ = true := by decide +kernel
private theorem row120 : rowOK ⟨1,2,0⟩ = true := by decide +kernel
private theorem row123 : rowOK ⟨1,2,3⟩ = true := by decide +kernel
private theorem row130 : rowOK ⟨1,3,0⟩ = true := by decide +kernel
private theorem row132 : rowOK ⟨1,3,2⟩ = true := by decide +kernel
private theorem row201 : rowOK ⟨2,0,1⟩ = true := by decide +kernel
private theorem row203 : rowOK ⟨2,0,3⟩ = true := by decide +kernel
private theorem row210 : rowOK ⟨2,1,0⟩ = true := by decide +kernel
private theorem row213 : rowOK ⟨2,1,3⟩ = true := by decide +kernel
private theorem row230 : rowOK ⟨2,3,0⟩ = true := by decide +kernel
private theorem row231 : rowOK ⟨2,3,1⟩ = true := by decide +kernel
private theorem row301 : rowOK ⟨3,0,1⟩ = true := by decide +kernel
private theorem row302 : rowOK ⟨3,0,2⟩ = true := by decide +kernel
private theorem row310 : rowOK ⟨3,1,0⟩ = true := by decide +kernel
private theorem row312 : rowOK ⟨3,1,2⟩ = true := by decide +kernel
private theorem row320 : rowOK ⟨3,2,0⟩ = true := by decide +kernel
private theorem row321 : rowOK ⟨3,2,1⟩ = true := by decide +kernel

private theorem tableOK : configurations.all rowOK = true := by
  simp [configurations,row012,row013,row021,row023,row031,row032,
    row102,row103,row120,row123,row130,row132,
    row201,row203,row210,row213,row230,row231,
    row301,row302,row310,row312,row320,row321]

private theorem ofLocalOK (u v : Triple K) (h : localOK u v = true) :
    if isBranch u v then fullValue u v ∈ palette else fullValue u v = 0 := by
  cases branch : isBranch u v <;> simpa [localOK,branch,List.contains_iff_mem] using h

private theorem localCheck : ∀ a b c p q r : K, let u := (⟨a,b,c⟩ : Triple K); let v := (⟨p,q,r⟩ : Triple K)
    properTriangle u = true → properTriangle v = true →
    if isBranch u v then fullValue u v ∈ palette else fullValue u v = 0 := by
  intro a b c p q r
  dsimp only
  intro hu hv
  have row := List.all_eq_true.mp tableOK _ (belongs a b c hu)
  have entry := List.all_eq_true.mp row _ (belongs p q r hv)
  exact ofLocalOK _ _ entry

private theorem noPair : target ≠ 0 ∧ (∀ a ∈ palette, a ≠ target) ∧
    (∀ a∈palette, ∀ b∈palette, a ^^^ b ≠ target) := by decide +kernel

private def addXor (xs : List α) (f : α → Nat) := xs.foldr (fun a x => f a ^^^ x) 0

private theorem xor_perm (xs ys : List α) (h : xs.Perm ys) (f : α → Nat) : addXor xs f = addXor ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [addXor] at ih ⊢; rw [ih]
  | swap => simp only [addXor,List.foldr_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

private theorem xor_maps (xs : List α) (f g : α → Nat) :
    addXor xs (fun a => f a ^^^ g a) = addXor xs f ^^^ addXor xs g := by
  induction xs with
  | nil => simp [addXor]
  | cons x xs ih => change (_ ^^^ _) ^^^ addXor xs _ = (_ ^^^ addXor xs _) ^^^ (_ ^^^ addXor xs _)
                    rw [ih]; ac_rfl

private theorem obs_add (x y : Int) : observation (x+y) = observation x ^^^ observation y := by
  unfold observation
  by_cases hx : x%2=0 <;> by_cases hy : y%2=0 <;> by_cases hxy : (x+y)%2=0 <;> simp [hx,hy,hxy] <;> omega

private theorem skew_cancel (m : Mesh F E) (f g : F → K) :
    addXor m.triangles (fun t => coBoundary (chart f t.faces) (chart g t.faces)) = 0 := by
  let d := fun p : F × F => directed (f p.1) (f p.2) (g p.1) (g p.2)
  let es := m.triangles.flatMap (arrows ·.faces)
  have reverseSum (as : List (F × F)) : addXor (as.map Prod.swap) d = addXor as (d ∘ Prod.swap) := by
    induction as with | nil => rfl | cons x xs ih => exact congrArg (d x.swap ^^^ ·) ih
  have same : addXor es d = addXor es (d ∘ Prod.swap) := (xor_perm _ _ m.oriented d).trans (reverseSum _)
  have triangles (ts : List (Triangle F E)) : addXor ts (fun t => coBoundary (chart f t.faces) (chart g t.faces)) =
      addXor (ts.flatMap (arrows ·.faces)) (fun p => d p ^^^ d p.swap) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      change (_ ^^^ _ ^^^ _) ^^^ addXor ts _ = (_ ^^^ _) ^^^ ((_ ^^^ _) ^^^ ((_ ^^^ _) ^^^ addXor _ _))
      rw [ih]; dsimp only [undirected,chart,d,Prod.swap,List.nil_append]; ac_rfl
  rw [triangles]
  change addXor es (fun p => d p ^^^ (d ∘ Prod.swap) p) = 0
  rw [xor_maps,same,Nat.xor_self]

private theorem xor_obs (ts : List α) (p q : α → Int) :
    addXor ts (fun t => observation (p t-q t)) = observation (addUp ts p - addUp ts q) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change observation _ ^^^ addXor ts _ = observation ((p t + addUp ts p) - (q t + addUp ts q))
    rw [ih,show (p t + addUp ts p) - (q t + addUp ts q) = (p t-q t)+(addUp ts p-addUp ts q) by omega,obs_add]

private theorem branch_only (ts : List α) (val : α → Nat) (atBranch : α → Bool)
    (rule : ∀ t∈ts, if atBranch t then val t∈palette else val t=0) :
    addXor ts val = addXor (ts.filter atBranch) val := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have localRule := rule t (by simp)
    have rest := ih (by intro a h; exact rule a (by simp [h]))
    cases h : atBranch t with
    | false => simp [h] at localRule; simpa [List.filter_cons,h,addXor,localRule] using rest
    | true => simpa [List.filter_cons,h,addXor] using congrArg (val t ^^^ ·) rest

private theorem at_most_two (ts : List α) (val : α → Nat) (h : ts.length ≤ 2) (ok : ∀ t∈ts,val t∈palette) :
    addXor ts val ≠ target := by
  cases ts with
  | nil => exact Ne.symm noPair.1
  | cons t ts =>
    have tv := ok t (by simp)
    cases ts with
    | nil => simpa [addXor] using noPair.2.1 _ tv
    | cons u us =>
      have uv := ok u (by simp)
      cases us with
      | nil => simpa [addXor] using noPair.2.2 _ tv _ uv
      | cons v vs => simp at h

def branching (m : Mesh F E) (c d : E → K) := (m.triangles.filter fun t =>
  c t.edges.a != d t.edges.a && c t.edges.b != d t.edges.b && c t.edges.c != d t.edges.c).length

theorem small_preserves (m : Mesh F E) (sphere : SimplyCoclosed m) (c d : E → K)
    (hc : proper m c) (hd : proper m d) (small : branching m c d ≤ 2) :
    (signs m c).count true % 4 = (signs m d).count true % 4 := by
  obtain ⟨f,p⟩ := integrate m sphere c hc
  obtain ⟨g,q⟩ := integrate m sphere d hd
  let A (t : Triangle F E) := chart f t.faces
  let B (t : Triangle F E) := chart g t.faces
  let val t := fullValue (A t) (B t)
  let isB t := isBranch (A t) (B t)
  let D := m.triangles.filter isB
  have read (f : F → K) (c : E → K) (pot : ∀ e,c e = xor (f (m.ends e).1) (f (m.ends e).2))
      (t : Triangle F E) (ht : t ∈ m.triangles) :
      c t.edges.a = xor (f t.faces.a) (f t.faces.b) ∧ c t.edges.b = xor (f t.faces.b) (f t.faces.c) ∧
      c t.edges.c = xor (f t.faces.c) (f t.faces.a) := by
    have one (e x y) (rel : either (m.ends e) x y) : c e = xor (f x) (f y) := by
      rcases rel with z|z <;> simp [pot e,z,xor,Nat.xor_comm]
    have ⟨a,b,d⟩ := m.incidence t ht; exact ⟨one _ _ _ a,one _ _ _ b,one _ _ _ d⟩
  have size : D.length ≤ 2 := by
    have eq : D = m.triangles.filter (fun t => c t.edges.a != d t.edges.a && c t.edges.b != d t.edges.b && c t.edges.c != d t.edges.c) := by
      apply List.filter_congr; intro t ht
      have ⟨ca,cb,cc⟩ := read f c p t ht; have ⟨da,db,dc⟩ := read g d q t ht
      simp [isB,isBranch,A,B,chart,ca,cb,cc,da,db,dc]
    simpa only [eq,branching] using small
  have rule (t) (ht : t ∈ m.triangles) : if isB t then val t ∈ palette else val t = 0 := by
    obtain ⟨u,v,z⟩ := (triangle_rows c f m hc p t ht).1
    obtain ⟨i,j,k⟩ := (triangle_rows d g m hd q t ht).1
    dsimp only [chart] at u v z i j k
    exact localCheck _ _ _ _ _ _ (by simp [properTriangle,u,v,z]) (by simp [properTriangle,i,j,k])
  have ne := at_most_two D val size (by
    intro t ht; obtain ⟨hm,yes⟩ := List.mem_filter.mp ht; simpa [yes] using rule t hm)
  have z : addXor m.triangles val ≠ target := (branch_only _ _ _ rule) ▸ ne
  have total : addXor m.triangles val = observation
      (addUp m.triangles (fun t => weight 0 (A t)) - addUp m.triangles (fun t => weight 0 (B t))) := by
    change addXor _ (fun t => coBoundary (A t) (B t) ^^^ observation _) = _
    rw [xor_maps,skew_cancel,xor_obs,Nat.zero_xor]
  rw [total] at z
  have even : (addUp m.triangles (fun t => weight 0 (A t)) - addUp m.triangles (fun t => weight 0 (B t))) % 2 = 0 := by
    unfold observation at z; split at z <;> simp_all
  have hf := signed_degree m c hc f p; have hg := signed_degree m d hd g q
  rw [sign_sum] at hf hg
  have counts (xs : List Bool) : xs.count true + xs.count false = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> simp at ih ⊢ <;> omega
  have cntC := counts (signs m c); have cntD := counts (signs m d)
  have eqLen : (signs m c).length = (signs m d).length := by simp [signs]
  dsimp only [A,B] at even
  omega

end Tait.Sphere.Theta
