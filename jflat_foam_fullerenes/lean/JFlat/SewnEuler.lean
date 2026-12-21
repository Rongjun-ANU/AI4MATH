/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnPages

/-! Euler inclusion and exclusion on the actual corner lists.
    Each exterior cut point and its stub cancel in the exterior
    graph. The product has the same Euler count as this graph.
    Joining the patch subtracts one interval per retained port.
    Attaching the resulting strip subtracts the shared web. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
noncomputable section
open Roots Interface

variable {a : Input} {j : Nat} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}

def exterior (a : Input) (c : Paint) (k : Nat) : Int :=
  ((a.web[0]!.length - 2 : Nat) : Int) - ((outside a).countP fun e => hue c e != k : Nat)

def retained (l : List Nat) (k : Nat) : Int := l.countP fun x => x != k

def patch (i : Nat) (l : List Nat) (k : Nat) : Int :=
  if i < 2 then 2 - (([shortColor i l].countP fun t => t != k : Nat) : Int)
  else retained l k - (([l[0]!,l[if i = 2 then 2 else 1]!].countP fun t => t != k : Nat) : Int)

theorem Model.balance (H : Model a) {i : Nat} (hi : i < 4) {c : Paint}
    (hc : Exhaust.Tait a.web[i]! (hue c)) (k : Nat) (hk : k < 3) :
    let l := (portsAt a.ports.toList i).map (hue c)
    webEuler a.web[i]! (hue c) k = exterior a c k + patch i l k - retained l k := by
  have vertices : (a.web[i]!.countP fun v => keep (hue c) k (labels v)) = a.web[i]!.length :=
    List.countP_eq_length.mpr fun _ hv => (two_legs hc hv hk).1
  have left (u : i < 2) :
      shortColor i ((portsAt a.ports.toList i).map (hue c)) = hue c a.mark := by
    have e := (H.short u hc).1
    unfold shortColor
    omega
  have outer : (outerEdges a.web a.mark a.ports).Perm (outside a) :=
    (unordered_perm a.web[0]!).symm.filter _
  obtain ⟨n,p,q,r,s,u,_,_,n0,e0,n1,e1,n2,e2,n3,e3⟩ := H
  have x0 := (unordered_perm _).trans (e0.trans (outer.append_right _))
  have x1 := (unordered_perm _).trans (e1.trans (outer.append_right _))
  have x2 := (unordered_perm _).trans (e2.trans (outer.append_right _))
  have x3 := (unordered_perm _).trans (e3.trans (outer.append_right _))
  dsimp only
  rw [webEuler,vertices,exterior,n0]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · rw [n0,x0.countP_eq,List.countP_append,patch,ite_eq_left (by decide),left (by decide)]
    simp [retained,u,portsAt,List.countP_cons]
    omega
  · rw [n1,x1.countP_eq,List.countP_append,patch,ite_eq_left (by decide),left (by decide)]
    simp [retained,u,portsAt,List.countP_cons]
    omega
  · rw [n2,x2.countP_eq,List.countP_append]
    simp [patch,u,portsAt,List.countP_cons]
    omega
  · rw [n3,x3.countP_eq,List.countP_append]
    simp [patch,u,portsAt,List.countP_cons]
    omega

set_option maxHeartbeats 1600000 in
theorem patch_check : [0,1,2,3].all (fun j => permutations3.all (fun u =>
    let p := Middle.color j u
    let l := Middle.trace j p
    [0,1,2].all fun k =>
      patch j l k == Middle.incoming j p k &&
      patch ((j+1)%4) l k == outgoing j p k)) = true := by decide +kernel

theorem patch_read (hj : j < 4) (o : Bool) {p : Paint} (v : Middle.valid j p = true)
    {k : Nat} (hk : k < 3) :
    patch (corner j o) (Middle.trace j p) k =
      if o then outgoing j p k else Middle.incoming j p k := by
  obtain ⟨u,hu,rfl⟩ := Middle.classified hj v
  have e := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp patch_check j (by simp; omega)) u hu) k (by simp; omega))
  cases o
  · exact eq_of_beq e.1
  · exact eq_of_beq e.2

namespace Strip
variable (P : Strip a j V W) (H : Model a) (o : Bool)
  (D : Body (diagram (a:=a) (j:=j) V W o)) (R : Ready a j)
  (src : Exhaust.Exact (graph a j o) (enumerate (graph a j o)).toList)
  (dst : Exhaust.Exact (graph a j (!o)) (enumerate (graph a j (!o))).toList)

include H R src dst in
theorem cells (h : D.Traced) {d : Paint} (U : P.Color o D d) {k : Nat} (hk : k < 3) :
    let p := P.pageColors (P.strip o D U.val)
    let b := P.restrict o D U
    (P.attach o D h).count d U k =
      D.count b.1.val b.2 k + ((Middle.tile j).chi p k + exterior a b.1.val k
        - retained (Middle.trace j p) k) - webEuler (graph a j o) (hue b.1.val) k := by
  obtain ⟨g,v,t,_⟩ := P.localColor H o D R src dst U
  let p := P.pageColors (P.strip o D U.val)
  let b := P.restrict o D U
  have i : corner j o < 4 := by unfold corner; split <;> have := R.side <;> omega
  have eq := H.balance i (src.sound _ b.1.property) k hk
  change webEuler (graph a j o) (hue b.1.val) k = exterior a b.1.val k +
    patch (corner j o) (signature a j o b.1.val).1 k - retained (signature a j o b.1.val).1 k at eq
  rw [← t,patch_read R.side o v hk] at eq
  change change j o (fill (a:=a) (j:=j) o d) k + D.count b.1.val b.2 k =
    D.count b.1.val b.2 k + ((Middle.tile j).chi p k + exterior a b.1.val k
      - retained (Middle.trace j p) k) - webEuler (graph a j o) (hue b.1.val) k
  rw [← g,eq,change]
  dsimp only [p]
  ring

end Strip
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
