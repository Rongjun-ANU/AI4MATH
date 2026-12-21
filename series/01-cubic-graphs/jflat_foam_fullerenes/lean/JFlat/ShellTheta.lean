/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellResult
import JFlat.ConeDisk

/-! A theta graph with three arbitrarily numbered edges.
Two adjacent triangles in the unit octahedron form its bigon. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed.Tri
namespace Theta

def Xp : Space := (1,0,0)
def Xm : Space := (-1,0,0)
def Yp : Space := (0,1,0)
def Ym : Space := (0,-1,0)
def Zp : Space := (0,0,1)

def arc (v : Space) := Between Xp v ∪ Between Xm v

def panel := page Xp Yp Zp ∪ page Xm Yp Zp

theorem segment (a b : Space) : Block (Between a b) := by
  have e (s t : ℝ) : PL.affinePoint a (b-a) 0 s t = ray a b s := by
    apply Prod.ext
    · simp [ray,PL.affinePoint]; ring
    apply Prod.ext <;> simp [ray,PL.affinePoint] <;> ring
  have q : Between a b = PL.face a (b-a) 0 false := by
    ext x
    constructor
    · rintro ⟨s,h,rfl⟩
      exact ⟨s,0,h,⟨le_rfl,zero_le_one⟩,by simp,e _ _⟩
    · rintro ⟨s,t,h,_,_,rfl⟩
      exact ⟨s,h,(e _ _).symm⟩
  rw [q]
  exact page_block _ _ _ _

theorem bind (b : Block S) (q : Block T) (i : x ∈ S) (j : x ∈ T) : CellTree (S ∪ T) :=
  .weld (.block b ⟨x,i⟩) (.block q ⟨x,j⟩) (.block (b.inter q) ⟨x,i,j⟩)

theorem arc_tree (v : Space) : CellTree (arc v) := by
  have m (u : Space) : v ∈ Between u v := ⟨1,⟨zero_le_one,le_rfl⟩,by simp [ray]⟩
  exact bind (segment _ _) (segment _ _) (m _) (m _)

theorem wire (v : Space) : Wires (arc v) :=
  .join (.single ⟨_,_,rfl⟩) (.single ⟨_,_,rfl⟩)

theorem panel_flat : FlatPanel panel := by
  have b (x : Space) : Block (page x Yp Zp) := by rw [as_face]; exact page_block _ _ _ _
  have p (x : Space) : PL.Polyhedral (page x Yp Zp) := by rw [as_face]; exact .page _ _ _ _
  have i (x : Space) : Yp ∈ page x Yp Zp := ⟨0,1,0,le_rfl,zero_le_one,le_rfl,by norm_num,by simp [bary]⟩
  refine ⟨.join (p _) (p _),?_,bind (b _) (b _) (i _) (i _)⟩
  rintro _ (⟨r,s,t,m,n,l,h,rfl⟩|⟨r,s,t,m,n,l,h,rfl⟩) <;>
    simpa [size,Xp,Xm,Yp,Zp,bary,abs_of_nonneg m,abs_of_nonneg n,abs_of_nonneg l] using h

theorem side_y : arc Yp ⊆ panel := by
  have h (a : Space) : Between a Yp ⊆ page a Yp Zp := by
    rintro _ ⟨r,⟨i,j⟩,rfl⟩
    exact ⟨1-r,r,0,sub_nonneg.mpr j,i,le_rfl,by ring,by simp [ray,bary]⟩
  exact union_subset_union (h _) (h _)

theorem side_z : arc Zp ⊆ panel := by
  have h (a : Space) : Between a Zp ⊆ page a Yp Zp := by
    rintro _ ⟨r,⟨i,j⟩,rfl⟩
    exact ⟨1-r,0,r,sub_nonneg.mpr j,le_rfl,i,by ring,by simp [ray,bary]⟩
  exact union_subset_union (h _) (h _)

theorem below : OnSphere (arc Ym) := by
  rintro _ (⟨r,⟨i,j⟩,rfl⟩|⟨r,⟨i,j⟩,rfl⟩) <;>
    simp [ray,size,Xp,Xm,Ym,abs_of_nonneg i,abs_of_nonneg (sub_nonneg.mpr j),abs_of_nonpos (sub_nonpos.mpr j)]

theorem meet : arc Ym ∩ panel ⊆ arc Yp ∩ arc Zp := by
  have pos : ∀ x ∈ panel, 0 ≤ x.2.1 := by
    rintro _ (⟨r,s,t,m,n,l,h,rfl⟩|⟨r,s,t,m,n,l,h,rfl⟩) <;>
      simpa [Xp,Xm,Yp,Zp,bary] using n
  have endpoint (x : Space) (m : x = Xp ∨ x = Xm) (v : Space) : x ∈ arc v := by
    have k : x ∈ Between x v := ⟨0,⟨le_rfl,zero_le_one⟩,by simp [ray]⟩
    rcases m with rfl|rfl
    · exact Or.inl k
    · exact Or.inr k
  rintro x ⟨i,j⟩
  have m : x = Xp ∨ x = Xm := by
    have l := pos x j
    rcases i with ⟨r,⟨u,v⟩,rfl⟩|⟨r,⟨u,v⟩,rfl⟩ <;>
      simp [ray,Xp,Xm,Ym] at l <;> have q : r = 0 := by linarith
    all_goals simp [q,ray]
  exact ⟨endpoint x m _,endpoint x m _⟩

end Theta
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed.Tri
namespace Theta

def net (e f a : ℕ) : Web := [(f,a,e),(e,a,f)]

def cap (e f a : ℕ) : Patch := ⟨[e,f],[a,a],a⟩

def drawing (e f a : ℕ) : Sketch := [(e,arc Yp),(f,arc Zp),(a,arc Ym)]

theorem complete (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) (nz : a ≠ 0) :
    Complete (net e f a) false [cap e f a] := by
  refine .fill rfl nz ⟨by simp [cap,ef],by simp [cap,ae,af],?_⟩
  refine ⟨net e f a,net e f a,[],rfl,by simp,.next (.inl rfl) (.next (.inl rfl) .empty),
    by simp,?_⟩
  simp [spliceAll,cap,strands,hub,edges,rep]
  rfl

theorem curves (e f a : ℕ) : Curves (drawing e f a) := by
  have m : Curves [] := by simp [Curves]
  exact ((m.add ⟨wire _,below⟩ a).add ⟨wire _,panel_flat.unit.mono side_z⟩ f).add
    ⟨wire _,panel_flat.unit.mono side_y⟩ e

theorem uses (e f a : ℕ) : Uses (net e f a) (drawing e f a) := by
  intro t h
  rw [edge_iff]
  refine ⟨(f,a,e),by simp [net],?_⟩
  simp [drawing] at h
  rcases h with rfl|rfl|rfl <;> simp [labels]

theorem face (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) :
    Facial (drawing e f a) (cap e f a) panel := by
  have i : edge (drawing e f a) e = arc Yp := by
    ext; simp [edge,drawing,showAt,select,Ne.symm ef,ae]
  have j : edge (drawing e f a) f = arc Zp := by
    ext; simp [edge,drawing,showAt,select,ef,af]
  have m : (f,a,e) ∈ corners (cap e f a) := by simp [corners,sectors,cap]
  refine ⟨panel_flat,?_,?_,?_⟩
  · intro n h
    simp [cap] at h
    rcases h with rfl|rfl
    · rw [i]; exact ⟨side_y,arc_tree _⟩
    · rw [j]; exact ⟨side_z,arc_tree _⟩
  · intro n h t q l x _ _
    refine ⟨_,m,?_⟩
    simp [cap] at h q
    grind
  · intro t h n x u v
    simp [drawing] at h
    rcases h with rfl|rfl|rfl
    · simp [cap] at n
    · simp [cap] at n
    · have k := meet (a:=x) ⟨u,v⟩
      exact ⟨_,m,rfl,j.symm ▸ k.2,i.symm ▸ k.1⟩

theorem recipe (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) :
    Recipe (drawing e f a) [cap e f a] :=
  .finish (.face (by simp [cap]) (face ef ae af))

end Theta
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed.Tri
namespace Theta

def equator := arc Yp ∪ arc Ym

theorem unit : OnSphere equator := by
  rintro x (m|m)
  · exact panel_flat.unit _ (side_y m)
  · exact below _ m

theorem horizontal (m : x ∈ equator) : x.2.2 = 0 := by
  rcases m with (⟨r,i,rfl⟩|⟨r,i,rfl⟩)|(⟨r,i,rfl⟩|⟨r,i,rfl⟩) <;>
    simp [ray,Xp,Xm,Yp,Ym]

theorem draw (p : PL.Rim) : (p.val.1,p.val.2,(0:ℝ)) ∈ equator := by
  rcases p with ⟨⟨u,v⟩,m⟩
  change |u| + |v| = 1 at m
  have i : |v| ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg v,by linarith [abs_nonneg u]⟩
  rcases le_total 0 v with h|h
  · left
    rw [abs_of_nonneg h] at m
    rcases le_total 0 u with l|l
    · exact Or.inl ⟨_,i,by rw [abs_of_nonneg l] at m; simp [ray,Xp,Yp,abs_of_nonneg h]; linarith⟩
    · exact Or.inr ⟨_,i,by rw [abs_of_nonpos l] at m; simp [ray,Xm,Yp,abs_of_nonneg h]; linarith⟩
  · right
    rw [abs_of_nonpos h] at m
    rcases le_total 0 u with l|l
    · exact Or.inl ⟨_,i,by rw [abs_of_nonneg l] at m; simp [ray,Xp,Ym,abs_of_nonpos h]; linarith⟩
    · exact Or.inr ⟨_,i,by rw [abs_of_nonpos l] at m; simp [ray,Xm,Ym,abs_of_nonpos h]; linarith⟩

def circle : PL.Rim ≃ₜ equator where
  toFun p := ⟨_,draw p⟩
  invFun x := ⟨(x.val.1,x.val.2.1),by
    simpa [size,horizontal x.property] using unit _ x.property⟩
  left_inv p := rfl
  right_inv x := Subtype.ext (Prod.ext rfl (Prod.ext rfl (horizontal x.property).symm))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def board (e f a : ℕ) := removeRim (drawing e f a) (cap e f a) panel

theorem terminal (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) :
    showAt all (board e f a).inner = equator := by
  have i : edge (drawing e f a) e = arc Yp := by
    ext; simp [edge,drawing,showAt,select,Ne.symm ef,ae]
  simp only [board,removeRim,cap,two]
  rw [i]
  ext
  simp [outside,drawing,showAt,all,select,equator,ae,af]

theorem filled : ∃ u : cone equator ≃ₜ PL.Cap.Diamond,
    ∀ p, PL.Cap.radius (u p).val = 1 ↔ p.val ∈ equator :=
  ⟨Fill.disk unit circle, Fill.boundary unit circle⟩

end Theta
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed.Tri
namespace Theta

theorem passes (e f a : ℕ) (g : ℕ → ℕ) : Passes [cap e f a] g := by
  simp [Passes,cap,EqualOn,joins]

theorem count (nz : a ≠ 0) (c : Paint) (k e f : ℕ) :
    totalChange (cap e f a) c k = 1 := by
  by_cases i : hue c a = k <;>
    simp [totalChange,cap,capLabels,nz,kept_cons,kept_nil,keep,rule,i]

theorem paintable (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) :
    ∃ g, Tait (net e f a) g := by
  refine ⟨fun i => if i = a then 0 else if i = e then 1 else 2,?_⟩
  simp [net,Tait,ef.symm,ae.symm,af.symm]

theorem spatial (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) (nz : a ≠ 0) :
    ∃ T, Realizes T (drawing e f a) all 1 ∧
      ∀ g, Tait (net e f a) g → ∃ c, (∀ i ∈ edges (net e f a), hue c i = g i) ∧
        (∃! h, Follows (net e f a) [cap e f a] c h) ∧
        (∀ k < 3, Realizes T (drawing e f a) (retain c k) 1 ∧
          region T (retain c k) ⊆ region T all ∧ Sweep.euler (region T (retain c k)) = 1) ∧
        ∀ ds ∈ dots 1, ∀ {K : Type} [Field K] (s : Specialization K),
          weight s T [cap e f a] c ds = s.product c [cap e f a] ds := by
  have d := complete ef ae af nz
  obtain ⟨T,o,m,h⟩ := realization d (curves _ _ _) (uses _ _ _) (recipe ef ae af)
  refine ⟨T,m,?_⟩
  intro g t
  obtain ⟨c,p,q,r,s⟩ := h g t
  have k := passes e f a g
  refine ⟨c,p,q.mp k,?_,?_⟩
  · intro i hi
    obtain ⟨u,v,b⟩ := r k i hi
    refine ⟨u,v,(Sweep.read b).trans ?_⟩
    have tc : Tait (net e f a) (hue c) := by
      intro j l
      have r (x) (i : x ∈ labels j) := p x (edge_iff.mpr ⟨j,l,i⟩)
      simpa only [r j.1 (by simp [labels]),r j.2.1 (by simp [labels]),
        r j.2.2 (by simp [labels])] using (show _ from t j l)
    rw [d.euler_sum tc (passes _ _ _ _) hi]
    simp [count nz]
  · intro ds hd K inst x
    exact ((s ds hd).2 x).2.1 k

end Theta
end
end JFlat.Disk.Unbounded.Shell
