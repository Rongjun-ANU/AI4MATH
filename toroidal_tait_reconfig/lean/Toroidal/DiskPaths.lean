import Toroidal.Disk

namespace Toroidal.Disk
open Dir

/-- Centers at hexagonal distance at most b-1. -/
def center (b : ℤ) (z : Cell) := |z.1|<b ∧ |z.2|<b ∧ |z.1-z.2|<b

/-- Exactly the vertices incident with the manuscript's radius-b cluster
of hexagonal faces are in the three b by b branch squares. -/
theorem disk_faces {b : ℤ} (hb : 0<b) (side : Bool) (z : Cell) :
    (∃ s, Valid b b (unchart side s z)) ↔ center b z ∨ center b (z+(1,1)) ∨
      center b (z+(if side then (1,0) else (0,1))) := by
  have three (p : Sector → Prop) : (∃ s, p s) ↔ p .base ∨ p .rot ∨ p .rot2 := by
    constructor
    · rintro ⟨s,h⟩; cases s <;> tauto
    · rintro (h|h|h) <;> exact ⟨_,h⟩
  rw [three]; cases side <;> simp [Valid,unchart,chart,center,abs_lt] <;> omega

/-- Vertices of the lifted honeycomb and physical single-edge walks. -/
inductive Walk : Vertex Cell → Vertex Cell → ℕ → Prop where
  | nil (u) : Walk u u 0
  | forward {u x n} (d) : Walk u (false,x) n → Walk u (true,x+offset d) (n+1)
  | back {u x n} (d) : Walk u (true,x+offset d) n → Walk u (false,x) (n+1)

private def level : Vertex Cell → ℤ := fun ⟨s,z⟩ => 2*z.2-(if s then 1 else 0)

private theorem level_le {u v n} (w : Walk u v n) : level v-level u ≤ n := by
  induction w with
  | nil => simp
  | forward d _ ih => cases d <;> simp [level,offset] at * <;> omega
  | back d _ ih => cases d <;> simp [level,offset] at * <;> omega

private theorem straight (x y : ℤ) (n : ℕ) :
    Walk (false,(x,y)) (true,(x,y+n+1)) (2*n+1) := by
  induction n with
  | zero => simpa [offset] using Walk.forward .up (Walk.nil (false,(x,y)))
  | succ n ih =>
    have mid : Walk (false,(x,y)) (false,(x,y+n+1)) (2*n+1+1) :=
      Walk.back .flat (by simpa [offset] using ih)
    convert Walk.forward .up mid using 1 <;> simp [offset] <;> omega

theorem strip_geodesic {a b : ℕ} (ab : b<a) (x : ℤ) :
    Walk (false,(x,(b:ℤ)-1)) (true,(x,(a:ℤ))) (2*(a-b)+1) ∧
    ∀ n, Walk (false,(x,(b:ℤ)-1)) (true,(x,(a:ℤ))) n → 2*(a-b)+1 ≤ n := by
  constructor
  · convert straight x ((b:ℤ)-1) (a-b) using 1; congr 2; omega
  · intro n w; have h := level_le w; simp [level] at h; omega

private def rotate (v : Vertex Cell) : Vertex Cell := (v.1,chart v.1 .rot v.2)
private def turn : Dir → Dir | .flat => .up | .left => .flat | .up => .left
private theorem rotated_edge (x : Cell) (d : Dir) :
    chart true .rot (x+offset d) = chart false .rot x+offset (turn d) := by
  cases d <;> ext <;> simp [chart,offset,turn] <;> omega
private theorem rotate_walk {u v n} (w : Walk u v n) : Walk (rotate u) (rotate v) n := by
  induction w with
  | nil => exact .nil _
  | @forward x _ d _ ih =>
    change Walk _ (true,chart true .rot (x+offset d)) _
    rw [rotated_edge]; exact .forward (turn d) ih
  | @back x _ d _ ih =>
    change Walk _ (true,chart true .rot (x+offset d)) _ at ih
    rw [rotated_edge] at ih; exact .back (turn d) ih

theorem sector_walk_iff (s : Sector) (u v : Vertex Cell) (n : ℕ) :
    Walk (u.1,chart u.1 s u.2) (v.1,chart v.1 s v.2) n ↔ Walk u v n := by
  have cube (w : Vertex Cell) : rotate (rotate (rotate w))=w := by
    obtain ⟨side,x⟩ := w; cases side <;> ext <;> simp [rotate,chart] <;> omega
  have sq (w : Vertex Cell) : (w.1,chart w.1 .rot2 w.2)=rotate (rotate w) := by
    obtain ⟨side,x⟩ := w; cases side <;> ext <;> simp [rotate,chart] <;> omega
  cases s with
  | base => rfl
  | rot =>
    change Walk (rotate u) (rotate v) n ↔ _
    exact ⟨fun h => by simpa only [cube] using rotate_walk (rotate_walk h),rotate_walk⟩
  | rot2 =>
    rw [sq,sq]
    exact ⟨fun h => by simpa only [cube] using rotate_walk h,fun h => rotate_walk (rotate_walk h)⟩

/-- The b straight strips in each of the three sectors. Their first and last
A-to-B ports agree across the period seam. -/
theorem returning_strips {a b : ℕ} (ab : b<a) (s : Sector) (i : Fin b) :
    let start : Vertex Cell := (false,(i.val,(b:ℤ)-1));
    let stop : Vertex Cell := (true,(i.val,(a:ℤ)));
    Walk (false,chart false s start.2) (true,chart true s stop.2) (2*(a-b)+1) ∧
    (∀ n, Walk (false,chart false s start.2) (true,chart true s stop.2) n → 2*(a-b)+1 ≤ n) ∧
    project a b (chart true s stop.2) = project a b (chart true s ((i.val:ℤ)-b,-(b:ℤ))) := by
  dsimp only
  let u : Vertex Cell := (false,(i.val,(b:ℤ)-1))
  let v : Vertex Cell := (true,(i.val,(a:ℤ)))
  have w := strip_geodesic ab (i.val:ℤ)
  refine ⟨(sector_walk_iff s u v _).2 w.1,fun n h => w.2 n ((sector_walk_iff s u v _).1 h),?_⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  cases s with
  | base => exact ⟨(0,1),by ext <;> simp [chart,periodMap]⟩
  | rot => exact ⟨(-1,-1),by ext <;> simp [chart,periodMap] <;> omega⟩
  | rot2 => exact ⟨(1,0),by ext <;> simp [chart,periodMap] <;> omega⟩

/-- In T(4,1) the strip of length seven has a three-edge shortcut after
projection. Its endpoints are not adjacent. -/
theorem quotient_shortcut :
    Walk (false,(0,0)) (true,(-1,-1)) 3 ∧
    project 4 1 (-1,-1) = project 4 1 (0,4) ∧
    ∀ d, project 4 1 (offset d) ≠ project 4 1 (0,4) := by
  constructor
  · have first : Walk (false,(0,0)) (true,(0,0)) 1 := by
      simpa [offset] using Walk.forward flat (Walk.nil (false,((0,0) : Cell)))
    have second : Walk (false,(0,0)) (false,(0,-1)) 2 :=
      Walk.back up (by simpa [offset] using first)
    simpa [offset] using Walk.forward left second
  constructor
  · exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨(0,-1),by ext <;> norm_num [periodMap]⟩
  · intro d h
    obtain ⟨⟨p,q⟩,h⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    cases d <;> norm_num [periodMap,offset] at hx hy <;> omega

end Toroidal.Disk
