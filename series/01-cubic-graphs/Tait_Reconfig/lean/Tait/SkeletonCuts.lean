import Tait.Skeleton

namespace Tait.Skeleton

/-- A finite set closed under a fixed-point-free involution splits into pairs. -/
theorem even_matched [DecidableEq X] (f : X → X) (inv : ∀ x,f (f x)=x) (free : ∀ x,f x≠x)
    (xs : List X) (nd : xs.Nodup) (closed : ∀ x∈xs,f x∈xs) : xs.length%2=0 := by
  generalize e : xs.length = n
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp at e; omega
    | cons x xs =>
      obtain ⟨hn,nd'⟩ := List.nodup_cons.mp nd
      have fx : f x ∈ xs := (List.mem_cons.mp (closed x (by simp))).resolve_left (free x)
      let ys := xs.erase (f x)
      have len : ys.length = xs.length-1 := List.length_erase_of_mem fx
      have pos : 0<xs.length := List.length_pos_of_mem fx
      have stable : ∀ y∈ys,f y∈ys := by
        intro y hy
        obtain ⟨different,mem⟩ := nd'.mem_erase_iff.mp hy
        have yx : y ≠ x := by rintro rfl; exact hn mem
        have fyx : f y ≠ x := by intro eq; exact different (by rw [←eq,inv])
        have fxy : f y ≠ f x := fun eq => yx (by simpa only [inv] using congrArg f eq)
        exact nd'.mem_erase_iff.mpr ⟨fxy,(List.mem_cons.mp (closed y (by simp [mem]))).resolve_left fyx⟩
      have h := ih ys.length (by simp at e; omega) ys (List.Pairwise.sublist List.erase_sublist nd') stable rfl
      simp at e; omega

private theorem split_len (p : X → Bool) (xs : List X) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [e] at ih ⊢ <;> omega

def crossing (xs : List X) (s : X → Bool) (f : X → X) := ((xs.filter s).filter (fun x => !s (f x))).length

theorem cut_parity [DecidableEq X] (xs : List X) (nd : xs.Nodup) (all : ∀ x, x∈xs) (s : X → Bool)
    (f : X → X) (inv : ∀ x,f (f x)=x) (free : ∀ x,f x≠x) :
    crossing xs s f % 2 = (xs.filter s).length % 2 := by
  let inside := (xs.filter s).filter (fun x => s (f x))
  have stable (x) (hx : x∈inside) : f x∈inside := by
    obtain ⟨mem,yes⟩ := List.mem_filter.mp hx
    have yesx := (List.mem_filter.mp mem).2
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨all _,yes⟩,by simpa [inv] using yesx⟩
  have ev := even_matched f inv free inside ((nd.filter _).filter _) stable
  have eq := split_len (fun x => s (f x)) (xs.filter s)
  change inside.length + crossing xs s f = _ at eq
  omega

def branchVertices (g : Graph V) (a b : V → Frame) : List (Branch a b) :=
  (g.vs.filter fun v => decide (degree (a v) (b v)=3)).attachWith _
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

theorem all_branches (g : Graph V) (a b : V → Frame) (v : Branch a b) : v∈branchVertices g a b := by
  rw [branchVertices,List.mem_attachWith]
  exact List.mem_filter.mpr ⟨g.complete _,decide_eq_true v.property⟩

theorem distinct_branches (g : Graph V) (a b : V → Frame) : (branchVertices g a b).Nodup := by
  have h : ((branchVertices g a b).map Subtype.val).Nodup := by
    rw [branchVertices,List.attachWith_map_subtype_val]
    exact g.nodup.filter _
  exact (List.pairwise_map.mp h).imp (fun ne eq => ne (congrArg Subtype.val eq))

variable {g : Graph V} {a b : V → Frame} (ha : Proper g a) (hb : Proper g b)

include ha hb in
theorem branch_count_even : (branchVertices g a b).length % 2 = 0 := by
  classical
  exact even_matched (neighbor ha hb 0) (neighbor_involution ha hb 0) (neighbor_free ha hb 0)
    _ (distinct_branches ..) (fun _ _ => all_branches ..)

/-- A cut of the suppressed multigraph counts each crossing edge exactly once
at its endpoint on the true side. Every colour individually forms a matching. -/
noncomputable def skeletonCut (s : Branch a b → Bool) := let vs := branchVertices g a b
  crossing vs s (neighbor ha hb 0) + crossing vs s (neighbor ha hb 1) + crossing vs s (neighbor ha hb 2)

theorem bridgeless (s : Branch a b → Bool) : skeletonCut ha hb s ≠ 1 := by
  classical
  have h (j : Color) := cut_parity (branchVertices g a b) (distinct_branches ..) (all_branches g a b) s
    (neighbor ha hb j) (neighbor_involution ha hb j) (neighbor_free ha hb j)
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have arithmetic (x y z : Nat) (hxy : x%2=y%2) (hyz : y%2=z%2) : x+y+z≠1 := by
    intro one
    have possibilities : (x=1 ∧ y=0 ∧ z=0) ∨ (x=0 ∧ y=1 ∧ z=0) ∨ (x=0 ∧ y=0 ∧ z=1) := by omega
    rcases possibilities with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> contradiction
  exact arithmetic _ _ _ (h0.trans h1.symm) (h1.trans h2.symm)

/-- The suppressed branching part has exactly the two vertices and three
parallel, differently coloured edges of a theta graph. Empty and purely
bicoloured cycle components do not contribute any branch vertices. -/
def IsTheta := ∃ v w : Branch a b, v≠w ∧
    (∀ z : Branch a b, z=v ∨ z=w) ∧ ∀ j, neighbor ha hb j v=w ∧ neighbor ha hb j w=v

theorem theta_iff_two : IsTheta ha hb ↔ (branchVertices g a b).length=2 := by
  classical
  constructor
  · rintro ⟨v,w,ne,all,_⟩
    have nd : ([v,w] : List (Branch a b)).Nodup := by simp [ne]
    have perm : (branchVertices g a b).Perm [v,w] := (List.perm_ext_iff_of_nodup (distinct_branches ..) nd).mpr (by
      intro z; simp [all_branches]; exact all z)
    exact perm.length_eq
  · intro size
    generalize eq : branchVertices g a b = xs at size
    cases xs with
    | nil => simp at size
    | cons v rest => cases rest with
      | nil => simp at size
      | cons w tail =>
        have ht : tail=[] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at size
          omega
        subst tail
        have nd := distinct_branches g a b
        rw [eq] at nd
        have ne : v≠w := by simpa using nd
        have all (z : Branch a b) : z=v ∨ z=w := by
          have hz := all_branches g a b z; simpa [eq] using hz
        exact ⟨v,w,ne,all,two_vertices_theta ha hb v w ne all⟩

end Tait.Skeleton
