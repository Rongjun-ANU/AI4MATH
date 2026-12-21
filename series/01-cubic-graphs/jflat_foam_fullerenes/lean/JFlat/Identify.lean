/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Specialize
import JFlat.Compare

namespace JFlat.Disk
noncomputable section
open Module

/-- External geometric inputs for a corner. The disk rule is uniform
over every realized path and dot assignment at that boundary. Motion
is the gluing rule on arbitrary homogeneous representatives. Only the
degree -5 extension requests the extra integral representative. -/
structure Rules {A B : Boundary} (D : Saddle A B) (X : Character A) (Y : Character B)
    (R : Web → Path → Prop) (t : Frame) (j : Nat) (lift : Bool) : Prop where
  disk : ∀ u : Word, R t.input.web[j]! u.path →
    u.dots ∈ dots (u.path.countP fun z => z.r.length == 2) →
    ∃ x : A.Free, X.represents x (t.observe j ⟨[u],false⟩)
  motion : ∀ x v, X.represents x v → Y.represents (D.onFree x) (t.saddle j v)
  divided : lift = true →
    ∃ x : A.Free, X.represents x (t.observe j (t.original j 127))

variable {A B : Boundary} {D : Saddle A B} {X : Character A} {Y : Character B}
    {R : Web → Path → Prop} {t : Frame} {j n : ℕ} {lift : Bool}

theorem construct (laws : Rules D X Y R t j lift) (collars : Collars R)
    (src : t.prepared j n lift = true) :
    ∃ xs : Fin n → A.Free, (∀ i, X.represents (xs i) (t.v j i.val)) ∧
      ∀ i, Y.represents (D.onFree (xs i)) (t.u j i.val) := by
  have ex : ∀ i : Fin n, ∃ x, X.represents x (t.v j i.val) ∧
      Y.represents (D.onFree x) (t.u j i.val) := by
    intro i
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp src).2 i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨valid,shape⟩,col⟩,im⟩ := h
    suffices hx : ∃ x, X.represents x (t.v j i.val) by
      obtain ⟨x,p⟩ := hx
      rw [im]
      exact ⟨x,p,laws.motion x _ p⟩
    rw [col]
    cases e : (t.original j i.val).divide with
    | true =>
      simp only [e,ite_true,Bool.and_eq_true,beq_iff_eq] at shape
      rw [shape.1.2]
      exact laws.divided shape.1.1.1
    | false =>
      simp only [e, Bool.false_eq_true, ite_false, beq_iff_eq] at shape
      obtain ⟨u,h⟩ := List.length_eq_one_iff.mp shape
      have hu : u ∈ (t.original j i.val).terms := by simp [h]
      obtain ⟨m,ds,_⟩ := valid_terms valid hu
      have er : t.original j i.val = ⟨[u],false⟩ := by
        generalize t.original j i.val = r at e h ⊢
        cases r with
        | mk ts c =>
          change c = false at e
          change ts = [u] at h
          rw [e,h]
      rw [er]
      exact laws.disk u (realize m collars) ds
  choose xs hx hy using ex
  exact ⟨xs,hx,hy⟩

/-- Convert a complete check of homogeneous scalar pairings into a matrix
identity over the binary field. Tests index rows, inputs index columns. -/
theorem block_read {m : ℕ} {xs ys : Array Column} {a : Bits}
    (X : Character A) {x : Fin n → A.Free} {y : Fin m → A.Free}
    (vx : ∀ i, X.represents (x i) xs[i.val]!)
    (vy : ∀ i, X.represents (y i) ys[i.val]!)
    (ok : compareBlock m n xs ys a = true) (i : Fin m) (k : Fin n) :
    A.testing (y i) (A.classOf (x k)) = decode m n a i k := by
  have q := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 k (List.mem_finRange k)
  have u := List.all_eq_true.mp q i (List.mem_finRange i)
  simp only [agreesBit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at u
  rw [read_pair X (vx k) (vy i) u.1]
  unfold decode digit
  rw [← u.2]
  simp

/-- Assemble representatives of all four corners from the local rules. -/
structure Geometric (D : Diagram) (t : Frame) (lift : Bool) where
  R : Web → Path → Prop
  collars : Collars R
  x : Character D.L0
  y : Character D.L1
  z : Character D.K0
  w : Character D.K1
  a : Rules D.a x y R t 0 lift
  b : Rules D.b y z R t 1 false
  c : Rules D.c z w R t 2 false
  d : Rules D.d w x R t 3 false

variable {G : Diagram} {s : Square} {dims : Quad} {web : Web} {m : ℕ}

theorem identify (geo : Geometric G t lift)
    (src : t.source web m dims lift = true) (ok : t.valid dims s = true) :
    G.Evidence s dims := by
  simp only [Frame.source,Bool.and_eq_true] at src
  obtain ⟨⟨⟨⟨_,ax⟩,ay⟩,az⟩,aw⟩ := src
  obtain ⟨x,vx,ux⟩ := construct geo.a geo.collars ax
  obtain ⟨y,vy,uy⟩ := construct geo.b geo.collars ay
  obtain ⟨z,vz,uz⟩ := construct geo.c geo.collars az
  obtain ⟨w,vw,uw⟩ := construct geo.d geo.collars aw
  simp only [Frame.valid,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨gx,gy⟩,gz⟩,gw⟩,pa⟩,pb⟩,pc⟩,pd⟩ := ok
  exact ⟨x,y,z,w,
    block_read geo.x vx vx gx, block_read geo.y vy vy gy,
    block_read geo.z vz vz gz, block_read geo.w vw vw gw,
    block_read geo.y (x:=fun i => G.a.onFree (x i)) ux vy pa,
    block_read geo.z (x:=fun i => G.b.onFree (y i)) uy vz pb,
    block_read geo.w (x:=fun i => G.c.onFree (z i)) uz vw pc,
    block_read geo.x (x:=fun i => G.d.onFree (w i)) uw vx pd⟩

end
end JFlat.Disk
