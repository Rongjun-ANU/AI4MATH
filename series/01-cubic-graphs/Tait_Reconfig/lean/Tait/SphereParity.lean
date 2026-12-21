import Tait.Parity

/-! A dual triangulation of an oriented cubic map. The sphere condition is the
vanishing of first cohomology with coefficients in Z/2: every closed edge
labelling is a difference of vertex potentials. This is the combinatorial
hypothesis used to integrate a given Tait colouring. -/
namespace Tait.Sphere

abbrev K := Fin 4
def xor (a b : K) : K := Fin.ofNat 4 (a.val ^^^ b.val)
def bit (i : Nat) (a : K) := a.val.testBit i
def encode (a b : Bool) : K := match a,b with
  | false,false => 0 | true,false => 1 | false,true => 2 | true,true => 3

structure Triangle (F E : Type) where
  faces : Triple F
  edges : Triple E

def arrows (t : Triple F) : List (F × F) := [(t.a,t.b),(t.b,t.c),(t.c,t.a)]

def either (p : F × F) (a b : F) := p=(a,b) ∨ p=(b,a)

structure Mesh (F E : Type) where
  triangles : List (Triangle F E)
  ends : E → F × F
  incidence : ∀ t∈triangles, either (ends t.edges.a) t.faces.a t.faces.b ∧
    either (ends t.edges.b) t.faces.b t.faces.c ∧ either (ends t.edges.c) t.faces.c t.faces.a
  oriented : (triangles.flatMap (arrows ·.faces)).Perm ((triangles.flatMap (arrows ·.faces)).map Prod.swap)

/-- Algebraic sphere condition for the finite dual complex. -/
def SimplyCoclosed (m : Mesh F E) := ∀ z : E → Bool,
  (∀ t∈m.triangles, ((z t.edges.a != z t.edges.b) != z t.edges.c) = false) →
  ∃ f : F → Bool, ∀ e, z e = (f (m.ends e).1 != f (m.ends e).2)

def valid (a b c : K) := a≠0 ∧ b≠0 ∧ c≠0 ∧ a≠b ∧ b≠c ∧ c≠a
instance (a b c : K) : Decidable (valid a b c) := inferInstanceAs (Decidable (_ ∧ _))

def proper (m : Mesh F E) (c : E → K) := ∀ t∈m.triangles,valid (c t.edges.a) (c t.edges.b) (c t.edges.c)

theorem integrate (m : Mesh F E) (sphere : SimplyCoclosed m) (c : E → K) (h : proper m c) :
    ∃ f : F → K, ∀ e, c e = xor (f (m.ends e).1) (f (m.ends e).2) := by
  have closed : ∀ a b c : K, valid a b c → ∀ i : Fin 2, ((bit i a != bit i b) != bit i c) = false := by decide
  obtain ⟨l,hl⟩ := sphere (bit 0 ∘ c) (fun t ht => closed _ _ _ (h t ht) 0)
  obtain ⟨r,hr⟩ := sphere (bit 1 ∘ c) (fun t ht => closed _ _ _ (h t ht) 1)
  have pack : ∀ a : K, ∀ lo ro lt rt : Bool, bit 0 a = (lo != lt) → bit 1 a = (ro != rt) →
      a=xor (encode lo ro) (encode lt rt) := by decide
  exact ⟨fun f => encode (l f) (r f),fun e => pack _ _ _ _ _ (hl e) (hr e)⟩

def ccw (a b c : K) := (a==1 && b==2 && c==3) || (a==2 && b==3 && c==1) || (a==3 && b==1 && c==2)
def signed (b : Bool) : Int := if b then 1 else -1
def facetSign (u : Triple K) := signed (ccw (xor u.a u.b) (xor u.b u.c) (xor u.c u.a))
def weight (j : K) (u : Triple K) : Int := if j≠u.a ∧ j≠u.b ∧ j≠u.c then facetSign u else 0

/-- An oriented edge complementary to the two missing tetrahedron labels. -/
def cochain (j : K) (a b : K) : Int :=
  let pick (p q : K) : Int := if a=p ∧ b=q then 1 else if a=q ∧ b=p then -1 else 0
  match j.val with | 1 => pick 2 3 | 2 => pick 3 1 | 3 => pick 1 2 | _ => 0

private theorem anti : ∀ j a b, cochain j a b = -cochain j b a := by decide
private theorem chain_identity : ∀ a b c : K, a≠b → b≠c → c≠a → ∀ j : K,
    cochain j a b + cochain j b c + cochain j c a =
      weight 0 ⟨a,b,c⟩ - weight j ⟨a,b,c⟩ := by decide
private theorem weight_sum : ∀ a b c : K, a≠b → b≠c → c≠a → let t := (⟨a,b,c⟩ : Triple K)
    facetSign t = weight 0 t + weight 1 t + weight 2 t + weight 3 t := by decide

def chart (f : F → K) (u : Triple F) : Triple K := ⟨f u.a,f u.b,f u.c⟩
def addUp (xs : List α) (f : α → Int) := (xs.map f).sum

private theorem perm_sum {xs ys : List Int} (p : xs.Perm ys) : xs.sum=ys.sum := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih] | swap => simp [Int.add_left_comm] | trans _ _ ih jh => exact ih.trans jh

private theorem antisym_sum (m : Mesh F E) (f : F → K) (j : K) :
    addUp (m.triangles.flatMap (arrows ·.faces)) (fun p => cochain j (f p.1) (f p.2)) = 0 := by
  let es := m.triangles.flatMap (arrows ·.faces)
  let k := fun p : F × F => cochain j (f p.1) (f p.2)
  have refl (ls : List (F × F)) : addUp (ls.map Prod.swap) k = -addUp ls k := by
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      have sw : k x.swap = -k x := anti _ _ _
      simp [addUp] at ih ⊢; rw [sw]; omega
  have same := perm_sum (m.oriented.map k)
  change addUp es k = addUp (es.map Prod.swap) k at same
  have := refl es; change addUp es k = 0; omega

theorem triangle_rows (c : E → K) (f : F → K) (m : Mesh F E)
    (h : proper m c) (potential : ∀ e, c e = xor (f (m.ends e).1) (f (m.ends e).2))
    (t : Triangle F E) (ht : t∈m.triangles) :
    let u := chart f t.faces
    (u.a ≠ u.b ∧ u.b ≠ u.c ∧ u.c ≠ u.a) ∧
    signed (ccw (c t.edges.a) (c t.edges.b) (c t.edges.c)) = facetSign u := by
  have localEdge (e : E) (x y : F) (p : either (m.ends e) x y) : c e = xor (f x) (f y) := by
    rcases p with p|p
    · simp [potential e,p]
    · simp [potential e,p,xor,Nat.xor_comm]
  obtain ⟨a,b,d⟩ := m.incidence t ht
  have ha := localEdge _ _ _ a; have hb := localEdge _ _ _ b; have hd := localEdge _ _ _ d
  have hp := h _ ht
  rw [ha,hb,hd] at hp ⊢
  have neq : ∀ x y z : K, valid (xor x y) (xor y z) (xor z x) → x≠y ∧ y≠z ∧ z≠x := by decide
  exact ⟨neq _ _ _ hp,rfl⟩

def signs (m : Mesh F E) (c : E → K) := m.triangles.map (fun t => ccw (c t.edges.a) (c t.edges.b) (c t.edges.c))

/-- On a closed, coherently oriented, face-colourable dual mesh, the signed
sum equals four times an integer (the signed count over one tetrahedron face). -/
theorem signed_degree (m : Mesh F E) (c : E → K) (h : proper m c)
    (f : F → K) (potential : ∀ e, c e = xor (f (m.ends e).1) (f (m.ends e).2)) :
    addUp (signs m c) signed = 4 * addUp m.triangles (fun t => weight 0 (chart f t.faces)) := by
  let w (j : K) (t : Triangle F E) := weight j (chart f t.faces)
  let W (j : K) := addUp m.triangles (w j)
  have eqWeights (j : K) : W 0 = W j := by
    have acc (xs : List (Triangle F E)) (sub : xs ⊆ m.triangles) :
        addUp (xs.flatMap (arrows ·.faces)) (fun p => cochain j (f p.1) (f p.2)) = addUp xs (w 0) - addUp xs (w j) := by
      induction xs with
      | nil => rfl
      | cons t ts ih =>
        have ⟨u,v,z⟩ := (triangle_rows c f m h potential t (sub (by simp))).1
        have key := chain_identity _ _ _ u v z j
        have rem := ih (fun _ hh => sub (by simp [hh]))
        simp [addUp,arrows] at rem ⊢
        change _ = w 0 t - w j t at key
        simp only [chart] at key
        omega
    have bound := acc m.triangles (fun _ hm => hm)
    rw [antisym_sum] at bound; unfold W; omega
  have acc (xs : List (Triangle F E)) (sub : xs ⊆ m.triangles) :
      addUp (xs.map (fun t => ccw (c t.edges.a) (c t.edges.b) (c t.edges.c))) signed =
      addUp xs (w 0) + addUp xs (w 1) + addUp xs (w 2) + addUp xs (w 3) := by
    induction xs with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨⟨u,v,z⟩,ht⟩ := triangle_rows c f m h potential t (sub (by simp))
      have key := ht.trans (weight_sum _ _ _ u v z)
      change _ = w 0 t + w 1 t + w 2 t + w 3 t at key
      have rem := ih (fun _ hh => sub (by simp [hh]))
      simp [addUp] at rem ⊢; omega
  have zz := acc m.triangles (fun _ hm => hm)
  change addUp (signs m c) signed = W 0 + W 1 + W 2 + W 3 at zz
  rw [←eqWeights 1,←eqWeights 2,←eqWeights 3] at zz
  change _ = 4 * W 0
  omega

theorem sign_sum (xs : List Bool) :
    addUp xs signed = (xs.count true : Int) - (xs.count false : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [addUp,signed] at ih ⊢ <;> omega

/-- The two numerical conclusions of Theorem 3.1(1) on a combinatorial
spherical dual mesh. -/
theorem static_parity (m : Mesh F E) (sphere : SimplyCoclosed m) (c : E → K) (h : proper m c) :
    let xs := signs m c
    xs.count true % 4 = xs.count false % 4 ∧ xs.count true % 2 = m.triangles.length / 2 % 2 := by
  obtain ⟨f,p⟩ := integrate m sphere c h
  have hz := signed_degree m c h f p
  rw [sign_sum] at hz
  have a : (signs m c).count true % 4 = (signs m c).count false % 4 := by omega
  exact ⟨a,by simpa [signs,Parity.positives] using Parity.signs_and_order (signs m c) a⟩

end Tait.Sphere
