/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.K33

/-! The actual eligible columns at the edge from vertex 0 to 1.
The remaining two incident labels determine the six ordered pairs
used in the generic dot product. -/
namespace JFlat.KRows

def portPair (c : Paint) : Option (Nat × Nat) := do
  let (_,a,b,u,v) ← cut k33 1
  guard (c[a]! == c[v]! && c[b]! == c[u]!)
  return (c[a]!,c[b]!)

def entries := (kColors.filter kEligible).toList.map portPair

def expected : List (Option (Nat × Nat)) :=
  [some (0,1),some (1,0),some (0,2),some (2,0),some (1,2),some (2,1)]

theorem edge :
    kEdges.head? = some 1 ∧
    cut k33 1 = some ([(6,4,7),(6,8,3),(9,8,5),(9,2,7)],2,3,4,5) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem ports : entries.Perm expected := by decide +kernel

def known : Web := [(1,2,3),(1,4,5),(6,4,7),(6,8,3),(9,8,5),(9,2,7)]
theorem graph : k33 = known := by decide +kernel

def code (f : Nat → Nat) := [f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9]

def patterns (v : Vertex) : List (List Nat) :=
  let (a,b,c) := v
  [[a,b,c,c,b,b,a,a,c],[a,b,c,b,c,a,c,b,a]]

def table := permutations3.flatMap patterns
def columns := kColors.toList.map fun s => code (fun e => s[e]!)

theorem no_repeat : table.Nodup := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem actual_entries : columns.Perm table := by decide +kernel

variable {a b c d e x y z w : Nat}

theorem order (h : (a,b,c) ∈ permutations3) (t : (a,d,e) ∈ permutations3) :
    (d = c ∧ e = b) ∨ (d = b ∧ e = c) := by
  simp [permutations3] at h t
  omega

theorem facts (h : (a,b,c) ∈ permutations3) :
    a+b+c = 3 ∧ a < 3 ∧ b < 3 ∧ c < 3 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp [permutations3] at h
  omega

theorem missing (h : (a,b,c) ∈ permutations3) (v : x < 3) (m : x ≠ b) (n : x ≠ c) :
    x = a := by
  simp [permutations3] at h
  omega

theorem classify (l : (a,b,c) ∈ permutations3) (r : (a,d,e) ∈ permutations3)
    (m : (x,d,y) ∈ permutations3) (n : (x,z,c) ∈ permutations3)
    (_s : (w,z,e) ∈ permutations3) (t : (w,b,y) ∈ permutations3) :
    [a,b,c,d,e,x,y,z,w] ∈ table := by
  refine List.mem_flatMap.mpr ⟨_,l,?_⟩
  rcases order l r with ⟨hd,he⟩|⟨hd,he⟩
  · have u := facts l
    have j := facts m
    have k := facts n
    have i := facts t
    have v : y = a := missing l j.2.2.2.1 (by omega) (by omega)
    have f : x = b := by omega
    have g : z = a := by omega
    have h : w = c := by omega
    simp [patterns,v,f,g,h,hd,he]
  · have u := facts l
    have j := facts m
    have k := facts n
    have i := facts t
    have v : x = a := missing l j.2.1 (by omega) (by omega)
    have f : y = c := by omega
    have g : z = b := by omega
    have h : w = a := by omega
    simp [patterns,v,f,g,h,hd,he]

theorem coverage (f : Nat → Nat) (u : tait k33 f) : code f ∈ columns := by
  rw [actual_entries.mem_iff]
  rw [graph] at u
  simp [tait,known,colored] at u
  obtain ⟨h,j,k,l,m,n⟩ := u
  exact classify h j k l m n

set_option maxHeartbeats 3000000 in
theorem correct (c : Paint) (hc : c ∈ kColors.toList) : tait k33 (fun e => c[e]!) := by
  have u : kColors.toList.all (fun s => k33.all (fun v =>
      permutations3.contains (colored (fun e => s[e]!) v))) = true := by decide +kernel
  exact fun v hv => List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp u _ hc) _ hv)

end JFlat.KRows
