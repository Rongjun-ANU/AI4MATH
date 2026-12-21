/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellStandard

/-! Suppress a vertex only when the shortcut is a new edge.
This keeps a simple link throughout, so each step is an actual
homeomorphism of pointed fans. -/
namespace JFlat.Disk.Unbounded.Shell.Joint.Local
open Spherical (Link)
open Spherical.Germ (Graph ends hasEnd far)
namespace SimpleLink

def target : Link → Graph
  | .regular => [(0,1),(1,2),(2,0)]
  | .seam => [(0,1),(1,2),(4,0),(4,1),(4,2)]
  | .tetra => [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

theorem standard (l : Link) : Same (fan (target l)) (fan (normal l)) := by
  cases l
  · exact reduce .sheet
  · exact reduce .endZip
  · exact ⟨Homeomorph.refl _,fun _ h => h⟩

local instance (g d : Graph) : Decidable (Equivalent g d) := by
  unfold Equivalent
  infer_instance

local instance (i j k : ℕ) (r : Graph) : Decidable (Fresh i j k r) := by
  unfold Fresh
  infer_instance

def short (g : Graph) (k : ℕ) : Option Graph :=
  match (g.filter (hasEnd k)).map (far k) with
  | [i,j] =>
    let r := g.filter fun a => !hasEnd k a
    if decide (Equivalent g ((i,k)::(j,k)::r)) && decide (Fresh i j k r) then some ((i,j)::r) else none
  | _ => none

theorem contraction {g d : Graph} {k : ℕ} (h : short g k = some d) :
    Same (fan g) (fan d) := by
  unfold short at h
  split at h
  · rename_i i j _
    dsimp only at h
    split at h
    · rename_i a
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp a
      cases Option.some.inj h
      exact shrink_edge i j k _ (of_decide_eq_true u) (of_decide_eq_true v)
        ⟨fun _ m => .inl m,fun _ m => .inl m⟩
    contradiction
  contradiction

def finish : ℕ → Graph → Graph
  | 0,g => g
  | n+1,g => match (ends g).findSome? (short g) with
    | some d => finish n d
    | none => g

theorem simplify (n : ℕ) (g : Graph) :
    Same (fan g) (fan (finish n g)) := by
  induction n generalizing g with
  | zero => exact ⟨Homeomorph.refl _,fun _ h => h⟩
  | succ n ih =>
    rw [finish]
    split
    · rename_i d h
      obtain ⟨_,k,_,_,m,_⟩ := List.findSome?_eq_some_iff.mp h
      exact (contraction m).then_map (ih d)
    · exact ⟨Homeomorph.refl _,fun _ h => h⟩

def rename : List ℕ → List ℕ → Equiv.Perm ℕ
  | x::xs,y::ys =>
    let p := Equiv.swap x y
    p.trans (rename (xs.map p) ys)
  | _,_ => Equiv.refl _

def verify (g : Graph) (l : Link) :=
  let d := finish g.length g
  let e := target l
  (ends e).eraseDups.permutations.any fun ys =>
    decide (Equivalent (edgesMap (rename (ends d).eraseDups ys) d) e)

theorem sound {g : Graph} {l : Link} (h : verify g l = true) :
    Same (fan g) (fan (normal l)) := by
  obtain ⟨ys,_,e⟩ := List.any_eq_true.mp h
  exact (simplify g.length g).then_map
    ((change_labels _ (of_decide_eq_true e)).then_map (standard l))

end SimpleLink
end JFlat.Disk.Unbounded.Shell.Joint.Local
