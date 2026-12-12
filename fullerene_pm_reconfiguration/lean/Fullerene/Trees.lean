-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Model
namespace Fullerene

/-- A local certificate gives a rank and parent index for each enumerated word.
    Missing data default to zero. Parent out of range fails the check. -/
structure Mark where
  w : Word
  rank : Nat
  parent : Nat

abbrev Cert := List (Nat × Nat)

def tag : List Word → Cert → List Mark
  | [],_ => []
  | x::xs,[] => ⟨x,0,0⟩ :: tag xs []
  | x::xs,(r,i)::ys => ⟨x,r,i⟩ :: tag xs ys

theorem tagged (xs : List Word) (c : Cert) : (tag xs c).map Mark.w = xs := by
  induction xs generalizing c with
  | nil => simp [tag]
  | cons x xs ih => cases c <;> simp [tag,ih]

def parentOK (L : Nat) (r : Word) (l : List Mark) (x : Mark) : Bool :=
  x.w == r || match l[x.parent]? with
  | none => false
  | some y => y.rank < x.rank && dist x.w y.w ≤ L

def tree (L : Nat) (xs : List Word) (c : Cert) : Bool :=
  let l := tag xs c
  l.all (parentOK L (xs.headD []) l)

def Joined (S : Word → Prop) (L : Nat) :=
  ∀ ⦃u v⦄, S u → S v → Chain S L u v

theorem tree_ok {L : Nat} {xs : List Word} {c : Cert} {S : Word → Prop}
    (spec : ∀ x, x ∈ xs ↔ S x) (pass : tree L xs c = true) : Joined S L := by
  let root := xs.headD []
  let l := tag xs c
  have hm (x : Word) : S x ↔ ∃ m ∈ l, m.w = x := by
    rw [← spec, ← List.mem_map (f := Mark.w), show l.map Mark.w = xs from tagged xs c]
  have go : ∀ k, ∀ x ∈ l, x.rank ≤ k → Chain S L x.w root := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro x hx lt
      have h : parentOK L root l x = true := List.all_eq_true.mp pass x hx
      have valid := (hm _).mpr ⟨x,hx,rfl⟩
      unfold parentOK at h
      rcases (Bool.or_eq_true _ _).mp h with r|s
      · rw [← eq_of_beq r]; exact .refl valid
      · split at s
        · contradiction
        · rename_i y hy
          have a := List.mem_of_getElem? hy
          have ⟨h1,h2⟩ := (Bool.and_eq_true _ _).mp s
          have t : y.rank < x.rank := of_decide_eq_true h1
          exact .trans (.hop valid ((hm _).mpr ⟨y,a,rfl⟩) (of_decide_eq_true h2))
            (ih y.rank (by omega) y a (Nat.le_refl _))
  intro u v hu hv
  obtain ⟨x,hx,rfl⟩ := (hm _).mp hu
  obtain ⟨y,hy,rfl⟩ := (hm _).mp hv
  exact .trans (go _ x hx (Nat.le_refl _)) (go _ y hy (Nat.le_refl _)).symm

def Fibre (p n a : Nat) (u : Word) := Pref p n u ∧ node u = a

def uniform (p n q L : Nat) :=
  ∀ a ∈ states p q, Joined (Fibre p n a) L

def fibreList (p n q a : Nat) :=
  (prefixes p q n).filter (fun u => node u == a)

theorem trees_ok {p n q L : Nat} {data : Nat → Cert}
    (hp : Width p)
    (h : (states p q).all (fun a => tree L (fibreList p n q a) (data a)) = true) :
    uniform p n q L := by
  intro a ha
  apply tree_ok _ (List.all_eq_true.mp h a ha)
  intro x
  have eq := (mem_states.mp ha).2
  simp only [fibreList,List.mem_filter,mem_prefixes hp,beq_iff_eq,Fibre]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2,eq]⟩,h.2⟩⟩

theorem small_ok {p n q L : Nat} {data : Cert}
    (hp : Width p) (h : tree L (words p q n) data = true) :
    Joined (Sec p n q) L :=
  tree_ok (fun _ => mem_words hp) h

end Fullerene
