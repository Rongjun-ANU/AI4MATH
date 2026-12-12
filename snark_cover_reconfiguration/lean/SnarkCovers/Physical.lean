-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Incidence
import SnarkCovers.Completion

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}

/-! This module identifies the cut model with perfect matchings of the actual
undirected edge set. Edges are indexed at their incoming claw. -/
def exitEdge (i : Fin k) (u : C) : Edge k :=
  if h : i.val+1 < k then (⟨i.val+1,h⟩,false,u)
  else (⟨0,by have := i.isLt; omega⟩,false,-u)

def slot (v : Vertex k) (a : C) : Edge k :=
  match v.2 with
  | none => (v.1,true,a)
  | some u =>
    if a = 0 then (v.1,false,u) else if a = 1 then exitEdge v.1 u else (v.1,true,u)

def incident (v : Vertex k) (e : Edge k) :=
  (endpoints e).1 = v ∨ (endpoints e).2 = v

theorem exit_end (i : Fin k) (u : C) :
    (endpoints (exitEdge i u)).2 = (i,some u) := by
  have hi := i.isLt
  unfold exitEdge
  split
  · simp [endpoints]
  · simp [endpoints,Fin.ext_iff]; omega

theorem slot_incident (v : Vertex k) (a : C) : incident v (slot v a) := by
  rcases v with ⟨i,_|u⟩
  · exact Or.inr rfl
  · fin_cases a
    · left; simp [slot,endpoints]; split <;> rfl
    · exact Or.inr (exit_end _ _)
    · exact Or.inl rfl

theorem left_slot (e : Edge k) :
    ∃ a, slot (endpoints e).1 a = e := by
  rcases e with ⟨i,b,u⟩
  cases b
  · exact ⟨0,by by_cases h : i.val = 0 <;> simp [endpoints,h,slot]⟩
  · exact ⟨2,rfl⟩

theorem right_slot (e : Edge k) :
    ∃ a, slot (endpoints e).2 a = e := by
  rcases e with ⟨i,b,u⟩
  cases b
  · refine ⟨1,?_⟩
    have hi := i.isLt
    by_cases h : i.val = 0
    · have p : ¬(k-1+1 < k) := by omega
      simp [endpoints,h,slot,exitEdge,p,Fin.ext_iff]
    · have p : i.val - 1 + 1 < k := by omega
      simp [endpoints,h,slot,exitEdge,p,Fin.ext_iff]
      omega
  · exact ⟨u,rfl⟩

theorem slots_exhaust (v : Vertex k) (e : Edge k) :
    incident v e ↔ ∃ a, slot v a = e := by
  constructor
  · rintro (rfl|rfl)
    · exact left_slot _
    · exact right_slot _
  · rintro ⟨a,rfl⟩; exact slot_incident _ _

theorem slots_injective (hk : 2 ≤ k) (v : Vertex k) : Function.Injective (slot v) := by
  rcases v with ⟨i,_|u⟩
  · exact fun a b h => congrArg (fun e : Edge k => e.2.2) h
  · have ne : (exitEdge i u).1 ≠ i := by
      have hi := i.isLt
      intro e
      unfold exitEdge at e
      split at e <;> simp [Fin.ext_iff] at e; omega
    have no : exitEdge i u ≠ (i,false,u) := fun h => ne (congrArg Prod.fst h)
    have flag : (exitEdge i u).2.1 = false := by unfold exitEdge; split <;> rfl
    have no' : exitEdge i u ≠ (i,true,u) := by
      intro h; rw [h] at flag; contradiction
    intro a b
    fin_cases a <;> fin_cases b <;>
     first
      | exact fun _ => rfl
      | exact fun h => False.elim (no h)
      | exact fun h => False.elim (no h.symm) | exact fun h => False.elim (no' h)
      | exact fun h => False.elim (no' h.symm) | exact fun h => False.elim (Bool.false_ne_true
        (congrArg (fun e : Edge k => e.2.1) h)) | exact fun h => False.elim (Bool.false_ne_true
        (congrArg (fun e : Edge k => e.2.1) h.symm))

def seam (m : Selection k) := ∀ u, m.link (Fin.last k) u = m.link 0 (-u)

theorem slot_value {m : Selection k} (h : seam m) (v : Vertex k) (a : C) :
    used m (slot v a) = atVertex m v a := by
  rcases v with ⟨i,_|u⟩
  · rfl
  · fin_cases a
    · rfl
    · change used m (exitEdge i u) = m.link i.succ u
      unfold exitEdge
      split
      · rfl
      · have e : i.succ = Fin.last k := by ext; simp; omega
        rw [e,h]; rfl
    · rfl

theorem physical_iff (hk : 2 ≤ k) (m : Selection k) :
    Perfect m ↔ seam m ∧ Completion.perfect incident (used m) := by
  constructor
  · intro h
    refine ⟨h.1,fun v => ?_⟩
    let a := readPort (atVertex m v)
    have eq (u) : used m (slot v u) = true ↔ u = a := by
      rw [slot_value h.1,← one_pulse _ (vertex_degree h v)]
      exact decide_eq_true_iff
    refine ⟨slot v a,⟨slot_incident _ _,(eq _).mpr rfl⟩,?_⟩
    rintro e ⟨i,g⟩
    obtain ⟨u,rfl⟩ := (slots_exhaust _ _).mp i
    rw [(eq _).mp g]
  · rintro ⟨s,p⟩
    have d (v : Vertex k) : weight (atVertex m v) = 1 := by
      obtain ⟨e,⟨i,g⟩,unique⟩ := p v
      obtain ⟨a,rfl⟩ := (slots_exhaust _ _).mp i
      have eq : atVertex m v = pulse a := by
        funext u
        rw [← slot_value s]
        apply Bool.eq_iff_iff.mpr
        simp only [pulse,decide_eq_true_eq]
        exact ⟨fun h => slots_injective hk v (unique _ ⟨slot_incident _ _,h⟩),fun h => h.symm ▸ g⟩
      rw [eq]; exact (show ∀ z : C, weight (pulse z) = 1 by decide +kernel) _
    exact ⟨s,fun i => ⟨d (i,none),fun u => d (i,some u)⟩⟩

theorem edge_adj (e f : Edge k) :
    touches e f ↔ ∃ v, incident v e ∧ incident v f := by
  simp only [incident,touches]
  constructor
  · rintro (h|h|h|h)
    · exact ⟨_,Or.inl rfl,Or.inl h.symm⟩
    · exact ⟨_,Or.inl rfl,Or.inr h.symm⟩
    · exact ⟨_,Or.inr rfl,Or.inl h.symm⟩
    · exact ⟨_,Or.inr rfl,Or.inr h.symm⟩
  · rintro ⟨v,h,g⟩; grind

theorem physical_cycle (m l : Selection k) :
    oneCycle m l ↔ Completion.connected incident (used m) (used l) := by
  simp only [oneCycle,Completion.connected,edge_adj]
  rfl

def cut (hk : 0 < k) (f : Edge k → Bool) : Selection k where
  link i u := if h : i.val < k then f (⟨i.val,h⟩,false,u) else f (⟨0,hk⟩,false,-u)
  spoke i u := f (i,true,u)

theorem cut_seam (hk : 0 < k) (f : Edge k → Bool) : seam (cut hk f) := by
  intro u
  simp [cut,hk]

theorem used_cut (hk : 0 < k) (f : Edge k → Bool) : used (cut hk f) = f := by
  funext e
  rcases e with ⟨i,_|_,u⟩
  · simp [cut,used,i.isLt]
  · rfl

theorem cut_used (hk : 0 < k) (m : Selection k) (h : seam m) : cut hk (used m) = m := by
  have e : (cut hk (used m)).link = m.link := by
    funext i u
    induction i using Fin.lastCases with
    | last => rw [cut_seam,h]; simp [cut,used,hk]
    | cast j => simp [cut,used,j.isLt]
  exact congrArg (fun g => Selection.mk g m.spoke) e

theorem cut_perfect (hk : 2 ≤ k) (f : Edge k → Bool) :
    Perfect (cut (by omega) f) ↔ Completion.perfect incident f := by
  rw [physical_iff hk,used_cut,and_iff_right (cut_seam _ f)]

def edgeCount (m : Fin n → Selection k) (e : Edge k) :=
  ∑ j, (used (m j) e).toNat

theorem physical_family (hk : 2 ≤ k) (m : Fin n → Selection k) :
    graphCover m ↔ (∀ j, seam (m j)) ∧ (∀ j, Completion.perfect incident (used (m j))) ∧
      ∀ e, needs n (edgeCount m e) := by
  constructor
  · rintro ⟨p,l,s⟩
    refine ⟨fun j => (p j).1,fun j => ((physical_iff hk _).mp (p j)).2,?_⟩
    rintro ⟨i,_|_,u⟩
    · exact l i.castSucc u
    · exact s i u
  · rintro ⟨s,p,c⟩
    refine ⟨fun j => (physical_iff hk _).mpr ⟨s j,p j⟩,?_,fun i u => c (i,true,u)⟩
    intro i u
    induction i using Fin.lastCases with
    | cast j => exact c (j,false,u)
    | last =>
      have zero : needs n (linkMultiplicity m 0 (-u)) := c (⟨0,by omega⟩,false,-u)
      have e : linkMultiplicity m (Fin.last k) u = linkMultiplicity m 0 (-u) :=
        sum_congr rfl fun j _ => congrArg Bool.toNat (s j u)
      rwa [e]

end
end SnarkCovers.Flower
