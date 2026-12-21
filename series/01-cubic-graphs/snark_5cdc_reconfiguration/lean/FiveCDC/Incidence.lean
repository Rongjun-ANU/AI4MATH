-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Components
namespace FiveCDC.Graph
variable {V E : Type} {L : Stars V E}

structure Inc (L : Stars V E) (ends : E → V × V) : Prop where
  slots : ∀ v i j, L v i = L v j → i = j
  incidence : ∀ e v, hit L v e ↔ v = (ends e).1 ∨ v = (ends e).2
  loopless : ∀ e, (ends e).1 ≠ (ends e).2
  order : ∀ e f, ends e = ends f ∨ ends e = (ends f).swap → e = f

variable {ends : E → V × V}
theorem Inc.cubic (c : Inc L ends) : Cubic L := by
  refine ⟨fun v _ _ => c.slots v _ _,fun e => ⟨_,_,c.loopless e,c.incidence e⟩,?_⟩
  intro u v e f n a b k l
  have s := (c.incidence e u).mp a
  have t := (c.incidence e v).mp b
  have r := (c.incidence f u).mp k
  have p := (c.incidence f v).mp l
  apply c.order
  rcases s with s|s <;> rcases t with t|t <;> rcases r with r|r <;> rcases p with p|p <;>
    simp only [Prod.ext_iff,Prod.fst_swap,Prod.snd_swap] <;> grind

def joined [DecidableEq V] (ends : E → V × V) (e f : E) :=
  decide ((ends e).1 = (ends f).1 ∨ (ends e).1 = (ends f).2 ∨
  (ends e).2 = (ends f).1 ∨ (ends e).2 = (ends f).2)
variable [DecidableEq V]
theorem Inc.common (c : Inc L ends) {e f : E} (h : joined ends e f = true) :
    ∃ v i j, L v i = e ∧ L v j = f := by
  have k : ∃ v, (v = (ends e).1 ∨ v = (ends e).2) ∧ (v = (ends f).1 ∨ v = (ends f).2) := by
    rcases of_decide_eq_true h with a|a|a|a
    · exact ⟨_,.inl rfl,.inl a⟩
    · exact ⟨_,.inl rfl,.inr a⟩
    · exact ⟨_,.inr rfl,.inl a⟩
    · exact ⟨_,.inr rfl,.inr a⟩
  obtain ⟨v,l,r⟩ := k
  obtain ⟨i,a⟩ := (c.incidence e v).mpr l
  obtain ⟨j,b⟩ := (c.incidence f v).mpr r
  exact ⟨v,i,j,a,b⟩

def walk (ends : E → V × V) : E → List E → Bool
  | _,[] => true
  | e,f::l => joined ends e f && walk ends f l

theorem Inc.propagate (c : Inc L ends) {x y : Bits E} (h : Closed L x y) (e : E) (l : List E)
    (w : walk ends e l = true) (s : ∀ f ∈ e::l, x f = true) : ∀ f ∈ e::l, y f = y e := by
  induction l generalizing e with
  | nil => simp
  | cons a l ih =>
    obtain ⟨t,k⟩ := Bool.and_eq_true _ _ |>.mp w
    obtain ⟨v,i,j,r,b⟩ := c.common t
    subst e a
    have eq : y (L v j) = y (L v i) := Bool.eq_iff_iff.mpr
      ⟨fun p => h v j i p (s _ (by simp)),fun p => h v i j p (s _ (by simp))⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · rfl
    · exact (ih _ k (fun g hg => s g (List.mem_cons_of_mem _ hg)) f hf).trans eq

def Trail (ends : E → V × V) (x : Bits E) (l : List E) : Prop :=
  (match l with | [] => false | e::r => walk ends e r) = true ∧ ∀ f, x f = true ↔ f ∈ l
instance [DecidableEq E] [Fintype E] (ends : E → V × V) (x : Bits E) (l : List E) :
    Decidable (Trail ends x l) := by unfold Trail; infer_instance

theorem Inc.circuit (c : Inc L ends) {x : Bits E} {l : List E} (v : (code L).even x)
    (h : Trail ends x l) : Circuit (code L) x := by
  cases l with
  | nil => exact False.elim (Bool.noConfusion h.1)
  | cons e l =>
    have s : ∀ f ∈ e::l, x f = true := fun f => (h.2 f).mpr
    have n := s e (by simp)
    refine ⟨v,fun z => by rw [z] at n; contradiction,?_⟩
    intro y ev sub nz
    have k := c.propagate ((closed_iff v sub).mpr ev) e l h.1 s
    have a : y e = true := by
      by_contra t
      apply nz; funext i
      exact Bool.eq_false_iff.mpr fun b => t ((k i ((h.2 i).mp (sub _ b))).symm.trans b)
    funext i
    exact Bool.eq_iff_iff.mpr ⟨sub i,fun b => (k i ((h.2 i).mp b)).trans a⟩

omit [DecidableEq V] in
theorem intersect {h a b : Bits E} (ev : (code L).even h) (ca : Circuit (code L) a)
    (cb : Circuit (code L) b) (la : Sub a h) (lb : Sub b h)
    (e : E) (p : a e = true) (q : b e = true) : a = b := by
  let x : Bits E := fun f => a f && b f
  have s : Sub x a := fun _ t => (Bool.and_eq_true _ _ |>.mp t).1
  have t : Sub x b := fun _ k => (Bool.and_eq_true _ _ |>.mp k).2
  have z : x ≠ zeroB := fun k => by have := congrFun k e; simp [x,p,q,zeroB] at this
  have k : Closed L h x := by
    intro v i j y u
    exact Bool.and_eq_true _ _ |>.mpr ⟨(closed_iff ev la).mpr ca.1 v i j (s _ y) u,
      (closed_iff ev lb).mpr cb.1 v i j (t _ y) u⟩
  have ex := (closed_iff ev (s.trans la)).mp k
  exact (ca.2.2 x ex s z).symm.trans (cb.2.2 x ex t z)
end FiveCDC.Graph
