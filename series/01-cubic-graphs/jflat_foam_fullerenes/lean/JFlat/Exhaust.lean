/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Facets

namespace JFlat.Disk.Exhaust

/-- Colors outside the active edge set are immaterial. -/
def Tait (w : Web) (f : Nat → Nat) : Prop :=
  ∀ v ∈ w, let a := f v.1; let b := f v.2.1; let c := f v.2.2
    a < 3 ∧ b < 3 ∧ c < 3 ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c

def readAt (v : Vertex) (f : Nat → Nat) : Vertex := (f v.1,f v.2.1,f v.2.2)

theorem local_iff (w : Web) (f : Nat → Nat) :
    Tait w f ↔ ∀ v ∈ w, readAt v f ∈ permutations3 := by
  unfold Tait
  apply forall_congr'
  intro v
  apply forall_congr'
  intro _
  simp only [permutations3,readAt,List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
  grind

abbrev Partial := List (Nat × Nat)
def matchesAll (p : Partial) (f : Nat → Nat) := ∀ e k, p.lookup e = some k → f e = k
def fits (p : Partial) (e k : Nat) := (p.lookup e).all (· == k)
def put (p : Partial) (v u : Vertex) : Partial :=
  (v.1,u.1)::(v.2.1,u.2.1)::(v.2.2,u.2.2)::p

theorem insert_match {p : Partial} {f : Nat → Nat}
    (h : matchesAll p f) (a : Nat) : matchesAll ((a,f a)::p) f := by
  intro e k he
  by_cases eq : e = a
  · subst e
    simpa using he
  · exact h e k (by simpa only [List.lookup_cons,show (e == a) = false from by simp [eq]] using he)

theorem keep {p : Partial} {f : Nat → Nat} (h : matchesAll p f) (a : Nat) :
    fits p a (f a) = true := by
  unfold fits
  cases u : p.lookup a with
  | none => rfl
  | some k => simp [h a k u]

/-- Exhaust all six local permutations. A failed branch has a conflict
with an assigned edge. At each leaf all active labels must be assigned
and the resulting key must occur in the target list. -/
def walk (es : List Nat) (keys : List (List Nat)) : Web → Partial → Bool
  | [], p => (es.all fun e => (p.lookup e).isSome) &&
      keys.contains (es.map fun e => (p.lookup e).getD 3)
  | v::vs, p => permutations3.all fun u =>
    if fits p v.1 u.1 && fits p v.2.1 u.2.1 && fits p v.2.2 u.2.2 then
      walk es keys vs (put p v u)
    else true

theorem walk_complete {es : List Nat} {keys : List (List Nat)} {w vs : Web}
    {p : Partial} {f : Nat → Nat} (t : Tait w f) (sub : ∀ v ∈ vs, v ∈ w)
    (h : matchesAll p f) (pass : walk es keys vs p = true) : es.map f ∈ keys := by
  induction vs generalizing p with
  | nil =>
    have a := Bool.and_eq_true_iff.mp pass
    have eq : es.map f = es.map (fun e => (p.lookup e).getD 3) := by
      apply List.map_congr_left
      intro e he
      have hit := List.all_eq_true.mp a.1 e he
      cases k : p.lookup e with
      | none => simp [k] at hit
      | some x => simp [h e x k]
    rw [eq]
    exact List.contains_iff_mem.mp a.2
  | cons v vs ih =>
    have g := (local_iff w f).mp t v (sub v (List.mem_cons_self ..))
    rw [walk] at pass
    have b := List.all_eq_true.mp pass _ g
    simp only [readAt,keep h,Bool.and_self,ite_true] at b
    exact ih (fun a ha => sub a (List.mem_cons_of_mem _ ha))
      (insert_match (insert_match (insert_match h _) _) _) b

def key (w : Web) (c : Paint) := (edges w).map (hue c)

def verify (w : Web) (cs : List Paint) : Bool :=
  let order := visitOrder w
  let keys := cs.map (key w)
  (order.all fun v => w.contains v) &&
  (cs.all fun c => w.all (proper c)) &&
  decide keys.Nodup && walk (edges w) keys order []

structure Exact (w : Web) (cs : List Paint) : Prop where
  sound : ∀ c ∈ cs, Tait w (hue c)
  distinct : (cs.map (key w)).Nodup
  complete : ∀ f, Tait w f → ∃ c ∈ cs, ∀ e ∈ edges w, hue c e = f e

theorem verify_sound {w : Web} {cs : List Paint} (ok : verify w cs = true) :
    Exact w cs := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨sub,valid⟩,nd⟩,walked⟩ := ok
  refine ⟨?_,nd,?_⟩
  · intro c hc
    rw [local_iff]
    intro v hv
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp valid _ hc) v hv)
  · intro f t
    have a := walk_complete t (fun v h => List.contains_iff_mem.mp
      (List.all_eq_true.mp sub v h)) (by intro e k h; simp at h) walked
    obtain ⟨c,hc,e⟩ := List.mem_map.mp a
    exact ⟨c,hc,List.map_inj_left.mp e⟩

def verified : Bool := marked.all fun z => verify z.1 (enumerate z.1).toList

theorem exhaust_replay : verified = true := by native_decide

theorem all_eight {w : Web} {b : Bool} (hw : (w,b) ∈ marked) :
    Exact w (enumerate w).toList :=
  verify_sound (List.all_eq_true.mp exhaust_replay _ hw)

/-- Quantified over arbitrary Tait colorings, independently of how the
initial enumerator proposed its list. -/
theorem all_extensions {w : Web} {b : Bool} (hw : (w,b) ∈ marked)
    (f : Nat → Nat) (t : Tait w f) :
    ∃ c ∈ (enumerate w).toList, (∀ e ∈ edges w, hue c e = f e) ∧
      ∀ p ∈ paths w b, ((signature p c).isSome = true ↔
        ∃ g, Agrees w p c g ∧ ∀ h, Agrees w p c h → h = g) := by
  obtain ⟨c,hc,eq⟩ := (all_eight hw).complete _ t
  exact ⟨c,hc,eq,fun _ hp => marked_coloring hw hp hc⟩

end JFlat.Disk.Exhaust
