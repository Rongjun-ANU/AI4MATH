-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Frozen

namespace FiveCDC
abbrev Port := Fin 3
abbrev Up (E : Type) := E ⊕ Port
variable {E : Type} {G : Code E} {p : Port → E}

def Star (G : Code E) (p : Port → E) :=
  ∀ x, G.even x → (x (p 0) ^^ x (p 1) ^^ x (p 2)) = false

def down (x : Bits (Up E)) : Bits E := fun e => x (.inl e)
def patch (p : Port → E) (x : Bits E) (t : Bool) : Bits (Up E)
  | .inl e => x e
  | .inr a => x (p a) ^^ t

-- The internal edge opposite port a differs from the incident old bit by
-- a constant. This is the solution of all three vertex equations.
def expand (G : Code E) (p : Port → E) : Code (Up E) where
  even x := G.even (down x) ∧ ∃ t, ∀ a, x (.inr a) = (down x (p a) ^^ t)
  nil := ⟨G.nil,false,fun _ => rfl⟩
  plus := by
    rintro x y ⟨hx,b,hb⟩ ⟨hy,d,hd⟩
    refine ⟨G.plus hx hy,b ^^ d, fun a => ?_⟩
    change (x (.inr a) ^^ y (.inr a)) = ((down x (p a) ^^ down y (p a)) ^^ (b ^^ d))
    rw [hb,hd]
    simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

def touches (p : Port → E) (x : Bits E) := x (p 0) || x (p 1) || x (p 2)
def piece (p : Port → E) (H : Bits (Up E)) (c : Bits E) : Bits (Up E)
  | .inl e => c e
  | .inr a => touches p c && H (.inr a)
def triangle : Bits (Up E)
  | .inl _ => false
  | .inr _ => true

variable {x y H : Bits (Up E)} {c : Bits E}

theorem down_sub (h : Sub x H) : Sub (down x) (down H) := fun e => h (.inl e)

theorem down_empty (h : (expand G p).even x) (z : down x = zeroB) (n : x ≠ zeroB) :
    x = triangle := by
  obtain ⟨_,b,hb⟩ := h
  cases b
  · exfalso; apply n; funext a
    cases a with
    | inl e => exact congrFun z e
    | inr i => simp [hb,z,zeroB]
  · funext a
    cases a with
    | inl e => exact congrFun z e
    | inr i => simp [hb,z,zeroB,triangle]

theorem triangle_circuit (G : Code E) (p : Port → E) : Circuit (expand G p) triangle := by
  refine ⟨⟨G.nil,true,fun _ => rfl⟩,fun h => ?_, fun y ey sy ny => down_empty ey ?_ ny⟩
  · exact Bool.noConfusion (congrFun h (.inr 0))
  · funext e; exact Bool.eq_false_iff.mpr fun h => Bool.noConfusion (sy (.inl e) h)

private theorem match3 : ∀ a b c d e f : Bool,
    (a ^^ b ^^ c) = false → (d ^^ e ^^ f) = false →
    (a = true → d = true) → (b = true → e = true) → (c = true → f = true) →
    (a || b || c) = true → a = d ∧ b = e ∧ c = f := by decide

theorem same_ports (s : Star G p) {a b : Bits E} (ea : G.even a) (eb : G.even b)
    (h : Sub a b) (t : touches p a = true) : ∀ i, a (p i) = b (p i) := by
  obtain ⟨r,u,v⟩ := match3 _ _ _ _ _ _ (s _ ea) (s _ eb) (h _) (h _) (h _) t
  intro i; fin_cases i
  · exact r
  · exact u
  · exact v

theorem piece_even (s : Star G p) (h : (expand G p).even H)
    (ec : G.even c) (sub : Sub c (down H)) : (expand G p).even (piece p H c) := by
  obtain ⟨e,b,hb⟩ := h
  refine ⟨ec,?_⟩
  cases ht : touches p c
  · have z : ∀ i, c (p i) = false := by
      simp only [touches, Bool.or_eq_false_iff] at ht
      intro i; fin_cases i
      · exact ht.1.1
      · exact ht.1.2
      · exact ht.2
    exact ⟨false,fun a => by change (touches p c && H (.inr a)) = (c (p a) ^^ false); rw [z,ht]; rfl⟩
  · exact ⟨b,fun a => by
      change (touches p c && H (.inr a)) = (c (p a) ^^ b)
      rw [ht,Bool.true_and,hb,same_ports s ec e sub ht]⟩

theorem piece_sub (p : Port → E) (h : Sub c (down H)) : Sub (piece p H c) H := by
  rintro (e|a)
  · exact h e
  · intro he; exact (Bool.and_eq_true _ _ |>.mp he).2

theorem piece_nonzero (p : Port → E) (H : Bits (Up E)) (n : c ≠ zeroB) :
    piece p H c ≠ zeroB := fun e => n (congrArg down e)

private theorem equal_bit : ∀ a b c d f : Bool, (a ^^ b ^^ c) = false →
    (a || b || c) = true →
    ((a ^^ d) = true → (a ^^ f) = true) →
    ((b ^^ d) = true → (b ^^ f) = true) →
    ((c ^^ d) = true → (c ^^ f) = true) → d = f := by decide

theorem agrees_inside (s : Star G p) (h : (expand G p).even H)
    (e : (expand G p).even x) (sub : Sub x H) (t : touches p (down x) = true) :
    ∀ a, x (.inr a) = H (.inr a) := by
  obtain ⟨eh,b,hb⟩ := h
  obtain ⟨ex,d,hd⟩ := e
  have hp := same_ports s ex eh (down_sub sub) t
  have hi (i : Port) : (down x (p i) ^^ d) = true → (down x (p i) ^^ b) = true := by
    rw [← hd, hp, ← hb]; exact sub _
  have eq := equal_bit _ _ _ _ _ (s _ ex) t (hi 0) (hi 1) (hi 2)
  intro a; rw [hd,hb,eq,hp]

theorem internal_not_full (s : Star G p) (h : (expand G p).even H)
    (ec : G.even c) (sub : Sub c (down H)) : ¬ Sub triangle (piece p H c) := by
  intro hf
  have k (i : Port) := Bool.and_eq_true _ _ |>.mp (show (touches p c && H (.inr i)) = true
    from hf (.inr i) rfl)
  have ht := (k 0).1
  have hp := same_ports s ec h.1 sub ht
  obtain ⟨eh,b,hb⟩ := h
  have r (i : Port) : (c (p i) ^^ b) = true := by rw [hp,← hb]; exact (k i).2
  exact (show ∀ a b c d : Bool, (a ^^ b ^^ c) = false → (a || b || c) = true →
      (a ^^ d) = true → (b ^^ d) = true → (c ^^ d) = true → False by decide)
    _ _ _ _ (s _ ec) ht (r 0) (r 1) (r 2)

theorem lift_circuit (s : Star G p) (h : (expand G p).even H)
    (k : Circuit G c) (sub : Sub c (down H)) : Circuit (expand G p) (piece p H c) := by
  have ec := piece_even s h k.1 sub
  refine ⟨ec,piece_nonzero p H k.2.1,?_⟩
  intro y ey sy ny
  have nz : down y ≠ zeroB := fun z =>
    internal_not_full s h k.1 sub ((down_empty ey z ny) ▸ sy)
  have eq := k.2.2 (down y) ey.1 (down_sub sy) nz
  funext a
  cases a with
  | inl e => exact congrFun eq e
  | inr i =>
    cases ht : touches p c
    · have hf : piece p H c (.inr i) = false := by simp [piece,ht]
      rw [hf]; exact Bool.eq_false_iff.mpr fun hy => Bool.noConfusion ((sy (.inr i) hy).symm.trans hf)
    · exact agrees_inside s ec ey sy (eq.symm ▸ ht) i

theorem project_circuit (s : Star G p) (k : Circuit (expand G p) x) :
    x = triangle ∨ Circuit G (down x) := by
  by_cases z : down x = zeroB
  · exact .inl (down_empty k.1 z k.2.1)
  refine .inr ⟨k.1.1,z,fun y ey sy ny => ?_⟩
  have eq := k.2.2 (piece p x y) (piece_even s k.1 ey sy) (piece_sub p sy) (piece_nonzero p x ny)
  exact congrArg down eq

end FiveCDC
