-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Extend
import Fullerene.Base
namespace Fullerene
set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {p q n L : Nat} {u v : Word}

theorem long52 (hn : 2 ≤ n) : Joined (Sec 5 n 2) 14 := by
  apply extend (r := ⟨17,1⟩) (d := 1) (by decide) (by decide) _ _ _ base52 hn
  · apply diamond_of; decide +kernel
  · apply dock_of; decide +kernel
  · apply covers_of (by decide); decide +kernel

theorem long54 (hn : 1 ≤ n) : Joined (Sec 5 n 4) 8 := by
  apply extend (r := ⟨23,5⟩) (d := 0) (by decide) (by decide) _ _ _ base54 hn
  · apply diamond_of; decide +kernel
  · apply dock_of; decide +kernel
  · apply covers_of (by decide); decide +kernel

theorem long62 (hn : 3 ≤ n) : Joined (Sec 6 n 2) 18 := by
  apply extend (r := ⟨33,1⟩) (d := 2) (by decide) (by decide) _ _ _ base62 hn
  · apply diamond_of; decide +kernel
  · apply dock_of; decide +kernel
  · apply covers_of (by decide); decide +kernel

theorem long64 (hn : 2 ≤ n) : Joined (Sec 6 n 4) 12 := by
  apply extend (r := ⟨39,5⟩) (d := 1) (by decide) (by decide) _ _ _ base64 hn
  · apply diamond_of; decide +kernel
  · apply dock_of; decide +kernel
  · apply covers_of (by decide); decide +kernel

theorem only_zero (hp : Width p) (h : Pref p n u) (hz : pc (node u) = 0) :
    u = List.replicate (n+1) (idle 0) := by
  have a : (caps p).all (fun x => pc x.d != 0 || x == idle 0) = true := by
    rcases hp with rfl|rfl <;> decide +kernel
  have b : (next p 0).all (fun x => x == idle 0) = true := by
    rcases hp with rfl|rfl <;> decide +kernel
  induction h with
  | top he =>
    have r := List.all_eq_true.mp a _ he
    simp only [node] at hz
    simp [hz] at r
    rw [r]; rfl
  | add hw he ih =>
    have t := (next_spec hp (hw.bound hp) he).2.1.symm.trans hz
    specialize ih t
    rw [(ones_zero _ _).mp t] at he
    rw [eq_of_beq (List.all_eq_true.mp b _ he),ih]
    simp only [List.replicate_succ]

theorem saturated (hp : Width p) (h : Sec p n 0 u) :
    u = foot (idle 0) :: List.replicate (n+1) (idle 0) := by
  obtain ⟨⟨e,w,rfl,hw,he,eq⟩,hq⟩ := h
  have a : (caps p).all (fun x => pc x.d != 0 || x == idle 0) = true := by
    rcases hp with rfl|rfl <;> decide +kernel
  have r := List.all_eq_true.mp a _ he
  change pc (node w) = 0 at hq
  simp [eq,hq] at r
  rw [r,only_zero hp hw hq]

theorem singleton (hp : Width p) : Joined (Sec p n 0) 0 := by
  intro x y hx hy
  have eq := (saturated hp hx).trans (saturated hp hy).symm
  subst y
  exact .refl hx

theorem full_mask {a : Nat} (h : a ∈ states 6 6) : a = 63 := by
  have t : (states 6 6).all (· == 63) = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp t _ h)

theorem full_prefix (n : Nat) : Joined (Fibre 6 n 63) 12 := by
  have hp : Width 6 := by decide
  induction n with
  | zero =>
    intro x y hx hy
    obtain ⟨hx,ex⟩ := hx
    obtain ⟨hy,ey⟩ := hy
    have d : (caps 6).all (fun a => (caps 6).all fun b => cost a b ≤ 12) = true :=
      by decide +kernel
    cases hx with
    | top ha =>
      cases hy with
      | top hb =>
        apply Chain.hop ⟨.top ha,ex⟩ ⟨.top hb,ey⟩
        simpa [dist] using List.all_eq_true.mp (List.all_eq_true.mp d _ ha) _ hb
  | succ n ih =>
    intro x y hx hy
    obtain ⟨hx,ex⟩ := hx
    obtain ⟨hy,ey⟩ := hy
    cases hx with
    | @add _ w a hw ha =>
      cases hy with
      | @add _ z b hz hb =>
        have pre {v : Word} {e : Tile} (hv : Pref 6 n v) (he : e ∈ next 6 (node v))
            (eq : e.d = 63) : node v = 63 := by
          have r := (next_spec hp (hv.bound hp) he).2.1
          rw [eq] at r
          exact full_mask (mem_states.mpr ⟨hv.bound hp,r.symm.trans (by decide)⟩)
        have ew := pre hw ha ex
        have ez := pre hz hb ey
        rw [ew] at ha
        rw [ez] at hb
        have d : (next 6 63).all (fun r => (next 6 63).all fun t => cost r t ≤ 12) = true :=
          by decide +kernel
        refine .trans (lift_fibre ha ex (ih ⟨hw,ew⟩ ⟨hz,ez⟩))
          (.hop ⟨.add hz (by rwa [ez]),ex⟩ ⟨.add hz (by rwa [ez]),ey⟩ ?_)
        simpa [dist] using List.all_eq_true.mp (List.all_eq_true.mp d _ ha) _ hb

theorem horizontal : Joined (Sec 6 n 6) 12 := by
  intro x y hx hy
  obtain ⟨⟨e,w,rfl,hw,he,ew⟩,qw⟩ := hx
  obtain ⟨⟨f,z,rfl,hz,hf,ez⟩,qz⟩ := hy
  have a : e ∈ ports 6 6 := mem_ports.mpr ⟨he,by rw [ew]; exact qw⟩
  have b : f ∈ ports 6 6 := mem_ports.mpr ⟨hf,by rw [ez]; exact qz⟩
  have te := full_mask (port_state (by decide) a)
  have tf := full_mask (port_state (by decide) b)
  have eq := te.trans tf.symm
  have r : Chain (Fibre 6 n e.d) 12 w z := by
    rw [te]
    exact full_prefix _ ⟨hw,ew.symm.trans te⟩ ⟨hz,ez.symm.trans tf⟩
  have d : (ports 6 6).all (fun i => (ports 6 6).all fun j => cost (foot i) (foot j) ≤ 12) = true :=
    by decide +kernel
  refine .trans (same_end a r)
    (.hop (finish a ⟨hz,ez.symm.trans eq.symm⟩) (finish b ⟨hz,ez.symm⟩) ?_)
  simpa [dist] using List.all_eq_true.mp (List.all_eq_true.mp d _ a) _ b

def limit (p n q : Nat) : Nat :=
  if q = 0 then 0 else
  if p = 5 then (if q = 2 ∧ 3 ≤ n then 14 else 8)
  else if q = 2 then (if 4 ≤ n then 18 else 8) else 12

def Admissible (p q : Nat) :=
  (p = 5 ∧ (q = 0 ∨ q = 2 ∨ q = 4)) ∨ (p = 6 ∧ (q = 0 ∨ q = 2 ∨ q = 4 ∨ q = 6))

theorem sector_joined (h : Admissible p q) (hn : 1 ≤ n) :
    Joined (Sec p n q) (limit p n q) := by
  rcases h with ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl|rfl⟩
  · exact singleton (by decide)
  · by_cases t : 3 ≤ n
    · simpa [limit,t] using long52 (n := n) (by omega)
    · have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl|rfl
      · exact small52_1
      · exact small52_2
  · simpa [limit] using long54 hn
  · exact singleton (by decide)
  · by_cases t : 4 ≤ n
    · simpa [limit,t] using long62 (n := n) (by omega)
    · have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl|rfl|rfl
      · exact small62_1
      · exact small62_2
      · exact small62_3
  · by_cases t : n = 1
    · subst n; exact small64_1
    · simpa [limit] using long64 (n := n) (by omega)
  · exact horizontal

theorem sector_upper (h : Admissible p q) (hn : 1 ≤ n) :
    Connected (PM p n) (Sec p n q) (limit p n q) := by
  have hp : Width p := by unfold Width; unfold Admissible at h; omega
  have small : limit p n q < 8*(n+1) := by unfold limit; split <;> first | omega | (split <;> first | omega | (split <;> first | omega | (split <;> omega)))
  exact fun _ _ x y => induced_walk hp small (sector_joined h hn x y)

end Fullerene
