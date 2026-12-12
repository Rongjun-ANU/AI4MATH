-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Support
namespace Fullerene

/-- Paths formulated directly with degree-one incidence selections and
    the connected-support definition of a cycle. F restricts the vertices. -/
inductive Route (p n : Nat) (F : Word → Prop) (L : Nat) : Word → Word → Prop where
  | stay {x} : Perfect p n x → F x → Route p n F L x x
  | step {x y} : Perfect p n x → F x → Perfect p n y → F y →
        Cycle p n x y → dist x y ≤ L → Route p n F L x y
  | trans {x y z} : Route p n F L x y → Route p n F L y z → Route p n F L x z

def Reconfig (p n : Nat) (F : Word → Prop) (L : Nat) :=
  ∀ ⦃x y⦄, Perfect p n x → F x → Perfect p n y → F y → Route p n F L x y

def Threshold (p n : Nat) (F : Word → Prop) (L : Nat) :=
  (∃ x, Perfect p n x ∧ F x) ∧ Reconfig p n F L ∧ (L = 0 ∨ (4 ≤ L ∧ L % 2 = 0)) ∧
    ∀ m, Reconfig p n F m → L ≤ m

variable {p n k q L : Nat} {x y : Word} {F S : Word → Prop}

theorem route_iff (hp : Width p) (hs : ∀ w, S w ↔ PM p n w ∧ F w) :
    Route p n F L x y ↔ Walk (PM p n) S L x y := by
  constructor
  · intro h
    induction h with
    | stay hx fx => exact .stay ((hs _).mpr ⟨(perfect_iff hp).mp hx,fx⟩)
    | step hx fx hy fy cy d =>
      have u := (perfect_iff hp).mp hx
      have v := (perfect_iff hp).mp hy
      exact .flip ((hs _).mpr ⟨u,fx⟩) ((hs _).mpr ⟨v,fy⟩) ((single_iff hp u v).mp cy) d
    | trans _ _ a b => exact .join a b
  · intro h
    induction h with
    | stay hx =>
      have f := (hs _).mp hx
      exact .stay ((perfect_iff hp).mpr f.1) f.2
    | flip hx hy cy d =>
      obtain ⟨u,a⟩ := (hs _).mp hx
      obtain ⟨v,b⟩ := (hs _).mp hy
      exact .step ((perfect_iff hp).mpr u) a ((perfect_iff hp).mpr v) b
        ((single_iff hp u v).mpr cy) d
    | join _ _ a b => exact .trans a b

theorem transfer (hp : Width p) (hs : ∀ w, S w ↔ PM p n w ∧ F w)
    (he : Exact (PM p n) S L) : Threshold p n F L := by
  have eq (m : Nat) : Reconfig p n F m ↔ Connected (PM p n) S m := by
    constructor
    · intro h u v hu hv
      obtain ⟨x,a⟩ := (hs _).mp hu
      obtain ⟨y,b⟩ := (hs _).mp hv
      exact (route_iff hp hs).mp (h ((perfect_iff hp).mpr x) a ((perfect_iff hp).mpr y) b)
    · intro h u v hu a hv b
      exact (route_iff hp hs).mpr (h ((hs _).mpr ⟨(perfect_iff hp).mp hu,a⟩)
        ((hs _).mpr ⟨(perfect_iff hp).mp hv,b⟩))
  obtain ⟨⟨x,hx⟩,a,b,d⟩ := he
  have hw := (hs _).mp hx
  exact ⟨⟨x,(perfect_iff hp).mpr hw.1,hw.2⟩,(eq _).mpr a,b,fun m c => d m ((eq m).mp c)⟩

def flux (p : Nat) (w : Word) := p - holes w

theorem flux_values (hp : Width p) (h : PM p n x) : holes x ≤ p := by
  have a := admissible_of hp h
  unfold Admissible at a; omega

theorem global_theorem (hp : Width p) (hk : 2 ≤ k) :
    Threshold p (k-1) (fun _ => True) (if p = 5 then 4*k else max 12 (4*k)) := by
  have t := global_exact (n := k-1) hp (by omega)
  unfold globalLimit at t
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at t
  exact transfer hp (by intro w; simp) t

theorem sector_theorem (hq : Admissible p q) (hk : 2 ≤ k) :
    Threshold p (k-1) (fun w => flux p w = p-q) (limit p (k-1) q) := by
  refine transfer hq.width ?_ (intra_exact hq (by omega : 1 ≤ k-1))
  intro w
  simp only [Sec,flux]
  apply and_congr_right
  intro h
  have b := flux_values hq.width h
  unfold Admissible at hq
  omega

theorem crossing_theorem (hp : Width p) (hk : 2 ≤ k) :
    (∃ u v, Perfect p (k-1) u ∧ Perfect p (k-1) v ∧ flux p u ≠ flux p v ∧
      Cycle p (k-1) u v ∧ dist u v ≤ L) ↔ 4*k ≤ L := by
  have eq : 4*k ≤ L ↔ Cross p (k-1) L := by
    rw [cross_exact hp,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [eq]
  constructor
  · rintro ⟨a,b,ha,hb,ne,c,d⟩
    have u := (perfect_iff hp).mp ha
    have v := (perfect_iff hp).mp hb
    exact ⟨a,b,u,v,fun h => ne (congrArg (p - ·) h),(single_iff hp u v).mp c,d⟩
  · rintro ⟨a,b,u,v,ne,c,d⟩
    have A := flux_values hp u
    have B := flux_values hp v
    exact ⟨a,b,(perfect_iff hp).mpr u,(perfect_iff hp).mpr v,by unfold flux; omega,
      (single_iff hp u v).mpr c,d⟩

theorem threshold_unique {M : Nat} (a : Threshold p n F L)
    (b : Threshold p n F M) : L = M :=
  Nat.le_antisymm (a.2.2.2 _ b.2.1) (b.2.2.2 _ a.2.1)

theorem zero_iff (hk : 2 ≤ k) (hq : Admissible p q) :
    Threshold p (k-1) (fun w => flux p w = p-q) 0 ↔ q = 0 := by
  have t := sector_theorem hq hk
  constructor
  · intro h
    have e := threshold_unique h t
    unfold limit at e
    repeat' first | split at e | omega
  · intro h
    simpa [limit,h] using t

end Fullerene
