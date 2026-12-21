-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Trees
namespace Fullerene
variable {p q n a L : Nat} {u v : Word} {e : Tile}

def Covers (p n q : Nat) := ∀ a ∈ states p q, ∃ u, Fibre p n a u

def coversB (p n q : Nat) :=
  (states p q).all fun a => (prefixes p q n).any fun u => node u == a

theorem covers_of (hp : Width p) (h : coversB p n q = true) : Covers p n q := by
  intro a ha
  obtain ⟨u,hu,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a ha)
  exact ⟨u,((mem_prefixes hp).mp hu).1,eq_of_beq eq⟩

theorem Covers.more (hp : Width p) (h : Covers p n q) : Covers p (n+1) q := by
  intro a ha
  obtain ⟨u,hu,eq⟩ := h _ ha
  exact ⟨idle (node u)::u,.add hu (idle_mem hp (hu.bound hp)),eq⟩

theorem lift_fibre {b : Nat} (he : e ∈ next p a) (hd : e.d = b)
    (h : Chain (Fibre p n a) L u v) :
    Chain (Fibre p (n+1) b) L (e::u) (e::v) := by
  refine h.map (e :: ·) ?_ ?_
  · rintro x ⟨hx,eq⟩
    exact ⟨.add hx (by rw [eq]; exact he),hd⟩
  · intro x y; simp [dist]

/-- Split a nonstationary row into two rows of the same total displacement.
    The final row uses a strictly smaller left-edge mask. -/
def diamondB (p q : Nat) :=
  (states p q).all fun b => (next p b).all fun z =>
    z == idle b || (next p b).any fun x => (next p x.d).any fun y =>
      y.d == z.d && y.h % 64 < z.h % 64 && cost (idle b) x + cost z y ≤ 6

def Diamond (p q : Nat) :=
  ∀ b ∈ states p q, ∀ z ∈ next p b, z = idle b ∨
    ∃ x ∈ next p b, ∃ y ∈ next p x.d, y.d = z.d ∧ y.h % 64 < z.h % 64 ∧
    cost (idle b) x + cost z y ≤ 6

theorem diamond_of (h : diamondB p q = true) : Diamond p q := by
  simpa only [diamondB,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc,Diamond] using h

theorem normalize (hp : Width p) (hl : 6 ≤ L) (diamond : Diamond p q)
    (prev : Covers p n q) (inside : uniform p (n+1) q L)
    (ha : a ∈ states p q) (hu : Pref p (n+1) u) (he : e ∈ next p (node u))
    (hd : e.d = a) :
    ∃ v, Fibre p (n+1) a v ∧
      Chain (Fibre p (n+2) a) L (e::u) (idle a::v) := by
  have key : ∀ k, ∀ w, Pref p (n+1) w → ∀ t ∈ next p (node w),
      t.d = a → t.h % 64 ≤ k → ∃ v, Fibre p (n+1) a v ∧
      Chain (Fibre p (n+2) a) L (t::w) (idle a::v) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro w hw t ht et lt
      have hqt := (next_spec hp (hw.bound hp) ht).2.1
      have hs : node w ∈ states p q :=
        mem_states.mpr ⟨hw.bound hp,hqt.symm.trans (et ▸ (mem_states.mp ha).2)⟩
      rcases diamond _ hs t ht with rfl|⟨x,hx,y,hy,ey,sm,cheap⟩
      · change node w = a at et
        refine ⟨w,⟨hw,et⟩,?_⟩
        rw [← et]; exact .refl ⟨.add hw ht,rfl⟩
      · obtain ⟨b,hb,eb⟩ := prev _ hs
        have h₁ : Fibre p (n+1) (node w) (idle (node w)::b) :=
          ⟨.add hb (by rw [eb]; exact idle_mem hp (hw.bound hp)),rfl⟩
        have h₂ : Pref p (n+1) (x::b) := .add hb (by rw [eb]; exact hx)
        obtain ⟨v,hv,link⟩ := ih (y.h%64) (by omega) _ h₂ y hy (ey.trans et) (Nat.le_refl _)
        refine ⟨v,hv,.trans (lift_fibre ht et (inside _ hs ⟨hw,rfl⟩ h₁))
          (.trans (.hop ?_ ?_ ?_) link)⟩
        · exact ⟨.add h₁.1 ht,et⟩
        · exact ⟨.add h₂ hy,ey.trans et⟩
        · simp only [dist,dist_self]; omega
  exact key _ u hu e he hd (Nat.le_refl _)

theorem uniform_step (hp : Width p) (hl : 6 ≤ L) (diamond : Diamond p q)
    (prev : Covers p n q) (inside : uniform p (n+1) q L) :
    uniform p (n+2) q L := by
  intro b hb s t hs ht
  obtain ⟨hs,es⟩ := hs
  obtain ⟨ht,et⟩ := ht
  cases hs with
  | add xs xe =>
    cases ht with
    | add ys ye =>
      obtain ⟨v,hv,c⟩ := normalize hp hl diamond prev inside hb xs xe es
      obtain ⟨w,hw,d⟩ := normalize hp hl diamond prev inside hb ys ye et
      exact .trans c (.trans (lift_fibre (idle_mem hp (mem_states.mp hb).1) rfl
        (inside _ hb hv hw)) d.symm)

def dockB (p q : Nat) (root : Tile) :=
  (ports p q).all fun e =>
    e == root || (ports p q).any fun f =>
      f.h < e.h && (states p q).any fun a =>
        (next p a).any fun x => x.d == e.d &&
          (next p a).any fun y =>
            y.d == f.d && cost (foot e) (foot f) + cost x y ≤ 8

def Dock (p q : Nat) (root : Tile) :=
  ∀ e ∈ ports p q, e = root ∨ ∃ f ∈ ports p q, f.h < e.h ∧
    ∃ a ∈ states p q, ∃ x ∈ next p a, x.d = e.d ∧
      ∃ y ∈ next p a, y.d = f.d ∧ cost (foot e) (foot f) + cost x y ≤ 8

theorem dock_of {r} (h : dockB p q r = true) : Dock p q r := by
  simpa only [dockB,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Dock] using h

theorem port_state (hp : Width p) (he : e ∈ ports p q) : e.d ∈ states p q :=
  mem_states.mpr ⟨(cap_spec hp (mem_ports.mp he).1).1,(mem_ports.mp he).2⟩

theorem finish (he : e ∈ ports p q) (hu : Fibre p n e.d u) :
    Sec p n q (foot e :: u) :=
  ⟨⟨e,u,rfl,hu.1,(mem_ports.mp he).1,hu.2.symm⟩,
    (congrArg pc hu.2).trans (mem_ports.mp he).2⟩

theorem same_end (he : e ∈ ports p q) (h : Chain (Fibre p n e.d) L u v) :
    Chain (Sec p n q) L (foot e::u) (foot e::v) :=
  h.map (foot e :: ·) (fun _ => finish he) (by intros; simp [dist])

theorem to_root {r} (hp : Width p) (hl : 8 ≤ L) (d : Dock p q r)
    (prev : Covers p n q) (inside : uniform p (n+1) q L)
    (hs : Sec p (n+1) q u) :
    ∃ v, r ∈ ports p q ∧ Fibre p (n+1) r.d v ∧ Chain (Sec p (n+1) q) L u (foot r::v) := by
  have key : ∀ k, ∀ e ∈ ports p q, e.h ≤ k → ∀ w, Fibre p (n+1) e.d w →
      ∃ v, r ∈ ports p q ∧ Fibre p (n+1) r.d v ∧
        Chain (Sec p (n+1) q) L (foot e::w) (foot r::v) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro t ht lt w hw
      rcases d _ ht with rfl|⟨f,hf,sm,a,ha,x,hx,ex,y,hy,ey,cheap⟩
      · exact ⟨w,ht,hw,.refl (finish ht hw)⟩
      obtain ⟨b,hb,eb⟩ := prev a ha
      have h₁ : Fibre p (n+1) t.d (x::b) := ⟨.add hb (by rwa [eb]),ex⟩
      have h₂ : Fibre p (n+1) f.d (y::b) := ⟨.add hb (by rwa [eb]),ey⟩
      obtain ⟨v,hr,hv,c⟩ := ih f.h (by omega) f hf (Nat.le_refl _) _ h₂
      refine ⟨v,hr,hv,.trans (same_end ht (inside _ (port_state hp ht) hw h₁))
        (.trans (.hop (finish ht h₁) (finish hf h₂) ?_) c)⟩
      simp only [dist,dist_self]
      omega
  obtain ⟨⟨t,w,rfl,hw,ht,eq⟩,hq⟩ := hs
  change pc (node w) = q at hq
  exact key _ t (mem_ports.mpr ⟨ht,by rw [eq,hq]⟩) (Nat.le_refl _) w ⟨hw,eq.symm⟩

theorem extend {d : Nat} {r : Tile} (hp : Width p) (hl : 8 ≤ L) (diamond : Diamond p q)
    (dock : Dock p q r) (cover : Covers p d q) (base : uniform p (d+1) q L)
    (hn : d+1 ≤ n) : Joined (Sec p n q) L := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [Nat.add_right_comm d 1 t]
  have pair : Covers p (d+t) q ∧ uniform p (d+t+1) q L := by
    induction t with
    | zero => exact ⟨cover,base⟩
    | succ t ih => exact ⟨ih.1.more hp,uniform_step hp (by omega) diamond ih.1 ih.2⟩
  intro x y hx hy
  obtain ⟨u,hr,hu,c⟩ := to_root hp hl dock pair.1 pair.2 hx
  obtain ⟨v,_,hv,e⟩ := to_root hp hl dock pair.1 pair.2 hy
  exact .trans c (.trans (same_end hr (pair.2 _ (port_state hp hr) hu hv)) e.symm)

end Fullerene
