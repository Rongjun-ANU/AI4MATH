-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Sign
namespace Fullerene.Sign
set_option maxHeartbeats 0
set_option maxRecDepth 8192
variable {p q a n : Nat} {u v : Word} {e : Tile}

theorem idle_zero (a : Nat) : oddEdge (idle a) = false := by
  simp [oddEdge,idle,Nat.mul_mod]

theorem more (hp : Width p) (h : CoversBoth p n q) : CoversBoth p (n+1) q := by
  intro b hb s
  obtain ⟨x,⟨hx,eq⟩,rfl⟩ := h b hb s
  exact ⟨idle b::x,⟨.add hx (by rw [eq]; exact idle_mem hp (mem_states.mp hb).1),rfl⟩,
    by simp [seam,idle_zero]⟩

def splitB (p q : Nat) :=
  (states p q).all fun b => (next p b).all fun z =>
    z == idle b || (next p b).any fun x => (next p x.d).any fun y =>
      y.d == z.d && y.h % 64 < z.h % 64 && cost (idle b) x + cost z y ≤ 6 &&
      (oddEdge y ^^ oddEdge x) == oddEdge z

def Split (p q : Nat) :=
  ∀ b ∈ states p q, ∀ z ∈ next p b, z = idle b ∨
    ∃ x ∈ next p b, ∃ y ∈ next p x.d, y.d = z.d ∧ y.h % 64 < z.h % 64 ∧
    cost (idle b) x + cost z y ≤ 6 ∧ (oddEdge y ^^ oddEdge x) = oddEdge z

theorem split_of (h : splitB p q = true) : Split p q := by
  simpa only [splitB,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc,Split] using h

theorem norm (hp : Width p) (localStep : Split p q)
    (prev : CoversBoth p n q) (inside : Inside p (n+1) q)
    (ha : a ∈ states p q) (hu : Pref p (n+1) u) (he : e ∈ next p (node u))
    (hd : e.d = a) :
    ∃ v, Fibre p (n+1) a v ∧ seam v = seam (e::u) ∧
      Chain (Fibre p (n+2) a) 8 (e::u) (idle a::v) := by
  have key : ∀ k, ∀ w, Pref p (n+1) w → ∀ t ∈ next p (node w),
      t.d = a → t.h % 64 ≤ k → ∃ v, Fibre p (n+1) a v ∧ seam v = seam (t::w) ∧
      Chain (Fibre p (n+2) a) 8 (t::w) (idle a::v) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro w hw t ht et lt
      have hqt := (next_spec hp (hw.bound hp) ht).2.1
      have hs : node w ∈ states p q :=
        mem_states.mpr ⟨hw.bound hp,hqt.symm.trans (et ▸ (mem_states.mp ha).2)⟩
      rcases localStep _ hs t ht with rfl|⟨x,hx,y,hy,ey,sm,cheap,par⟩
      · change node w = a at et
        refine ⟨w,⟨hw,et⟩,by simp [seam,idle_zero],?_⟩
        rw [← et]; exact .refl ⟨.add hw ht,rfl⟩
      · obtain ⟨b,⟨hb,eb⟩,sb⟩ := prev _ hs (seam w)
        have h₁ : Fibre p (n+1) (node w) (idle (node w)::b) :=
          ⟨.add hb (by rw [eb]; exact idle_mem hp (hw.bound hp)),rfl⟩
        have h₂ : Pref p (n+1) (x::b) := .add hb (by rw [eb]; exact hx)
        obtain ⟨v,hv,sv,link⟩ := ih (y.h%64) (by omega) _ h₂ y hy (ey.trans et) (Nat.le_refl _)
        refine ⟨v,hv,?_,.trans (lift_fibre ht et (inside _ hs ⟨hw,rfl⟩ h₁ ?_))
          (.trans (.hop ?_ ?_ ?_) link)⟩
        · rw [sv,seam,seam,← Bool.xor_assoc,par,sb,seam]
        · simp [seam,idle_zero,sb]
        · exact ⟨.add h₁.1 ht,et⟩
        · exact ⟨.add h₂ hy,ey.trans et⟩
        · simp only [dist,dist_self]; omega
  exact key _ u hu e he hd (Nat.le_refl _)

theorem step (hp : Width p) (d : Split p q)
    (prev : CoversBoth p n q) (inside : Inside p (n+1) q) : Inside p (n+2) q := by
  intro b hb s t hs ht eq
  obtain ⟨hs,es⟩ := hs
  obtain ⟨ht,et⟩ := ht
  cases hs with
  | add xs xe =>
    cases ht with
    | add ys ye =>
      obtain ⟨v,hv,a,c⟩ := norm hp d prev inside hb xs xe es
      obtain ⟨w,hw,f,g⟩ := norm hp d prev inside hb ys ye et
      exact .trans c (.trans (lift_fibre (idle_mem hp (mem_states.mp hb).1) rfl
        (inside _ hb hv hw (a.trans (eq.trans f.symm)))) g.symm)

theorem root {r} (hp : Width p) (d : Dock p q r)
    (prev : CoversBoth p n q) (inside : Inside p (n+1) q)
    (hs : Sec p (n+1) q u) :
    ∃ v, r ∈ ports p q ∧ Fibre p (n+1) r.d v ∧ Chain (Sec p (n+1) q) 8 u (foot r::v) := by
  have key : ∀ k, ∀ e ∈ ports p q, e.h ≤ k → ∀ w, Fibre p (n+1) e.d w →
      ∃ v, r ∈ ports p q ∧ Fibre p (n+1) r.d v ∧
        Chain (Sec p (n+1) q) 8 (foot e::w) (foot r::v) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro t ht lt w hw
      rcases d _ ht with rfl|⟨f,hf,sm,a,ha,x,hx,ex,y,hy,ey,cheap⟩
      · exact ⟨w,ht,hw,.refl (finish ht hw)⟩
      obtain ⟨b,⟨hb,eb⟩,sb⟩ := prev a ha (oddEdge x ^^ seam w)
      have h₁ : Fibre p (n+1) t.d (x::b) := ⟨.add hb (by rwa [eb]),ex⟩
      have h₂ : Fibre p (n+1) f.d (y::b) := ⟨.add hb (by rwa [eb]),ey⟩
      obtain ⟨v,hr,hv,c⟩ := ih f.h (by omega) f hf (Nat.le_refl _) _ h₂
      refine ⟨v,hr,hv,.trans (same_end ht (inside _ (port_state hp ht) hw h₁ ?_))
        (.trans (.hop (finish ht h₁) (finish hf h₂) ?_) c)⟩
      · rw [seam,sb]; cases oddEdge x <;> simp
      · simp only [dist,dist_self]; omega
  obtain ⟨⟨t,w,rfl,hw,ht,eq⟩,hq⟩ := hs
  change pc (node w) = q at hq
  exact key _ t (mem_ports.mpr ⟨ht,by rw [eq,hq]⟩) (Nat.le_refl _) w ⟨hw,eq.symm⟩

theorem stable {B K} (h : Barrier p q B) (lt : K < B)
    (s : Sec p n q u) (t : Sec p n q v) (d : dist u v ≤ K) : seam u = seam v :=
  Classical.byContradiction fun ne => (Nat.not_lt.mpr (Nat.le_trans (h s t ne) d)) lt

theorem long {B d : Nat} {r : Tile} (hp : Width p) (bar : Barrier p q B) (lt : 8 < B)
    (localStep : Split p q) (dock : Dock p q r) (cover : CoversBoth p d q)
    (seed : Inside p (d+1) q) (hn : d+1 ≤ n) (s : Bool) : Whole p n q s := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [Nat.add_right_comm d 1 t]
  have pair : CoversBoth p (d+t) q ∧ Inside p (d+t+1) q := by
    induction t with
    | zero => exact ⟨cover,seed⟩
    | succ t ih => exact ⟨more hp ih.1,step hp localStep ih.1 ih.2⟩
  intro x y hx hy ax ay
  obtain ⟨u,hr,hu,c⟩ := root hp dock pair.1 pair.2 hx
  obtain ⟨v,_,hv,e⟩ := root hp dock pair.1 pair.2 hy
  have eq : seam u = seam v := by
    have h := (induced_walk hp (by omega) c).invariant seam (fun _ _ => stable bar lt)
    have g := (induced_walk hp (by omega) e).invariant seam (fun _ _ => stable bar lt)
    have eq := h.symm.trans ((ax.trans ay.symm).trans g)
    rw [seam,seam] at eq
    cases h' : oddEdge (foot r) <;> simp [h'] at eq <;> exact eq
  exact .trans c (.trans (same_end hr (pair.2 _ (port_state hp hr) hu hv eq)) e.symm)

end Fullerene.Sign
