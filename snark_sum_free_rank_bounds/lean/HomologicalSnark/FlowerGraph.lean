import HomologicalSnark.FlowerWords

/-! Identification of the forbidden edge sets with twisted transfer paths.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerCells
open FlowerTransfer (State colors adjacent label twist twistState Path)

private def pack (a b c : Letter) : State :=
  Fin.ofNat 27 (9*(a.toNat-1) + 3*(b.toNat-1) + (c.toNat-1))

private theorem unpack : ∀ a b c : Letter, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    colors (pack a b c) = (a,b,c) := by decide
private theorem packed_twist : ∀ a b c : Letter,
    pack (twist a) (twist b) (twist c) = twistState (pack a b c) := by decide

private theorem nonzero_colors : ∀ a : State,
    (colors a).1 ≠ 0 ∧ (colors a).2.1 ≠ 0 ∧ (colors a).2.2 ≠ 0 := by decide

private theorem unpack_path {a b w} (path : Path a w b) :
    ∃ x y z, ColourTrail (colors a).1 x (colors b).1 ∧
      ColourTrail (colors a).2.1 y (colors b).2.1 ∧
      ColourTrail (colors a).2.2 z (colors b).2.2 ∧ Sum3 xor3 x y z w := by
  induction path with
  | nil a => exact ⟨[],[],[],rfl,rfl,rfl,.nil⟩
  | @cons a next b u w edge eq _ ih =>
    obtain ⟨x,y,z,hx,hy,hz,hs⟩ := ih
    obtain ⟨n1,n2,n3⟩ := nonzero_colors next
    simp only [adjacent, Bool.and_eq_true, bne_iff_ne] at edge
    obtain ⟨⟨e1,e2⟩,e3⟩ := edge
    subst u
    exact ⟨_::x,_::y,_::z,⟨n1,e1,hx⟩,⟨n2,e2,hy⟩,⟨n3,e3,hz⟩,.cons hs⟩

private theorem pack_path {x y z w} (hs : Sum3 xor3 x y z w)
    {a b c f g h : Letter} (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (tx : ColourTrail a x f) (ty : ColourTrail b y g) (tz : ColourTrail c z h) :
    Path (pack a b c) w (pack f g h) := by
  induction hs generalizing a b c with
  | nil =>
    change a = f at tx; change b = g at ty; change c = h at tz
    subst f; subst g; subst h
    exact .nil _
  | @cons i j k xs ys zs ws _ ih =>
    obtain ⟨ni,di,tx⟩ := tx
    obtain ⟨nj,dj,ty⟩ := ty
    obtain ⟨nk,dk,tz⟩ := tz
    apply Path.cons (b := pack i j k) _ _ (ih ni nj nk tx ty tz)
    · simp [adjacent,unpack _ _ _ na nb nc,unpack _ _ _ ni nj nk,di,dj,dk]
    · simp only [label,unpack _ _ _ ni nj nk,xor3]

theorem path_iff_three_words (w : List Letter) :
    (∃ a, Path a w (twistState a)) ↔ ∃ x y z, ProperWord x ∧ ProperWord y ∧ ProperWord z ∧
      Sum3 xor3 x y z w := by
  constructor
  · rintro ⟨a,path⟩
    obtain ⟨x,y,z,hx,hy,hz,hs⟩ := unpack_path path
    rw [FlowerTransfer.twistState_colors] at hx hy hz
    obtain ⟨na,nb,nc⟩ := nonzero_colors a
    exact ⟨x,y,z,⟨_,na,hx⟩,⟨_,nb,hy⟩,⟨_,nc,hz⟩,hs⟩
  · rintro ⟨x,y,z,⟨a,na,tx⟩,⟨b,nb,ty⟩,⟨c,nc,tz⟩,hs⟩
    refine ⟨pack a b c, ?_⟩
    rw [← packed_twist]
    exact pack_path hs na nb nc tx ty tz

private theorem exists_sum (f : α → α → α → α) (x y z : List α) (ey : y.length = x.length)
    (ez : z.length = x.length) : ∃ w, Sum3 f x y z w := by
  induction x generalizing y z with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp ey
    obtain rfl := List.length_eq_zero_iff.mp ez
    exact ⟨[],.nil⟩
  | cons a x ih =>
    cases y with | nil => simp at ey | cons b y =>
      cases z with | nil => simp at ez | cons c z =>
        obtain ⟨w,tail⟩ := ih y z (by simpa using ey) (by simpa using ez)
        exact ⟨_,.cons tail⟩

theorem length_fromWord (w : List Letter) : (fromWord w).length = w.length := by
  simpa only [linkWord,List.length_map,fromWord] using congrArg List.length (realize_word w (seam (lastWord 0 w)))

theorem forbidden_iff_path (ss : List Cell) (odd : ss.length % 2 = 1) :
    Forbidden ss ↔ ∃ w, fromWord w = ss ∧ ∃ a, Path a w (twistState a) := by
  constructor
  · rintro ⟨x,y,z,fx,fy,fz,add⟩
    obtain ⟨lx,ly,lz⟩ := sum3_lengths add
    obtain ⟨px,rx⟩ := factor_word fx (lx ▸ odd)
    obtain ⟨py,ry⟩ := factor_word fy (ly ▸ odd)
    obtain ⟨pz,rz⟩ := factor_word fz (lz ▸ odd)
    obtain ⟨w,hs⟩ := exists_sum xor3 (linkWord x) (linkWord y) (linkWord z)
      (by simp [linkWord,lx,ly]) (by simp [linkWord,lx,lz])
    have added := sum_fromWord hs
    rw [rx,ry,rz] at added
    exact ⟨w,sum3_unique added add,(path_iff_three_words _).mpr ⟨_,_,_,px,py,pz,hs⟩⟩
  · rintro ⟨w,rfl,path⟩
    obtain ⟨x,y,z,px,py,pz,hs⟩ := (path_iff_three_words _).mp path
    rw [length_fromWord] at odd
    have pos : 0 < w.length := by omega
    obtain ⟨lx,ly,lz⟩ := sum3_lengths hs
    exact ⟨_,_,_,word_factor px (by intro h; simp_all),word_factor py (by intro h; simp_all),
      word_factor pz (by intro h; simp_all),sum_fromWord hs⟩

end HomologicalSnark.FlowerCells
