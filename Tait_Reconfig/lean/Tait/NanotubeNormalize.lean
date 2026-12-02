import Tait.NanotubeSouth

namespace Tait.Nanotube.Connectivity
open Tait.Nanotube

def natRes (x : Nat) : Residue := ⟨x%4, Nat.mod_lt _ (by decide)⟩

/-- Exchange the other two names, keeping the specified colour fixed. -/
def flip (fixed c : Color) : Color := (third fixed c).getD c
def flipWord (c : Color) (v : Word) : Word := v.map (flip c)

def localImage (c : Color) (number : Nat) (p q : Tile) : Bool :=
  decide (q.upper = flipWord c p.upper) &&
  decide (q.offset = natRes number - p.offset) &&
  (q.marks.atColor c == p.marks.atColor c)

def flipCheck (w n : Nat) (tiles : Word → List Tile) : Bool :=
  (words w).all fun v => colors.all fun c =>
    (tiles v).all fun p => (tiles (flipWord c v)).any (localImage c n p)

private theorem flipCheck_sound {w n : Nat} {tiles : Word → List Tile} (h : flipCheck w n tiles = true)
    (v : Word) (width : v.length=w) (c : Color) (p : Tile) (hp : p∈tiles v) :
    ∃ q∈tiles (flipWord c v), q.upper=flipWord c p.upper ∧ q.offset=natRes n-p.offset ∧
      q.marks.atColor c=p.marks.atColor c := by
  have P := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h v ((mem_words _ _).mpr width)) c (mem_colors _)) p hp
  simpa [localImage,and_assoc] using List.any_eq_true.mp P

private theorem poleFlip5N : flipCheck 5 5 (poleTiles true) = true := by native_decide
private theorem poleFlip5S : flipCheck 5 5 (poleTiles false) = true := by native_decide
private theorem beltFlip5 {forward : Bool} : flipCheck 5 10 (beltTiles forward) = true := by
  cases forward <;> native_decide

private theorem normalizationCheck :
    (words 5).all (fun v => !(fiveAdmissible v) || majorityRed v ||
      colors.any (fun c => majorityRed (flipWord c v))) = true := by decide +kernel

private theorem normalize_word (v : Word) (hv : v.length=5) (adm : fiveAdmissible v=true) :
    majorityRed v=true ∨ ∃ c, majorityRed (flipWord c v)=true := by
  have h := List.all_eq_true.mp normalizationCheck v ((mem_words _ _).mpr hv)
  simpa [adm] using h

def weight5 : Nat → Residue
  | 0 => natRes 5
  | L+1 => weight5 L + natRes 10

theorem weight5_val (L : Nat) : (weight5 L).val = (5+10*L)%4 := by
  induction L with
  | zero => rfl
  | succ L ih => rw [weight5,Fin.val_add,ih]; change (_ + 2) % 4 = _; omega

private theorem additive_image :
    ∀ W N a b : Residue, (W-a)+(N-b)=(W+N)-(a+b) := by decide

theorem flip_cap (L : Nat) (v : Word) (width : v.length=5) (c : Color) {x : Code}
    (xmem : x∈codes L v) : ∃ y∈codes L (flipWord c v), agree c x y=true ∧
      residue y=weight5 L-residue x := by
  induction L generalizing v x with
  | zero =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp xmem
    obtain ⟨q,hq,_,ho,hm⟩ := flipCheck_sound poleFlip5N v width c p hp
    exact ⟨[q],List.mem_map.mpr ⟨q,hq,rfl⟩, by simp [agree,hm],
        by simpa [residue,weight5] using ho⟩
  | succ L ih =>
    obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp xmem
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp ht
    obtain ⟨q,hq,hu,ho,hm⟩ := flipCheck_sound beltFlip5 v width c p hp
    obtain ⟨ys,hys,he,hr⟩ := ih _ ((tile_belt _ _ _ hp).length_eq.trans width) hxs
    refine ⟨q::ys,List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨ys,hu ▸ hys,rfl⟩⟩,
       by simp [agree,hm,he],?_⟩
    simp only [residue, hr,ho,weight5,additive_image]

theorem poleEnd_image {w : Nat} {sector : Word → Bool} {p : Tile} (hp : p∈ends w sector) :
    p∈poleTiles false p.upper := by
  obtain ⟨v,_,hp⟩ := List.mem_flatMap.mp hp
  have hu : p.upper=v := by
    obtain ⟨seed,_,ht⟩ := List.mem_filterMap.mp hp
    cases h : polePath false v seed with
    | none => simp [h] at ht
    | some z =>
      obtain ⟨last,r⟩ := z
      by_cases he : last=seed
      · simp [h,he] at ht
        subst p; rfl
      · simp [h,he] at ht
  rwa [hu]

theorem EndValid.filling {w L : Nat} {accept : Word → Bool} {s : Sector} {r : Residue} {xs : Code}
    (hs : ∀ v, v.length=w → accept v=true → s.accepts v=true) (h : EndValid w L accept r xs) :
    ClosedFilling w L s r := by
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp h.1
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hm
  obtain ⟨width,hsec⟩ := ends_good hp
  have north := (valid_iff_filling _ _ _ width (residue ys)).mp ⟨ys,hy,rfl⟩
  have pole : PoleFilling false p.upper p.offset := by
    apply (poleOffsets_spec _ _ _).mp
    rw [← poleTiles_offsets]
    exact List.mem_map.mpr ⟨p,poleEnd_image hp,rfl⟩
  exact ⟨_,_,_,hs _ width hsec,north,pole,h.2⟩

private theorem flip_closed_residue (k : Nat) (hk : 4≤k) (r : Residue) (hr : r.val%2=k%2) :
    (weight5 (k-1)+natRes 5)-r = r := by
  have h : weight5 (k-1)+natRes 5 = r+r := by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_add,weight5_val]
    change (_+1)%4=_
    omega
  rw [h]
  exact (by decide : ∀ a : Residue, a+a-a=a) _

theorem end_mono {w L : Nat} {a b : Word → Bool} (inc : ∀ v, a v=true → b v=true)
    {r : Residue} {xs : Code} (h : EndValid w L a r xs) : EndValid w L b r xs := by
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp h.1
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hp
  have hv' := List.mem_filter.mp hv
  exact ⟨List.mem_flatMap.mpr ⟨p,List.mem_flatMap.mpr
    ⟨v,List.mem_filter.mpr ⟨hv'.1,inc _ hv'.2⟩,hp⟩,hm⟩,h.2⟩

theorem joined_mono {a b : Code → Prop} (subs : ∀ x, a x → b x) {x y : Code}
    (h : Joined a x y) : Joined b x y := by
  induction h with
  | refl => exact .refl _
  | edge h => exact .edge ⟨subs _ h.1,subs _ h.2.1,h.2.2⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

private theorem red_subset : ∀ v, majorityRed v=true → fiveAdmissible v=true :=
  fun _ h => (Bool.and_eq_true_iff.mp h).1

/-- A full transposition of the other two colours fixes one entire matching.
It normalizes the south majority while preserving each tube's residue. -/
theorem normalize_five (k : Nat) (hk : 4 ≤ k) {r : Residue} {x : Code}
    (valid : EndValid 5 (k-1) fiveAdmissible r x) :
    ∃ y, EndValid 5 (k-1) majorityRed r y ∧ Joined (EndValid 5 (k-1) fiveAdmissible r) x y := by
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp valid.1
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hm
  obtain ⟨width,adm⟩ := ends_good hp
  have pmem := poleEnd_image hp
  rcases normalize_word _ width adm with red | ⟨c,red⟩
  · have hred : p∈ends 5 majorityRed := List.mem_flatMap.mpr
      ⟨p.upper,List.mem_filter.mpr ⟨(mem_words _ _).mpr width,red⟩,pmem⟩
    exact ⟨_,end_cons.mpr ⟨hred,hxs,valid.2⟩,.refl _⟩
  · obtain ⟨q,hq,hu,ho,hm⟩ := flipCheck_sound poleFlip5S p.upper width c p pmem
    obtain ⟨ys,hys,he,hr⟩ := flip_cap _ _ width c hxs
    have redPole : q∈ends 5 majorityRed := List.mem_flatMap.mpr
      ⟨flipWord c p.upper,List.mem_filter.mpr
        ⟨(mem_words _ _).mpr (by simpa [flipWord] using width),red⟩,hq⟩
    have closedParity := (fivefold_parity k hk r).mp
      (EndValid.filling (s:=.all) (fun _ _ _ => rfl) valid)
    have val : EndValid 5 (k-1) majorityRed r (q::ys) := by
      refine end_cons.mpr ⟨redPole,hu ▸ hys,?_⟩
      rw [hr,ho,additive_image]
      have H := valid.2
      change residue xs+p.offset=r at H
      rw [H,flip_closed_residue k hk r closedParity]
    exact ⟨_,val,.edge ⟨valid,end_mono red_subset val,
      List.any_eq_true.mpr ⟨c,mem_colors _,by simp [agree,hm,he]⟩⟩⟩

theorem remove_normalization (k : Nat) (hk : 4≤k)
    (h : EndProperty 5 (k-1) majorityRed) : EndProperty 5 (k-1) fiveAdmissible := by
  intro r a b ha hb
  obtain ⟨a',ha',pa⟩ := normalize_five k hk ha
  obtain ⟨b',hb',pb⟩ := normalize_five k hk hb
  exact .trans pa (.trans (joined_mono (fun _ => end_mono red_subset) (h _ _ _ ha' hb')) (.symm pb))

end Tait.Nanotube.Connectivity
