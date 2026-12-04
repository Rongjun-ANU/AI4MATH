import ParityTunneling.RowColorings

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Recoloring one whole two-color component gives an actual proper edge
coloring of the same tube. -/
namespace ParityTunneling.SwitchConstruction
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open PhysicalMoves WidthMoves RowColorings

theorem incidence_eq {w L r i} (hr : r≤L+1) (hi : i<rowSize w L r) :
    incidence w L r i=[spoke w L r i,.ring r ((i+rowSize w L r-1)%rowSize w L r),.ring r i] := by
  have inside := not_le.mpr hi
  simpa [incidence,rowSize,not_lt.mpr hr,show ¬i≥rowSize w L r from inside] using
    (show (if r>L+1 ∨ i≥rowSize w L r then ([] : List Key) else
      [spoke w L r i,.ring r ((i+rowSize w L r-1)%rowSize w L r),.ring r i])=_ from
      if_neg (not_or.mpr ⟨not_lt.mpr hr,inside⟩))

theorem live_at {w} (width : w=5 ∨ w=6) {L r i} (hr : r≤L+1) (hi : i<rowSize w L r) :
    ∀ k∈incidence w L r i, Live w L k := by
  have pos : 0<rowSize w L r := by omega
  have sp : Live w L (spoke w L r i) := by
    by_cases north : r=0
    · subst r; simpa [spoke,Live] using (show i<w by simpa [rowSize] using hi)
    by_cases south : r=L+1
    · subst r; simp [spoke,Live] at *; simpa [rowSize] using hi
    let f := (r-1)%2==0
    let s := (slots w f)[i]?.getD ⟨false,0⟩
    have all : (slots w f).all (fun t => decide (t.column<w))=true := by
      rcases width with rfl|rfl <;> cases f <;> decide
    have col : s.column<w := by
      cases e : (slots w f)[i]? with
      | none => simp [s,e]; omega
      | some t => exact (show s=t by simp [s,e]) ▸ of_decide_eq_true (List.all_eq_true.mp all t (List.mem_of_getElem? e))
    change Live w L (spoke w L r i)
    simp only [spoke,if_neg north,if_neg south]
    change (if s.lower then r else r-1)≤L ∧ s.column<w
    exact ⟨by split <;> omega,col⟩
  rw [incidence_eq hr hi]
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl
  · exact sp
  · exact ⟨hr,Nat.mod_lt _ pos⟩
  · exact ⟨hr,hi⟩

noncomputable def paint (w L : Nat) (f : Paint) (o : Color) (root k : Key) :=
  open Classical in if Path (Related w L (build w L f) o) root k then flip o (f k) else f k
private theorem flip_fixed (o : Color) : flip o o=o := by cases o <;> rfl
private theorem vertex_flip (o a b c : Color) (h : vertexProper (some a) (some b) (some c)) :
    vertexProper (some (flip o a)) (some (flip o b)) (some (flip o c)) := by
  have inj : ∀ a b : Color, flip o a=flip o b ↔ a=b := by cases o <;> decide
  simpa [vertexProper,inj] using h

theorem proper {w} (width : w=5 ∨ w=6) {L f} (h : Proper w L f) (o : Color) (root : Key) :
    Proper w L (paint w L f o root) := by
  classical
  intro r hr i hi
  let star := incidence w L r i
  let path (k) := Path (Related w L (build w L f) o) root k
  let g := paint w L f o root
  have mask (k) (hk : k∈star) (ne : f k≠o) : active o (read (build w L f) k)=true := by
    simp [read_build,live_at width hr hi k hk,active,ne]
  have uniform : (∀ k∈star, g k=f k) ∨ (∀ k∈star, g k=flip o (f k)) := by
    by_cases hit : ∃ k∈star, f k≠o ∧ path k
    · right
      obtain ⟨a,ha,ca,p⟩ := hit
      intro k hk
      by_cases c : f k=o
      · simp [g,paint,c,flip_fixed]
      · exact if_pos (p.trans (.edge ⟨⟨r,i,ha,hk⟩,mask _ ha ca,mask _ hk c⟩))
    · left
      intro k hk
      by_cases c : f k=o
      · simp [g,paint,c,flip_fixed]
      · exact if_neg (fun p => hit ⟨k,hk,c,p⟩)
  let s := spoke w L r i
  let a := Key.ring r ((i+rowSize w L r-1)%rowSize w L r)
  let b := Key.ring r i
  have eq : star=[s,a,b] := incidence_eq hr hi
  have m : s∈star ∧ a∈star ∧ b∈star := by rw [eq]; simp
  have orig : vertexProper (some (f s)) (some (f a)) (some (f b)) := h r hr i hi
  change vertexProper (some (g s)) (some (g a)) (some (g b))
  rcases uniform with unchanged|swapped
  · rwa [unchanged s m.1,unchanged a m.2.1,unchanged b m.2.2]
  · rw [swapped s m.1,swapped a m.2.1,swapped b m.2.2]
    exact vertex_flip _ _ _ _ orig

/-- Every root in the complementary factor has a legal switch target. -/
theorem exists_switch {w} (width : w=5 ∨ w=6) {L x} (hx : IsProper w L Sector.all.accepts x)
    (o : Color) (root : Key) : ∃ y, IsProper w L Sector.all.accepts y ∧
      ∀ k, read y k=switched w L x o root k := by
  classical
  obtain ⟨f,rfl⟩ := exists_build x hx
  refine ⟨build w L (paint w L f o root),(build_iff width L _).mpr (proper width ((build_iff width L _).mp hx) _ _),?_⟩
  intro k
  simp only [switched,read_build]
  by_cases live : Live w L k
  · simp only [if_pos live,Option.map_some,paint]
    split <;> rfl
  · simp [live]
end ParityTunneling.SwitchConstruction
