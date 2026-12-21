/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnGeometry
import JFlat.SewnCertificate

/-! The same eight strips used in the marked squares carry the real
    incidences, link models, singular lines and Euler identities. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film

def linksFour (a : Input) :=
  (List.range 4).all fun j => stars a j && tally a j && branching a j

theorem links_data_only (a : Input) :
    linksFour ⟨#[],a.web,#[],a.ports,a.mark,#[],#[]⟩ = linksFour a := by rfl

theorem at_frame {t : Frame} {w : Web} {m : Nat} {d : Quad} {b : Bool}
    (h : t.source w m d b = true) (p : linksFour (baseInput w m) = true) :
    linksFour t.input = true := by
  simp only [Frame.source,Bool.and_eq_true,beq_iff_eq] at h
  rw [← links_data_only t.input,h.1.1.1.1.1]
  rw [baseInput,h.1.1.1.1.2] at p
  exact p

theorem triangulation {a : Input} {j : Nat} (h : linksFour a = true) (hj : j < 4)
    (v : verify a j = true) (l : sighted a.web[j]! = true)
    (r : sighted a.web[(j+1)%4]! = true) :
    Triangulated (strip v l r) := by
  obtain ⟨q,k⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨ok,u⟩ := Bool.and_eq_true_iff.mp q
  have m := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  obtain ⟨s,g⟩ := Bool.and_eq_true_iff.mp m
  obtain ⟨b,t⟩ := Bool.and_eq_true_iff.mp s
  refine ⟨rfl,rfl,?_,ok,u,k,b,t,g⟩
  intro A ha x hx w
  obtain ⟨i,hi,f⟩ := List.mem_flatMap.mp ha
  have p := slot_iff.mp hi
  rw [owned u p f]
  exact (toward ok (inside p f) hx w).trans (on_ribbon ok u p f)

theorem eight_links :
    (linksFour (baseInput JFlat.c30 15) && linksFour (baseInput JFlat.w4 4)) = true := by
  native_decide

end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film

namespace JFlat.Disk.MarkedInput
open Spherical.Fixed Spherical.Fixed.Ordinary.Sewn Spherical.Fixed.Ordinary.Sewn.Film

structure Realized {a : Input} (G : Geometry a) : Prop where
  model : Model a
  ih : Triangulated G.ih
  unzip : Triangulated G.unzip
  saddle : Triangulated G.saddle
  zip : Triangulated G.zip

theorem realized {a : Input} (v : verifyFour a = true) (h : linksFour a = true) (M : Model a) :
    Realized (Film.square v) := by
  have atCorner (i : Nat) (hi : i < 4) : sighted a.web[i]! = true ∧ verify a i = true :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp v i (List.mem_range.mpr hi))
  obtain ⟨x,i⟩ := atCorner 0 (by decide)
  obtain ⟨y,u⟩ := atCorner 1 (by decide)
  obtain ⟨z,s⟩ := atCorner 2 (by decide)
  obtain ⟨w,r⟩ := atCorner 3 (by decide)
  exact ⟨M,triangulation h (by decide) i x y,triangulation h (by decide) u y z,
    triangulation h (by decide) s z w,triangulation h (by decide) r w x⟩

theorem c_realized {t : Frame} (trace : cFrame = some t) : Realized (c_geometry trace) := by
  obtain ⟨_,g,_⟩ := c30_certificate
  have src := (Bool.and_eq_true_iff.mp four_replay).1
  rw [trace,g] at src
  have z := (Bool.and_eq_true_iff.mp src).1
  unfold c_geometry
  apply realized
  · exact at_frame z (Bool.and_eq_true_iff.mp eight_links).1
  · exact c30_model z

theorem w_realized {t s e : Frame} (trace : wFrames = some (t,s,e)) :
    Realized (w_geometry trace) := by
  obtain ⟨_,g,_⟩ := w4_certificate
  have src := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,g] at src
  simp only [wPass,Bool.and_eq_true] at src
  unfold w_geometry
  apply realized
  · rw [(w_input trace).2.1]
    exact at_frame src.1.1.1.2 (Bool.and_eq_true_iff.mp eight_links).2
  · rw [(w_input trace).2.1]
    exact w4_model src.1.1.1.2

end JFlat.Disk.MarkedInput
