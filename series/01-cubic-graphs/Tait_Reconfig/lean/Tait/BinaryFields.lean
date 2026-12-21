import Std

/-! Counting binary fields on the vertices and edges of a finite graph.
The character sum is an elementary form of orthogonality over the two-element field. -/
namespace Tait.BinaryFields

def toggle [DecidableEq A] (a : A) (f : A → Bool) (x : A) : Bool :=
  if x = a then !(f x) else f x

@[simp] theorem toggle_twice [DecidableEq A] (a : A) (f : A → Bool) :
    toggle a (toggle a f) = f := by
  funext x
  by_cases h : x = a <;> simp [toggle,h]

def fields [DecidableEq A] : List A → List (A → Bool)
  | [] => [fun _ => false]
  | a :: xs => fields xs ++ (fields xs).map (toggle a)

theorem fields_length [DecidableEq A] (xs : List A) :
    (fields xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [fields,ih,Nat.pow_succ,Nat.mul_two]

theorem outside [DecidableEq A] {xs : List A} {f : A → Bool}
    (hf : f ∈ fields xs) {u : A} (hu : u ∉ xs) : f u = false := by
  induction xs generalizing f with
  | nil => simp [fields] at hf; rw [hf]
  | cons a xs ih =>
    simp only [fields,List.mem_append,List.mem_map] at hf
    have ha : u ≠ a := fun h => hu (by simp [h])
    have ht : u ∉ xs := fun h => hu (List.mem_cons_of_mem a h)
    rcases hf with h | ⟨g,h,rfl⟩
    · exact ih h ht
    · simpa [toggle,ha] using ih h ht

theorem mem_fields [DecidableEq A] (xs : List A) (nd : xs.Nodup) (f : A → Bool)
    (supported : ∀ x, x ∉ xs → f x = false) : f ∈ fields xs := by
  induction xs generalizing f with
  | nil =>
    have h : f = fun _ => false := funext fun x => supported x (by simp)
    simp [fields,h]
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    have rest (x : A) (hx : x ∉ xs) (ne : x ≠ a) := supported x (by simp [ne,hx])
    simp only [fields,List.mem_append,List.mem_map]
    cases h : f a with
    | false =>
      left; apply ih ht; intro x hx
      by_cases eq : x=a
      · simpa [eq] using h
      · exact rest x hx eq
    | true =>
      right; refine ⟨toggle a f,ih ht _ ?_,toggle_twice ..⟩
      intro x hx
      by_cases eq : x=a
      · simp [toggle,eq,h]
      · simp [toggle,eq,rest x hx eq]

theorem fields_nodup [DecidableEq A] {xs : List A} (nd : xs.Nodup) :
    (fields xs).Nodup := by
  induction xs with
  | nil => simp [fields]
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    apply List.nodup_append.mpr
    have inj (f g : A → Bool) (h : f ≠ g) (e : toggle a f = toggle a g) : False :=
      h (by simpa using congrArg (toggle a) e)
    refine ⟨ih ht,(ih ht).map (toggle a) inj,?_⟩
    intro f hf g hg eq
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
    have atA := congrFun eq a
    simp [toggle,outside hf ha,outside hk ha] at atA

def char (x y : Bool) : Int := if x && y then -1 else 1

def product (xs : List A) (f : A → Int) : Int :=
  (xs.map f).foldr (· * ·) 1

def total (xs : List A) (f : A → Int) : Int := (xs.map f).sum

@[simp] theorem prod_nil (f : A → Int) : product [] f = 1 := rfl
@[simp] theorem prod_cons (a : A) (xs : List A) (f : A → Int) :
    product (a::xs) f = f a * product xs f := rfl
@[simp] theorem sum_nil (f : A → Int) : total [] f = 0 := rfl
@[simp] theorem sum_cons (a : A) (xs : List A) (f : A → Int) :
    total (a::xs) f = f a + total xs f := rfl

theorem total_congr (xs : List A) {f g : A → Int} (h : ∀ a ∈ xs, f a = g a) :
    total xs f = total xs g := congrArg List.sum (List.map_congr_left h)

theorem product_congr (xs : List A) {f g : A → Int} (h : ∀ a ∈ xs, f a = g a) :
    product xs f = product xs g := congrArg (List.foldr (· * ·) 1) (List.map_congr_left h)

theorem total_mul (xs : List A) (k : Int) (f : A → Int) :
    total xs (fun a => k * f a) = k * total xs f := by
  induction xs with | nil => simp | cons a xs ih => simp [ih,Int.mul_add]

theorem total_add (xs : List A) (f g : A → Int) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with | nil => simp | cons a xs ih => simp only [sum_cons,ih]; omega

theorem exchange (xs : List A) (ys : List B) (f : A → B → Int) :
    total xs (fun a => total ys (f a)) = total ys (fun b => total xs (fun a => f a b)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    induction ys with | nil => rfl | cons y ys ih => rw [sum_cons,←ih]; rfl
  | cons a xs ih => rw [sum_cons,ih,←total_add]; rfl

def dot (xs : List A) (f g : A → Bool) : Int := product xs (fun a => char (f a) (g a))

def zeroOn (xs : List A) (f : A → Bool) := xs.all (fun a => !(f a))

theorem orthogonal [DecidableEq A] (xs : List A) (nd : xs.Nodup) (f : A → Bool) :
    total (fields xs) (dot xs f) = if zeroOn xs f then (2 : Int)^xs.length else 0 := by
  induction xs with
  | nil => simp [fields,total,dot,zeroOn]
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    have unchanged (g : A → Bool) : dot xs f (toggle a g) = dot xs f g := by
      apply product_congr; intro x hx
      have ne : x ≠ a := fun h => ha (h ▸ hx)
      simp [toggle,ne]
    have part₀ (g) (hg : g ∈ fields xs) :
        dot (a::xs) f g = dot xs f g := by simp [dot,outside hg ha,char]
    have part₁ (g) (hg : g ∈ fields xs) :
        dot (a::xs) f (toggle a g) = char (f a) true * dot xs f g := by
      change char (f a) (toggle a g a) * dot xs f (toggle a g) = _
      rw [unchanged]; simp [toggle,outside hg ha]
    have splitSum : total (fields (a::xs)) (dot (a::xs) f) =
        total (fields xs) (dot (a::xs) f) +
        total (fields xs) (fun g => dot (a::xs) f (toggle a g)) := by
      simp [total,fields,List.map_map,Function.comp_def]
    rw [splitSum,total_congr _ part₀,total_congr _ part₁,total_mul,ih ht]
    change _ = if (!f a && zeroOn xs f) then (2 : Int)^(xs.length+1) else 0
    cases h : f a <;> cases k : zeroOn xs f <;> simp [char,Int.pow_succ] <;> omega

theorem total_indicator (xs : List A) (p : A → Bool) (k : Int) :
    total xs (fun a => if p a then k else 0) = ((xs.filter p).length : Int) * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases h : p a <;> simp [h,ih,Int.add_mul,Int.add_comm]

theorem product_append (xs ys : List A) (f : A → Int) :
    product (xs ++ ys) f = product xs f * product ys f := by
  induction xs with | nil => simp | cons a xs ih => simp [ih,Int.mul_assoc]

theorem product_flatMap (xs : List A) (g : A → List B) (f : B → Int) :
    product (xs.flatMap g) f = product xs (fun a => product (g a) f) := by
  induction xs <;> simp [*,product_append]

theorem product_perm {xs ys : List A} (h : xs.Perm ys) (f : A → Int) :
    product xs f = product ys f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp [Int.mul_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

end Tait.BinaryFields

