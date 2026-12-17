import Mathlib

namespace Rps

abbrev Vec (F : Type) := Fin 3 → F

def mul {F : Type} [Field F] (x y : Vec F) : Vec F :=
  ![x 0 * y 0 + x 0 * y 1 + x 1 * y 0,
    x 1 * y 1 + x 1 * y 2 + x 2 * y 1,
    x 2 * y 2 + x 0 * y 2 + x 2 * y 0]

theorem add_mul {F : Type} [Field F] (x y z : Vec F) :
    mul (x + y) z = mul x z + mul y z := by
  ext i
  fin_cases i <;> simp [mul] <;> ring

theorem mul_add {F : Type} [Field F] (x y z : Vec F) :
    mul x (y + z) = mul x y + mul x z := by
  ext i
  fin_cases i <;> simp [mul] <;> ring

theorem smul_mul {F : Type} [Field F] (a : F) (x y : Vec F) :
    mul (a • x) y = a • mul x y := by
  ext i
  fin_cases i <;> simp [mul, smul_eq_mul] <;> ring

theorem mul_smul {F : Type} [Field F] (a : F) (x y : Vec F) :
    mul x (a • y) = a • mul x y := by
  ext i
  fin_cases i <;> simp [mul, smul_eq_mul] <;> ring

inductive Term (n : ℕ) where
  | leaf : Fin n → Term n
  | fork : Term n → Term n → Term n
  deriving DecidableEq

def Term.variables {n : ℕ} : Term n → List (Fin n)
  | .leaf i => [i]
  | .fork left right => left.variables ++ right.variables

def Term.evaluate {F : Type} [Field F] {n : ℕ} (m : Fin n → Vec F) : Term n → Vec F
  | .leaf i => m i
  | .fork left right => mul (left.evaluate m) (right.evaluate m)

theorem Term.evaluate_update_absent {F : Type} [Field F] {n : ℕ}
    (t : Term n) (m : Fin n → Vec F) (i : Fin n) (x : Vec F)
    (h : i ∉ t.variables) : t.evaluate (Function.update m i x) = t.evaluate m := by
  induction t with
  | leaf j =>
    have hne : j ≠ i := by simpa [Term.variables, ne_comm] using h
    exact Function.update_of_ne hne x m
  | fork left right hl hr =>
    simp only [Term.variables, List.mem_append, not_or] at h
    simp only [Term.evaluate, hl h.1, hr h.2]

theorem Term.evaluate_update_add {F : Type} [Field F] {n : ℕ}
    (t : Term n) (ht : t.variables.Nodup) (m : Fin n → Vec F)
    (i : Fin n) (hi : i ∈ t.variables) (x y : Vec F) :
    t.evaluate (Function.update m i (x + y)) =
      t.evaluate (Function.update m i x) + t.evaluate (Function.update m i y) := by
  induction t with
  | leaf j =>
    have h : i = j := by simpa [Term.variables] using hi
    subst j
    simp [Term.evaluate]
  | fork left right hl hr =>
    simp only [Term.variables, List.nodup_append] at ht
    simp only [Term.variables, List.mem_append] at hi
    rcases hi with hLeft | hRight
    · have hrAbsent : i ∉ right.variables := fun h => ht.2.2 i hLeft i h rfl
      simp only [Term.evaluate, right.evaluate_update_absent _ _ _ hrAbsent,
        hl ht.1 hLeft, add_mul]
    · have hlAbsent : i ∉ left.variables := fun h => ht.2.2 i h i hRight rfl
      simp only [Term.evaluate, left.evaluate_update_absent _ _ _ hlAbsent,
        hr ht.2.1 hRight, mul_add]

theorem Term.evaluate_update_smul {F : Type} [Field F] {n : ℕ}
    (t : Term n) (ht : t.variables.Nodup) (m : Fin n → Vec F)
    (i : Fin n) (hi : i ∈ t.variables) (a : F) (x : Vec F) :
    t.evaluate (Function.update m i (a • x)) =
      a • t.evaluate (Function.update m i x) := by
  induction t with
  | leaf j =>
    have h : i = j := by simpa [Term.variables] using hi
    subst j
    simp [Term.evaluate]
  | fork left right hl hr =>
    simp only [Term.variables, List.nodup_append] at ht
    simp only [Term.variables, List.mem_append] at hi
    rcases hi with hLeft | hRight
    · have hrAbsent : i ∉ right.variables := fun h => ht.2.2 i hLeft i h rfl
      simp only [Term.evaluate, right.evaluate_update_absent _ _ _ hrAbsent,
        hl ht.1 hLeft, smul_mul]
    · have hlAbsent : i ∉ left.variables := fun h => ht.2.2 i h i hRight rfl
      simp only [Term.evaluate, left.evaluate_update_absent _ _ _ hlAbsent,
        hr ht.2.1 hRight, mul_smul]

def Term.Full {n : ℕ} (t : Term n) : Prop :=
  t.variables.Nodup ∧ ∀ i, i ∈ t.variables

instance {n : ℕ} (t : Term n) : Decidable t.Full :=
  inferInstanceAs (Decidable (t.variables.Nodup ∧ ∀ i, i ∈ t.variables))

def Term.asMultilinearMap {F : Type} [Field F] {n : ℕ}
    (t : Term n) (h : t.Full) : MultilinearMap F (fun _ : Fin n => Vec F) (Vec F) where
  toFun m := t.evaluate m
  map_update_add' := by
    intro inst m i x y
    have hInst : inst = instDecidableEqFin n := Subsingleton.elim _ _
    cases hInst
    exact t.evaluate_update_add h.1 m i (h.2 i) x y
  map_update_smul' := by
    intro inst m i a x
    have hInst : inst = instDecidableEqFin n := Subsingleton.elim _ _
    cases hInst
    exact t.evaluate_update_smul h.1 m i (h.2 i) a x

def Term.word {n : ℕ} : Term n → List (Option (Fin n))
  | .leaf i => [some i]
  | .fork left right => left.word ++ right.word ++ [none]

def tokenStep {F : Type} [Field F] {n : ℕ} (m : Fin n → Vec F)
    (stack : Option (List (Vec F))) (token : Option (Fin n)) :
    Option (List (Vec F)) :=
  match stack, token with
  | some current, some i => some (m i :: current)
  | some (right :: left :: rest), none => some (mul left right :: rest)
  | _, _ => none

def wordValue {F : Type} [Field F] {n : ℕ} (word : List (Option (Fin n)))
    (m : Fin n → Vec F) : Option (Vec F) :=
  match word.foldl (tokenStep m) (some []) with
  | some [value] => some value
  | _ => none

theorem Term.word_foldl {F : Type} [Field F] {n : ℕ} (t : Term n)
    (m : Fin n → Vec F) (stack : List (Vec F)) :
    t.word.foldl (tokenStep m) (some stack) = some (t.evaluate m :: stack) := by
  induction t generalizing stack with
  | leaf i => rfl
  | fork left right hl hr =>
    simp only [Term.word, List.foldl_append, Term.evaluate, hl, hr]
    rfl

theorem Term.word_value {F : Type} [Field F] {n : ℕ} (t : Term n)
    (m : Fin n → Vec F) : wordValue t.word m = some (t.evaluate m) := by
  rw [wordValue, t.word_foldl]

theorem Term.word_variable_count {n : ℕ} (t : Term n) (i : Fin n) :
    (t.word.filter (fun token => token == some i)).length = t.variables.count i := by
  induction t with
  | leaf j =>
    by_cases h : j = i <;> simp [Term.word, Term.variables, h, Ne.symm]
  | fork left right hl hr =>
    simp [Term.word, Term.variables, List.filter_append, hl, hr]

end Rps
