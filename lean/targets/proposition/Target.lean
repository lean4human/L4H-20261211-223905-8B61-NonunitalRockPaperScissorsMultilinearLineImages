import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (F : Type) [Field F] (ω : F), (3 : F) ≠ 0 → ω ^ 3 = 1 → ω ≠ 1 →
    let product (x y : Fin 3 → F) : Fin 3 → F :=
      ![x 0 * y 0 + x 0 * y 1 + x 1 * y 0,
        x 1 * y 1 + x 1 * y 2 + x 2 * y 1,
        x 2 * y 2 + x 0 * y 2 + x 2 * y 0]
    -- A variable token pushes its value. A multiplication token joins two subtrees.
    let monomialValue {arity : ℕ} (word : List (Option (Fin arity)))
        (inputs : Fin arity → Fin 3 → F) : Option (Fin 3 → F) :=
      let step (stack : Option (List (Fin 3 → F))) (token : Option (Fin arity)) :
          Option (List (Fin 3 → F)) :=
        match stack, token with
        | some current, some i => some (inputs i :: current)
        | some (right :: left :: rest), none => some (product left right :: rest)
        | _, _ => none
      match word.foldl step (some []) with
      | some [value] => some value
      | _ => none
    let realizes (generator : Fin 3 → F) : Prop :=
      ∃ (arity terms : ℕ) (coefficient : Fin terms → F)
        (word : Fin terms → List (Option (Fin arity))),
        0 < arity ∧
        -- Whether evaluation succeeds depends only on the shape of the word.
        (∀ j : Fin terms,
          monomialValue (word j) (fun _ _ => 0) ≠ none ∧
            ∀ i : Fin arity, ((word j).filter (fun token => token == some i)).length = 1) ∧
        Set.range (fun (inputs : Fin arity → Fin 3 → F) (k : Fin 3) =>
          Finset.univ.sum (fun j : Fin terms =>
            coefficient j * ((monomialValue (word j) inputs).getD (fun _ => 0)) k)) =
          Set.range (fun (scalar : F) (k : Fin 3) => scalar * generator k)
    let u : Fin 3 → F := ((1 + 2 * ω) / 3 : F) • ![1, ω, ω ^ 2]
    let v : Fin 3 → F := ((1 + 2 * ω ^ 2) / 3 : F) • ![1, ω ^ 2, ω]
    realizes u ∧ realizes v
