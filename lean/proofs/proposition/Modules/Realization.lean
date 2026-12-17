import LineCertificate

namespace Rps

def realizes {F : Type} [Field F] (generator : Vec F) : Prop :=
  ∃ (arity terms : ℕ) (coefficient : Fin terms → F)
    (word : Fin terms → List (Option (Fin arity))), 0 < arity ∧
    (∀ j : Fin terms, wordValue (F := F) (word j) (fun _ _ => 0) ≠ none ∧
      ∀ i : Fin arity, ((word j).filter (fun token => token == some i)).length = 1) ∧
    Set.range (fun (inputs : Fin arity → Vec F) (k : Fin 3) =>
      ∑ j : Fin terms, coefficient j * ((wordValue (word j) inputs).getD (fun _ => 0)) k) =
      Set.range (fun (scalar : F) (k : Fin 3) => scalar * generator k)

theorem realizes_of_poly {F : Type} [Field F] {n : ℕ} (i : Fin n)
    (es : List (Entry n)) (h : Full es) (w c : F) (hc : c ≠ 0)
    (hLine : ∀ m, poly es h w m = poly es h w m 0 • eigenvector w)
    (hNonzero : ∃ m, poly es h w m 0 ≠ 0) : realizes (c • eigenvector w) := by
  classical
  refine ⟨n, es.length, fun j => es[j].coefficient w, fun j => es[j].term.word,
    Nat.zero_lt_of_lt i.isLt, ?_, ?_⟩
  · intro j
    refine ⟨by rw [Term.word_value]; exact Option.some_ne_none _, ?_⟩
    intro v
    rw [Term.word_variable_count]
    exact List.count_eq_one_of_mem (h j).1 ((h j).2 v)
  have hFun : (fun (inputs : Fin n → Vec F) (k : Fin 3) =>
      ∑ j : Fin es.length, es[j].coefficient w *
        ((wordValue es[j].term.word inputs).getD (fun _ => 0)) k) =
      (fun inputs => poly es h w inputs) := by
    funext inputs k
    simp only [Term.word_value, Option.getD_some, poly_apply]
  rw [hFun]
  change Set.range (fun m => poly es h w m) =
    Set.range (fun scalar : F => scalar • (c • eigenvector w))
  ext output
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨poly es h w m 0 / c, ?_⟩
    dsimp only
    rw [smul_smul, div_mul_cancel₀ _ hc]
    exact (hLine m).symm
  · rintro ⟨a, rfl⟩
    obtain ⟨m, hm⟩ := hNonzero
    let s := a * c / poly es h w m 0
    refine ⟨Function.update m i (s • m i), ?_⟩
    dsimp only
    rw [MultilinearMap.map_update_smul, Function.update_eq_self, hLine m, smul_smul, smul_smul]
    dsimp only [s]
    rw [div_mul_cancel₀ _ hm]

theorem cube_root_relation {F : Type} [Field F] {w : F}
    (hCube : w ^ 3 = 1) (hNe : w ≠ 1) : w ^ 2 + w + 1 = 0 := by
  have hf : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hCube
  exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hNe)

theorem realizes_eigenline {F : Type} [Field F] (w : F) (hCube : w ^ 3 = 1)
    (hNe : w ≠ 1) (c : F) (hc : c ≠ 0) : realizes (c • eigenvector w) := by
  have hRoot := cube_root_relation hCube hNe
  by_cases hTwo : (2 : F) = 0
  · let _ : CharP F 2 := (CharP.charP_iff_prime_eq_zero (R := F) Nat.prime_two).mpr hTwo
    refine realizes_of_poly 0 charTwo charTwo_full w c hc ?_ (charTwo_nonzero w)
    apply poly_on_line _ _ _ hCube hRoot 2 _ charTwo_certificate
    intro z hz
    rw [CharP.intCast_eq_intCast_mod F 2]
    change ((z % 2 : ℤ) : F) = 0
    rw [hz, Int.cast_zero]
  · refine realizes_of_poly 0 evenSafe evenSafe_full w c hc ?_ (evenSafe_nonzero w hTwo)
    apply poly_on_line _ _ _ hCube hRoot 0 _ evenSafe_certificate
    intro z hz
    simp only [Int.emod_zero] at hz
    simp [hz]

theorem scale_ne_zero {F : Type} [Field F] (w : F)
    (hRoot : w ^ 2 + w + 1 = 0) (hThree : (3 : F) ≠ 0) : (1 + 2 * w) / 3 ≠ 0 := by
  refine div_ne_zero (fun hz => hThree ?_) hThree
  calc
    (3 : F) = 4 * (w ^ 2 + w + 1) - (1 + 2 * w) ^ 2 := by ring
    _ = 0 := by simp [hRoot, hz]

end Rps
