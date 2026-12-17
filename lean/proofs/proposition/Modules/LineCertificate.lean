import Polynomial

namespace Rps

def validCoefficients {n : ℕ} (es : List (Entry n)) (d : ℤ) (m : Fin n → Fin 3) : Prop :=
  let c0 := basisCoeff es m 0
  let c1 := basisCoeff es m 1
  let c2 := basisCoeff es m 2
  (c1.1 + c0.2) % d = 0 ∧ (c1.2 - c0.1 + c0.2) % d = 0 ∧
  (c2.1 - c0.2 + c0.1) % d = 0 ∧ (c2.2 + c0.1) % d = 0

instance {n : ℕ} (es : List (Entry n)) (d : ℤ) (m : Fin n → Fin 3) :
    Decidable (validCoefficients es d m) := by
  unfold validCoefficients
  infer_instance

private theorem evenSafe_table : ∀ a b c d e : Fin 3,
    validCoefficients evenSafe 0 ![a, b, c, d, e] := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide +kernel

theorem evenSafe_certificate (m : Fin 5 → Fin 3) : validCoefficients evenSafe 0 m := by
  have hm : ![m 0, m 1, m 2, m 3, m 4] = m := by
    ext i
    fin_cases i <;> rfl
  rw [← hm]
  exact evenSafe_table _ _ _ _ _
private theorem charTwo_row00 : ∀ c d e f : Fin 3,
    validCoefficients charTwo 2 ![0, 0, c, d, e, f] := by
  intro c
  fin_cases c <;> decide +kernel

private theorem charTwo_row01 : ∀ c d e f : Fin 3,
    validCoefficients charTwo 2 ![0, 1, c, d, e, f] := by
  intro c
  fin_cases c <;> decide +kernel

private theorem charTwo_row02 : ∀ c d e f : Fin 3,
    validCoefficients charTwo 2 ![0, 2, c, d, e, f] := by
  intro c
  fin_cases c <;> decide +kernel

private theorem charTwo_row10 : ∀ c d e f : Fin 3,
    validCoefficients charTwo 2 ![1, 0, c, d, e, f] := by
  intro c
  fin_cases c <;> decide +kernel

private theorem charTwo_row11 : ∀ c d e f : Fin 3,
    validCoefficients charTwo 2 ![1, 1, c, d, e, f] := by
  intro c
  fin_cases c <;> decide +kernel

private theorem charTwo_row12 : ∀ c d e f : Fin 3,
    validCoefficients charTwo 2 ![1, 2, c, d, e, f] := by
  intro c
  fin_cases c <;> decide +kernel

private theorem charTwo_row20 : ∀ c d e f : Fin 3,
    validCoefficients charTwo 2 ![2, 0, c, d, e, f] := by
  intro c
  fin_cases c <;> decide +kernel

private theorem charTwo_row21 : ∀ c d e f : Fin 3,
    validCoefficients charTwo 2 ![2, 1, c, d, e, f] := by
  intro c
  fin_cases c <;> decide +kernel

private theorem charTwo_row22 : ∀ c d e f : Fin 3,
    validCoefficients charTwo 2 ![2, 2, c, d, e, f] := by
  intro c
  fin_cases c <;> decide +kernel

private theorem charTwo_table : ∀ a b c d e f : Fin 3,
    validCoefficients charTwo 2 ![a, b, c, d, e, f] := by
  intro a b
  fin_cases a <;> fin_cases b
  · exact charTwo_row00
  · exact charTwo_row01
  · exact charTwo_row02
  · exact charTwo_row10
  · exact charTwo_row11
  · exact charTwo_row12
  · exact charTwo_row20
  · exact charTwo_row21
  · exact charTwo_row22


theorem charTwo_certificate (m : Fin 6 → Fin 3) : validCoefficients charTwo 2 m := by
  have hm : ![m 0, m 1, m 2, m 3, m 4, m 5] = m := by
    ext i
    fin_cases i <;> rfl
  rw [← hm]
  exact charTwo_table _ _ _ _ _ _

def eigenvector {F : Type} [Field F] (w : F) : Vec F := ![1, w, w ^ 2]

noncomputable def lineProjection {F : Type} [Field F] (w : F) : Vec F →ₗ[F] Vec F :=
  (LinearMap.proj 0).smulRight (eigenvector w)

theorem poly_on_line {F : Type} [Field F] {n : ℕ} (es : List (Entry n)) (h : Full es)
    (w : F) (hCube : w ^ 3 = 1) (hRoot : w ^ 2 + w + 1 = 0) (d : ℤ)
    (hCast : ∀ i : ℤ, i % d = 0 → (i : F) = 0)
    (hc : ∀ m, validCoefficients es d m) (m : Fin n → Vec F) :
    poly es h w m = poly es h w m 0 • eigenvector w := by
  have hMaps : poly es h w = (lineProjection w).compMultilinearMap (poly es h w) := by
    refine Module.Basis.ext_multilinear (fun _ : Fin n => Pi.basisFun F (Fin 3)) ?_
    intro a
    simp only [Pi.basisFun_apply, LinearMap.compMultilinearMap_apply]
    change poly es h w (fun j => standardVector (F := F) (a j)) =
      poly es h w (fun j => standardVector (F := F) (a j)) 0 • eigenvector w
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, poly_on_basis]
    let c0 := basisCoeff es a 0
    let c1 := basisCoeff es a 1
    let c2 := basisCoeff es a 2
    have ⟨hA, hB, hC, hD⟩ := hc a
    have hA' := hCast _ hA
    have hB' := hCast _ hB
    have hC' := hCast _ hC
    have hD' := hCast _ hD
    change ((c1.1 + c0.2 : ℤ) : F) = 0 at hA'
    change ((c1.2 - c0.1 + c0.2 : ℤ) : F) = 0 at hB'
    change ((c2.1 - c0.2 + c0.1 : ℤ) : F) = 0 at hC'
    change ((c2.2 + c0.1 : ℤ) : F) = 0 at hD'
    push_cast at hA' hB' hC' hD'
    fin_cases i
    · simp [eigenvector]
    · change interpret w c1 = interpret w c0 * w
      unfold interpret
      linear_combination hA' + w * hB' - (c0.2 : F) * hRoot
    · change interpret w c2 = interpret w c0 * w ^ 2
      unfold interpret
      linear_combination hC' + w * hD' - (c0.1 : F) * hRoot - (c0.2 : F) * hCube
  exact DFunLike.congr_fun hMaps m

theorem evenSafe_nonzero {F : Type} [Field F] (w : F) (hTwo : (2 : F) ≠ 0) :
    ∃ m, poly evenSafe evenSafe_full w m 0 ≠ 0 := by
  let a : Fin 5 → Fin 3 := ![0, 1, 2, 1, 2]
  refine ⟨fun i => standardVector (a i), ?_⟩
  rw [poly_on_basis, show basisCoeff evenSafe a 0 = (2, 0) by decide]
  simpa [interpret] using hTwo

theorem charTwo_nonzero {F : Type} [Field F] [CharP F 2] (w : F) :
    ∃ m, poly charTwo charTwo_full w m 0 ≠ 0 := by
  let a : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]
  refine ⟨fun i => standardVector (a i), ?_⟩
  rw [poly_on_basis, show basisCoeff charTwo a 0 = (1, 0) by decide]
  simp [interpret]

end Rps
