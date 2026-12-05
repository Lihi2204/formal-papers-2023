module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Shehab, Abdullateef Almohamad,
   Mohamed Elsayed, Ahmed Badawy, Tamer Khattab, Nizar Zorba, Mazen Hasna, Daniele Trinchero,
   "Terahertz Multiple Access: A Deep Reinforcement Learning Controlled Multihop IRS Topology",
   arXiv:2303.09476 (v1), https://arxiv.org/abs/2303.09476v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09476.Defs

/-!
# Cascaded IRS Terahertz Multiple Access: Received Power Factorization and Bounds

Formalization of the free-space path-loss factorization, per-reflecting-unit (RU) power relations,
step-by-step matrix expansion of the cascaded channel, polar-form equivalence (Proposition I and
Appendix I), and the coherent received-power upper bound with phase-alignment optimality.

## Main declarations

* `Papers.arxiv_2303_09476.fsplUserToIrs2_mul_fsplIrs1ToRx`,
  `Papers.arxiv_2303_09476.reflectedPowerIRS2_eq_reflectedPowerIRS1`,
  `Papers.arxiv_2303_09476.capturedPowerRx_eq_reflectedPowerIRS2`:
  three-hop free-space path-loss factorization and sequential per-RU reflected/captured power
  relations.
* `Papers.arxiv_2303_09476.hr_conjTranspose_mul_diagonal_apply`,
  `Papers.arxiv_2303_09476.hr_mul_diag_mul_H_conjTranspose_apply`,
  `Papers.arxiv_2303_09476.hr_mul_diag_mul_H_mul_diag_apply`,
  `Papers.arxiv_2303_09476.cascadedChannelScalar_eq_sum`:
  step-by-step matrix expansion of the cascaded dual-IRS scalar channel.
* `Papers.arxiv_2303_09476.star_eq_norm_mul_exp_neg_arg`,
  `Papers.arxiv_2303_09476.receivedPowerPolarGeneral_eq_matrix`,
  `Papers.arxiv_2303_09476.receivedPowerPolarGeneral_eq_receivedPowerPolar`,
  `Papers.arxiv_2303_09476.proposition_I`,
  `Papers.arxiv_2303_09476.proposition_I_arg`:
  polar-form equivalence between the matrix-product received power and the double-sum polar
  expression.
* `Papers.arxiv_2303_09476.coherentPowerUpperBound`,
  `Papers.arxiv_2303_09476.receivedPowerMatrix_le_coherentPowerUpperBound`,
  `Papers.arxiv_2303_09476.receivedPowerPolar_le_coherentPowerUpperBound`,
  `Papers.arxiv_2303_09476.receivedPowerPolar_eq_coherentPowerUpperBound_of_aligned`,
  `Papers.arxiv_2303_09476.receivedPowerMatrix_eq_coherentPowerUpperBound_of_aligned`:
  coherent upper bound on total received power and exact attainment under constant total phase
  alignment.

## Source correspondence

* `main.tex` (`arXiv:2303.09476v1`):
  Section II (`main.tex:418-433`, `\eqref{FSPL,total}`), Section III-A (`main.tex:485-515`,
  `P^k_{r,m}`, `\eqref{Prmn}`, `P^k_{rx,mn}`, `\eqref{Total Received Power Initial Exp}`,
  `\eqref{Total Received Power}`), phase alignment (`main.tex:538-542`, `\eqref{Solve_for_Phases}`),
  Proposition I (`main.tex:683-690`), Section IV-A (`main.tex:726`,
  `\eqref{eq:SNR-Upperbound}` numerator), and Appendix I (`main.tex:1333-1440`).

## Formalization Notes

* In Appendix I (`main.tex:1406`, `main.tex:1414`), the $1 \times M$ row vector
  $\mathbf{h}_r^H \mathbf{\Phi}_N \mathbf{H}_{mn}^H \mathbf{\Phi}_M$ is printed with an
  extraneous outer $\sum_{m=1}^M$ inside the $1 \times M$ brackets before multiplying by
  $\mathbf{h}_{t,k}^H$, and the intermediate display at `main.tex:1427` prints $e^{-j\eta_m}$,
  $e^{-j\phi_{mn}}$, and $e^{-j\psi_n}$ inside the exponent (immediately corrected at
  `main.tex:1429`). Proposition I itself (`main.tex:683-689`) holds as stated.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09476

open scoped Matrix

/-! ### 1. Free-Space Path Loss and Per-RU Power Factorizations -/

section PowerFactorization

/-- The product of the first-hop free-space path loss from user to the first IRS and the
subsequent two-hop free-space path loss to the receiver equals the total three-hop free-space
path loss. -/
theorem fsplUserToIrs2_mul_fsplIrs1ToRx
    (lam Gt Gθi1 Gθr1 Gθi2 Gθr2 Gr rtk r2 r3 : ℝ) :
    fsplUserToIrs2 lam Gt Gθi1 Gθr1 rtk * fsplIrs1ToRx lam Gθi2 Gθr2 Gr r2 r3 =
      totalFSPL lam Gt Gθi1 Gθr1 Gθi2 Gθr2 Gr rtk r2 r3 := by
  rw [fsplUserToIrs2_def, fsplIrs1ToRx_def, totalFSPL_def, div_mul_div_comm]
  ring

/-- The power reflected from the second IRS reflecting unit `n` illuminated by the first IRS
reflecting unit `m` factors through the power reflected from unit `m` of the first IRS. -/
theorem reflectedPowerIRS2_eq_reflectedPowerIRS1
    (lam Gt Gθi1 Gθr1 Gθi2 Gθr2 rtk r2 Pt : ℝ) (htm αm Hmn αn : ℂ) :
    reflectedPowerIRS2 lam Gt Gθi1 Gθr1 Gθi2 Gθr2 rtk r2 Pt htm αm Hmn αn =
      reflectedPowerIRS1 lam Gt Gθi1 Gθr1 rtk Pt htm αm *
        ((lam / (4 * Real.pi)) ^ 2 * (Gθi2 * Gθr2) * ‖Hmn‖ ^ 2 * ‖αn‖ ^ 2 / r2 ^ 2) := by
  rw [reflectedPowerIRS2_def, reflectedPowerIRS1_def,
    div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_div_comm]
  ring

/-- The captured power at the receiver via reflecting units `m` and `n` factors as the power
reflected from unit `n` of the second IRS times the third-hop free-space path gain and receiver
channel gain. -/
theorem capturedPowerRx_eq_reflectedPowerIRS2
    (lam Gt Gθi1 Gθr1 Gθi2 Gθr2 Gr rtk r2 r3 Pt : ℝ) (htm αm Hmn αn hrn : ℂ) :
    capturedPowerRx lam Gt Gθi1 Gθr1 Gθi2 Gθr2 Gr rtk r2 r3 Pt htm αm Hmn αn hrn =
      reflectedPowerIRS2 lam Gt Gθi1 Gθr1 Gθi2 Gθr2 rtk r2 Pt htm αm Hmn αn *
        ((lam / (4 * Real.pi)) ^ 2 * Gr * ‖hrn‖ ^ 2 / r3 ^ 2) := by
  rw [capturedPowerRx_def, totalFSPL_def, reflectedPowerIRS2_def,
    div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_div_comm]
  ring

end PowerFactorization

/-! ### 2. Step-by-Step Matrix Expansion of the Cascaded Channel -/

section MatrixExpansion

/-- Multiplying the conjugate transpose of the receiver channel vector on the right by a
diagonal reflection matrix scales each entry by the corresponding reflection weight. -/
theorem hr_conjTranspose_mul_diagonal_apply {N : ℕ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (φN : Fin N → ℂ) (n : Fin N) :
    (hrᴴ * Matrix.diagonal φN) 0 n = star (hr n 0) * φN n := by
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

/-- Expanding the product of the conjugate-transposed receiver channel, the second IRS diagonal
reflection matrix, and the conjugate-transposed inter-IRS channel matrix yields a sum over the
second IRS elements. -/
theorem hr_mul_diag_mul_H_conjTranspose_apply {M N : ℕ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (φN : Fin N → ℂ) (m : Fin M) :
    (hrᴴ * Matrix.diagonal φN * Hᴴ) 0 m =
      ∑ n : Fin N, star (hr n 0) * φN n * star (H m n) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hr_conjTranspose_mul_diagonal_apply, Matrix.conjTranspose_apply]

/-- Multiplying the partially cascaded row vector on the right by the first IRS diagonal
reflection matrix multiplies each `m`-th entry by `φM m`. -/
theorem hr_mul_diag_mul_H_mul_diag_apply {M N : ℕ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (φM : Fin M → ℂ) (φN : Fin N → ℂ) (m : Fin M) :
    (hrᴴ * Matrix.diagonal φN * Hᴴ * Matrix.diagonal φM) 0 m =
      (∑ n : Fin N, star (hr n 0) * φN n * star (H m n)) * φM m := by
  rw [Matrix.mul_diagonal, hr_mul_diag_mul_H_conjTranspose_apply]

/-- The scalar cascaded end-to-end channel expands into the double sum over all reflecting-unit
pairs `(m, n)` of the first and second IRSs. -/
theorem cascadedChannelScalar_eq_sum {M N : ℕ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (φM : Fin M → ℂ) (φN : Fin N → ℂ) :
    cascadedChannelScalar hr H ht φM φN =
      ∑ m : Fin M, ∑ n : Fin N,
        star (hr n 0) * φN n * star (H m n) * φM m * star (ht 0 m) := by
  rw [cascadedChannelScalar_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hr_mul_diag_mul_H_mul_diag_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.sum_mul]

end MatrixExpansion

/-! ### 3. Polar Representation and Received Power Equivalence -/

section PolarEquivalence

private theorem star_ofReal_mul_exp_I_mul (r θ : ℝ) :
    star ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
  change (starRingEnd ℂ) ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = _
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]

private theorem eq_norm_mul_exp_I_arg (z : ℂ) :
    z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
  rw [mul_comm Complex.I]
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- Every complex number `z` satisfies `star z = ‖z‖ * exp (-I * arg z)`. -/
theorem star_eq_norm_mul_exp_neg_arg (z : ℂ) :
    star z = (‖z‖ : ℂ) * Complex.exp (-Complex.I * (Complex.arg z : ℂ)) := by
  conv_lhs => rw [eq_norm_mul_exp_I_arg z]
  exact star_ofReal_mul_exp_I_mul ‖z‖ (Complex.arg z)

/-- When the complex channel entries and IRS reflection coefficients are written in polar form,
the matrix-product received power coincides with the general polar-form double-sum received power.
-/
theorem receivedPowerPolarGeneral_eq_matrix {M N : ℕ} (L Pt Ωk Ω3 : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (αM : Fin M → ℂ) (αN : Fin N → ℂ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ)
    (η : Fin M → ℝ) (ψ : Fin N → ℝ)
    (hht : ∀ m : Fin M, ht 0 m = (‖ht 0 m‖ : ℂ) * Complex.exp (Complex.I * (φt m : ℂ)))
    (hH : ∀ m : Fin M, ∀ n : Fin N,
      H m n = (‖H m n‖ : ℂ) * Complex.exp (Complex.I * (φH m n : ℂ)))
    (hhr : ∀ n : Fin N, hr n 0 = (‖hr n 0‖ : ℂ) * Complex.exp (Complex.I * (φr n : ℂ)))
    (hαM : ∀ m : Fin M, αM m = (‖αM m‖ : ℂ) * Complex.exp (-Complex.I * (η m : ℂ)))
    (hαN : ∀ n : Fin N, αN n = (‖αN n‖ : ℂ) * Complex.exp (-Complex.I * (ψ n : ℂ))) :
    receivedPowerMatrix L Pt Ωk Ω3 hr H ht αM αN =
      receivedPowerPolarGeneral L Pt Ωk Ω3 ht H hr αM αN φt φH φr η ψ := by
  rw [receivedPowerMatrix_def, receivedPowerPolarGeneral_def]
  have hscalar :
      (Real.sqrt L : ℂ) * Complex.exp (-Complex.I * (Ω3 : ℂ)) *
          cascadedChannelScalar hr H ht αM αN * Complex.exp (-Complex.I * (Ωk : ℂ)) =
        (Real.sqrt L : ℂ) *
          ∑ m : Fin M, ∑ n : Fin N,
            ((‖ht 0 m‖ * ‖αM m‖ * ‖H m n‖ * ‖αN n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
              Complex.exp (-Complex.I *
                ((φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 : ℝ) : ℂ)) := by
    rw [cascadedChannelScalar_eq_sum]
    have hmul :
        (Real.sqrt L : ℂ) * Complex.exp (-Complex.I * (Ω3 : ℂ)) *
            (∑ m : Fin M, ∑ n : Fin N,
              star (hr n 0) * αN n * star (H m n) * αM m * star (ht 0 m)) *
            Complex.exp (-Complex.I * (Ωk : ℂ)) =
          (Real.sqrt L : ℂ) *
            (Complex.exp (-Complex.I * (Ω3 : ℂ)) *
              (∑ m : Fin M, ∑ n : Fin N,
                star (hr n 0) * αN n * star (H m n) * αM m * star (ht 0 m)) *
              Complex.exp (-Complex.I * (Ωk : ℂ))) := by
      ring
    rw [hmul]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    conv_lhs =>
      rw [hhr n, hH m n, hht m, hαN n, hαM m,
        star_ofReal_mul_exp_I_mul, star_ofReal_mul_exp_I_mul, star_ofReal_mul_exp_I_mul]
    have hexp :
        Complex.exp (-Complex.I * (Ω3 : ℂ)) *
            ((‖hr n 0‖ : ℂ) * Complex.exp (-Complex.I * (φr n : ℂ)) *
              ((‖αN n‖ : ℂ) * Complex.exp (-Complex.I * (ψ n : ℂ))) *
              ((‖H m n‖ : ℂ) * Complex.exp (-Complex.I * (φH m n : ℂ))) *
              ((‖αM m‖ : ℂ) * Complex.exp (-Complex.I * (η m : ℂ))) *
              ((‖ht 0 m‖ : ℂ) * Complex.exp (-Complex.I * (φt m : ℂ)))) *
            Complex.exp (-Complex.I * (Ωk : ℂ)) =
          ((‖ht 0 m‖ * ‖αM m‖ * ‖H m n‖ * ‖αN n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (φt m : ℂ)) * Complex.exp (-Complex.I * (η m : ℂ)) *
              Complex.exp (-Complex.I * (φH m n : ℂ)) * Complex.exp (-Complex.I * (ψ n : ℂ)) *
              Complex.exp (-Complex.I * (φr n : ℂ)) * Complex.exp (-Complex.I * (Ωk : ℂ)) *
              Complex.exp (-Complex.I * (Ω3 : ℂ))) := by
      push_cast
      ring
    rw [hexp]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hscalar]

/-- Under unit-modulus reflection constraints on both IRSs, the general polar-form received
power reduces to the unit-modulus polar-form received power. -/
theorem receivedPowerPolarGeneral_eq_receivedPowerPolar {M N : ℕ} (L Pt Ωk Ω3 : ℝ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (αM : Fin M → ℂ) (αN : Fin N → ℂ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ)
    (η : Fin M → ℝ) (ψ : Fin N → ℝ)
    (hM : IsUnitModulusReflection αM) (hN : IsUnitModulusReflection αN) :
    receivedPowerPolarGeneral L Pt Ωk Ω3 ht H hr αM αN φt φH φr η ψ =
      receivedPowerPolar L Pt Ωk Ω3 ht H hr φt φH φr η ψ := by
  rw [isUnitModulusReflection_iff_norm_eq_one] at hM hN
  rw [receivedPowerPolarGeneral_def, receivedPowerPolar_def]
  simp_rw [hM, hN, mul_one]

/-- For unit-modulus IRS phase-shift vectors and polar channel representations, the
matrix-product total received power equals the unit-modulus polar double-sum received power. -/
theorem proposition_I {M N : ℕ} (L Pt Ωk Ω3 : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ)
    (η : Fin M → ℝ) (ψ : Fin N → ℝ)
    (hht : ∀ m : Fin M, ht 0 m = (‖ht 0 m‖ : ℂ) * Complex.exp (Complex.I * (φt m : ℂ)))
    (hH : ∀ m : Fin M, ∀ n : Fin N,
      H m n = (‖H m n‖ : ℂ) * Complex.exp (Complex.I * (φH m n : ℂ)))
    (hhr : ∀ n : Fin N, hr n 0 = (‖hr n 0‖ : ℂ) * Complex.exp (Complex.I * (φr n : ℂ))) :
    receivedPowerMatrix L Pt Ωk Ω3 hr H ht (phaseShiftVec η) (phaseShiftVec ψ) =
      receivedPowerPolar L Pt Ωk Ω3 ht H hr φt φH φr η ψ := by
  have hαM : ∀ m : Fin M,
      phaseShiftVec η m =
        (‖phaseShiftVec η m‖ : ℂ) * Complex.exp (-Complex.I * (η m : ℂ)) := fun m ↦ by
    rw [norm_phaseShiftVec, Complex.ofReal_one, one_mul, phaseShiftVec_apply]
  have hαN : ∀ n : Fin N,
      phaseShiftVec ψ n =
        (‖phaseShiftVec ψ n‖ : ℂ) * Complex.exp (-Complex.I * (ψ n : ℂ)) := fun n ↦ by
    rw [norm_phaseShiftVec, Complex.ofReal_one, one_mul, phaseShiftVec_apply]
  rw [receivedPowerPolarGeneral_eq_matrix L Pt Ωk Ω3 hr H ht (phaseShiftVec η)
      (phaseShiftVec ψ) φt φH φr η ψ hht hH hhr hαM hαN]
  exact receivedPowerPolarGeneral_eq_receivedPowerPolar L Pt Ωk Ω3 ht H hr
    (phaseShiftVec η) (phaseShiftVec ψ) φt φH φr η ψ
    (isUnitModulusReflection_phaseShiftVec η) (isUnitModulusReflection_phaseShiftVec ψ)

/-- Unconditional polar equivalence for the matrix-product total received power using the
principal arguments `Complex.arg` of the channel matrix entries. -/
theorem proposition_I_arg {M N : ℕ} (L Pt Ωk Ω3 : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ)
    (η : Fin M → ℝ) (ψ : Fin N → ℝ) :
    receivedPowerMatrix L Pt Ωk Ω3 hr H ht (phaseShiftVec η) (phaseShiftVec ψ) =
      receivedPowerPolar L Pt Ωk Ω3 ht H hr
        (fun m ↦ Complex.arg (ht 0 m))
        (fun m n ↦ Complex.arg (H m n))
        (fun n ↦ Complex.arg (hr n 0))
        η ψ :=
  proposition_I L Pt Ωk Ω3 hr H ht _ _ _ η ψ
    (fun m ↦ eq_norm_mul_exp_I_arg (ht 0 m))
    (fun m n ↦ eq_norm_mul_exp_I_arg (H m n))
    (fun n ↦ eq_norm_mul_exp_I_arg (hr n 0))

end PolarEquivalence

/-! ### 4. Coherent Power Upper Bound and Phase Alignment Optimality -/

section CoherentUpperBound

/-- Coherent power upper bound $L P_t (\sum_m \sum_n |h_{t,m}| |H_{mn}| |h_{rn}|)^2$ achieved
when all cascaded paths add constructively in phase under unit-modulus reflections. -/
def coherentPowerUpperBound {M N : ℕ} (L Pt : ℝ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) : ℝ :=
  L * Pt * (∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖) ^ 2

/-- Definitional expansion of `coherentPowerUpperBound`. -/
theorem coherentPowerUpperBound_def {M N : ℕ} (L Pt : ℝ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) :
    coherentPowerUpperBound L Pt ht H hr =
      L * Pt * (∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖) ^ 2 := by
  rfl

/-- Nonnegativity of `coherentPowerUpperBound` whenever `0 ≤ L` and `0 ≤ Pt`. -/
theorem coherentPowerUpperBound_nonneg {M N : ℕ} {L Pt : ℝ}
    (ht : Matrix (Fin 1) (Fin M) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (hL : 0 ≤ L) (hPt : 0 ≤ Pt) :
    0 ≤ coherentPowerUpperBound L Pt ht H hr := by
  rw [coherentPowerUpperBound_def]
  exact mul_nonneg (mul_nonneg hL hPt) (sq_nonneg _)

private theorem norm_exp_neg_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  have h : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Under unit-modulus reflection constraints and nonnegative path-loss and transmit-power
parameters, the matrix-product received power is bounded above by the coherent upper bound. -/
theorem receivedPowerMatrix_le_coherentPowerUpperBound {M N : ℕ} (L Pt Ωk Ω3 : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (φM : Fin M → ℂ) (φN : Fin N → ℂ)
    (hL : 0 ≤ L) (hPt : 0 ≤ Pt)
    (hM : IsUnitModulusReflection φM) (hN : IsUnitModulusReflection φN) :
    receivedPowerMatrix L Pt Ωk Ω3 hr H ht φM φN ≤
      coherentPowerUpperBound L Pt ht H hr := by
  rw [isUnitModulusReflection_iff_norm_eq_one] at hM hN
  rw [receivedPowerMatrix_def, coherentPowerUpperBound_def]
  have hnorm_inner :
      ‖cascadedChannelScalar hr H ht φM φN‖ ≤
        ∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ := by
    rw [cascadedChannelScalar_eq_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    simp only [norm_mul, norm_star, hM m, hN n, mul_one]
    exact le_of_eq (by ring)
  have hnorm :
      ‖(Real.sqrt L : ℂ) * Complex.exp (-Complex.I * (Ω3 : ℂ)) *
          cascadedChannelScalar hr H ht φM φN * Complex.exp (-Complex.I * (Ωk : ℂ))‖ ≤
        Real.sqrt L * ∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg L),
      norm_exp_neg_I_mul_ofReal, mul_one]
    exact mul_le_mul_of_nonneg_left hnorm_inner (Real.sqrt_nonneg L)
  have hsq :
      ‖(Real.sqrt L : ℂ) * Complex.exp (-Complex.I * (Ω3 : ℂ)) *
          cascadedChannelScalar hr H ht φM φN * Complex.exp (-Complex.I * (Ωk : ℂ))‖ ^ 2 ≤
        L * (∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖) ^ 2 := by
    calc
      ‖(Real.sqrt L : ℂ) * Complex.exp (-Complex.I * (Ω3 : ℂ)) *
          cascadedChannelScalar hr H ht φM φN * Complex.exp (-Complex.I * (Ωk : ℂ))‖ ^ 2
        ≤ (Real.sqrt L *
            ∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (Real.sqrt L) ^ 2 *
            (∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖) ^ 2 := by ring
      _ = L * (∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖) ^ 2 := by
          rw [Real.sq_sqrt hL]
  calc
    ‖(Real.sqrt L : ℂ) * Complex.exp (-Complex.I * (Ω3 : ℂ)) *
        cascadedChannelScalar hr H ht φM φN * Complex.exp (-Complex.I * (Ωk : ℂ))‖ ^ 2 * Pt
      ≤ L * (∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖) ^ 2 * Pt :=
        mul_le_mul_of_nonneg_right hsq hPt
    _ = L * Pt * (∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖) ^ 2 := by ring

/-- For any channel and IRS phase configurations, the unit-modulus polar-form received power is
bounded above by the coherent upper bound when `0 ≤ L` and `0 ≤ Pt`. -/
theorem receivedPowerPolar_le_coherentPowerUpperBound {M N : ℕ} (L Pt Ωk Ω3 : ℝ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (hr : Matrix (Fin N) (Fin 1) ℂ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ)
    (η : Fin M → ℝ) (ψ : Fin N → ℝ)
    (hL : 0 ≤ L) (hPt : 0 ≤ Pt) :
    receivedPowerPolar L Pt Ωk Ω3 ht H hr φt φH φr η ψ ≤
      coherentPowerUpperBound L Pt ht H hr := by
  rw [receivedPowerPolar_def, coherentPowerUpperBound_def]
  have hsum_nonneg : ∀ m : Fin M, ∀ n : Fin N, 0 ≤ ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ :=
    fun m n ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hnorm_sum :
      ‖∑ m : Fin M, ∑ n : Fin N,
          ((‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
            Complex.exp (-Complex.I *
              ((φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 : ℝ) : ℂ))‖ ≤
        ∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hsum_nonneg m n),
      norm_exp_neg_I_mul_ofReal, mul_one]
  have hnorm :
      ‖(Real.sqrt L : ℂ) *
          ∑ m : Fin M, ∑ n : Fin N,
            ((‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
              Complex.exp (-Complex.I *
                ((φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 : ℝ) : ℂ))‖ ≤
        Real.sqrt L * ∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg L)]
    exact mul_le_mul_of_nonneg_left hnorm_sum (Real.sqrt_nonneg L)
  have hsq :
      ‖(Real.sqrt L : ℂ) *
          ∑ m : Fin M, ∑ n : Fin N,
            ((‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
              Complex.exp (-Complex.I *
                ((φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 : ℝ) : ℂ))‖ ^ 2 ≤
        L * (∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖) ^ 2 := by
    calc
      ‖(Real.sqrt L : ℂ) *
          ∑ m : Fin M, ∑ n : Fin N,
            ((‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
              Complex.exp (-Complex.I *
                ((φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 : ℝ) : ℂ))‖ ^ 2
        ≤ (Real.sqrt L *
            ∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (Real.sqrt L) ^ 2 *
            (∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖) ^ 2 := by ring
      _ = L * (∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖) ^ 2 := by
          rw [Real.sq_sqrt hL]
  calc
    ‖(Real.sqrt L : ℂ) *
        ∑ m : Fin M, ∑ n : Fin N,
          ((‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
            Complex.exp (-Complex.I *
              ((φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 : ℝ) : ℂ))‖ ^ 2 * Pt
      ≤ L * (∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖) ^ 2 * Pt :=
        mul_le_mul_of_nonneg_right hsq hPt
    _ = L * Pt * (∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖) ^ 2 := by ring

/-- When all cascaded paths share a constant total phase `ν` and `0 ≤ L`, the unit-modulus
polar-form received power achieves the coherent upper bound. -/
theorem receivedPowerPolar_eq_coherentPowerUpperBound_of_aligned {M N : ℕ}
    (L Pt Ωk Ω3 ν : ℝ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (hr : Matrix (Fin N) (Fin 1) ℂ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ)
    (η : Fin M → ℝ) (ψ : Fin N → ℝ)
    (hL : 0 ≤ L)
    (halign : ∀ m : Fin M, ∀ n : Fin N,
      φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 = ν) :
    receivedPowerPolar L Pt Ωk Ω3 ht H hr φt φH φr η ψ =
      coherentPowerUpperBound L Pt ht H hr := by
  rw [receivedPowerPolar_def, coherentPowerUpperBound_def]
  have hsum_eq :
      (∑ m : Fin M, ∑ n : Fin N,
          ((‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
            Complex.exp (-Complex.I *
              ((φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 : ℝ) : ℂ))) =
        ((∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ν : ℂ)) := by
    have h1 :
        (∑ m : Fin M, ∑ n : Fin N,
            ((‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
              Complex.exp (-Complex.I *
                ((φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 : ℝ) : ℂ))) =
          ∑ m : Fin M, ∑ n : Fin N,
            ((‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (ν : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      rw [halign m n]
    rw [h1]
    simp_rw [← Finset.sum_mul]
    push_cast
    rfl
  have hS_nonneg : 0 ≤ ∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  rw [hsum_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg L),
    Complex.norm_real, Real.norm_of_nonneg hS_nonneg, norm_exp_neg_I_mul_ofReal, mul_one,
    mul_pow, Real.sq_sqrt hL]
  ring

/-- Under polar channel representations, if all cascaded paths share a constant total phase `ν`
and `0 ≤ L`, then the matrix-product received power achieves the coherent upper bound. -/
theorem receivedPowerMatrix_eq_coherentPowerUpperBound_of_aligned {M N : ℕ}
    (L Pt Ωk Ω3 ν : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ)
    (η : Fin M → ℝ) (ψ : Fin N → ℝ)
    (hL : 0 ≤ L)
    (hht : ∀ m : Fin M, ht 0 m = (‖ht 0 m‖ : ℂ) * Complex.exp (Complex.I * (φt m : ℂ)))
    (hH : ∀ m : Fin M, ∀ n : Fin N,
      H m n = (‖H m n‖ : ℂ) * Complex.exp (Complex.I * (φH m n : ℂ)))
    (hhr : ∀ n : Fin N, hr n 0 = (‖hr n 0‖ : ℂ) * Complex.exp (Complex.I * (φr n : ℂ)))
    (halign : ∀ m : Fin M, ∀ n : Fin N,
      φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 = ν) :
    receivedPowerMatrix L Pt Ωk Ω3 hr H ht (phaseShiftVec η) (phaseShiftVec ψ) =
      coherentPowerUpperBound L Pt ht H hr := by
  rw [proposition_I L Pt Ωk Ω3 hr H ht φt φH φr η ψ hht hH hhr]
  exact receivedPowerPolar_eq_coherentPowerUpperBound_of_aligned
    L Pt Ωk Ω3 ν ht H hr φt φH φr η ψ hL halign

/-- Unconditional phase-alignment optimality for the matrix-product received power using the
principal arguments `Complex.arg` of the channel entries. -/
theorem receivedPowerMatrix_eq_coherentPowerUpperBound_of_aligned_arg {M N : ℕ}
    (L Pt Ωk Ω3 ν : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ)
    (η : Fin M → ℝ) (ψ : Fin N → ℝ)
    (hL : 0 ≤ L)
    (halign : ∀ m : Fin M, ∀ n : Fin N,
      Complex.arg (ht 0 m) + η m + Complex.arg (H m n) + ψ n + Complex.arg (hr n 0) +
        Ωk + Ω3 = ν) :
    receivedPowerMatrix L Pt Ωk Ω3 hr H ht (phaseShiftVec η) (phaseShiftVec ψ) =
      coherentPowerUpperBound L Pt ht H hr := by
  rw [proposition_I_arg]
  exact receivedPowerPolar_eq_coherentPowerUpperBound_of_aligned
    L Pt Ωk Ω3 ν ht H hr _ _ _ η ψ hL halign

end CoherentUpperBound

end Papers.arxiv_2303_09476
