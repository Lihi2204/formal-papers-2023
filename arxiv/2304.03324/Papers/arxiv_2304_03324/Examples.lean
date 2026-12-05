module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional
   Donoho-Stark-Elad-Bruckstein-Ricaud-Torrésani Uncertainty Principle", arXiv:2304.03324 (v2),
   https://arxiv.org/abs/2304.03324v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03324.Uncertainty

/-!
# Non-Vacuity Witnesses and Sharpness Examples

Concrete intended-domain witnesses verifying non-vacuity and sharpness for the definitions and
theorems of `arXiv:2304.03324v2` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Redundant Parseval `2`-Schauder frame (`n = 3 > dim = 2`)**: the Mercedes-Benz Parseval
   frame (`mercedesBenzFrame`) in `EuclideanSpace ℝ (Fin 2)` induces a genuinely non-orthonormal
   `2`-Schauder frame of cardinality `3`, paired with the standard orthonormal basis of
   cardinality `2` in `functional_donoho_stark`.
2. **Non-Hilbert `p`-Schauder frames (`p = 3 ≠ 2`, `q = 3 / 2`)**: canonical `3`-Schauder frame
   on `PiLp (ENNReal.ofReal 3) (fun _ : Fin 3 ↦ ℝ)` and redundant `4`-element `3`-Schauder frame
   on `PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ)` (`n = 4 > dim = 2`) paired with the
   `2`-element canonical frame (`m = 2`), achieving exact equality in both inequalities of
   `functional_donoho_stark`.
3. **Sharpness / equality witness (`Question` at lines 238–240 of `DONOHO-STARK.tex`)**: for every
   `d ≥ 1`, the first standard basis vector `e₀ ∈ ℂ^d` has time support `1` and Fourier support
   `d`, achieving exact equality in `functional_donoho_stark` (at `p = q = 2`) and
   `donoho_stark_uncertainty`.

## Main declarations

* `Papers.arxiv_2304_03324.mercedesBenzFrame`: the 3-vector Mercedes-Benz Parseval frame in `ℝ²`.
* `Papers.arxiv_2304_03324.mercedesBenzFrame_def`: definitional equation for `mercedesBenzFrame`.
* `Papers.arxiv_2304_03324.isParseval_mercedesBenzFrame`: direct proof that `mercedesBenzFrame`
  is a Parseval frame via `FiniteFrame.isParseval_iff`.
* `Papers.arxiv_2304_03324.norm_mercedesBenzFrame_zero_ne_one`: witness that
  `mercedesBenzFrame` is genuinely non-orthonormal (`‖mercedesBenzFrame 0‖ ≠ 1`).
* `Papers.arxiv_2304_03324.isPSchauderFrame_mercedesBenzFrame`: `2`-Schauder frame induced by
  `mercedesBenzFrame`.
* `Papers.arxiv_2304_03324.mercedesBenz_and_basisFun_uncertainty`: joint satisfiability of
  `functional_donoho_stark` for `mercedesBenzFrame` (`n = 3`) and `basisFun` (`m = 2`).
* `Papers.arxiv_2304_03324.mercedesBenz_concrete_uncertainty_witness`: explicit support
  cardinalities (`3` and `1`), cross-coherence (`√(2 / 3)`), and uncertainty bounds at `e₀ ∈ ℝ²`.
* `Papers.arxiv_2304_03324.nonHilbert_three_schauder_frame_witness`: joint satisfiability of
  `functional_donoho_stark` at `(p, q) = (3, 3 / 2)` on `ℓ³(Fin 3)`.
* `Papers.arxiv_2304_03324.redundant_three_schauder_frame_witness`: redundant `4`-element
  `3`-Schauder frame paired with the `2`-element canonical frame on `ℓ³(Fin 2)`, achieving exact
  equality in both inequalities of `functional_donoho_stark`.
* `Papers.arxiv_2304_03324.equality_witness_basisFun_zero`: exact equality in
  `functional_donoho_stark` and `donoho_stark_uncertainty` at `e₀ ∈ ℂ^d`.

## Source correspondence

* `DONOHO-STARK.tex`, Section 2, Definition `\label{PSF}`, Theorem `\label{FDS}`, and Question
  (lines 238–240).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_03324

section MercedesBenzWitness

open scoped InnerProductSpace

/-- The 3-vector Mercedes-Benz Parseval frame in `EuclideanSpace ℝ (Fin 2)`:
`τ 0 = (√(2/3), 0)`, `τ 1 = (-1/√6, 1/√2)`, `τ 2 = (-1/√6, -1/√2)`. -/
noncomputable def mercedesBenzFrame : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![Real.sqrt (2 / 3), 0],
    WithLp.toLp 2 ![-(Real.sqrt 6)⁻¹, (Real.sqrt 2)⁻¹],
    WithLp.toLp 2 ![-(Real.sqrt 6)⁻¹, -(Real.sqrt 2)⁻¹]]

/-- Definitional equation for `mercedesBenzFrame`. -/
theorem mercedesBenzFrame_def :
    mercedesBenzFrame =
      ![WithLp.toLp 2 ![Real.sqrt (2 / 3), 0],
        WithLp.toLp 2 ![-(Real.sqrt 6)⁻¹, (Real.sqrt 2)⁻¹],
        WithLp.toLp 2 ![-(Real.sqrt 6)⁻¹, -(Real.sqrt 2)⁻¹]] := by rfl

/-- `mercedesBenzFrame` is a Parseval frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isParseval_mercedesBenzFrame : FiniteFrame.IsParseval ℝ mercedesBenzFrame := by
  rw [FiniteFrame.isParseval_iff]
  intro x
  rw [Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  change (x 0 * mercedesBenzFrame 0 0 + x 1 * mercedesBenzFrame 0 1) ^ 2 +
      (x 0 * mercedesBenzFrame 1 0 + x 1 * mercedesBenzFrame 1 1) ^ 2 +
      (x 0 * mercedesBenzFrame 2 0 + x 1 * mercedesBenzFrame 2 1) ^ 2 =
    x 0 ^ 2 + x 1 ^ 2
  have h00 : mercedesBenzFrame 0 0 = Real.sqrt (2 / 3) := rfl
  have h01 : mercedesBenzFrame 0 1 = 0 := rfl
  have h10 : mercedesBenzFrame 1 0 = -(Real.sqrt 6)⁻¹ := rfl
  have h11 : mercedesBenzFrame 1 1 = (Real.sqrt 2)⁻¹ := rfl
  have h20 : mercedesBenzFrame 2 0 = -(Real.sqrt 6)⁻¹ := rfl
  have h21 : mercedesBenzFrame 2 1 = -(Real.sqrt 2)⁻¹ := rfl
  rw [h00, h01, h10, h11, h20, h21]
  have h23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv6 : (Real.sqrt 6)⁻¹ ^ 2 = 1 / 6 := by
    rw [inv_pow, h6]
    norm_num
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, h2]
    norm_num
  ring_nf
  rw [h23, hinv6, hinv2]
  ring

private lemma mercedesBenzFrame_00 : mercedesBenzFrame 0 0 = Real.sqrt (2 / 3) := rfl

private lemma mercedesBenzFrame_01 : mercedesBenzFrame 0 1 = 0 := rfl

private lemma mercedesBenzFrame_10 : mercedesBenzFrame 1 0 = -(Real.sqrt 6)⁻¹ := rfl

private lemma mercedesBenzFrame_11 : mercedesBenzFrame 1 1 = (Real.sqrt 2)⁻¹ := rfl

private lemma mercedesBenzFrame_20 : mercedesBenzFrame 2 0 = -(Real.sqrt 6)⁻¹ := rfl

private lemma mercedesBenzFrame_21 : mercedesBenzFrame 2 1 = -(Real.sqrt 2)⁻¹ := rfl

private lemma inv_sqrt_six_le_sqrt_two_thirds : (Real.sqrt 6)⁻¹ ≤ Real.sqrt (2 / 3) := by
  have hsq : ((Real.sqrt 6)⁻¹) ^ 2 ≤ (Real.sqrt (2 / 3)) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  exact (sq_le_sq₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp hsq

private lemma inv_sqrt_two_le_sqrt_two_thirds : (Real.sqrt 2)⁻¹ ≤ Real.sqrt (2 / 3) := by
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 ≤ (Real.sqrt (2 / 3)) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  exact (sq_le_sq₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp hsq

/-- `mercedesBenzFrame 0` has norm `√(2 / 3) ≠ 1`, witnessing that `mercedesBenzFrame` is
genuinely non-orthonormal. -/
theorem norm_mercedesBenzFrame_zero_ne_one : ‖mercedesBenzFrame 0‖ ≠ 1 := by
  intro h1
  have hsq : ‖mercedesBenzFrame 0‖ ^ 2 = 1 := by rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mercedesBenzFrame_00,
    mercedesBenzFrame_01] at hsq
  simp only [Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at hsq
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- `mercedesBenzFrame` induces a genuine non-orthogonal `2`-Schauder frame of cardinality `3`
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isPSchauderFrame_mercedesBenzFrame :
    IsPSchauderFrame ℝ 2 (parsevalDualFrame ℝ mercedesBenzFrame) mercedesBenzFrame :=
  isPSchauderFrame_of_isParseval isParseval_mercedesBenzFrame

/-- Joint satisfiability of `functional_donoho_stark` on `EuclideanSpace ℝ (Fin 2)` for two
`2`-Schauder frames of unequal cardinalities (`n = 3` and `m = 2`). -/
theorem mercedesBenz_and_basisFun_uncertainty {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    (1 / crossCoherence (parsevalDualFrame ℝ mercedesBenzFrame)
      (EuclideanSpace.basisFun (Fin 2) ℝ) ≤
      (supportCard (parsevalDualFrame ℝ mercedesBenzFrame) x : ℝ) ^ ((1 : ℝ) / 2) *
        (supportCard (parsevalDualFrame ℝ (EuclideanSpace.basisFun (Fin 2) ℝ)) x : ℝ) ^
          ((1 : ℝ) / 2)) ∧
    (1 / crossCoherence (parsevalDualFrame ℝ (EuclideanSpace.basisFun (Fin 2) ℝ))
      mercedesBenzFrame ≤
      (supportCard (parsevalDualFrame ℝ (EuclideanSpace.basisFun (Fin 2) ℝ)) x : ℝ) ^
        ((1 : ℝ) / 2) *
        (supportCard (parsevalDualFrame ℝ mercedesBenzFrame) x : ℝ) ^ ((1 : ℝ) / 2)) := by
  have hconj22 : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  exact functional_donoho_stark hconj22 isPSchauderFrame_mercedesBenzFrame
    (isPSchauderFrame_of_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ)) hx

/-- Concrete evaluation of `functional_donoho_stark` on `mercedesBenzFrame` (cardinality `3`) and
`EuclideanSpace.basisFun (Fin 2) ℝ` (cardinality `2`) at `x = EuclideanSpace.basisFun (Fin 2) ℝ 0`:
all `3` Mercedes-Benz coefficients are nonzero (`supportCard = 3`), the standard basis support is
`1`, both cross-coherences equal `√(2 / 3)`, and both uncertainty inequalities hold. -/
theorem mercedesBenz_concrete_uncertainty_witness :
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    x ≠ 0 ∧
    supportCard (parsevalDualFrame ℝ mercedesBenzFrame) x = 3 ∧
    supportCard (parsevalDualFrame ℝ (EuclideanSpace.basisFun (Fin 2) ℝ)) x = 1 ∧
    crossCoherence (parsevalDualFrame ℝ mercedesBenzFrame)
      (EuclideanSpace.basisFun (Fin 2) ℝ) = Real.sqrt (2 / 3) ∧
    crossCoherence (parsevalDualFrame ℝ (EuclideanSpace.basisFun (Fin 2) ℝ))
      mercedesBenzFrame = Real.sqrt (2 / 3) ∧
    (1 / crossCoherence (parsevalDualFrame ℝ mercedesBenzFrame)
      (EuclideanSpace.basisFun (Fin 2) ℝ) ≤
      (supportCard (parsevalDualFrame ℝ mercedesBenzFrame) x : ℝ) ^ ((1 : ℝ) / 2) *
        (supportCard (parsevalDualFrame ℝ (EuclideanSpace.basisFun (Fin 2) ℝ)) x : ℝ) ^
          ((1 : ℝ) / 2)) ∧
    (1 / crossCoherence (parsevalDualFrame ℝ (EuclideanSpace.basisFun (Fin 2) ℝ))
      mercedesBenzFrame ≤
      (supportCard (parsevalDualFrame ℝ (EuclideanSpace.basisFun (Fin 2) ℝ)) x : ℝ) ^
        ((1 : ℝ) / 2) *
        (supportCard (parsevalDualFrame ℝ mercedesBenzFrame) x : ℝ) ^ ((1 : ℝ) / 2)) := by
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have hx : x ≠ 0 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 0
  have hsupp_mb : supportCard (parsevalDualFrame ℝ mercedesBenzFrame) x = 3 := by
    rw [supportCard_eq_card_filter]
    have hall : (Finset.univ.filter fun j : Fin 3 ↦
        parsevalDualFrame ℝ mercedesBenzFrame j x ≠ 0) = Finset.univ := by
      ext j
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, iff_true, parsevalDualFrame_apply, x]
      rw [real_inner_comm, EuclideanSpace.basisFun_inner]
      fin_cases j
      · change mercedesBenzFrame 0 0 ≠ 0
        rw [mercedesBenzFrame_00]
        exact (Real.sqrt_pos.mpr (by norm_num)).ne'
      · change mercedesBenzFrame 1 0 ≠ 0
        rw [mercedesBenzFrame_10]
        exact neg_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
      · change mercedesBenzFrame 2 0 ≠ 0
        rw [mercedesBenzFrame_20]
        exact neg_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hsupp_std : supportCard (parsevalDualFrame ℝ (EuclideanSpace.basisFun (Fin 2) ℝ)) x = 1 := by
    rw [supportCard_parsevalDualFrame, frameSupportCard_orthonormalBasis]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).supportCard_basis_self 0
  have hcoh1 : crossCoherence (parsevalDualFrame ℝ mercedesBenzFrame)
      (EuclideanSpace.basisFun (Fin 2) ℝ) = Real.sqrt (2 / 3) := by
    refine le_antisymm ?_ ?_
    · rw [crossCoherence_le_iff (Real.sqrt_nonneg _)]
      intro j k
      rw [parsevalDualFrame_apply, real_inner_comm, EuclideanSpace.basisFun_inner,
        Real.norm_eq_abs]
      fin_cases j <;> fin_cases k
      · change |mercedesBenzFrame 0 0| ≤ _
        rw [mercedesBenzFrame_00, abs_of_nonneg (Real.sqrt_nonneg _)]
      · change |mercedesBenzFrame 0 1| ≤ _
        rw [mercedesBenzFrame_01, abs_zero]
        exact Real.sqrt_nonneg _
      · change |mercedesBenzFrame 1 0| ≤ _
        rw [mercedesBenzFrame_10, abs_neg, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact inv_sqrt_six_le_sqrt_two_thirds
      · change |mercedesBenzFrame 1 1| ≤ _
        rw [mercedesBenzFrame_11, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact inv_sqrt_two_le_sqrt_two_thirds
      · change |mercedesBenzFrame 2 0| ≤ _
        rw [mercedesBenzFrame_20, abs_neg, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact inv_sqrt_six_le_sqrt_two_thirds
      · change |mercedesBenzFrame 2 1| ≤ _
        rw [mercedesBenzFrame_21, abs_neg, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact inv_sqrt_two_le_sqrt_two_thirds
    · calc
        Real.sqrt (2 / 3) =
            ‖parsevalDualFrame ℝ mercedesBenzFrame 0 (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ := by
          rw [parsevalDualFrame_apply, real_inner_comm, EuclideanSpace.basisFun_inner,
            mercedesBenzFrame_00, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ crossCoherence (parsevalDualFrame ℝ mercedesBenzFrame)
              (EuclideanSpace.basisFun (Fin 2) ℝ) :=
          norm_apply_le_crossCoherence _ _ 0 0
  have hcoh2 : crossCoherence (parsevalDualFrame ℝ (EuclideanSpace.basisFun (Fin 2) ℝ))
      mercedesBenzFrame = Real.sqrt (2 / 3) := by
    rw [← frameMutualCoherence_def, frameMutualCoherence_symm, frameMutualCoherence_def, hcoh1]
  have hunc := mercedesBenz_and_basisFun_uncertainty hx
  exact ⟨hx, hsupp_mb, hsupp_std, hcoh1, hcoh2, hunc.1, hunc.2⟩

end MercedesBenzWitness

section NonHilbertWitness

/-- Non-Hilbert `p`-Schauder frame witness at `p = 3` (`q = 3 / 2`) on
`PiLp (ENNReal.ofReal 3) (fun _ : Fin 3 ↦ ℝ)`: the canonical coordinate functionals and basis
form a `3`-Schauder frame satisfying `functional_donoho_stark`. -/
theorem nonHilbert_three_schauder_frame_witness :
    let _ : Fact (1 ≤ ENNReal.ofReal 3) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
    let f := coordFunctionalLp (𝕜 := ℝ) (ι := Fin 3) 3
    let τ := stdBasisLp (𝕜 := ℝ) (ι := Fin 3) 3
    let x := stdBasisLp (𝕜 := ℝ) (ι := Fin 3) 3 0
    IsPSchauderFrame ℝ 3 f τ ∧ x ≠ 0 ∧
      1 / crossCoherence f τ ≤
        (supportCard f x : ℝ) ^ ((1 : ℝ) / 3) *
          (supportCard f x : ℝ) ^ ((1 : ℝ) / (3 / 2 : ℝ)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 3) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  let f := coordFunctionalLp (𝕜 := ℝ) (ι := Fin 3) 3
  let τ := stdBasisLp (𝕜 := ℝ) (ι := Fin 3) 3
  let x := stdBasisLp (𝕜 := ℝ) (ι := Fin 3) 3 0
  have hf : IsPSchauderFrame ℝ 3 f τ := isPSchauderFrame_stdBasisLp (by norm_num)
  have hx : x ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [x] at h00
  have hconj : (3 : ℝ).HolderConjugate (3 / 2) := ⟨by norm_num, by norm_num, by norm_num⟩
  exact ⟨hf, hx, (functional_donoho_stark hconj hf hf hx).1⟩

private lemma norm_coordFunctionalLp_smul_stdBasisLp (k i : Fin 2) (a : ℝ) :
    let _ : Fact (1 ≤ ENNReal.ofReal 3) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
    ‖coordFunctionalLp (𝕜 := ℝ) (ι := Fin 2) 3 k (a • stdBasisLp (𝕜 := ℝ) (ι := Fin 2) 3 i)‖ =
      if k = i then |a| else 0 := by
  let _ : Fact (1 ≤ ENNReal.ofReal 3) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  rw [coordFunctionalLp_apply, PiLp.smul_apply, stdBasisLp_apply, Pi.single_apply]
  split_ifs with h <;> simp

/-- Redundant non-Hilbert `3`-Schauder frame witness (`n = 4 > dim = 2`, `p = 3`, `q = 3 / 2`)
on `PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ)`: splitting each canonical coordinate functional
into two equal `ℓ³`-weighted copies yields a `4`-element `3`-Schauder frame `(f, τ)` whose pairing
with the `2`-element canonical frame `(g, ω)` at `x = δ₀` achieves exact equality in both
inequalities of `functional_donoho_stark` with unequal frame cardinalities (`4 ≠ 2`). -/
theorem redundant_three_schauder_frame_witness :
    let _ : Fact (1 ≤ ENNReal.ofReal 3) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
    let c : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 3)
    let ζ₀ := coordFunctionalLp (𝕜 := ℝ) (ι := Fin 2) 3 0
    let ζ₁ := coordFunctionalLp (𝕜 := ℝ) (ι := Fin 2) 3 1
    let δ₀ := stdBasisLp (𝕜 := ℝ) (ι := Fin 2) 3 0
    let δ₁ := stdBasisLp (𝕜 := ℝ) (ι := Fin 2) 3 1
    let f : Fin 4 → StrongDual ℝ (PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ)) :=
      ![c • ζ₀, c • ζ₀, c • ζ₁, c • ζ₁]
    let τ : Fin 4 → PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ) :=
      ![(2 * c)⁻¹ • δ₀, (2 * c)⁻¹ • δ₀, (2 * c)⁻¹ • δ₁, (2 * c)⁻¹ • δ₁]
    let g := coordFunctionalLp (𝕜 := ℝ) (ι := Fin 2) 3
    let ω := stdBasisLp (𝕜 := ℝ) (ι := Fin 2) 3
    let x := stdBasisLp (𝕜 := ℝ) (ι := Fin 2) 3 0
    IsPSchauderFrame ℝ 3 f τ ∧ IsPSchauderFrame ℝ 3 g ω ∧ x ≠ 0 ∧
      supportCard f x = 2 ∧ supportCard g x = 1 ∧
      crossCoherence f ω = c ∧ crossCoherence g τ = (2 * c)⁻¹ ∧
      (1 / crossCoherence f ω ≤
        (supportCard f x : ℝ) ^ ((1 : ℝ) / 3) *
          (supportCard g x : ℝ) ^ ((1 : ℝ) / (3 / 2 : ℝ))) ∧
      (1 / crossCoherence g τ ≤
        (supportCard g x : ℝ) ^ ((1 : ℝ) / 3) *
          (supportCard f x : ℝ) ^ ((1 : ℝ) / (3 / 2 : ℝ))) ∧
      (1 / crossCoherence f ω =
        (supportCard f x : ℝ) ^ ((1 : ℝ) / 3) *
          (supportCard g x : ℝ) ^ ((1 : ℝ) / (3 / 2 : ℝ))) ∧
      (1 / crossCoherence g τ =
        (supportCard g x : ℝ) ^ ((1 : ℝ) / 3) *
          (supportCard f x : ℝ) ^ ((1 : ℝ) / (3 / 2 : ℝ))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 3) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  let c : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 3)
  let ζ₀ := coordFunctionalLp (𝕜 := ℝ) (ι := Fin 2) 3 0
  let ζ₁ := coordFunctionalLp (𝕜 := ℝ) (ι := Fin 2) 3 1
  let δ₀ := stdBasisLp (𝕜 := ℝ) (ι := Fin 2) 3 0
  let δ₁ := stdBasisLp (𝕜 := ℝ) (ι := Fin 2) 3 1
  let f : Fin 4 → StrongDual ℝ (PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ)) :=
    ![c • ζ₀, c • ζ₀, c • ζ₁, c • ζ₁]
  let τ : Fin 4 → PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ) :=
    ![(2 * c)⁻¹ • δ₀, (2 * c)⁻¹ • δ₀, (2 * c)⁻¹ • δ₁, (2 * c)⁻¹ • δ₁]
  let g := coordFunctionalLp (𝕜 := ℝ) (ι := Fin 2) 3
  let ω := stdBasisLp (𝕜 := ℝ) (ι := Fin 2) 3
  let x := stdBasisLp (𝕜 := ℝ) (ι := Fin 2) 3 0
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_cube : c ^ (3 : ℝ) = 1 / 2 := by
    dsimp only [c]
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have hg : IsPSchauderFrame ℝ 3 g ω := isPSchauderFrame_stdBasisLp (by norm_num)
  have hf : IsPSchauderFrame ℝ 3 f τ := by
    rw [isPSchauderFrame_iff]
    refine ⟨by norm_num, fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [Fin.sum_univ_four]
      have hnorm_v : ‖v‖ ^ (3 : ℝ) = ‖v 0‖ ^ (3 : ℝ) + ‖v 1‖ ^ (3 : ℝ) := by
        rw [hg.norm_rpow_eq_sum v, Fin.sum_univ_two]
        rfl
      have hterm0 : ‖f 0 v‖ ^ (3 : ℝ) = (1 / 2) * ‖v 0‖ ^ (3 : ℝ) := by
        change ‖(c • ζ₀) v‖ ^ (3 : ℝ) = _
        rw [smul_apply, smul_eq_mul, norm_mul,
          Real.norm_of_nonneg hc_pos.le, Real.mul_rpow hc_pos.le (norm_nonneg _), hc_cube]
        rfl
      have hterm1 : ‖f 1 v‖ ^ (3 : ℝ) = (1 / 2) * ‖v 0‖ ^ (3 : ℝ) := hterm0
      have hterm2 : ‖f 2 v‖ ^ (3 : ℝ) = (1 / 2) * ‖v 1‖ ^ (3 : ℝ) := by
        change ‖(c • ζ₁) v‖ ^ (3 : ℝ) = _
        rw [smul_apply, smul_eq_mul, norm_mul,
          Real.norm_of_nonneg hc_pos.le, Real.mul_rpow hc_pos.le (norm_nonneg _), hc_cube]
        rfl
      have hterm3 : ‖f 3 v‖ ^ (3 : ℝ) = (1 / 2) * ‖v 1‖ ^ (3 : ℝ) := hterm2
      rw [hterm0, hterm1, hterm2, hterm3, hnorm_v]
      ring
    · rw [Fin.sum_univ_four]
      have hrec := eq_sum_coordFunctionalLp_smul_stdBasisLp (𝕜 := ℝ) (ι := Fin 2) 3 v
      rw [Fin.sum_univ_two] at hrec
      have hterm0 : f 0 v • τ 0 = (c * (2 * c)⁻¹ * v 0) • δ₀ := by
        change (c * v 0) • ((2 * c)⁻¹ • δ₀) = _
        rw [smul_smul]
        congr 1
        ring
      have hterm1 : f 1 v • τ 1 = (c * (2 * c)⁻¹ * v 0) • δ₀ := hterm0
      have hterm2 : f 2 v • τ 2 = (c * (2 * c)⁻¹ * v 1) • δ₁ := by
        change (c * v 1) • ((2 * c)⁻¹ • δ₁) = _
        rw [smul_smul]
        congr 1
        ring
      have hterm3 : f 3 v • τ 3 = (c * (2 * c)⁻¹ * v 1) • δ₁ := hterm2
      rw [hterm0, hterm1, hterm2, hterm3, ← add_smul, add_assoc, ← add_smul]
      have hhalf0 : c * (2 * c)⁻¹ * v 0 + c * (2 * c)⁻¹ * v 0 = v 0 := by
        field_simp [hc_ne]
        ring
      have hhalf1 : c * (2 * c)⁻¹ * v 1 + c * (2 * c)⁻¹ * v 1 = v 1 := by
        field_simp [hc_ne]
        ring
      rw [hhalf0, hhalf1]
      exact hrec
  have hx : x ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [x] at h00
  have hsupp_f : supportCard f x = 2 := by
    rw [supportCard_eq_card_filter]
    have hfilt : (Finset.univ.filter fun j : Fin 4 ↦ f j x ≠ 0) = ({0, 1} : Finset (Fin 4)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j <;>
        simp [f, ζ₀, ζ₁, x, hc_ne]
    rw [hfilt]
    decide
  have hsupp_g : supportCard g x = 1 := by
    rw [supportCard_eq_card_filter]
    have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ g k x ≠ 0) = ({0} : Finset (Fin 2)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases k <;>
        simp [g, x]
    rw [hfilt]
    decide
  have hcoh_fw : crossCoherence f ω = c := by
    refine le_antisymm ?_ ?_
    · rw [crossCoherence_le_iff hc_pos.le]
      intro j k
      fin_cases j <;> fin_cases k <;>
        simp [f, ω, ζ₀, ζ₁, abs_of_nonneg hc_pos.le, hc_pos.le]
    · calc
        c = ‖f 0 (ω 0)‖ := by
          simp [f, ω, ζ₀, abs_of_nonneg hc_pos.le]
        _ ≤ crossCoherence f ω := norm_apply_le_crossCoherence f ω 0 0
  have hcoh_gt : crossCoherence g τ = (2 * c)⁻¹ := by
    have h2c_pos : 0 < (2 * c)⁻¹ := inv_pos.mpr (by positivity)
    refine le_antisymm ?_ ?_
    · rw [crossCoherence_le_iff h2c_pos.le]
      intro k j
      fin_cases k <;> fin_cases j
      · change ‖g 0 ((2 * c)⁻¹ • δ₀)‖ ≤ _
        rw [norm_coordFunctionalLp_smul_stdBasisLp]
        simp only [↓reduceIte, abs_of_nonneg h2c_pos.le, le_rfl]
      · change ‖g 0 ((2 * c)⁻¹ • δ₀)‖ ≤ _
        rw [norm_coordFunctionalLp_smul_stdBasisLp]
        simp only [↓reduceIte, abs_of_nonneg h2c_pos.le, le_rfl]
      · change ‖g 0 ((2 * c)⁻¹ • δ₁)‖ ≤ _
        rw [norm_coordFunctionalLp_smul_stdBasisLp]
        simp only [Fin.reduceEq, ↓reduceIte, h2c_pos.le]
      · change ‖g 0 ((2 * c)⁻¹ • δ₁)‖ ≤ _
        rw [norm_coordFunctionalLp_smul_stdBasisLp]
        simp only [Fin.reduceEq, ↓reduceIte, h2c_pos.le]
      · change ‖g 1 ((2 * c)⁻¹ • δ₀)‖ ≤ _
        rw [norm_coordFunctionalLp_smul_stdBasisLp]
        simp only [Fin.reduceEq, ↓reduceIte, h2c_pos.le]
      · change ‖g 1 ((2 * c)⁻¹ • δ₀)‖ ≤ _
        rw [norm_coordFunctionalLp_smul_stdBasisLp]
        simp only [Fin.reduceEq, ↓reduceIte, h2c_pos.le]
      · change ‖g 1 ((2 * c)⁻¹ • δ₁)‖ ≤ _
        rw [norm_coordFunctionalLp_smul_stdBasisLp]
        simp only [↓reduceIte, abs_of_nonneg h2c_pos.le, le_rfl]
      · change ‖g 1 ((2 * c)⁻¹ • δ₁)‖ ≤ _
        rw [norm_coordFunctionalLp_smul_stdBasisLp]
        simp only [↓reduceIte, abs_of_nonneg h2c_pos.le, le_rfl]
    · calc
        (2 * c)⁻¹ = ‖g 0 (τ 0)‖ := by
          change _ = ‖g 0 ((2 * c)⁻¹ • δ₀)‖
          rw [norm_coordFunctionalLp_smul_stdBasisLp]
          simp only [↓reduceIte, abs_of_nonneg h2c_pos.le]
        _ ≤ crossCoherence g τ := norm_apply_le_crossCoherence g τ 0 0
  have hconj : (3 : ℝ).HolderConjugate (3 / 2) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hunc := functional_donoho_stark hconj hf hg hx
  have heq1 :
      1 / crossCoherence f ω =
        (supportCard f x : ℝ) ^ ((1 : ℝ) / 3) *
          (supportCard g x : ℝ) ^ ((1 : ℝ) / (3 / 2 : ℝ)) := by
    rw [hcoh_fw, hsupp_f, hsupp_g]
    simp only [Nat.cast_ofNat, Nat.cast_one, Real.one_rpow, mul_one]
    dsimp only [c]
    rw [one_div, ← Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    norm_num
  have heq2 :
      1 / crossCoherence g τ =
        (supportCard g x : ℝ) ^ ((1 : ℝ) / 3) *
          (supportCard f x : ℝ) ^ ((1 : ℝ) / (3 / 2 : ℝ)) := by
    rw [hcoh_gt, hsupp_g, hsupp_f]
    simp only [Nat.cast_one, Real.one_rpow, one_mul, Nat.cast_ofNat, one_div]
    rw [inv_inv]
    dsimp only [c]
    have hhalf : (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ (-((1 : ℝ) / 3)) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    rw [hhalf]
    calc
      (2 : ℝ) * (2 : ℝ) ^ (-((1 : ℝ) / 3)) =
          (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((1 : ℝ) / 3)) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ ((1 : ℝ) + -((1 : ℝ) / 3)) := (Real.rpow_add (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ ((3 / 2 : ℝ)⁻¹) := by norm_num
  exact ⟨hf, hg, hx, hsupp_f, hsupp_g, hcoh_fw, hcoh_gt, hunc.1, hunc.2, heq1, heq2⟩

end NonHilbertWitness

section EqualitySharpness

open scoped InnerProductSpace

/-- Sharpness / equality witness for `donoho_stark_uncertainty` and `functional_donoho_stark`
(relating to the equality question on lines 238–240 of `DONOHO-STARK.tex`): for every `d ≥ 1`
(`[NeZero d]`), the first standard basis vector `e₀ = EuclideanSpace.basisFun (Fin d) ℂ ⟨0, _⟩`
has canonical support `1` and Fourier support `d`, achieving exact equality `1 * d = d` and
`1 / (1 / √d) = 1^(1/2) * d^(1/2)`. -/
theorem equality_witness_basisFun_zero (d : ℕ) [NeZero d] :
    let e₀ := EuclideanSpace.basisFun (Fin d) ℂ ⟨0, NeZero.pos d⟩
    (EuclideanSpace.basisFun (Fin d) ℂ).supportCard e₀ = 1 ∧
    (fourierOrthonormalBasisFin d).supportCard e₀ = d ∧
    ((EuclideanSpace.basisFun (Fin d) ℂ).supportCard e₀ : ℝ) *
      ((fourierOrthonormalBasisFin d).supportCard e₀ : ℝ) = (d : ℝ) ∧
    1 / crossCoherence (parsevalDualFrame ℂ (EuclideanSpace.basisFun (Fin d) ℂ))
      (fourierOrthonormalBasisFin d) =
      ((supportCard (parsevalDualFrame ℂ (EuclideanSpace.basisFun (Fin d) ℂ)) e₀ : ℝ)) ^
        ((1 : ℝ) / 2) *
      ((supportCard (parsevalDualFrame ℂ (fourierOrthonormalBasisFin d)) e₀ : ℝ)) ^
        ((1 : ℝ) / 2) := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let e₀ := EuclideanSpace.basisFun (Fin d) ℂ i₀
  have hsupp1 : (EuclideanSpace.basisFun (Fin d) ℂ).supportCard e₀ = 1 :=
    (EuclideanSpace.basisFun (Fin d) ℂ).supportCard_basis_self i₀
  have hsupp2 : (fourierOrthonormalBasisFin d).supportCard e₀ = d := by
    classical
    rw [OrthonormalBasis.supportCard_def]
    have hall : (Finset.univ.filter fun j : Fin d ↦
        (fourierOrthonormalBasisFin d).repr e₀ j ≠ 0) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [(fourierOrthonormalBasisFin d).repr_apply_apply]
      intro h0
      have hnorm0 : ‖⟪(fourierOrthonormalBasisFin d) j, e₀⟫_ℂ‖ = 0 := by simp [h0]
      rw [norm_inner_symm] at hnorm0
      have hmc : ‖⟪e₀, (fourierOrthonormalBasisFin d) j⟫_ℂ‖ = 1 / Real.sqrt d :=
        norm_inner_basisFun_fourierOrthonormalBasisFin d i₀ j
      linarith [one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d)))]
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hcoh : crossCoherence (parsevalDualFrame ℂ (EuclideanSpace.basisFun (Fin d) ℂ))
      (fourierOrthonormalBasisFin d) = 1 / Real.sqrt d := by
    rw [← frameMutualCoherence_def, frameMutualCoherence_orthonormalBasis,
      mutualCoherence_basisFun_fourierOrthonormalBasisFin]
  refine ⟨hsupp1, hsupp2, ?_, ?_⟩
  · rw [hsupp1, hsupp2]
    simp
  · rw [hcoh, supportCard_parsevalDualFrame, supportCard_parsevalDualFrame,
      frameSupportCard_orthonormalBasis, frameSupportCard_orthonormalBasis, hsupp1, hsupp2]
    simp only [Nat.cast_one, Real.one_rpow, one_mul, one_div_one_div]
    rw [← Real.sqrt_eq_rpow]

end EqualitySharpness

end Papers.arxiv_2304_03324
