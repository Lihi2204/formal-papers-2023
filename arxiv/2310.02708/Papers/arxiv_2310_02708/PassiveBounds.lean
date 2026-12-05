module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Shanpu Shen, Matteo Nerini,
   Marco Di Renzo, Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Mutual Coupling: Modeling and Optimization", arXiv:2310.02708 (v1),
   https://arxiv.org/abs/2310.02708v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02708.Algorithm

/-!
# Neumann Step Approximation `(b)` and Uniform Passive Bounds (Section III.C.3)

Formalizes the quantitative `O(δ^2)` step approximation `(b)` (`surrogateGain_step_approx`)
for imaginary-part updates `bdRisUpdate`, coercivity of strictly passive mutual coupling matrices
`Z_II`, and uniform upper bounds on `‖(Z_II + Z_I)⁻¹‖_∞`, `‖iterCoeffA‖^2`, and `surrogateGain`
over all lossless reciprocal group BD-RIS impedances `Z_I` (`FINAL_VERSION.tex`, lines 386–390).

## Main declarations

- `Papers.arxiv_2310_02708.linfty_opNorm_bdRisImpedance_le_of_norm_le`: `L^∞` operator norm bound
  for entrywise-bounded block-diagonal matrices.
- `Papers.arxiv_2310_02708.siso_exact_sq_sub_surrogate_sq_abs_le_of_norm_le`: `O(δ^2)` gap
  between exact and surrogate squared gains for entrywise-bounded updates.
- `Papers.arxiv_2310_02708.neumannStepError`,
  `Papers.arxiv_2310_02708.surrogateGain_step_approx`: quantitative step `(b)` approximation.
- `Papers.arxiv_2310_02708.exists_coercive_bound_of_isStrictlyPassive`,
  `Papers.arxiv_2310_02708.uniform_bdRis_inv_bound_of_isStrictlyPassive`: uniform passive
  coercivity and resolvent inverse bound across all group BD-RIS impedances.
- `Papers.arxiv_2310_02708.surrogateGain_sub_iterCoeffA_sq_le`,
  `Papers.arxiv_2310_02708.iterCoeffA_sq_bounded_of_isStrictlyPassive`,
  `Papers.arxiv_2310_02708.surrogateGain_bounded_of_isStrictlyPassive`: uniform objective bounds.

## Source correspondence

- `FINAL_VERSION.tex` (`arXiv:2310.02708v1`): Section III.C.3 (`lines 386–390`), repairing the
  unproved upper-boundedness step via strict passivity of `Z_II`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section III.C.3 monotonicity
(`lines 389–390`).
-/

public section

namespace Papers.arxiv_2310_02708

open Matrix
open scoped Matrix.Norms.Operator

/-! ### 1. Quantitative Step `(b)` Error Bound and Uniform Passive Upper Bound -/

section StepApproxAndPassiveBound

/-- `L^∞` operator norm bound for `bdRisImpedance blocks` when every block entry has norm at
most `δ` (`0 ≤ δ`). -/
theorem linfty_opNorm_bdRisImpedance_le_of_norm_le {G Mbar : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ}
    (hle : ∀ g m n, ‖blocks g m n‖ ≤ δ) :
    ‖bdRisImpedance blocks‖ ≤ (Mbar : ℝ) * δ := by
  rw [linfty_opNorm_bdRisImpedance_eq]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg Mbar) hδ)).mpr fun g ↦ ?_
  rw [← coe_nnNorm, Matrix.linfty_opNNNorm_def]
  let δ' : NNReal := ⟨δ, hδ⟩
  have hrow : ∀ i : Fin Mbar, (∑ j : Fin Mbar, ‖blocks g i j‖₊) ≤ Mbar • δ' := fun i ↦ by
    calc
      ∑ j : Fin Mbar, ‖blocks g i j‖₊
        ≤ ∑ _j : Fin Mbar, δ' := Finset.sum_le_sum fun j _ ↦ NNReal.coe_le_coe.mp (hle g i j)
      _ = Mbar • δ' := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact (NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ hrow i)).trans_eq
    (by rw [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]; rfl)

private lemma norm_dotProduct_mulVec_le {M : ℕ} (w : Fin M → ℂ)
    (A : Matrix (Fin M) (Fin M) ℂ) (v : Fin M → ℂ) :
    ‖w ⬝ᵥ (A *ᵥ v)‖ ≤ (∑ i, ‖w i‖) * (‖A‖ * ‖v‖) := by
  have hdot : ‖w ⬝ᵥ (A *ᵥ v)‖ ≤ (∑ i, ‖w i‖) * ‖A *ᵥ v‖ := by
    rw [dotProduct]
    calc
      ‖∑ i, w i * (A *ᵥ v) i‖
        ≤ ∑ i, ‖w i * (A *ᵥ v) i‖ := norm_sum_le _ _
      _ = ∑ i, ‖w i‖ * ‖(A *ᵥ v) i‖ := Finset.sum_congr rfl fun i _ ↦ norm_mul _ _
      _ ≤ ∑ i, ‖w i‖ * ‖A *ᵥ v‖ := by
          gcongr with i
          exact norm_le_pi_norm (A *ᵥ v) i
      _ = (∑ i, ‖w i‖) * ‖A *ᵥ v‖ := (Finset.sum_mul _ _ _).symm
  exact hdot.trans (mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

/-- Explicit `O(δ^2)` bound between the squared exact SISO gain after adding `bdRisImpedance blocks`
and its first-order surrogate when block entries satisfy `‖blocks g m n‖ ≤ δ`. -/
theorem siso_exact_sq_sub_surrogate_sq_abs_le_of_norm_le {G Mbar : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    {Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hA : IsUnit (Z_II + Z_I)) (z_IT : Fin (G * Mbar) → ℂ)
    {blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ}
    (hle : ∀ g m n, ‖blocks g m n‖ ≤ δ)
    (hsmall : (Mbar : ℝ) * δ * ‖(Z_II + Z_I)⁻¹‖ < 1) :
    |‖z_RT - z_RI ⬝ᵥ ((Z_II + Z_I + bdRisImpedance blocks)⁻¹ *ᵥ z_IT)‖ ^ 2 -
        ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT +
          iterVecB z_RI Z_II Z_I ⬝ᵥ (bdRisImpedance blocks *ᵥ iterVecC Z_II Z_I z_IT)‖ ^ 2| ≤
      ((∑ i, ‖z_RI i‖) * (((Mbar : ℝ) * δ) ^ 2 * ‖(Z_II + Z_I)⁻¹‖ ^ 3 /
        (1 - (Mbar : ℝ) * δ * ‖(Z_II + Z_I)⁻¹‖)) * ‖z_IT‖) *
      (2 * (‖z_RT‖ + (∑ i, ‖z_RI i‖) *
        (‖(Z_II + Z_I)⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖(Z_II + Z_I)⁻¹‖)) * ‖z_IT‖)) := by
  set Ω := bdRisImpedance blocks
  set A := Z_II + Z_I
  set u := z_RT - z_RI ⬝ᵥ ((A + Ω)⁻¹ *ᵥ z_IT)
  set v := iterCoeffA z_RT z_RI Z_II Z_I z_IT +
    iterVecB z_RI Z_II Z_I ⬝ᵥ (Ω *ᵥ iterVecC Z_II Z_I z_IT)
  have hΩ : ‖Ω‖ ≤ (Mbar : ℝ) * δ := linfty_opNorm_bdRisImpedance_le_of_norm_le hδ hle
  have hΩsmall : ‖Ω‖ * ‖A⁻¹‖ < 1 :=
    (mul_le_mul_of_nonneg_right hΩ (norm_nonneg _)).trans_lt hsmall
  have hpos : 0 < 1 - (Mbar : ℝ) * δ * ‖A⁻¹‖ := sub_pos.mpr hsmall
  have hMnorm : ∀ M : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ,
      ‖M‖ ≤ ‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖) →
      ‖z_RT - z_RI ⬝ᵥ (M *ᵥ z_IT)‖ ≤
        ‖z_RT‖ + (∑ i, ‖z_RI i‖) * (‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖ := by
    intro M hM
    calc
      ‖z_RT - z_RI ⬝ᵥ (M *ᵥ z_IT)‖
        ≤ ‖z_RT‖ + ‖z_RI ⬝ᵥ (M *ᵥ z_IT)‖ := norm_sub_le _ _
      _ ≤ ‖z_RT‖ + (∑ i, ‖z_RI i‖) * (‖M‖ * ‖z_IT‖) :=
          add_le_add_right (norm_dotProduct_mulVec_le z_RI M z_IT) _
      _ ≤ ‖z_RT‖ + (∑ i, ‖z_RI i‖) * ((‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖) := by
          gcongr
      _ = _ := by ring
  have hu : ‖u‖ ≤
      ‖z_RT‖ + (∑ i, ‖z_RI i‖) * (‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖ :=
    hMnorm (A + Ω)⁻¹ ((linfty_opNorm_inv_add_le hA hΩsmall).trans (by gcongr))
  have hv_eq : v = z_RT - z_RI ⬝ᵥ ((A⁻¹ - A⁻¹ * Ω * A⁻¹) *ᵥ z_IT) := by
    dsimp only [v, A]
    rw [iterCoeffA_def, iterVecB_def, iterVecC_def, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.sub_mulVec, dotProduct_sub]
    ring
  have hv_mat : ‖A⁻¹ - A⁻¹ * Ω * A⁻¹‖ ≤ ‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖) := by
    have ht0 : 0 ≤ (Mbar : ℝ) * δ * ‖A⁻¹‖ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg Mbar) hδ) (norm_nonneg _)
    have h1t : 1 + (Mbar : ℝ) * δ * ‖A⁻¹‖ ≤ (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)⁻¹ := by
      rw [← one_div (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖), le_div_iff₀ hpos]
      nlinarith [sq_nonneg ((Mbar : ℝ) * δ * ‖A⁻¹‖)]
    calc
      ‖A⁻¹ - A⁻¹ * Ω * A⁻¹‖
        ≤ ‖A⁻¹‖ + ‖A⁻¹ * Ω * A⁻¹‖ := norm_sub_le _ _
      _ ≤ ‖A⁻¹‖ + ‖A⁻¹ * Ω‖ * ‖A⁻¹‖ := by
          gcongr; exact Matrix.linfty_opNorm_mul _ _
      _ ≤ ‖A⁻¹‖ + (‖A⁻¹‖ * ‖Ω‖) * ‖A⁻¹‖ := by
          gcongr; exact Matrix.linfty_opNorm_mul _ _
      _ ≤ ‖A⁻¹‖ + (‖A⁻¹‖ * ((Mbar : ℝ) * δ)) * ‖A⁻¹‖ := by gcongr
      _ = ‖A⁻¹‖ * (1 + (Mbar : ℝ) * δ * ‖A⁻¹‖) := by ring
      _ ≤ ‖A⁻¹‖ * (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)⁻¹ := by gcongr
      _ = ‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖) := (div_eq_mul_inv _ _).symm
  have hv : ‖v‖ ≤
      ‖z_RT‖ + (∑ i, ‖z_RI i‖) * (‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖ := by
    rw [hv_eq]
    exact hMnorm _ hv_mat
  have hdiff : ‖u - v‖ ≤
      (∑ i, ‖z_RI i‖) * (((Mbar : ℝ) * δ) ^ 2 * ‖A⁻¹‖ ^ 3 /
        (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖ := by
    have hrem : ‖(A + Ω)⁻¹ - (A⁻¹ - A⁻¹ * Ω * A⁻¹)‖ ≤
        ((Mbar : ℝ) * δ) ^ 2 * ‖A⁻¹‖ ^ 3 / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖) :=
      (linfty_opNorm_inv_add_sub_firstOrder_le hA hΩsmall).trans (by gcongr)
    dsimp only [u, v, A]
    rw [siso_exact_sub_surrogate_eq, norm_neg]
    calc
      ‖z_RI ⬝ᵥ (((Z_II + Z_I + Ω)⁻¹ -
          ((Z_II + Z_I)⁻¹ - (Z_II + Z_I)⁻¹ * Ω * (Z_II + Z_I)⁻¹)) *ᵥ z_IT)‖
        ≤ (∑ i, ‖z_RI i‖) *
            (‖(A + Ω)⁻¹ - (A⁻¹ - A⁻¹ * Ω * A⁻¹)‖ * ‖z_IT‖) :=
          norm_dotProduct_mulVec_le z_RI _ z_IT
      _ ≤ (∑ i, ‖z_RI i‖) *
            ((((Mbar : ℝ) * δ) ^ 2 * ‖A⁻¹‖ ^ 3 /
              (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖) := by gcongr
      _ = _ := by ring
  have hsq : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
    exact (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v)
      (add_nonneg (norm_nonneg u) (norm_nonneg v))).trans_eq (mul_comm _ _)
  refine hsq.trans ?_
  calc
    ‖u - v‖ * (‖u‖ + ‖v‖)
      ≤ ((∑ i, ‖z_RI i‖) * (((Mbar : ℝ) * δ) ^ 2 * ‖A⁻¹‖ ^ 3 /
          (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖) *
        ((‖z_RT‖ + (∑ i, ‖z_RI i‖) * (‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖) +
          (‖z_RT‖ + (∑ i, ‖z_RI i‖) * (‖A⁻¹‖ / (1 - (Mbar : ℝ) * δ * ‖A⁻¹‖)) * ‖z_IT‖)) := by
        gcongr
    _ = _ := by ring

/-- Explicit `O(δ^2)` Neumann approximation error bound for one step of the SISO BD-RIS algorithm.
-/
noncomputable def neumannStepError (Mbar : ℕ) (δ invNorm : ℝ) (z_RT : ℂ)
    {M : ℕ} (z_RI z_IT : Fin M → ℂ) : ℝ :=
  ((∑ i, ‖z_RI i‖) * (((Mbar : ℝ) * δ) ^ 2 * invNorm ^ 3 /
    (1 - (Mbar : ℝ) * δ * invNorm)) * ‖z_IT‖) *
  (2 * (‖z_RT‖ + (∑ i, ‖z_RI i‖) *
    (invNorm / (1 - (Mbar : ℝ) * δ * invNorm)) * ‖z_IT‖))

theorem neumannStepError_def (Mbar : ℕ) (δ invNorm : ℝ) (z_RT : ℂ)
    {M : ℕ} (z_RI z_IT : Fin M → ℂ) :
    neumannStepError Mbar δ invNorm z_RT z_RI z_IT =
      ((∑ i, ‖z_RI i‖) * (((Mbar : ℝ) * δ) ^ 2 * invNorm ^ 3 /
        (1 - (Mbar : ℝ) * δ * invNorm)) * ‖z_IT‖) *
      (2 * (‖z_RT‖ + (∑ i, ‖z_RI i‖) *
        (invNorm / (1 - (Mbar : ℝ) * δ * invNorm)) * ‖z_IT‖)) := by rfl

theorem neumannStepError_nonneg {Mbar : ℕ} {δ invNorm : ℝ} (hinv : 0 ≤ invNorm)
    (hsmall : (Mbar : ℝ) * δ * invNorm < 1) (z_RT : ℂ) {M : ℕ} (z_RI z_IT : Fin M → ℂ) :
    0 ≤ neumannStepError Mbar δ invNorm z_RT z_RI z_IT := by
  rw [neumannStepError_def]
  have hpos : 0 < 1 - (Mbar : ℝ) * δ * invNorm := sub_pos.mpr hsmall
  positivity

/-- Step `(b)` (`FINAL_VERSION.tex`, line 387): quantitative `O(δ^2)` approximation between the
updated exact channel gain `|a(Z_I + j Im{Ω})|^2` and `surrogateGain` at `Z_I`. -/
theorem surrogateGain_step_approx {G Mbar : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (z_RT : ℂ)
    (z_RI : Fin (G * Mbar) → ℂ) {Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hA : IsUnit (Z_II + Z_I)) (z_IT : Fin (G * Mbar) → ℂ)
    (hsmall : (Mbar : ℝ) * δ * ‖(Z_II + Z_I)⁻¹‖ < 1) :
    let Ω := optOmegaMatrix G Mbar z_RT z_RI Z_II Z_I z_IT δ
    let Z_next := bdRisUpdate Z_I Ω
    |‖iterCoeffA z_RT z_RI Z_II Z_next z_IT‖ ^ 2 -
        surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ| ≤
      neumannStepError Mbar δ ‖(Z_II + Z_I)⁻¹‖ z_RT z_RI z_IT := by
  intro Ω Z_next
  set blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ :=
    fun g ↦ Complex.I • (reconstructSymmBlock Mbar
      (optOmegaVec δ (iterCoeffA z_RT z_RI Z_II Z_I z_IT)
        (iterEP z_RI Z_II Z_I z_IT g))).map (fun z ↦ (z.im : ℂ))
  have hmap : Complex.I • Ω.map (fun z ↦ (z.im : ℂ)) = bdRisImpedance blocks := by
    dsimp only [Ω]
    rw [optOmegaMatrix_def, bdRisImpedance_map (fun z : ℂ ↦ (z.im : ℂ)) (by simp),
      ← bdRisImpedance_def, ← bdRisImpedance_smul]
    rfl
  have hZnext : Z_II + Z_next = Z_II + Z_I + bdRisImpedance blocks := by
    dsimp only [Z_next]
    rw [bdRisUpdate_def, hmap, add_assoc]
  have hsurr :
      surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ =
        ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT +
          iterVecB z_RI Z_II Z_I ⬝ᵥ (bdRisImpedance blocks *ᵥ iterVecC Z_II Z_I z_IT)‖ ^ 2 := by
    rw [surrogateGain_def, hmap]
  have hle : ∀ g m n, ‖blocks g m n‖ ≤ δ := fun g m n ↦ by
    simp only [blocks, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      reconstructSymmBlock_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have him := Complex.abs_im_le_norm (optOmegaVec δ
      (iterCoeffA z_RT z_RI Z_II Z_I z_IT) (iterEP z_RI Z_II Z_I z_IT g)
      ⟨symTriIndex m.val n.val, symTriIndex_le m.val n.val m.isLt n.isLt⟩)
    exact him.trans_eq (optOmegaVec_norm hδ _ _ _)
  rw [iterCoeffA_def z_RT z_RI Z_II Z_next z_IT, hZnext, hsurr, neumannStepError_def]
  exact siso_exact_sq_sub_surrogate_sq_abs_le_of_norm_le hδ z_RT z_RI hA z_IT hle hsmall

/-- Every strictly passive matrix `Z_II` on `Fin M → ℂ` satisfies a uniform coercivity lower
bound `γ * ‖x‖ ^ 2 ≤ (star x ⬝ᵥ (Z_II *ᵥ x)).re` with `0 < γ`. -/
theorem exists_coercive_bound_of_isStrictlyPassive {M : ℕ} {Z_II : Matrix (Fin M) (Fin M) ℂ}
    (hII : IsStrictlyPassive Z_II) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x : Fin M → ℂ, γ * ‖x‖ ^ 2 ≤ (star x ⬝ᵥ (Z_II *ᵥ x)).re := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim _ _
    subst hx
    simp
  · let f : (Fin M → ℂ) → ℝ := fun x ↦ (star x ⬝ᵥ (Z_II *ᵥ x)).re
    have hf_cont : Continuous f := by
      dsimp only [f]
      fun_prop
    let S : Set (Fin M → ℂ) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    have hS_ne : S.Nonempty := by
      refine ⟨fun _ ↦ 1, ?_⟩
      simp [S, pi_norm_const]
    obtain ⟨x₀, hx₀S, hx₀min⟩ := hS_comp.exists_isMinOn hS_ne hf_cont.continuousOn
    have hx₀norm : ‖x₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hx₀S
    have hx₀ne : x₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx₀norm
      exact zero_ne_one hx₀norm
    refine ⟨f x₀, hII.re_pos hx₀ne, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx
      simp [f]
    · set r : ℝ := ‖x‖
      have hr : 0 < r := norm_pos_iff.mpr hx
      set u : Fin M → ℂ := (r⁻¹ : ℝ) • x
      have huS : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr)]
        exact inv_mul_cancel₀ hr.ne'
      have hmin : f x₀ ≤ f u := hx₀min huS
      have hscale : f x = r ^ 2 * f u := by
        have hxu : x = (r : ℂ) • u := by
          ext i
          dsimp only [u]
          rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
            ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
        have hdot :
            star ((r : ℂ) • u) ⬝ᵥ (Z_II *ᵥ ((r : ℂ) • u)) =
              ((r ^ 2 : ℝ) : ℂ) * (star u ⬝ᵥ (Z_II *ᵥ u)) := by
          have hstar : star ((r : ℂ) • u) = (r : ℂ) • star u := by
            ext i
            simp
          rw [hstar, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            smul_eq_mul]
          push_cast
          ring
        dsimp only [f]
        rw [hxu, hdot, Complex.re_ofReal_mul]
      rw [← show f x = (star x ⬝ᵥ (Z_II *ᵥ x)).re from rfl, hscale, mul_comm (f x₀)]
      exact mul_le_mul_of_nonneg_left hmin (sq_nonneg r)

/-- Uniform `L^∞` inverse operator-norm bound over all group BD-RIS impedances `Z_I` when `Z_II`
is strictly passive. -/
theorem uniform_bdRis_inv_bound_of_isStrictlyPassive {G Mbar : ℕ}
    {Z_II : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ} (hII : IsStrictlyPassive Z_II) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ,
      IsGroupBDRISImpedance Z_I → ‖(Z_II + Z_I)⁻¹‖ ≤ B := by
  obtain ⟨γ, hγpos, hγ⟩ := exists_coercive_bound_of_isStrictlyPassive hII
  refine ⟨((G * Mbar : ℕ) : ℝ) / γ, div_nonneg (Nat.cast_nonneg _) hγpos.le, fun Z_I hI ↦ ?_⟩
  set A := Z_II + Z_I
  have hA : IsUnit A := isUnit_add_of_isStrictlyPassive_of_isGroupBDRIS hII hI
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hvec : ∀ v : Fin (G * Mbar) → ℂ, ‖A⁻¹ *ᵥ v‖ ≤ (((G * Mbar : ℕ) : ℝ) / γ) * ‖v‖ := by
    intro v
    set x := A⁻¹ *ᵥ v
    by_cases hx : x = 0
    · simp only [hx, norm_zero]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hγpos.le) (norm_nonneg v)
    · have hAx : A *ᵥ x = v := by
        dsimp only [x]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec]
      have hre : γ * ‖x‖ ^ 2 ≤ (star x ⬝ᵥ v).re := by
        rw [← hAx, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
          hI.star_dotProduct_mulVec_re_eq_zero x, add_zero]
        exact hγ x
      have hcs : (star x ⬝ᵥ v).re ≤ ((G * Mbar : ℕ) : ℝ) * ‖x‖ * ‖v‖ := by
        refine (Complex.re_le_norm _).trans ?_
        rw [dotProduct]
        calc
          ‖∑ j, star (x j) * v j‖
            ≤ ∑ j, ‖star (x j) * v j‖ := norm_sum_le _ _
          _ = ∑ j, ‖x j‖ * ‖v j‖ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_mul, norm_star]
          _ ≤ ∑ _j : Fin (G * Mbar), ‖x‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦
              mul_le_mul (norm_le_pi_norm x j) (norm_le_pi_norm v j)
                (norm_nonneg _) (norm_nonneg _)
          _ = ((G * Mbar : ℕ) : ℝ) * ‖x‖ * ‖v‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmul : γ * ‖x‖ ≤ ((G * Mbar : ℕ) : ℝ) * ‖v‖ := by nlinarith
      rw [← le_div_iff₀' hγpos] at hmul
      exact hmul.trans_eq (mul_div_right_comm _ _ _)
  let B' : NNReal := ⟨((G * Mbar : ℕ) : ℝ) / γ, div_nonneg (Nat.cast_nonneg _) hγpos.le⟩
  change (‖A⁻¹‖₊ : ℝ) ≤ (B' : ℝ)
  rw [Matrix.linfty_opNNNorm_def, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  let v : Fin (G * Mbar) → ℂ := fun j ↦
    if A⁻¹ i j = 0 then 0 else star (A⁻¹ i j) / (‖A⁻¹ i j‖ : ℂ)
  have hv_norm : ‖v‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
    dsimp only [v]
    split_ifs with h0
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hrow : ∑ j, ‖A⁻¹ i j‖ = ((A⁻¹ *ᵥ v) i).re := by
    rw [Matrix.mulVec, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [v]
    split_ifs with h0
    · simp [h0]
    · set z := A⁻¹ i j
      have hnorm0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      have hmul : z * (star z / (‖z‖ : ℂ)) = (‖z‖ : ℂ) := by
        rw [mul_div_assoc', Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
        push_cast
        rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnorm0)]
      rw [hmul, Complex.ofReal_re]
  calc
    ∑ j, ((‖A⁻¹ i j‖₊ : ℝ))
      = ((A⁻¹ *ᵥ v) i).re := hrow
    _ ≤ ‖(A⁻¹ *ᵥ v) i‖ := Complex.re_le_norm _
    _ ≤ ‖A⁻¹ *ᵥ v‖ := norm_le_pi_norm _ i
    _ ≤ (((G * Mbar : ℕ) : ℝ) / γ) * ‖v‖ := hvec v
    _ ≤ (((G * Mbar : ℕ) : ℝ) / γ) * 1 :=
        mul_le_mul_of_nonneg_left hv_norm (div_nonneg (Nat.cast_nonneg _) hγpos.le)
    _ = (B' : ℝ) := mul_one _

private lemma iterCoeffA_norm_le_of_inv_le {M : ℕ} (z_RT : ℂ) (z_RI : Fin M → ℂ)
    {Z_II Z_I : Matrix (Fin M) (Fin M) ℂ} (z_IT : Fin M → ℂ) {Binv : ℝ}
    (hinv : ‖(Z_II + Z_I)⁻¹‖ ≤ Binv) :
    ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT‖ ≤ ‖z_RT‖ + (∑ i, ‖z_RI i‖) * Binv * ‖z_IT‖ := by
  rw [iterCoeffA_def]
  have hdot : ‖z_RI ⬝ᵥ ((Z_II + Z_I)⁻¹ *ᵥ z_IT)‖ ≤
      (∑ i, ‖z_RI i‖) * (‖(Z_II + Z_I)⁻¹‖ * ‖z_IT‖) :=
    norm_dotProduct_mulVec_le z_RI (Z_II + Z_I)⁻¹ z_IT
  calc
    ‖z_RT - z_RI ⬝ᵥ ((Z_II + Z_I)⁻¹ *ᵥ z_IT)‖
      ≤ ‖z_RT‖ + ‖z_RI ⬝ᵥ ((Z_II + Z_I)⁻¹ *ᵥ z_IT)‖ := norm_sub_le _ _
    _ ≤ ‖z_RT‖ + (∑ i, ‖z_RI i‖) * (‖(Z_II + Z_I)⁻¹‖ * ‖z_IT‖) := by gcongr
    _ ≤ ‖z_RT‖ + (∑ i, ‖z_RI i‖) * (Binv * ‖z_IT‖) := by gcongr
    _ = _ := by ring

private lemma sum_norm_iterEP_le_of_inv_le {G Mbar : ℕ} (z_RI : Fin (G * Mbar) → ℂ)
    {Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ} (z_IT : Fin (G * Mbar) → ℂ)
    {Binv : ℝ} (hinv : ‖(Z_II + Z_I)⁻¹‖ ≤ Binv) :
    ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2), ‖iterEP z_RI Z_II Z_I z_IT g i‖ ≤
      (Mbar : ℝ) * (∑ i, ‖z_RI i‖) * Binv ^ 2 * ‖z_IT‖ := by
  let b := iterVecB z_RI Z_II Z_I
  let c := iterVecC Z_II Z_I z_IT
  have hBinv0 : 0 ≤ Binv := (norm_nonneg _).trans hinv
  have hb_sum : ∑ r : Fin (G * Mbar), ‖b r‖ ≤ (∑ i, ‖z_RI i‖) * Binv := by
    have hvecMul : ∀ i, ‖b i‖ ≤ ∑ j, ‖z_RI j‖ * ‖(Z_II + Z_I)⁻¹ j i‖ := fun i ↦ by
      dsimp only [b]
      rw [iterVecB_def, vecMul, dotProduct]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
    calc
      ∑ i, ‖b i‖
        ≤ ∑ i, ∑ j, ‖z_RI j‖ * ‖(Z_II + Z_I)⁻¹ j i‖ := Finset.sum_le_sum fun i _ ↦ hvecMul i
      _ = ∑ j, ‖z_RI j‖ * ∑ i, ‖(Z_II + Z_I)⁻¹ j i‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j, ‖z_RI j‖ * ‖(Z_II + Z_I)⁻¹‖ := by
          gcongr with j
          rw [← coe_nnNorm, Matrix.linfty_opNNNorm_def]
          simpa only [NNReal.coe_sum, coe_nnNorm] using NNReal.coe_le_coe.mpr
            (Finset.le_sup (f := fun r ↦ ∑ col, ‖(Z_II + Z_I)⁻¹ r col‖₊) (Finset.mem_univ j))
      _ ≤ ∑ j, ‖z_RI j‖ * Binv := by gcongr
      _ = (∑ j, ‖z_RI j‖) * Binv := (Finset.sum_mul _ _ _).symm
  have hc_norm : ‖c‖ ≤ Binv * ‖z_IT‖ := by
    dsimp only [c]
    rw [iterVecC_def]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
  have hP_col : ∀ g : Fin G,
      ∑ k : Fin (Mbar * (Mbar + 1) / 2), ‖iterEP z_RI Z_II Z_I z_IT g k‖ ≤
        ∑ r : Fin (Mbar * Mbar), ‖iterVecEFlat b c g r‖ := fun g ↦ by
    have hrow : ∀ r : Fin (Mbar * Mbar),
        ∑ k : Fin (Mbar * (Mbar + 1) / 2), ‖duplicationMatrix Mbar r k‖ = 1 := fun r ↦ by
      obtain ⟨k₀, ⟨hk0, hoth⟩, -⟩ := duplicationMatrix_row_unique Mbar r
      rw [Finset.sum_eq_single k₀]
      · rw [hk0, norm_one]
      · intro k _ hk
        rw [hoth k hk, norm_zero]
      · intro hmem
        exact (hmem (Finset.mem_univ k₀)).elim
    calc
      ∑ k, ‖iterEP z_RI Z_II Z_I z_IT g k‖
        = ∑ k, ‖∑ r, iterVecEFlat b c g r * duplicationMatrix Mbar r k‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [iterEP_def, vecMul, dotProduct]
      _ ≤ ∑ k, ∑ r, ‖iterVecEFlat b c g r‖ * ‖duplicationMatrix Mbar r k‖ := by
            refine Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans ?_
            exact Finset.sum_le_sum fun r _ ↦ (norm_mul _ _).le
      _ = ∑ r, ‖iterVecEFlat b c g r‖ * ∑ k, ‖duplicationMatrix Mbar r k‖ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ r, ‖iterVecEFlat b c g r‖ := by
            refine Finset.sum_congr rfl fun r _ ↦ by rw [hrow r, mul_one]
  have hb_split :
      ∑ g : Fin G, ∑ j : Fin Mbar, ‖groupSlice b g j‖ = ∑ r : Fin (G * Mbar), ‖b r‖ := by
    rw [← Equiv.sum_comp (groupEquiv G Mbar), Fintype.sum_prod_type_right]
    simp only [groupSlice_apply]
  calc
    ∑ g : Fin G, ∑ k, ‖iterEP z_RI Z_II Z_I z_IT g k‖
      ≤ ∑ g : Fin G, ∑ r : Fin (Mbar * Mbar), ‖iterVecEFlat b c g r‖ :=
        Finset.sum_le_sum fun g _ ↦ hP_col g
    _ = ∑ g : Fin G, ∑ ij : Fin Mbar × Fin Mbar, ‖groupSlice c g ij.1‖ * ‖groupSlice b g ij.2‖ :=
        by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← Equiv.sum_comp finProdFinEquiv]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        simp [iterVecEFlat_apply]
    _ ≤ ∑ g : Fin G, ∑ ij : Fin Mbar × Fin Mbar, (Binv * ‖z_IT‖) * ‖groupSlice b g ij.2‖ := by
        gcongr with g ij
        dsimp only [c]
        rw [groupSlice_apply]
        exact (norm_le_pi_norm _ _).trans hc_norm
    _ = (Mbar : ℝ) * (Binv * ‖z_IT‖) * ∑ g : Fin G, ∑ j : Fin Mbar, ‖groupSlice b g j‖ := by
        have hstep : ∀ g : Fin G,
            (∑ ij : Fin Mbar × Fin Mbar, (Binv * ‖z_IT‖) * ‖groupSlice b g ij.2‖) =
              (Mbar : ℝ) * (Binv * ‖z_IT‖) * ∑ j : Fin Mbar, ‖groupSlice b g j‖ := fun g ↦ by
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        simp_rw [hstep, ← Finset.mul_sum]
    _ = (Mbar : ℝ) * (Binv * ‖z_IT‖) * ∑ r : Fin (G * Mbar), ‖b r‖ := by rw [hb_split]
    _ ≤ (Mbar : ℝ) * (Binv * ‖z_IT‖) * ((∑ i, ‖z_RI i‖) * Binv) := by gcongr
    _ = (Mbar : ℝ) * (∑ i, ‖z_RI i‖) * Binv ^ 2 * ‖z_IT‖ := by ring

/-- Quantitative upper bound on the surrogate excess `surrogateGain - ‖iterCoeffA‖^2` in terms of
`δ` and `‖(Z_II + Z_I)⁻¹‖ ≤ Binv`. -/
theorem surrogateGain_sub_iterCoeffA_sq_le {G Mbar : ℕ} (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    {Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ} (z_IT : Fin (G * Mbar) → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) {Binv : ℝ} (hinv : ‖(Z_II + Z_I)⁻¹‖ ≤ Binv) :
    let Ca := ‖z_RT‖ + (∑ i, ‖z_RI i‖) * Binv * ‖z_IT‖
    let Ce := (Mbar : ℝ) * (∑ i, ‖z_RI i‖) * Binv ^ 2 * ‖z_IT‖
    0 ≤ surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ -
        ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT‖ ^ 2 ∧
      surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ -
          ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT‖ ^ 2 ≤
        2 * Ca * Ce * δ + 2 * Ce ^ 2 * δ ^ 2 := by
  intro Ca Ce
  set a := iterCoeffA z_RT z_RI Z_II Z_I z_IT
  set eP := iterEP z_RI Z_II Z_I z_IT
  set θ := fun g i ↦ Complex.arg a - Complex.arg (eP g i)
  have hlower := norm_sq_iterCoeffA_le_surrogateGain z_RT z_RI Z_II Z_I z_IT hδ
  refine ⟨sub_nonneg.mpr (hlower.1.trans hlower.2), ?_⟩
  have ha : ‖a‖ ≤ Ca := iterCoeffA_norm_le_of_inv_le z_RT z_RI z_IT hinv
  have hS :
      ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2), ‖eP g i‖ * Real.sin (θ g i) ^ 2 ≤ Ce :=
    (Finset.sum_le_sum fun g _ ↦ Finset.sum_le_sum fun i _ ↦ by
      have h1 : Real.sin (θ g i) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      exact mul_le_of_le_one_right (norm_nonneg _) h1).trans
      (sum_norm_iterEP_le_of_inv_le z_RI z_IT hinv)
  have hR_abs :
      |∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
        ‖eP g i‖ * Real.sin (θ g i) * Real.cos (θ g i)| ≤ Ce := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun g _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)).trans (sum_norm_iterEP_le_of_inv_le z_RI z_IT hinv)
    rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
    have hs : |Real.sin (θ g i)| ≤ 1 := Real.abs_sin_le_one _
    have hc : |Real.cos (θ g i)| ≤ 1 := Real.abs_cos_le_one _
    calc
      ‖eP g i‖ * |Real.sin (θ g i)| * |Real.cos (θ g i)|
        ≤ ‖eP g i‖ * 1 * 1 := by gcongr
      _ = ‖eP g i‖ := by ring
  have hS0 :
      0 ≤ ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2), ‖eP g i‖ * Real.sin (θ g i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hCe0 : 0 ≤ Ce := hS0.trans hS
  have hCa0 : 0 ≤ Ca := by
    have hBinv0 : 0 ≤ Binv := (norm_nonneg _).trans hinv
    dsimp only [Ca]
    positivity
  rw [surrogateGain_eq_sq_add_sq]
  have hsq1 :
      (‖a‖ + δ * ∑ g, ∑ i, ‖eP g i‖ * Real.sin (θ g i) ^ 2) ^ 2 - ‖a‖ ^ 2 ≤
        2 * Ca * Ce * δ + Ce ^ 2 * δ ^ 2 := by
    have hdiff :
        (‖a‖ + δ * ∑ g, ∑ i, ‖eP g i‖ * Real.sin (θ g i) ^ 2) ^ 2 - ‖a‖ ^ 2 =
          2 * ‖a‖ * (∑ g, ∑ i, ‖eP g i‖ * Real.sin (θ g i) ^ 2) * δ +
            (∑ g, ∑ i, ‖eP g i‖ * Real.sin (θ g i) ^ 2) ^ 2 * δ ^ 2 := by ring
    rw [hdiff]
    gcongr
  have hsq2 :
      (δ * ∑ g, ∑ i, ‖eP g i‖ * Real.sin (θ g i) * Real.cos (θ g i)) ^ 2 ≤ Ce ^ 2 * δ ^ 2 := by
    rw [mul_pow, mul_comm (δ ^ 2) _]
    have hsqabs :
        (∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
          ‖eP g i‖ * Real.sin (θ g i) * Real.cos (θ g i)) ^ 2 ≤ Ce ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hR_abs 2
    exact mul_le_mul_of_nonneg_right hsqabs (sq_nonneg δ)
  linarith

/-- Uniform upper bound on the channel gain `‖iterCoeffA ... Z_I ...‖ ^ 2` over all group BD-RIS
impedances `Z_I` when `Z_II` is strictly passive (`FINAL_VERSION.tex`, line 390). -/
theorem iterCoeffA_sq_bounded_of_isStrictlyPassive {G Mbar : ℕ} (z_RT : ℂ)
    (z_RI : Fin (G * Mbar) → ℂ) {Z_II : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hII : IsStrictlyPassive Z_II) (z_IT : Fin (G * Mbar) → ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ,
      IsGroupBDRISImpedance Z_I → ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT‖ ^ 2 ≤ B := by
  obtain ⟨Binv, _, hBinv⟩ := uniform_bdRis_inv_bound_of_isStrictlyPassive hII
  refine ⟨(‖z_RT‖ + (∑ i, ‖z_RI i‖) * Binv * ‖z_IT‖) ^ 2, sq_nonneg _, fun Z_I hI ↦ ?_⟩
  exact pow_le_pow_left₀ (norm_nonneg _)
    (iterCoeffA_norm_le_of_inv_le z_RT z_RI z_IT (hBinv Z_I hI)) 2

/-- Uniform upper bound on `surrogateGain` over all group BD-RIS impedances `Z_I` and step sizes
`0 ≤ δ ≤ δ_max` when `Z_II` is strictly passive (`FINAL_VERSION.tex`, line 390). -/
theorem surrogateGain_bounded_of_isStrictlyPassive {G Mbar : ℕ} (z_RT : ℂ)
    (z_RI : Fin (G * Mbar) → ℂ) {Z_II : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hII : IsStrictlyPassive Z_II) (z_IT : Fin (G * Mbar) → ℂ) {δ_max : ℝ} (hδm : 0 ≤ δ_max) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ) (δ : ℝ),
      IsGroupBDRISImpedance Z_I → 0 ≤ δ → δ ≤ δ_max →
      surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ ≤ B := by
  obtain ⟨Binv, hBinv0, hBinv⟩ := uniform_bdRis_inv_bound_of_isStrictlyPassive hII
  let Ca : ℝ := ‖z_RT‖ + (∑ i, ‖z_RI i‖) * Binv * ‖z_IT‖
  let Ce : ℝ := (Mbar : ℝ) * (∑ i, ‖z_RI i‖) * Binv ^ 2 * ‖z_IT‖
  refine ⟨Ca ^ 2 + 2 * Ca * Ce * δ_max + 2 * Ce ^ 2 * δ_max ^ 2, by positivity,
    fun Z_I δ hI hδ0 hδ1 ↦ ?_⟩
  have hinv := hBinv Z_I hI
  have ha := pow_le_pow_left₀ (norm_nonneg _) (iterCoeffA_norm_le_of_inv_le z_RT z_RI z_IT hinv) 2
  have hexcess := (surrogateGain_sub_iterCoeffA_sq_le z_RT z_RI z_IT hδ0 hinv).2
  have hCa0 : 0 ≤ Ca := add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hBinv0) (norm_nonneg _))
  have hCe0 : 0 ≤ Ce := by dsimp [Ce]; positivity
  have hδsq : δ ^ 2 ≤ δ_max ^ 2 := pow_le_pow_left₀ hδ0 hδ1 2
  calc
    surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ
      = ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT‖ ^ 2 +
          (surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ -
            ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT‖ ^ 2) := by ring
    _ ≤ Ca ^ 2 + (2 * Ca * Ce * δ + 2 * Ce ^ 2 * δ ^ 2) := add_le_add ha hexcess
    _ ≤ Ca ^ 2 + (2 * Ca * Ce * δ_max + 2 * Ce ^ 2 * δ_max ^ 2) := by gcongr
    _ = _ := by ring

end StepApproxAndPassiveBound

end Papers.arxiv_2310_02708
