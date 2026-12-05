module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicky Kouni, Yannis Panagakis,
   "Generalization analysis of an unfolding network for analysis-based Compressed Sensing",
   arXiv:2303.05582 (v3), https://arxiv.org/abs/2303.05582, DOI:
   https://doi.org/10.1016/j.acha.2025.101787. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05582.LipschitzDecoder
public import Papers.arxiv_2303_05582.RademacherComplexity
public import Papers.arxiv_2303_05582.ChainingBounds

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Covering Estimates, Generalization Error Bounds, and Non-Vacuity Witness

Frobenius covering numbers for the enhanced batch matrix class `enhancedMatrixClass`
(Proposition `\ref{mcover}`), shifted multiscale `(1 / 10)`-adic chaining bounds for
`empiricalRademacherMSE`, the main ADMM-DAD generalization error bounds (`thm_gentheorem`,
`thm_gengentheorem`), and an intended-domain non-vacuity witness jointly inhabiting all theorem
hypotheses (`m = 1`, `n = 2`, `N = 3`, `L = 2`). Compiling counterexamples for the source
statement discrepancies recorded in `README.md#formalization-notes` live in
`Papers/arxiv-2303.05582/SourceCounterexamples.lean`.

## Main declarations

- `Papers.«arxiv-2303.05582».prop_mcover`: Frobenius covering number bound for
  `enhancedMatrixClass` (Proposition `\ref{mcover}`, Eq. (56)).
- `Papers.«arxiv-2303.05582».two_mul_empiricalRademacherMSE_le_chaining`: shifted multiscale
  chaining bound for `2 * empiricalRademacherMSE` on `enhancedHypothesisClass`.
- `Papers.«arxiv-2303.05582».thm_gentheorem`: general high-probability MSE generalization bound
  for `enhancedHypothesisClass` (Theorem `\ref{gentheorem}`, Eq. (59)).
- `Papers.«arxiv-2303.05582».thm_gengentheorem`: noisy compressed-sensing specialization with
  `B_in = B_out` (Theorem `\ref{gengentheorem}`, Eq. (61)).
- `Papers.«arxiv-2303.05582».exists_intended_domain_generalization_witness`: concrete redundant
  frame (`N = 3 > n = 2 > m = 1`, `L = 2`) and two-point distribution jointly satisfying all
  hypotheses of `thm_gentheorem` and `thm_gengentheorem`.

## Source correspondence

Corresponds to `elsarticle_template_num_names.tex`
(`arXiv:2303.05582v3`):
- Proposition `mcover` (`\label{mcover}`, `L557–575`, Eq. (56)): `prop_mcover`.
- Theorem `gentheorem` (`\label{gentheorem}`, `L579–603`, Eq. (59)):
  `two_mul_empiricalRademacherMSE_le_chaining`, `thm_gentheorem`.
- Theorem `gengentheorem` (`\label{gengentheorem}`, `L605–614`, Eq. (61)): `thm_gengentheorem`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal
open scoped Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2303_05582

/-! ### 1. Covering Numbers of `enhancedMatrixClass` (Proposition `mcover`) -/

section MatrixClassCovering

open scoped Matrix.Norms.Frobenius

/-- Frobenius covering number bound for the enhanced batch matrix class `enhancedMatrixClass`
(Proposition `\ref{mcover}`, Eq. (56)): for `0 < α ≤ β`, `0 < ρ`, `0 < lam`, `0 < B_out`, `2 ≤ L`,
and `0 < ε`, the `ε`-covering number of `enhancedMatrixClass N A ρ lam B_out α β L Y` in Frobenius
norm is at most `(1 + 2 * √β * lipschitzSigma A ρ α β L Y / ε) ^ (N * n)`. -/
theorem prop_mcover {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ρ lam B_out α β ε : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hρ : 0 < ρ) (hlam : 0 < lam)
    (hB_out : 0 < B_out) {L : ℕ} (hL : 2 ≤ L) (Y : Matrix (Fin m) (Fin s) ℝ) (hε : 0 < ε) :
    (Metric.coveringNumber (Real.toNNReal ε)
      (enhancedMatrixClass N A ρ lam B_out α β L Y) : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 2 * √β * lipschitzSigma A ρ α β L Y / ε) ^ (N * n)) := by
  have hβ : 0 < β := hα.trans_le hαβ
  let F : Matrix (Fin N) (Fin n) ℝ → Matrix (Fin n) (Fin s) ℝ := fun Φ ↦
    clipOutMat B_out (admmAffineMap A ρ Φ Y (admmIntermediateDecoder A ρ lam Φ L Y))
  have hM_eq : enhancedMatrixClass N A ρ lam B_out α β L Y = F '' frameClass N n α β := by
    ext M
    simp [F, mem_enhancedMatrixClass_iff, mem_image, eq_comm]
  rw [hM_eq]
  refine coveringNumber_image_opNorm_ball_frobNorm_le (Real.sqrt_pos.mpr hβ)
    (fun Φ hΦ ↦ opNorm_le_sqrt_of_isFrameWithBounds (mem_frameClass_iff.mp hΦ))
    (lipschitzSigma_nonneg A hα hαβ hρ L Y) hε
    (fun Φ₁ hΦ₁ Φ₂ hΦ₂ ↦ ?_)
  have hlip := cor_lipdec A (mem_frameClass_iff.mp hΦ₁) (mem_frameClass_iff.mp hΦ₂)
    hρ hlam hB_out L hL Y
  rwa [← opNorm_neg (Φ₂ - Φ₁), neg_sub] at hlip

end MatrixClassCovering

/-! ### 2. Shifted Multiscale Chaining Bound for `empiricalRademacherMSE` -/

section ShiftedChaining

private lemma abs_shifted_mse_le {n : ℕ} {B_in B_out : ℝ} {u x : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ ≤ B_out) (hx : ‖x‖ ≤ B_in) :
    |‖u - x‖ ^ 2 - ‖x‖ ^ 2| ≤ 2 * (B_in + B_out) * B_out := by
  have hB_in : 0 ≤ B_in := (norm_nonneg x).trans hx
  have hB_out : 0 ≤ B_out := (norm_nonneg u).trans hu
  have hident : ‖u - x‖ ^ 2 - ‖x‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, x⟫_ℝ := by
    rw [norm_sub_sq_real]; ring
  have hinner : |⟪u, x⟫_ℝ| ≤ B_out * B_in :=
    (abs_real_inner_le_norm u x).trans (mul_le_mul hu hx (norm_nonneg x) hB_out)
  have habs_inner := abs_le.mp hinner
  have hu_sq : ‖u‖ ^ 2 ≤ B_out ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
  rw [hident]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖u‖], by nlinarith⟩

private lemma abs_shifted_mse_sub_le {n : ℕ} {B_in B_out : ℝ}
    {u v x : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ ≤ B_out) (hv : ‖v‖ ≤ B_out) (hx : ‖x‖ ≤ B_in) :
    |(‖u - x‖ ^ 2 - ‖x‖ ^ 2) - (‖v - x‖ ^ 2 - ‖x‖ ^ 2)| ≤
      2 * (B_in + B_out) * ‖u - v‖ := by
  rw [sub_sub_sub_cancel_right]
  have hux : ‖u - x‖ ≤ B_out + B_in := (norm_sub_le u x).trans (add_le_add hu hx)
  have hvx : ‖v - x‖ ≤ B_out + B_in := (norm_sub_le v x).trans (add_le_add hv hx)
  have hrev : |‖u - x‖ - ‖v - x‖| ≤ ‖u - v‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (u - x) (v - x)
  calc |‖u - x‖ ^ 2 - ‖v - x‖ ^ 2|
    _ = |(‖u - x‖ + ‖v - x‖) * (‖u - x‖ - ‖v - x‖)| := by ring_nf
    _ = (‖u - x‖ + ‖v - x‖) * |‖u - x‖ - ‖v - x‖| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ 2 * (B_in + B_out) * ‖u - v‖ :=
        mul_le_mul (by linarith) hrev (abs_nonneg _) (by linarith [norm_nonneg (u - x)])

/-- Shifted multiscale `(1 / 10)`-adic chaining upper bound for `2 * empiricalRademacherMSE` on
`enhancedHypothesisClass`: subtracting the `Φ`-independent target norm `‖x_i‖^2` via
`empiricalRademacherComplexity_translate` yields radius `2 * √s * (B_in + B_out) * B_out` and
Lipschitz constant `2 * (B_in + B_out) * Σ_L`, giving the exact constant `8` and ratio
`2 * √β * Σ_L / (√s * B_out)` of Theorem `\ref{gentheorem}` (Eq. (59)). -/
theorem two_mul_empiricalRademacherMSE_le_chaining {m n N s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ lam B_in B_out α β : ℝ} {L : ℕ}
    (hs : 0 < s) (hα : 0 < α) (hαβ : α ≤ β) (hρ : 0 < ρ) (hlam : 0 < lam)
    (hB_in : 0 ≤ B_in) (hB_out : 0 < B_out) (hL : 2 ≤ L)
    {S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hx : ∀ i : Fin s, ‖(S i).1‖ ≤ B_in) :
    2 * empiricalRademacherMSE (enhancedHypothesisClass N A ρ lam B_out α β L) S ≤
      8 * (B_in + B_out) * B_out * √(((N * n : ℕ) : ℝ) / (s : ℝ)) *
        √(Real.log (Real.exp 1 *
          (1 + 2 * √β * lipschitzSigma A ρ α β L (sampleMatY S) / (√(s : ℝ) * B_out)))) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsqrt_s_pos : 0 < √(s : ℝ) := Real.sqrt_pos.mpr hs_pos
  have hsum_B_pos : 0 < B_in + B_out := by linarith
  let Z := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  let H := enhancedHypothesisClass N A ρ lam B_out α β L
  let loss (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (z : Z) : ℝ :=
    ‖h z.2 - z.1‖ ^ 2
  let shLoss (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (z : Z) : ℝ :=
    ‖h z.2 - z.1‖ ^ 2 - ‖z.1‖ ^ 2
  let g₀ : Z → ℝ := fun z ↦ ‖z.1‖ ^ 2
  have hsh_bdd : ∃ C, ∀ f ∈ shLoss '' H, ∀ i : Fin s, |f (S i)| ≤ C := by
    refine ⟨2 * (B_in + B_out) * B_out, ?_⟩
    rintro _ ⟨h, hh, rfl⟩ i
    obtain ⟨Φ, _, rfl⟩ := mem_enhancedHypothesisClass_iff.mp hh
    exact abs_shifted_mse_le (norm_admmDecoder_le hB_out.le Φ L (S i).2) (hx i)
  have himg_eq : loss '' H = (· + g₀) '' (shLoss '' H) := by
    ext f
    simp only [mem_image, exists_exists_and_eq_and]
    refine exists_congr fun h ↦ and_congr_right fun _ ↦ ?_
    have heq : loss h = shLoss h + g₀ := by
      ext z; dsimp [loss, shLoss, g₀]; ring
    rw [heq]
  have hrad_shift : empiricalRademacherMSE H S =
      ProbabilityTheory.empiricalRademacherComplexity (shLoss '' H) S := by
    rw [empiricalRademacherMSE_def, himg_eq,
      ProbabilityTheory.empiricalRademacherComplexity_translate hsh_bdd g₀]
  let G : Matrix (Fin N) (Fin n) ℝ → Fin s → ℝ := fun Φ i ↦
    ‖admmDecoder A ρ lam B_out Φ L (S i).2 - (S i).1‖ ^ 2 - ‖(S i).1‖ ^ 2
  let R : ℝ := 2 * √(s : ℝ) * (B_in + B_out) * B_out
  let sigL : ℝ := lipschitzSigma A ρ α β L (sampleMatY S)
  let L_lip : ℝ := 2 * (B_in + B_out) * sigL
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hsigL_nn : 0 ≤ sigL := lipschitzSigma_nonneg A hα hαβ hρ L (sampleMatY S)
  have hL_nn : 0 ≤ L_lip := by dsimp [L_lip]; positivity
  have hG_bdd : ∀ Φ ∈ frameClass N n α β, √(∑ i : Fin s, G Φ i ^ 2) ≤ R := fun Φ _ ↦ by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) hR_pos.le).mp ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hpt : ∀ i : Fin s, G Φ i ^ 2 ≤ (2 * (B_in + B_out) * B_out) ^ 2 := fun i ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_shifted_mse_le (norm_admmDecoder_le hB_out.le Φ L (S i).2) (hx i)) 2
    refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsq_s : √(s : ℝ) ^ 2 = (s : ℝ) := Real.sq_sqrt hs_pos.le
    dsimp [R]
    calc (s : ℝ) * (2 * (B_in + B_out) * B_out) ^ 2
      _ = 4 * √(s : ℝ) ^ 2 * (B_in + B_out) ^ 2 * B_out ^ 2 := by rw [hsq_s]; ring
      _ = (2 * √(s : ℝ) * (B_in + B_out) * B_out) ^ 2 := by ring
  have hG_lip : ∀ Φ₁ ∈ frameClass N n α β, ∀ Φ₂ ∈ frameClass N n α β,
      √(∑ i : Fin s, (G Φ₁ i - G Φ₂ i) ^ 2) ≤ L_lip * opNorm (Φ₁ - Φ₂) :=
    fun Φ₁ hΦ₁ Φ₂ hΦ₂ ↦ by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _)
        (mul_nonneg hL_nn (opNorm_nonneg (Φ₁ - Φ₂)))).mp ?_
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      let M₁ := clipOutMat B_out (admmAffineMap A ρ Φ₁ (sampleMatY S)
        (admmIntermediateDecoder A ρ lam Φ₁ L (sampleMatY S)))
      let M₂ := clipOutMat B_out (admmAffineMap A ρ Φ₂ (sampleMatY S)
        (admmIntermediateDecoder A ρ lam Φ₂ L (sampleMatY S)))
      have hpt : ∀ i : Fin s, (G Φ₁ i - G Φ₂ i) ^ 2 ≤
          (2 * (B_in + B_out)) ^ 2 *
            ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fun k ↦ (M₁ - M₂) k i)‖ ^ 2 := fun i ↦ by
        rw [← sq_abs]
        have h1 : |G Φ₁ i - G Φ₂ i| ≤
            2 * (B_in + B_out) *
              ‖admmDecoder A ρ lam B_out Φ₁ L (S i).2 -
                admmDecoder A ρ lam B_out Φ₂ L (S i).2‖ :=
          abs_shifted_mse_sub_le
            (norm_admmDecoder_le hB_out.le Φ₁ L (S i).2)
            (norm_admmDecoder_le hB_out.le Φ₂ L (S i).2) (hx i)
        have hcol : admmDecoder A ρ lam B_out Φ₁ L (S i).2 -
            admmDecoder A ρ lam B_out Φ₂ L (S i).2 =
            (EuclideanSpace.equiv (Fin n) ℝ).symm (fun k ↦ (M₁ - M₂) k i) := by
          rw [admmDecoder_eq_batch_col A ρ lam B_out Φ₁ L S i,
            admmDecoder_eq_batch_col A ρ lam B_out Φ₂ L S i]
          ext k
          simp [M₁, M₂, Matrix.sub_apply]
        rw [hcol] at h1
        exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)
      have hsum_le : (∑ i : Fin s, (G Φ₁ i - G Φ₂ i) ^ 2) ≤
          (2 * (B_in + B_out)) ^ 2 * frobNorm (M₁ - M₂) ^ 2 := by
        refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq ?_
        rw [← Finset.mul_sum, ← frobNorm_sq_eq_sum_col_norm_sq]
      have hcor := cor_lipdec A (mem_frameClass_iff.mp hΦ₁) (mem_frameClass_iff.mp hΦ₂)
        hρ hlam hB_out L hL (sampleMatY S)
      rw [← opNorm_neg (Φ₂ - Φ₁), neg_sub] at hcor
      have hcor_sq : frobNorm (M₁ - M₂) ^ 2 ≤ (sigL * opNorm (Φ₁ - Φ₂)) ^ 2 :=
        pow_le_pow_left₀ (frobNorm_nonneg _) hcor 2
      exact hsum_le.trans ((mul_le_mul_of_nonneg_left hcor_sq (sq_nonneg _)).trans_eq
        (by dsimp [L_lip]; ring))
  have hchain := radic_chaining_image_opNorm_ball_vec_le hβ
    (fun Φ hΦ ↦ opNorm_le_sqrt_of_isFrameWithBounds (mem_frameClass_iff.mp hΦ))
    hR_pos hG_bdd hL_nn hG_lip
  have hrad_eq : ProbabilityTheory.empiricalRademacherComplexity (shLoss '' H) S =
      (s : ℝ)⁻¹ * 𝔼 ε : Fin s → ℤˣ,
        sSup ((fun v : Fin s → ℝ ↦ ∑ i : Fin s, ((ε i : ℤ) : ℝ) * v i) ''
          (G '' frameClass N n α β)) := by
    rw [ProbabilityTheory.empiricalRademacherComplexity_def, Fintype.card_fin]
    have hcongr_univ :
        @Finset.univ (Fin s → ℤˣ) (@Pi.instFintype (Fin s) (fun _ ↦ ℤˣ) (Classical.decEq _) _ _) =
          @Finset.univ (Fin s → ℤˣ) inferInstance := by ext; simp
    rw [hcongr_univ, Finset.mul_expect]
    refine Finset.expect_congr rfl fun ε _ ↦ ?_
    have hset : ((fun f : Z → ℝ ↦ (s : ℝ)⁻¹ * ∑ i : Fin s, ((ε i : ℤ) : ℝ) * f (S i)) ''
        (shLoss '' H)) =
        ((s : ℝ)⁻¹) • ((fun v : Fin s → ℝ ↦ ∑ i : Fin s, ((ε i : ℤ) : ℝ) * v i) ''
          (G '' frameClass N n α β)) := by
      ext r
      dsimp only [H, shLoss, G]
      simp only [mem_image, mem_smul_set, smul_eq_mul, exists_exists_and_eq_and,
        mem_enhancedHypothesisClass_iff]
      constructor
      · rintro ⟨_, ⟨Φ, hΦ, rfl⟩, rfl⟩; exact ⟨Φ, hΦ, rfl⟩
      · rintro ⟨Φ, hΦ, rfl⟩; exact ⟨_, ⟨Φ, hΦ, rfl⟩, rfl⟩
    rw [hset, Real.sSup_smul_of_nonneg (inv_nonneg.mpr hs_pos.le), smul_eq_mul]
  have hratio : 2 * √β * L_lip / R = 2 * √β * sigL / (√(s : ℝ) * B_out) := by
    dsimp [L_lip, R]
    have h1 := hsum_B_pos.ne'
    have h2 := hsqrt_s_pos.ne'
    have h3 := hB_out.ne'
    field_simp
  have hpref : 2 * (s : ℝ)⁻¹ * (2 * R * √((N * n : ℕ) : ℝ)) =
      8 * (B_in + B_out) * B_out * √(((N * n : ℕ) : ℝ) / (s : ℝ)) := by
    dsimp [R]
    rw [Real.sqrt_div (Nat.cast_nonneg (N * n))]
    have h1 := hs_pos.ne'
    have h2 := hsqrt_s_pos.ne'
    field_simp
    rw [Real.sq_sqrt hs_pos.le]
    ring
  rw [hrad_shift, hrad_eq]
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hchain (inv_nonneg.mpr hs_pos.le)) zero_le_two
  refine hmul.trans_eq ?_
  rw [hratio]
  calc 2 * ((s : ℝ)⁻¹ * (2 * R * √((N * n : ℕ) : ℝ) *
          √(Real.log (Real.exp 1 * (1 + 2 * √β * sigL / (√(s : ℝ) * B_out))))))
    _ = (2 * (s : ℝ)⁻¹ * (2 * R * √((N * n : ℕ) : ℝ))) *
          √(Real.log (Real.exp 1 * (1 + 2 * √β * sigL / (√(s : ℝ) * B_out)))) := by ring
    _ = 8 * (B_in + B_out) * B_out * √(((N * n : ℕ) : ℝ) / (s : ℝ)) *
          √(Real.log (Real.exp 1 *
            (1 + 2 * √β * lipschitzSigma A ρ α β L (sampleMatY S) / (√(s : ℝ) * B_out)))) := by
        rw [hpref]

end ShiftedChaining

/-! ### 3. Main ADMM-DAD Generalization Error Bounds (`gentheorem` and `gengentheorem`) -/

section MainGeneralizationBounds

private lemma hasCountablePointwiseDense_mse_enhancedHypothesisClass {m n N : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ lam B_out α β : ℝ} {L : ℕ}
    (hρ : 0 < ρ) (hlam : 0 < lam) (hB_out : 0 < B_out) (hL : 2 ≤ L) :
    ProbabilityTheory.HasCountablePointwiseDense
      ((fun (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
        (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ ‖h z.2 - z.1‖ ^ 2) ''
        enhancedHypothesisClass N A ρ lam B_out α β L) := by
  let Z := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  let _ : SecondCountableTopology (Matrix (Fin N) (Fin n) ℝ) :=
    show SecondCountableTopology (Fin N → Fin n → ℝ) from inferInstance
  let _ : SecondCountableTopology (frameClass N n α β) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let _ : FirstCountableTopology (frameClass N n α β) := inferInstance
  let Ψ_sub : frameClass N n α β → Z → ℝ :=
    fun Φ z ↦ ‖admmDecoder A ρ lam B_out Φ.1 L z.2 - z.1‖ ^ 2
  have hcont : ∀ z : Z, Continuous (fun Φ : frameClass N n α β ↦ Ψ_sub Φ z) := fun z ↦
    ((continuous_admmDecoder_phi_subtype A hρ hlam hB_out L hL z.2).sub
      continuous_const).norm.pow 2
  have hsep :=
    ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous
      (Set.univ : Set (frameClass N n α β)) Ψ_sub hcont
  have heq : ((fun (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (z : Z) ↦ ‖h z.2 - z.1‖ ^ 2) '' enhancedHypothesisClass N A ρ lam B_out α β L) =
      Ψ_sub '' Set.univ := by
    ext g
    simp only [Ψ_sub, mem_image, mem_univ, true_and, Subtype.exists,
      mem_enhancedHypothesisClass_iff]
    constructor
    · rintro ⟨_, ⟨Φ, hΦ, rfl⟩, rfl⟩; exact ⟨Φ, hΦ, rfl⟩
    · rintro ⟨Φ, hΦ, rfl⟩; exact ⟨_, ⟨Φ, hΦ, rfl⟩, rfl⟩
  rwa [heq]

private lemma measurable_mse_enhancedHypothesisClass {m n N : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ lam B_out α β : ℝ} {L : ℕ} (hB_out : 0 < B_out) :
    ∀ g ∈ ((fun (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
        (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ ‖h z.2 - z.1‖ ^ 2) ''
        enhancedHypothesisClass N A ρ lam B_out α β L), Measurable g := by
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨Φ, _, rfl⟩ := mem_enhancedHypothesisClass_iff.mp hh
  exact (((continuous_admmDecoder_right A hB_out Φ L).comp continuous_snd).sub
    continuous_fst).norm.pow 2 |>.measurable

/-- High-probability generalization error bound for the enhanced ADMM-DAD hypothesis class
`enhancedHypothesisClass` (Theorem `\ref{gentheorem}`, Eq. (59)): if `(x, y) ∼ 𝒟` satisfies
`‖x‖ ≤ B_in` and `‖y‖ ≤ B_in` `𝒟`-almost surely, then with probability at least `1 - δ` over an
i.i.d. training sample `S ∼ 𝒟^s`, every decoder `h ∈ enhancedHypothesisClass N A ρ lam B_out α β L`
satisfies Eq. (59) with `Σ_L = lipschitzSigma A ρ α β L (sampleMatY S)`. -/
theorem thm_gentheorem {m n s : ℕ} (N : ℕ)
    (𝒟 : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    [MeasureTheory.IsProbabilityMeasure 𝒟] (hs : 0 < s)
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ lam B_in B_out α β : ℝ} {L : ℕ}
    (hα : 0 < α) (hαβ : α ≤ β) (hρ : 0 < ρ) (hlam : 0 < lam)
    (hB_in : 0 ≤ B_in) (hB_out : 0 < B_out) (hL : 2 ≤ L)
    (h_supp : ∀ᵐ z ∂𝒟, ‖z.1‖ ≤ B_in ∧ ‖z.2‖ ≤ B_in)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (MeasureTheory.Measure.pi fun _ : Fin s ↦ 𝒟).real
      {S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
        ∀ h ∈ enhancedHypothesisClass N A ρ lam B_out α β L,
          trueMSE 𝒟 h ≤ empiricalTrainMSE S h +
            8 * (B_in + B_out) * B_out * √(((N * n : ℕ) : ℝ) / (s : ℝ)) *
              √(Real.log (Real.exp 1 *
                (1 + 2 * √β * lipschitzSigma A ρ α β L (sampleMatY S) /
                  (√(s : ℝ) * B_out)))) +
            4 * (B_in + B_out) ^ 2 * √(2 * Real.log (4 / δ) / (s : ℝ))} := by
  let Z := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  let H := enhancedHypothesisClass N A ρ lam B_out α β L
  let U : Set Z := {z : Z | ‖z.1‖ ≤ B_in ∧ ‖z.2‖ ≤ B_in}
  have hU_meas : MeasurableSet U :=
    (measurableSet_le continuous_fst.norm.measurable measurable_const).inter
      (measurableSet_le continuous_snd.norm.measurable measurable_const)
  have hc_nn : 0 ≤ (B_in + B_out) ^ 2 := sq_nonneg _
  have hbdd : ∀ h ∈ H, ∀ z ∈ U, ‖h z.2 - z.1‖ ^ 2 ≤ (B_in + B_out) ^ 2 := by
    intro h hh z hz
    obtain ⟨Φ, _, rfl⟩ := mem_enhancedHypothesisClass_iff.mp hh
    have hdec : ‖admmDecoder A ρ lam B_out Φ L z.2‖ ≤ B_out :=
      norm_admmDecoder_le (A := A) (ρ := ρ) (lam := lam) hB_out.le Φ L z.2
    have hnorm : ‖admmDecoder A ρ lam B_out Φ L z.2 - z.1‖ ≤ B_in + B_out :=
      (norm_sub_le _ _).trans (by linarith [hdec, hz.1])
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hpac := thm_radem_mse_ae 𝒟 hs H
    (hasCountablePointwiseDense_mse_enhancedHypothesisClass A hρ hlam hB_out hL)
    (measurable_mse_enhancedHypothesisClass A hB_out)
    hU_meas h_supp hc_nn hbdd hδ hδ1
  let Ps := MeasureTheory.Measure.pi fun _ : Fin s ↦ 𝒟
  have hS_ae : ∀ᵐ S : Fin s → Z ∂Ps, ∀ i : Fin s, S i ∈ U :=
    ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin s ↦ 𝒟) i).map_eq.symm ▸ h_supp)
  have hcompl0 : Ps.real {S : Fin s → Z | ¬ ∀ i : Fin s, S i ∈ U} = 0 := by
    rw [Measure.real, ae_iff.mp hS_ae, ENNReal.toReal_zero]
  let P_ev : Set (Fin s → Z) := {S | ∀ h ∈ H,
    trueMSE 𝒟 h ≤ empiricalTrainMSE S h + 2 * empiricalRademacherMSE H S +
      4 * (B_in + B_out) ^ 2 * √(2 * Real.log (4 / δ) / (s : ℝ))}
  let T_ev : Set (Fin s → Z) := {S | ∀ h ∈ H,
    trueMSE 𝒟 h ≤ empiricalTrainMSE S h +
      8 * (B_in + B_out) * B_out * √(((N * n : ℕ) : ℝ) / (s : ℝ)) *
        √(Real.log (Real.exp 1 *
          (1 + 2 * √β * lipschitzSigma A ρ α β L (sampleMatY S) / (√(s : ℝ) * B_out)))) +
      4 * (B_in + B_out) ^ 2 * √(2 * Real.log (4 / δ) / (s : ℝ))}
  have hsub : P_ev ⊆ T_ev ∪ {S : Fin s → Z | ¬ ∀ i : Fin s, S i ∈ U} := fun S hSP ↦ by
    by_cases hSU : ∀ i : Fin s, S i ∈ U
    · refine Or.inl fun h hh ↦ ?_
      have h1 := hSP h hh
      have h2 := two_mul_empiricalRademacherMSE_le_chaining A hs hα hαβ hρ hlam hB_in hB_out hL
        (N := N) (S := S) (fun i ↦ (hSU i).1)
      linarith
    · exact Or.inr hSU
  have hle_sum : Ps.real P_ev ≤ Ps.real T_ev + Ps.real {S | ¬ ∀ i : Fin s, S i ∈ U} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  change 1 - δ ≤ Ps.real T_ev
  linarith

/-- Specialization of Theorem `\ref{gentheorem}` to noisy compressed-sensing measurements
`y = A x + e` (`‖e‖ ≤ ε_noise`, `ε_noise > 0`) with equal input/output clipping bound
`B_in = B_out` (`∀ᵐ z ∂𝒟, ‖z.1‖ ≤ B_out ∧ ‖z.2‖ ≤ B_out`, Theorem `\ref{gengentheorem}`, Eq. (61)).
-/
theorem thm_gengentheorem {m n s : ℕ} (N : ℕ)
    (𝒟 : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    [MeasureTheory.IsProbabilityMeasure 𝒟] (hs : 0 < s)
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ lam B_out α β ε_noise : ℝ} {L : ℕ}
    (hα : 0 < α) (hαβ : α ≤ β) (hρ : 0 < ρ) (hlam : 0 < lam) (hB_out : 0 < B_out)
    (hε_noise : 0 < ε_noise)
    (h_cs : ∀ᵐ z ∂𝒟, ∃ e : EuclideanSpace ℝ (Fin m), ‖e‖ ≤ ε_noise ∧
      z.2 = (EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ z.1.ofLp) + e)
    (h_supp : ∀ᵐ z ∂𝒟, ‖z.1‖ ≤ B_out ∧ ‖z.2‖ ≤ B_out) (hL : 2 ≤ L)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (MeasureTheory.Measure.pi fun _ : Fin s ↦ 𝒟).real
      {S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
        ∀ h ∈ enhancedHypothesisClass N A ρ lam B_out α β L,
          trueMSE 𝒟 h ≤ empiricalTrainMSE S h +
            16 * B_out ^ 2 *
              (√(((N * n : ℕ) : ℝ) / (s : ℝ)) *
                √(Real.log (Real.exp 1 *
                  (1 + 2 * √β * lipschitzSigma A ρ α β L (sampleMatY S) /
                    (√(s : ℝ) * B_out)))) +
                √(2 * Real.log (4 / δ) / (s : ℝ)))} := by
  have h_combined : ∀ᵐ z ∂𝒟, (‖z.1‖ ≤ B_out ∧ ‖z.2‖ ≤ B_out) ∧
      (∃ e : EuclideanSpace ℝ (Fin m), ‖e‖ ≤ ε_noise ∧
        z.2 = (EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ z.1.ofLp) + e ∧ 0 < ε_noise) :=
    h_supp.and (h_cs.mono fun z ⟨e, he, hz⟩ ↦ ⟨e, he, hz, hε_noise⟩)
  have hgen := thm_gentheorem N 𝒟 hs A hα hαβ hρ hlam hB_out.le hB_out hL
    (h_combined.mono fun _ hz ↦ hz.1) hδ hδ1
  refine hgen.trans (measureReal_mono fun S hS h hh ↦ ?_)
  refine (hS h hh).trans_eq ?_
  ring

end MainGeneralizationBounds

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private def witnessA : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

private def witnessPhi : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 1 else 0)
    else if i.val = 1 then (if j.val = 1 then 1 else 0)
    else (if j.val = 0 then 1 else 0)

private lemma witnessPhi_mem_frameClass : witnessPhi ∈ frameClass 3 2 1 2 := by
  rw [mem_frameClass_iff, isFrameWithBounds_iff_mulVec]
  refine ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  have hnorm_x : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_Φx : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (witnessPhi *ᵥ x.ofLp)‖ ^ 2 =
      2 * x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : (witnessPhi *ᵥ x.ofLp) 0 = x.ofLp 0 := by
      simp [witnessPhi, Matrix.mulVec, dotProduct]
    have h1 : (witnessPhi *ᵥ x.ofLp) 1 = x.ofLp 1 := by
      simp [witnessPhi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h2 : (witnessPhi *ᵥ x.ofLp) 2 = x.ofLp 0 := by
      simp [witnessPhi, Matrix.mulVec, dotProduct]
    change ‖(witnessPhi *ᵥ x.ofLp) 0‖ ^ 2 + ‖(witnessPhi *ᵥ x.ofLp) 1‖ ^ 2 +
        ‖(witnessPhi *ᵥ x.ofLp) 2‖ ^ 2 = 2 * x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2
    rw [h0, h1, h2]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  rw [hnorm_x, hnorm_Φx]
  exact ⟨by nlinarith [sq_nonneg (x.ofLp 0)], by nlinarith [sq_nonneg (x.ofLp 1)]⟩

private lemma opNorm_witnessA : opNorm witnessA = 1 := by
  refine le_antisymm (opNorm_le_bound witnessA zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
    have h0 : (witnessA *ᵥ x.ofLp) 0 = x.ofLp 0 := by
      simp [witnessA, Matrix.mulVec, dotProduct]
    change ‖(witnessA *ᵥ x.ofLp) 0‖ ^ 2 ≤ ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2
    rw [h0]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · let e₀ : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun j ↦ if j = 0 then 1 else 0)
    have he₀_norm : ‖e₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₀]
    have hAe₀ : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (witnessA *ᵥ e₀.ofLp)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      have h0 : (witnessA *ᵥ e₀.ofLp) 0 = 1 := by
        simp [witnessA, e₀, Matrix.mulVec, dotProduct]
      change ‖(witnessA *ᵥ e₀.ofLp) 0‖ ^ 2 = 1 ^ 2
      rw [h0]
      simp
    have hmul := opNorm_mulVec_le witnessA e₀
    rw [he₀_norm, hAe₀, mul_one] at hmul
    exact hmul

private lemma opNorm_witnessPhi_inv : opNorm (frameOpMat witnessPhi)⁻¹ = 1 := by
  have hS_eq : frameOpMat witnessPhi =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (2 : ℝ) else 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frameOpMat_def, Matrix.mul_apply, Function.swap, witnessPhi, Fin.sum_univ_three]
    norm_num
  have hSinv_eq : (frameOpMat witnessPhi)⁻¹ =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℝ) else 1) := by
    rw [hS_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul, hSinv_eq]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℝ) else 1) *ᵥ x.ofLp) 0 =
        (1 / 2 : ℝ) * x.ofLp 0 := by simp [Matrix.mulVec_diagonal]
    have h1 : (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℝ) else 1) *ᵥ x.ofLp) 1 =
        x.ofLp 1 := by simp [Matrix.mulVec_diagonal]
    change ‖((Matrix.diagonal _ *ᵥ x.ofLp) 0)‖ ^ 2 + ‖((Matrix.diagonal _ *ᵥ x.ofLp) 1)‖ ^ 2 ≤
      ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2
    rw [h0, h1]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0)]
  · let e₁ : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun j ↦ if j = 1 then 1 else 0)
    have he₁_norm : ‖e₁‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₁]
    have hSe₁ : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
        ((frameOpMat witnessPhi)⁻¹ *ᵥ e₁.ofLp)‖ = 1 := by
      rw [hSinv_eq]
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℝ) else 1) *ᵥ
          e₁.ofLp) 0 = 0 := by simp [e₁, Matrix.mulVec_diagonal]
      have h1 : (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℝ) else 1) *ᵥ
          e₁.ofLp) 1 = 1 := by simp [e₁, Matrix.mulVec_diagonal]
      change ‖((Matrix.diagonal _ *ᵥ e₁.ofLp) 0)‖ ^ 2 +
        ‖((Matrix.diagonal _ *ᵥ e₁.ofLp) 1)‖ ^ 2 = 1 ^ 2
      rw [h0, h1]
      simp
    have hmul := opNorm_mulVec_le (frameOpMat witnessPhi)⁻¹ e₁
    rw [he₁_norm, hSe₁, mul_one] at hmul
    exact hmul

/-- Concrete intended-domain non-vacuity witness (`m = 1 < n = 2 < N = 3`, `L = 2`, `s = 2`,
`A ≠ 0`, redundant non-tight frame `witnessPhi ∈ frameClass 3 2 1 2`, Assumption `\ref{assume2}`,
and a two-point probability distribution `𝒟` on `(x, A x + e)` with distinct support points) jointly
inhabiting all hypotheses of `thm_gentheorem` and `thm_gengentheorem`. -/
theorem exists_intended_domain_generalization_witness :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (Φ : Matrix (Fin 3) (Fin 2) ℝ)
      (𝒟 : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
      (z₀ z₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      A ≠ 0 ∧ z₀ ≠ z₁ ∧
      Φ ∈ frameClass 3 2 1 2 ∧
      (1 / 2 : ℝ) * opNorm (frameOpMat Φ)⁻¹ * opNorm A < 1 ∧
      (enhancedHypothesisClass 3 A (1 / 2) (1 / 4) 2 1 2 2).Nonempty ∧
      ∃ (_ : MeasureTheory.IsProbabilityMeasure 𝒟),
        𝒟 {z₀} ≠ 0 ∧ 𝒟 {z₁} ≠ 0 ∧
        (∀ᵐ z ∂𝒟, ∃ e : EuclideanSpace ℝ (Fin 1), ‖e‖ ≤ (1 / 10 : ℝ) ∧
          z.2 = (EuclideanSpace.equiv (Fin 1) ℝ).symm (A *ᵥ z.1.ofLp) + e) ∧
        (∀ᵐ z ∂𝒟, ‖z.1‖ ≤ (2 : ℝ) ∧ ‖z.2‖ ≤ (2 : ℝ)) ∧
        1 - (1 / 4 : ℝ) ≤ (MeasureTheory.Measure.pi fun _ : Fin 2 ↦ 𝒟).real
          {S : Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) |
            ∀ h ∈ enhancedHypothesisClass 3 A (1 / 2) (1 / 4) 2 1 2 2,
              trueMSE 𝒟 h ≤ empiricalTrainMSE S h +
                16 * (2 : ℝ) ^ 2 *
                  (√(((3 * 2 : ℕ) : ℝ) / (2 : ℝ)) *
                    √(Real.log (Real.exp 1 *
                      (1 + 2 * √(2 : ℝ) * lipschitzSigma A (1 / 2) 1 2 2 (sampleMatY S) /
                        (√(2 : ℝ) * 2)))) +
                    √(2 * Real.log (4 / (1 / 4 : ℝ)) / (2 : ℝ)))} := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let y₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun j ↦ if j = 0 then 1 else 0)
  let y₁ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  let z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := (x₀, y₀)
  let z₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := (x₁, y₁)
  let 𝒟 : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac z₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac z₁
  have hA_ne : witnessA ≠ 0 := by
    intro h0
    have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 0) h0
    simp [witnessA] at h1
  have hassume2 : (1 / 2 : ℝ) * opNorm (frameOpMat witnessPhi)⁻¹ * opNorm witnessA < 1 := by
    rw [opNorm_witnessPhi_inv, opNorm_witnessA]
    norm_num
  have hz_ne : z₀ ≠ z₁ := by
    intro heq
    have h1 : x₀.ofLp 0 = x₁.ofLp 0 := congrArg (fun p ↦ p.1.ofLp 0) heq
    simp [x₀, x₁] at h1
  have hprob : IsProbabilityMeasure 𝒟 := by
    refine ⟨?_⟩
    simp only [𝒟, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]
  have hz₀_pos : 𝒟 {z₀} ≠ 0 := by
    simp only [𝒟, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply_of_mem (mem_singleton z₀)]
    intro h0
    have hle : (1 / 2 : ℝ≥0∞) * 1 ≤ 0 := (le_add_right le_rfl).trans_eq h0
    norm_num at hle
  have hz₁_pos : 𝒟 {z₁} ≠ 0 := by
    simp only [𝒟, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply_of_mem (mem_singleton z₁)]
    intro h0
    have hle : (1 / 2 : ℝ≥0∞) * 1 ≤ 0 := (le_add_left le_rfl).trans_eq h0
    norm_num at hle
  have hae_two : ∀ {P : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → Prop},
      P z₀ → P z₁ → ∀ᵐ z ∂𝒟, P z := fun {P} hp0 hp1 ↦ by
    rw [ae_iff]
    simp only [𝒟, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hd0 : Measure.dirac z₀ {z | ¬P z} = 0 := by simp [hp0]
    have hd1 : Measure.dirac z₁ {z | ¬P z} = 0 := by simp [hp1]
    simp [hd0, hd1]
  have hx₁_norm : ‖x₁‖ ≤ 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x₁]
  have hy₁_norm : ‖y₁‖ ≤ 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [y₁]
  have h_supp : ∀ᵐ z ∂𝒟, ‖z.1‖ ≤ (2 : ℝ) ∧ ‖z.2‖ ≤ (2 : ℝ) :=
    hae_two ⟨by simp [z₀, x₀], by simp [z₀, y₀]⟩ ⟨hx₁_norm, hy₁_norm⟩
  have h_cs : ∀ᵐ z ∂𝒟, ∃ e : EuclideanSpace ℝ (Fin 1), ‖e‖ ≤ (1 / 10 : ℝ) ∧
      z.2 = (EuclideanSpace.equiv (Fin 1) ℝ).symm (witnessA *ᵥ z.1.ofLp) + e := by
    refine hae_two ⟨0, by norm_num, ?_⟩ ⟨0, by norm_num, ?_⟩
    · ext i; fin_cases i; simp [z₀, x₀, y₀]
    · ext i; fin_cases i; simp [z₁, x₁, y₁, witnessA, Matrix.mulVec, dotProduct]
  have h_hne : (enhancedHypothesisClass 3 witnessA (1 / 2) (1 / 4) 2 1 2 2).Nonempty :=
    ⟨admmDecoder witnessA (1 / 2) (1 / 4) 2 witnessPhi 2,
      mem_enhancedHypothesisClass_iff.mpr ⟨witnessPhi, witnessPhi_mem_frameClass, rfl⟩⟩
  refine ⟨witnessA, witnessPhi, 𝒟, z₀, z₁, hA_ne, hz_ne, witnessPhi_mem_frameClass, hassume2,
    h_hne, hprob, hz₀_pos, hz₁_pos, h_cs, h_supp, ?_⟩
  exact thm_gengentheorem 3 𝒟 (by decide) witnessA (ρ := 1 / 2) (lam := 1 / 4) (B_out := 2)
    (α := 1) (β := 2) (ε_noise := 1 / 10) (L := 2) zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h_cs h_supp (by decide)
    (δ := 1 / 4) (by norm_num) (by norm_num)

end NonVacuityWitness

end Papers.arxiv_2303_05582
