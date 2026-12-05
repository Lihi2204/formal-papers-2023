module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Jiaxi Zhao, "Scaling Limits of
   the Wasserstein information matrix on Gaussian Mixture Models", arXiv:2309.12997 (v1),
   https://arxiv.org/abs/2309.12997. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12997.DeltaOneInhomog
public import Papers.arxiv_2309_12997.DeltaOneLaplace
public import Papers.arxiv_2309_12997.SecondOrderMetric

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scaling Limits of 1D Gaussian and Laplace Wasserstein Information Matrices

This module proves the main fixed-mean scaling-limit theorems of `arXiv:2309.12997v1`:

1. **Theorem 2**:
   homogeneous 1D Gaussian mixture Wasserstein scaling limit in both entrywise and matrix
   form, plus the `IsValidTheta` specialization.
2. **Remark 3** (`\label{L-limit}`, L356–376 and L711): homogeneous 1D Laplace mixture
   all-order polynomial exactness `((G_W^{Lap})_{ij} / K_Lap(σ)) - G_{W̃,ij} = O(σ^m)` for
   all `m : ℕ` and the resulting scaling limit.
3. **Theorem 3 and uniform-scale mismatch** (`\label{thm:inW-limit}`, L515–554):
variance-matched inhomogeneous scaling limit,
   single-interval diagonal scaling limit for arbitrary strictly increasing means `StrictMono μ`,
   and failure of a common scaling factor whenever two adjacent mean gaps differ.
4. **Example 3** (L557–599): explicit 3-component inhomogeneous GMM `μ = (-1, 0, 2)` exhibiting
   uniform-variance divergence and variance-matched convergence under `s = (1, 1, 3)`.
5. **Theorem 4** (`\label{thm:second-order-metric}`, L612–632):
   repaired second-order homogeneous GMM Wasserstein expansion with `O(σ⁴)` remainder across
   all matrix entries.

## Main declarations

- `Papers.arxiv_2309_12997.isScalingLimit_gmmWassersteinMatrix_homog`,
  `Papers.arxiv_2309_12997.tendsto_gmmWassersteinMatrix_homog`,
  `Papers.arxiv_2309_12997.isScalingLimit_gmmWassersteinMatrix_homog_theta`: Theorem 2.
- `Papers.arxiv_2309_12997.isBigO_laplaceWassersteinMatrix_homog_sub`,
  `Papers.arxiv_2309_12997.isScalingLimit_laplaceWassersteinMatrix_homog`: Remark 3 (`L-limit`).
- `Papers.arxiv_2309_12997.isScalingLimit_gmmWassersteinMatrix_inhomog`,
  `Papers.arxiv_2309_12997.tendsto_gmmWassersteinMatrix_inhomog`,
  `Papers.arxiv_2309_12997.tendsto_gmmWassersteinMatrix_uniformScale_diag`,
  `Papers.arxiv_2309_12997.tendsto_gmmWassersteinMatrix_uniformScale_diag_ratio`,
  `Papers.arxiv_2309_12997.not_exists_common_scalingLimit_of_gap_lt`: Theorem 3 and uniform
  variance mismatch.
- `Papers.arxiv_2309_12997.example3Means`, `Papers.arxiv_2309_12997.example3ScaleMults`,
  `Papers.arxiv_2309_12997.strictMono_example3Means`,
  `Papers.arxiv_2309_12997.isInhomogeneousMatched_example3`,
  `Papers.arxiv_2309_12997.tendsto_example3_uniformScale_zero`,
  `Papers.arxiv_2309_12997.tendsto_example3_uniformScale_one`,
  `Papers.arxiv_2309_12997.tendsto_example3_uniformScale_ratio`,
  `Papers.arxiv_2309_12997.example3ScalingFactor`,
  `Papers.arxiv_2309_12997.example3LimitMatrix`,
  `Papers.arxiv_2309_12997.example3ScalingFactor_eq`,
  `Papers.arxiv_2309_12997.inhomogWassersteinLimitMatrix_example3`,
  `Papers.arxiv_2309_12997.isScalingLimit_gmmWassersteinMatrix_example3`: Example 3.
- `Papers.arxiv_2309_12997.isBigO_gmmWassersteinMatrix_secondOrder`: Theorem 4.

## Source correspondence

- `Scaling.tex` (`arXiv:2309.12997v1`):
  - `\label{thm1-informal}` (L80–85),
    `\label{equ:W-limit-matrix}` (L262–277, L337–355):
    `isScalingLimit_gmmWassersteinMatrix_homog`, `tendsto_gmmWassersteinMatrix_homog`,
    `isScalingLimit_gmmWassersteinMatrix_homog_theta`.
  - `\label{L-limit}` (Remark 3, L356–376, L711):
    `isBigO_laplaceWassersteinMatrix_homog_sub`, `isScalingLimit_laplaceWassersteinMatrix_homog`.
  - `\label{thm:inW-limit}`, `\label{equ:inWasserstein-limit}` (L515–554):
    `isScalingLimit_gmmWassersteinMatrix_inhomog`, `tendsto_gmmWassersteinMatrix_inhomog`,
    `tendsto_gmmWassersteinMatrix_uniformScale_diag`,
    `tendsto_gmmWassersteinMatrix_uniformScale_diag_ratio`,
    `not_exists_common_scalingLimit_of_gap_lt`.
  - Example 3 (L557–599): `example3Means`, `example3ScaleMults`, `strictMono_example3Means`,
    `isInhomogeneousMatched_example3`, `tendsto_example3_uniformScale_zero`,
    `tendsto_example3_uniformScale_one`, `tendsto_example3_uniformScale_ratio`,
    `example3ScalingFactor`, `example3LimitMatrix`, `example3ScalingFactor_eq`,
    `inhomogWassersteinLimitMatrix_example3`, `isScalingLimit_gmmWassersteinMatrix_example3`.
  - `\label{thm:second-order-metric}`, `\label{equ:2-metric}` (L612–632, L670–710):
    `isBigO_gmmWassersteinMatrix_secondOrder`.

## Formalization notes

- Theorem 4 (`\label{equ:2-metric}`, L616–629, L696–709): factoring `π / 2` cancels the linear
  `log(p_i / p_{i+1})` terms between `g'(1) = π / 4` and `σ / l`, yielding `secondOrderCoeff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_12997

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

private lemma tendsto_pow_nhdsGT_zero {m : ℕ} (hm : 0 < m) :
    Tendsto (fun σ : ℝ ↦ σ ^ m) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have h0 : Tendsto (fun σ : ℝ ↦ σ ^ m) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((0 : ℝ) ^ m)) :=
    ((continuous_pow m).tendsto 0).mono_left nhdsWithin_le_nhds
  rwa [zero_pow hm.ne'] at h0

private lemma tendsto_exp_neg_div_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ Real.exp (-c / σ ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hu : Tendsto (fun σ : ℝ ↦ c / σ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [div_eq_mul_inv, inv_pow, Function.comp_def] using
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero).const_mul_atTop hc
  simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp hu)

/-! ### 1. Theorem 2: Homogeneous Gaussian Wasserstein Scaling Limit -/

/-- Theorem 2: entrywise
scaling limit of `gmmWassersteinMatrix` on a homogeneous 1D GMM as `σ → 0⁺`. -/
theorem isScalingLimit_gmmWassersteinMatrix_homog {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) :
    IsScalingLimit (fun σ ↦ gmmWassersteinMatrix p μ (fun _ ↦ σ)) (homogScalingFactor d)
      (wassersteinLimitMatrix p) := by
  rw [isScalingLimit_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [wassersteinLimitMatrix_apply_self]
    have hsub : Tendsto (fun σ ↦ (gmmWassersteinMatrix p μ (fun _ ↦ σ) i i -
        gmmTwoCompIntegral p μ (fun _ ↦ σ) i) / homogScalingFactor d σ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      (isBigO_gmmWassersteinMatrix_homog_diag_sub hμ hd hp i).trans_tendsto
        (tendsto_pow_nhdsGT_zero (by norm_num : 0 < 4))
    have hI := tendsto_gmmTwoCompIntegral_div_homog hμ hd hp i
    simpa only [sub_div, sub_add_cancel, zero_add] using hsub.add hI
  · rw [wassersteinLimitMatrix_apply_of_ne p hij]
    exact (isBigO_gmmWassersteinMatrix_homog_offDiag_div hμ hd hp hij 1).trans_tendsto
      (tendsto_pow_nhdsGT_zero one_pos)

/-- Theorem 2: matrix-topology convergence of the rescaled
homogeneous 1D GMM Wasserstein information matrix as `σ → 0⁺`. -/
theorem tendsto_gmmWassersteinMatrix_homog {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) :
    Tendsto (fun σ ↦ (homogScalingFactor d σ)⁻¹ • gmmWassersteinMatrix p μ (fun _ ↦ σ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (wassersteinLimitMatrix p)) :=
  isScalingLimit_iff_tendsto_matrix.mp (isScalingLimit_gmmWassersteinMatrix_homog hμ hd hp)

/-- Theorem 2 specialized to admissible cumulative tail coordinates `IsValidTheta θ`. -/
theorem isScalingLimit_gmmWassersteinMatrix_homog_theta {n : ℕ} {θ : Fin n → ℝ}
    {μ : Fin (n + 1) → ℝ} {d : ℝ} (hθ : IsValidTheta θ) (hμ : IsHomogeneousMeans μ d)
    (hd : 0 < d) :
    IsScalingLimit (fun σ ↦ gmmWassersteinMatrix (weightsOfTheta θ) μ (fun _ ↦ σ))
      (homogScalingFactor d) (wassersteinLimitMatrix (weightsOfTheta θ)) :=
  isScalingLimit_gmmWassersteinMatrix_homog hμ hd (forall_pos_weightsOfTheta_iff.mpr hθ)

/-! ### 2. Remark 3 (`L-limit`): Homogeneous Laplace All-Order Exactness and Scaling Limit -/

/-- Remark 3 (`\label{L-limit}`, L356–376 and L711): for every `m : ℕ` and every entry `(i, j)`,
`(G_W^{Lap})_{ij} / K_Lap(σ) - G_{W̃,ij} = O(σ ^ m)` as `σ → 0⁺`. -/
theorem isBigO_laplaceWassersteinMatrix_homog_sub {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (i j : Fin n) (m : ℕ) :
    (fun σ ↦ laplaceWassersteinMatrix p μ (fun _ ↦ σ) i j / laplaceScalingFactor d σ -
        wassersteinLimitMatrix p i j) =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ m) := by
  by_cases hij : i = j
  · subst hij
    have hdiag := isBigO_laplaceWassersteinMatrix_homog_diag_sub hμ hd hp i m
    have htwo := isBigO_laplaceTwoCompIntegral_div_sub hμ hd hp i m
    refine (hdiag.add htwo).congr' (Eventually.of_forall fun σ ↦ ?_) EventuallyEq.rfl
    rw [wassersteinLimitMatrix_apply_self]
    ring
  · rw [wassersteinLimitMatrix_apply_of_ne p hij]
    simpa only [sub_zero] using isBigO_laplaceWassersteinMatrix_homog_offDiag_div hμ hd hp hij m

/-- Remark 3: scaling limit of `laplaceWassersteinMatrix` on a homogeneous
1D Laplace mixture model as `σ → 0⁺`. -/
theorem isScalingLimit_laplaceWassersteinMatrix_homog {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) :
    IsScalingLimit (fun σ ↦ laplaceWassersteinMatrix p μ (fun _ ↦ σ)) (laplaceScalingFactor d)
      (wassersteinLimitMatrix p) := by
  rw [isScalingLimit_iff]
  intro i j
  have hsub := (isBigO_laplaceWassersteinMatrix_homog_sub hμ hd hp i j 1).trans_tendsto
    (tendsto_pow_nhdsGT_zero one_pos)
  simpa only [sub_add_cancel, zero_add] using hsub.add_const (wassersteinLimitMatrix p i j)

/-! ### 3. Theorem 3 and Uniform-Variance Mismatch -/

/-- Theorem 3: entrywise scaling
limit of `gmmWassersteinMatrix` on a variance-matched inhomogeneous 1D GMM as `σ → 0⁺`. -/
theorem isScalingLimit_gmmWassersteinMatrix_inhomog {n : ℕ} {p μ s : Fin (n + 1) → ℝ} {d : ℝ}
    (hm : IsInhomogeneousMatched μ s d) (hd : 0 < d) (hp : ∀ k, 0 < p k)
    (hs : ∀ k, 0 < s k) :
    IsScalingLimit (fun σ ↦ gmmWassersteinMatrix p μ (fun k ↦ s k * σ)) (inhomogScalingFactor d)
      (inhomogWassersteinLimitMatrix p s) := by
  rw [isScalingLimit_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    have hsub := tendsto_gmmWassersteinMatrix_inhomog_diag_sub hm hd hp hs i
    have hI := tendsto_gmmTwoCompIntegral_div_inhomog hm hd hp hs i
    simpa only [sub_div, sub_add_cancel, zero_add] using hsub.add hI
  · rw [inhomogWassersteinLimitMatrix_apply_of_ne p s hij]
    exact (isBigO_gmmWassersteinMatrix_offDiag_div_inhomog (hm.strictMono hs hd) hd hp hs hij 1
      ).trans_tendsto (tendsto_pow_nhdsGT_zero one_pos)

/-- Theorem 3: matrix-topology convergence of the rescaled
variance-matched inhomogeneous 1D GMM Wasserstein information matrix as `σ → 0⁺`. -/
theorem tendsto_gmmWassersteinMatrix_inhomog {n : ℕ} {p μ s : Fin (n + 1) → ℝ} {d : ℝ}
    (hm : IsInhomogeneousMatched μ s d) (hd : 0 < d) (hp : ∀ k, 0 < p k)
    (hs : ∀ k, 0 < s k) :
    Tendsto (fun σ ↦ (inhomogScalingFactor d σ)⁻¹ •
        gmmWassersteinMatrix p μ (fun k ↦ s k * σ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (inhomogWassersteinLimitMatrix p s)) :=
  isScalingLimit_iff_tendsto_matrix.mp (isScalingLimit_gmmWassersteinMatrix_inhomog hm hd hp hs)

private lemma strictMono_gmmPDF_le_on_Icc {n : ℕ} {p μ : Fin (n + 1) → ℝ} {σ : ℝ}
    (hμ : StrictMono μ) (hp : ∀ k, 0 < p k) (hσ : 0 < σ) (i : Fin n) {x : ℝ}
    (hx : x ∈ Set.Icc (μ i.castSucc) (μ i.succ)) :
    let δgap := Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun m : Fin n ↦ μ m.succ - μ m.castSucc
    let p0 := min (p i.castSucc) (p i.succ)
    let CM := (∑ k, p k) / p0
    gmmPDF p μ (fun _ ↦ σ) x ≤ (1 + CM * Real.exp (-δgap ^ 2 / (2 * σ ^ 2))) *
      (p i.castSucc * gaussianCompPDF (μ i.castSucc) σ x +
        p i.succ * gaussianCompPDF (μ i.succ) σ x) := by
  intro δgap p0 CM
  have hp0 : 0 < p0 := lt_min (hp i.castSucc) (hp i.succ)
  set S2 := p i.castSucc * gaussianCompPDF (μ i.castSucc) σ x +
    p i.succ * gaussianCompPDF (μ i.succ) σ x
  have hS2_pos : 0 < S2 := add_pos (mul_pos (hp _) (gaussianCompPDF_pos hσ x))
    (mul_pos (hp _) (gaussianCompPDF_pos hσ x))
  have hterm : ∀ k ∈ Finset.univ \ ({i.castSucc, i.succ} : Finset (Fin (n + 1))),
      p k * gaussianCompPDF (μ k) σ x ≤
        p k * (Real.exp (-δgap ^ 2 / (2 * σ ^ 2)) * (S2 / p0)) := by
    intro k hk
    have htri := mem_sdiff_pair_lt_or_gt hk
    have hstep : ∀ (a : Fin (n + 1)), p0 ≤ p a → p a * gaussianCompPDF (μ a) σ x ≤ S2 →
        (x - μ a) ^ 2 + δgap ^ 2 ≤ (x - μ k) ^ 2 →
        gaussianCompPDF (μ k) σ x ≤ Real.exp (-δgap ^ 2 / (2 * σ ^ 2)) * (S2 / p0) := by
      intro a hpa haS hsq
      have h1 : gaussianCompPDF (μ k) σ x ≤
          Real.exp (-δgap ^ 2 / (2 * σ ^ 2)) * gaussianCompPDF (μ a) σ x := by
        rw [gaussianCompPDF_eq hσ, gaussianCompPDF_eq hσ, mul_comm (Real.exp _), mul_assoc,
          ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 : gaussianCompPDF (μ a) σ x ≤ S2 / p0 := by
        rw [le_div_iff₀ hp0]
        exact (mul_le_mul_of_nonneg_left hpa (gaussianCompPDF_nonneg _ _ _)).trans
          ((mul_comm _ _).trans_le haS)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    refine mul_le_mul_of_nonneg_left ?_ (hp k).le
    rcases htri with hlt | hgt
    · let m₀ : Fin n := ⟨k.val, Nat.lt_trans (Fin.lt_def.mp hlt) i.isLt⟩
      have hm₀_cs : m₀.castSucc = k := Fin.ext rfl
      have hm₀_s : m₀.succ ≤ i.castSucc :=
        Fin.le_iff_val_le_val.mpr (by simp only [m₀, Fin.val_succ, Fin.val_castSucc]; exact hlt)
      have hgap0 : δgap ≤ μ m₀.succ - μ m₀.castSucc :=
        Finset.inf'_le (fun m : Fin n ↦ μ m.succ - μ m.castSucc) (Finset.mem_univ m₀)
      have hδ_pos : 0 < δgap :=
        (Finset.lt_inf'_iff ⟨i, Finset.mem_univ i⟩).mpr fun m _ ↦
          sub_pos.mpr (hμ m.castSucc_lt_succ)
      have hd1 : δgap ≤ μ i.castSucc - μ k := by
        have hle := hμ.monotone hm₀_s
        rw [hm₀_cs] at hgap0
        linarith
      exact hstep i.castSucc (min_le_left _ _)
        (le_add_of_nonneg_right (mul_nonneg (hp _).le (gaussianCompPDF_nonneg _ _ _)))
        (by nlinarith [hx.1])
    · have hgt_val := Fin.lt_def.mp hgt
      rw [Fin.val_succ] at hgt_val
      let m₁ : Fin n := ⟨k.val - 1, by omega⟩
      have hm₁_s : m₁.succ = k := Fin.ext (by dsimp [m₁]; omega)
      have hm₁_cs : i.succ ≤ m₁.castSucc :=
        Fin.le_iff_val_le_val.mpr (by dsimp [m₁]; omega)
      have hgap1 : δgap ≤ μ m₁.succ - μ m₁.castSucc :=
        Finset.inf'_le (fun m : Fin n ↦ μ m.succ - μ m.castSucc) (Finset.mem_univ m₁)
      have hδ_pos : 0 < δgap :=
        (Finset.lt_inf'_iff ⟨i, Finset.mem_univ i⟩).mpr fun m _ ↦
          sub_pos.mpr (hμ m.castSucc_lt_succ)
      have hd2 : δgap ≤ μ k - μ i.succ := by
        have hle := hμ.monotone hm₁_cs
        rw [hm₁_s] at hgap1
        linarith
      exact hstep i.succ (min_le_right _ _)
        (le_add_of_nonneg_left (mul_nonneg (hp _).le (gaussianCompPDF_nonneg _ _ _)))
        (by nlinarith [hx.2])
  rw [gmmPDF_apply, univ_sum_eq_pair_add_sdiff (fun k ↦ p k * gaussianCompPDF (μ k) σ x) i]
  have hrest : (∑ k ∈ Finset.univ \ ({i.castSucc, i.succ} : Finset (Fin (n + 1))),
        p k * gaussianCompPDF (μ k) σ x) ≤
      (∑ k, p k) / p0 * Real.exp (-δgap ^ 2 / (2 * σ ^ 2)) * S2 :=
    ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg fun k ↦ (hp k).le)
        (mul_nonneg (Real.exp_pos _).le (div_nonneg hS2_pos.le hp0.le))).trans_eq (by ring))
  change S2 + _ ≤ _; linarith

/-- Single-interval diagonal scaling limit for an arbitrary strictly increasing mean sequence `μ`
under uniform component variance `σ_k = σ` (`Scaling.tex` L515, L558–564). -/
theorem tendsto_gmmWassersteinMatrix_uniformScale_diag {n : ℕ} {p μ : Fin (n + 1) → ℝ}
    (hμ : StrictMono μ) (hp : ∀ k, 0 < p k) (i : Fin n) :
    Tendsto (fun σ ↦ gmmWassersteinMatrix p μ (fun _ ↦ σ) i i /
        homogScalingFactor (μ i.succ - μ i.castSucc) σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / Real.sqrt (p i.castSucc * p i.succ))) := by
  set a := μ i.castSucc
  set b := μ i.succ
  set d := b - a
  have hd : 0 < d := sub_pos.mpr (hμ i.castSucc_lt_succ)
  let p₂ : Fin 2 → ℝ := fun k ↦ if k = 0 then p i.castSucc else p i.succ
  let μ₂ : Fin 2 → ℝ := fun k ↦ if k = 0 then a else b
  have hμ₂ : IsHomogeneousMeans μ₂ d := isHomogeneousMeans_iff.mpr fun j ↦ by
    fin_cases j; simp [μ₂, d]
  have hp₂ : ∀ k : Fin 2, 0 < p₂ k := fun k ↦ by fin_cases k <;> simp [p₂, hp _]
  have hI_eq : ∀ σ, gmmTwoCompIntegral p₂ μ₂ (fun _ ↦ σ) 0 =
      gmmTwoCompIntegral p μ (fun _ ↦ σ) i :=
    fun σ ↦ by simp only [gmmTwoCompIntegral_apply, μ₂, p₂]; rfl
  have hI_lim : Tendsto (fun σ ↦ gmmTwoCompIntegral p μ (fun _ ↦ σ) i / homogScalingFactor d σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / Real.sqrt (p i.castSucc * p i.succ))) := by
    have h0 := tendsto_gmmTwoCompIntegral_div_homog hμ₂ hd hp₂ 0
    have hp2_0 : p₂ (0 : Fin 1).castSucc = p i.castSucc := rfl
    have hp2_1 : p₂ (0 : Fin 1).succ = p i.succ := rfl
    simpa only [hI_eq, hp2_0, hp2_1] using h0
  set δgap := Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun m : Fin n ↦ μ m.succ - μ m.castSucc
  have hδgap : 0 < δgap :=
    (Finset.lt_inf'_iff ⟨i, Finset.mem_univ i⟩).mpr fun m _ ↦ sub_pos.mpr (hμ m.castSucc_lt_succ)
  set p0 := min (p i.castSucc) (p i.succ)
  have hp0 : 0 < p0 := lt_min (hp i.castSucc) (hp i.succ)
  set CM := (∑ k, p k) / p0
  have hCM : 0 ≤ CM := div_nonneg (Finset.sum_nonneg fun k _ ↦ (hp k).le) hp0.le
  set Ctail := gaussianTailDensityConst ^ 2 * (1 / (2 * p i.castSucc) + 1 / (2 * p i.succ))
  have hCtail : 0 ≤ Ctail := mul_nonneg (sq_nonneg _)
    (add_nonneg (div_nonneg zero_le_one (by linarith [hp i.castSucc]))
      (div_nonneg zero_le_one (by linarith [hp i.succ])))
  set Cstrip := (d / 4) * Real.sqrt (2 * Real.pi) * (1 / p i.castSucc + 1 / p i.succ)
  let ε₁ : ℝ → ℝ := fun σ ↦ CM * Real.exp (-δgap ^ 2 / (2 * σ ^ 2))
  let ε₂ : ℝ → ℝ := fun σ ↦ 2 * Real.exp (-d ^ 2 / (32 * σ ^ 2))
  let Sstrip : ℝ → ℝ := fun σ ↦ Cstrip * σ * Real.exp (d ^ 2 / (32 * σ ^ 2))
  let lowFun : ℝ → ℝ := fun σ ↦ ((1 - ε₂ σ) / (1 + ε₁ σ)) *
    (gmmTwoCompIntegral p μ (fun _ ↦ σ) i / homogScalingFactor d σ -
      Sstrip σ / homogScalingFactor d σ)
  let upFun : ℝ → ℝ := fun σ ↦
    gmmTwoCompIntegral p μ (fun _ ↦ σ) i / homogScalingFactor d σ +
      Ctail * σ ^ 2 / homogScalingFactor d σ
  have hε₁_lim : Tendsto ε₁ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa only [ε₁, show ∀ σ : ℝ, -δgap ^ 2 / (2 * σ ^ 2) = -(δgap ^ 2 / 2) / σ ^ 2 by
      intro; ring, mul_zero] using
      (tendsto_exp_neg_div_sq (by positivity : 0 < δgap ^ 2 / 2)).const_mul CM
  have hε₂_lim : Tendsto ε₂ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa only [ε₂, show ∀ σ : ℝ, -d ^ 2 / (32 * σ ^ 2) = -(d ^ 2 / 32) / σ ^ 2 by
      intro; ring, mul_zero] using
      (tendsto_exp_neg_div_sq (by positivity : 0 < d ^ 2 / 32)).const_mul 2
  have hSstrip_lim : Tendsto (fun σ ↦ Sstrip σ / homogScalingFactor d σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine (isBigO_exp_sq (by positivity : 0 < 3 * d ^ 2 / 32) 2 1
      (C := |Cstrip| * d / Real.sqrt (2 * Real.pi ^ 3)) ?_).trans_tendsto
      (tendsto_pow_nhdsGT_zero one_pos)
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hK := homogScalingFactor_pos hd hσ
    rw [abs_div, abs_of_pos hK, homogScalingFactor_apply]
    have hK' : 0 < Real.sqrt (2 * Real.pi ^ 3) * (σ ^ 3 / d) * Real.exp (d ^ 2 / (8 * σ ^ 2)) :=
      by simpa only [homogScalingFactor_apply] using hK
    have hpi : Real.sqrt (2 * Real.pi ^ 3) ≠ 0 := by positivity
    have hexp : Real.exp (d ^ 2 / (32 * σ ^ 2)) / Real.exp (d ^ 2 / (8 * σ ^ 2)) =
        Real.exp (-(3 * d ^ 2 / 32) / σ ^ 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc |Sstrip σ| / (Real.sqrt (2 * Real.pi ^ 3) * (σ ^ 3 / d) * Real.exp (d ^ 2 / (8 * σ ^ 2)))
        ≤ |Cstrip| * σ * Real.exp (d ^ 2 / (32 * σ ^ 2)) /
            (Real.sqrt (2 * Real.pi ^ 3) * (σ ^ 3 / d) * Real.exp (d ^ 2 / (8 * σ ^ 2))) := by
          refine div_le_div_of_nonneg_right ?_ hK'.le
          dsimp only [Sstrip]; rw [abs_mul, abs_mul, abs_of_pos hσ, abs_of_pos (Real.exp_pos _)]
      _ = (|Cstrip| * d / Real.sqrt (2 * Real.pi ^ 3)) *
            ((σ⁻¹) ^ 2 * Real.exp (-(3 * d ^ 2 / 32) / σ ^ 2)) := by
          rw [← hexp]; field_simp [hd.ne', hσ.ne', hpi]
  have hCtail_lim : Tendsto (fun σ ↦ Ctail * σ ^ 2 / homogScalingFactor d σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine (isBigO_exp_sq (by positivity : 0 < d ^ 2 / 8) 1 1
      (C := Ctail * d / Real.sqrt (2 * Real.pi ^ 3)) ?_).trans_tendsto
      (tendsto_pow_nhdsGT_zero one_pos)
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hK := homogScalingFactor_pos hd hσ
    rw [abs_div, abs_of_pos hK, homogScalingFactor_apply,
      abs_of_nonneg (mul_nonneg hCtail (sq_nonneg σ))]
    have hpi : Real.sqrt (2 * Real.pi ^ 3) ≠ 0 := by positivity
    refine le_of_eq ?_
    rw [show -(d ^ 2 / 8) / σ ^ 2 = -(d ^ 2 / (8 * σ ^ 2)) by ring, Real.exp_neg]
    field_simp [hd.ne', hσ.ne', hpi]
  have hlow_lim : Tendsto lowFun (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (1 / Real.sqrt (p i.castSucc * p i.succ))) := by
    have hcoeff : Tendsto (fun σ ↦ (1 - ε₂ σ) / (1 + ε₁ σ))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
      have hdiv := (((tendsto_const_nhds (x := (1 : ℝ))).sub hε₂_lim).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hε₁_lim) (by norm_num)).congr
          (f₂ := fun σ ↦ (1 - ε₂ σ) / (1 + ε₁ σ)) (fun _ ↦ rfl)
      simpa only [sub_zero, add_zero, div_one] using hdiv
    simpa only [one_mul, sub_zero] using hcoeff.mul (hI_lim.sub hSstrip_lim)
  have hup_lim : Tendsto upFun (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (1 / Real.sqrt (p i.castSucc * p i.succ))) := by
    simpa only [add_zero] using hI_lim.add hCtail_lim
  have h_le_up : lowFun ≤ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun σ ↦ gmmWassersteinMatrix p μ (fun _ ↦ σ) i i / homogScalingFactor d σ := by
    filter_upwards [self_mem_nhdsWithin, hε₂_lim.eventually (Iio_mem_nhds zero_lt_one)] with
      σ (hσ : 0 < σ) hε₂
    have hK := homogScalingFactor_pos hd hσ
    let S2 : ℝ → ℝ := fun x ↦
      p i.castSucc * gaussianCompPDF a σ x + p i.succ * gaussianCompPDF b σ x
    have hS2_pos : ∀ x, 0 < S2 x := fun x ↦
      add_pos (mul_pos (hp i.castSucc) (gaussianCompPDF_pos hσ x))
        (mul_pos (hp i.succ) (gaussianCompPDF_pos hσ x))
    have hS2_cont : Continuous (fun x ↦ (S2 x)⁻¹) :=
      (((continuous_gaussianCompPDF_of_pos hσ).const_mul _).add
        ((continuous_gaussianCompPDF_of_pos hσ).const_mul _)).inv₀ fun x ↦ (hS2_pos x).ne'
    have hnum : ∀ x ∈ Set.Icc (a + d / 4) (b - d / 4),
        1 - ε₂ σ ≤ (gmmThetaTangentCDF μ (fun _ ↦ σ) i x) ^ 2 := by
      intro x ⟨hx1, hx2⟩
      have hq_le : gaussianQ (d / (4 * σ)) ≤ ε₂ σ / 4 :=
        (gaussianQ_le_half_mul_exp_neg_sq_div_two (by positivity : 0 ≤ d / (4 * σ))).trans_eq
          (by
            dsimp only [ε₂]
            rw [show -(d / (4 * σ)) ^ 2 / 2 = -d ^ 2 / (32 * σ ^ 2) by ring]
            ring)
      have ht1 : 1 - gaussianCompCDF a σ x ≤ ε₂ σ / 4 := by
        rw [gaussianCompCDF_eq_zero_one hσ, ← gaussianQ_eq_one_sub_cdf]
        exact (antitone_gaussianQ (by
          rw [div_le_div_iff₀ (by positivity) hσ]; nlinarith)).trans hq_le
      have ht2 : gaussianCompCDF b σ x ≤ ε₂ σ / 4 := by
        rw [gaussianCompCDF_eq_zero_one hσ, show (x - b) / σ = -((b - x) / σ) by ring,
          TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← gaussianQ_eq_one_sub_cdf]
        exact (antitone_gaussianQ (by
          rw [div_le_div_iff₀ (by positivity) hσ]; nlinarith)).trans hq_le
      have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - ε₂ σ / 2)
        (by linarith : 1 - ε₂ σ / 2 ≤ gaussianCompCDF a σ x - gaussianCompCDF b σ x) 2
      rw [gmmThetaTangentCDF_apply, ← neg_sq, neg_sub]
      change 1 - ε₂ σ ≤ (gaussianCompCDF a σ x - gaussianCompCDF b σ x) ^ 2
      nlinarith [sq_nonneg (ε₂ σ)]
    have hε₁_nn : 0 ≤ ε₁ σ := mul_nonneg hCM (Real.exp_pos _).le
    have hmain := diag_ge_of_strip (F := gmmThetaTangentCDF μ (fun _ ↦ σ) i)
      (ρ := gmmPDF p μ (fun _ ↦ σ)) (S2 := S2) (a := a) (b := b)
      (δ₁ := d / 4) (δ₂ := d / 4)
      (B₁ := (Real.sqrt (2 * Real.pi) * σ / p i.castSucc) * Real.exp (d ^ 2 / (32 * σ ^ 2)))
      (B₂ := (Real.sqrt (2 * Real.pi) * σ / p i.succ) * Real.exp (d ^ 2 / (32 * σ ^ 2)))
      (M₁ := 1 + ε₁ σ) (c := 1 - ε₂ σ) (by positivity) (by positivity)
      (by change d / 4 + d / 4 < d; linarith) (by linarith) (by linarith)
      (fun x ↦ gmmPDF_pos hp (fun _ ↦ hσ.ne') x) hS2_pos hS2_cont
      (by simpa only [sq] using integrable_gmmWassersteinMatrix_entry hp (fun _ ↦ hσ) i i)
      (fun x ⟨hx1, hx2⟩ ↦ by
        simpa only [max_self] using inv_twoComp_gaussian_le (hp i.castSucc) (hp i.castSucc)
          (hp i.succ) hσ hσ (Or.inl ⟨le_rfl, (div_le_div_of_nonneg_right
            (by nlinarith : (x - a) ^ 2 ≤ (d / 4) ^ 2) (by positivity)).trans_eq (by ring)⟩))
      (fun x ⟨hx1, hx2⟩ ↦ by
        simpa only [max_self] using inv_twoComp_gaussian_le (hp i.succ) (hp i.castSucc)
          (hp i.succ) hσ hσ (Or.inr ⟨le_rfl, (div_le_div_of_nonneg_right
            (by nlinarith : (x - b) ^ 2 ≤ (d / 4) ^ 2) (by positivity)).trans_eq (by ring)⟩))
      (fun x hx ↦ strictMono_gmmPDF_le_on_Icc hμ hp hσ i hx) hnum
    have hlow_eq : lowFun σ = ((1 - ε₂ σ) / (1 + ε₁ σ)) *
        ((∫ x in a..b, (S2 x)⁻¹) - (d / 4) * ((Real.sqrt (2 * Real.pi) * σ / p i.castSucc) *
            Real.exp (d ^ 2 / (32 * σ ^ 2))) -
          (d / 4) * ((Real.sqrt (2 * Real.pi) * σ / p i.succ) *
            Real.exp (d ^ 2 / (32 * σ ^ 2)))) / homogScalingFactor d σ := by
      dsimp only [lowFun, Sstrip, Cstrip]; rw [gmmTwoCompIntegral_apply]
      ring
    rw [hlow_eq]
    refine div_le_div_of_nonneg_right ?_ hK.le
    rw [gmmWassersteinMatrix_apply]
    simpa only [sq] using hmain
  have h_le_top : (fun σ ↦ gmmWassersteinMatrix p μ (fun _ ↦ σ) i i / homogScalingFactor d σ)
      ≤ᶠ[nhdsWithin 0 (Set.Ioi 0)] upFun := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hK := homogScalingFactor_pos hd hσ
    dsimp only [upFun]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hK.le
    exact (gmmWassersteinMatrix_diag_le hμ hp (fun _ ↦ hσ) i).trans_eq
      (by dsimp only [Ctail]; ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim h_le_up h_le_top

/-- Ratio of diagonal Wasserstein matrix entries `(G_W)_{ii} / (G_W)_{jj} → 0` under uniform
variance scaling whenever the `i`-th mean gap is strictly smaller than the `j`-th (L515). -/
theorem tendsto_gmmWassersteinMatrix_uniformScale_diag_ratio {n : ℕ} {p μ : Fin (n + 1) → ℝ}
    (hμ : StrictMono μ) (hp : ∀ k, 0 < p k) {i j : Fin n}
    (hgap : μ i.succ - μ i.castSucc < μ j.succ - μ j.castSucc) :
    Tendsto (fun σ ↦ gmmWassersteinMatrix p μ (fun _ ↦ σ) i i /
        gmmWassersteinMatrix p μ (fun _ ↦ σ) j j)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  set d₁ := μ i.succ - μ i.castSucc
  set d₂ := μ j.succ - μ j.castSucc
  have hd₁ : 0 < d₁ := sub_pos.mpr (hμ i.castSucc_lt_succ)
  have hd₂ : 0 < d₂ := sub_pos.mpr (hμ j.castSucc_lt_succ)
  have h1 := tendsto_gmmWassersteinMatrix_uniformScale_diag hμ hp i
  have h2 := tendsto_gmmWassersteinMatrix_uniformScale_diag hμ hp j
  set L₂ : ℝ := 1 / Real.sqrt (p j.castSucc * p j.succ)
  have hL₂ : 0 < L₂ := div_pos zero_lt_one (Real.sqrt_pos.mpr (mul_pos (hp _) (hp _)))
  have hK_ratio : Tendsto (fun σ ↦ homogScalingFactor d₁ σ / homogScalingFactor d₂ σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hexp : Tendsto (fun σ : ℝ ↦ (d₂ / d₁) * Real.exp (-((d₂ ^ 2 - d₁ ^ 2) / 8) / σ ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_exp_neg_div_sq (by nlinarith : 0 < (d₂ ^ 2 - d₁ ^ 2) / 8)).const_mul (d₂ / d₁)
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    rw [homogScalingFactor_apply, homogScalingFactor_apply,
      show -((d₂ ^ 2 - d₁ ^ 2) / 8) / σ ^ 2 = d₁ ^ 2 / (8 * σ ^ 2) - d₂ ^ 2 / (8 * σ ^ 2) by ring,
      Real.exp_sub]
    have hpi : Real.sqrt (2 * Real.pi ^ 3) ≠ 0 := by positivity
    field_simp [hd₁.ne', hd₂.ne', hσ.ne', hpi]
  have hprod : Tendsto (fun σ ↦
      (gmmWassersteinMatrix p μ (fun _ ↦ σ) i i / homogScalingFactor d₁ σ) /
        (gmmWassersteinMatrix p μ (fun _ ↦ σ) j j / homogScalingFactor d₂ σ) *
        (homogScalingFactor d₁ σ / homogScalingFactor d₂ σ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hmul := ((h1.div h2 hL₂.ne').mul hK_ratio).congr
      (f₂ := fun σ ↦ (gmmWassersteinMatrix p μ (fun _ ↦ σ) i i / homogScalingFactor d₁ σ) /
        (gmmWassersteinMatrix p μ (fun _ ↦ σ) j j / homogScalingFactor d₂ σ) *
        (homogScalingFactor d₁ σ / homogScalingFactor d₂ σ)) (fun _ ↦ rfl)
    simpa only [mul_zero] using hmul
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h2.eventually (lt_mem_nhds hL₂)] with σ (hσ : 0 < σ) hpos
  have hK₁ := homogScalingFactor_pos hd₁ hσ
  have hK₂ := homogScalingFactor_pos hd₂ hσ
  have hG₂ : gmmWassersteinMatrix p μ (fun _ ↦ σ) j j ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div] at hpos; exact lt_asymm hpos (by positivity)
  field_simp [hK₁.ne', hK₂.ne', hG₂]

/-- Nonexistence of a common scaling factor `K(σ)` yielding nonzero finite limits at both `i` and
`j` under uniform variance scaling when `μ_{i+1} - μ_i < μ_{j+1} - μ_j` (L515). -/
theorem not_exists_common_scalingLimit_of_gap_lt {n : ℕ} {p μ : Fin (n + 1) → ℝ}
    (hμ : StrictMono μ) (hp : ∀ k, 0 < p k) {i j : Fin n}
    (hgap : μ i.succ - μ i.castSucc < μ j.succ - μ j.castSucc) :
    ¬ ∃ (K : ℝ → ℝ) (Glim : Matrix (Fin n) (Fin n) ℝ),
      IsScalingLimit (fun σ ↦ gmmWassersteinMatrix p μ (fun _ ↦ σ)) K Glim ∧
        Glim i i ≠ 0 ∧ Glim j j ≠ 0 := by
  rintro ⟨K, Glim, hlim, hGi, hGj⟩
  have hi := (isScalingLimit_iff.mp hlim) i i
  have hj := (isScalingLimit_iff.mp hlim) j j
  have hratio := tendsto_gmmWassersteinMatrix_uniformScale_diag_ratio hμ hp hgap
  have hdiv : Tendsto (fun σ ↦ (gmmWassersteinMatrix p μ (fun _ ↦ σ) i i / K σ) /
      (gmmWassersteinMatrix p μ (fun _ ↦ σ) j j / K σ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Glim i i / Glim j j)) := hi.div hj hGj
  have heq : (fun σ ↦ (gmmWassersteinMatrix p μ (fun _ ↦ σ) i i / K σ) /
      (gmmWassersteinMatrix p μ (fun _ ↦ σ) j j / K σ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun σ ↦ gmmWassersteinMatrix p μ (fun _ ↦ σ) i i /
        gmmWassersteinMatrix p μ (fun _ ↦ σ) j j) := by
    filter_upwards [hi.eventually_ne hGi, hj.eventually_ne hGj] with σ h1 h2
    have hK : K σ ≠ 0 := fun h0 ↦ h1 (by rw [h0, div_zero])
    have hG : gmmWassersteinMatrix p μ (fun _ ↦ σ) j j ≠ 0 := fun h0 ↦ h2 (by rw [h0, zero_div])
    field_simp [hK, hG]
  exact div_ne_zero hGi hGj (tendsto_nhds_unique (hdiv.congr' heq) hratio)

/-! ### 4. Example 3: 3-Component Inhomogeneous GMM (`Scaling.tex` L557–599) -/

/-- Component means `μ = (-1, 0, 2)` for the 3-component inhomogeneous GMM in Example 3. -/
def example3Means : Fin 3 → ℝ := ![-1, 0, 2]

lemma example3Means_def : example3Means = ![-1, 0, 2] := by rfl

@[simp, grind =]
theorem example3Means_apply (k : Fin 3) : example3Means k = ![-1, 0, 2] k := by rfl

/-- Variance-matched scale multipliers `s = (1, 1, 3)` for Example 3. -/
def example3ScaleMults : Fin 3 → ℝ := ![1, 1, 3]

lemma example3ScaleMults_def : example3ScaleMults = ![1, 1, 3] := by rfl

@[simp, grind =]
theorem example3ScaleMults_apply (k : Fin 3) : example3ScaleMults k = ![1, 1, 3] k := by rfl

/-- Strict monotonicity of the component means `example3Means`. -/
theorem strictMono_example3Means : StrictMono example3Means := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i <;> simp [example3Means]

/-- Variance-matching identity `(μ_{i+1} - μ_i) / (s_i + s_{i+1}) = 1 / 2` for Example 3. -/
theorem isInhomogeneousMatched_example3 :
    IsInhomogeneousMatched example3Means example3ScaleMults (1 / 2) := by
  rw [isInhomogeneousMatched_iff]
  intro i
  fin_cases i <;> simp [example3Means, example3ScaleMults] <;> norm_num

/-- Uniform-scale limit of entry `(0, 0)` with local factor `K(1; σ)` in Example 3 (L561). -/
theorem tendsto_example3_uniformScale_zero {p : Fin 3 → ℝ} (hp : ∀ k, 0 < p k) :
    Tendsto (fun σ ↦ gmmWassersteinMatrix p example3Means (fun _ ↦ σ) 0 0 /
        homogScalingFactor 1 σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((Real.sqrt (p 0 * p 1))⁻¹)) := by
  have h1 := tendsto_gmmWassersteinMatrix_uniformScale_diag strictMono_example3Means hp 0
  simpa [example3Means, one_div] using h1

/-- Uniform-scale limit of entry `(1, 1)` with local factor `K(2; σ)` in Example 3 (L562). -/
theorem tendsto_example3_uniformScale_one {p : Fin 3 → ℝ} (hp : ∀ k, 0 < p k) :
    Tendsto (fun σ ↦ gmmWassersteinMatrix p example3Means (fun _ ↦ σ) 1 1 /
        homogScalingFactor 2 σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((Real.sqrt (p 1 * p 2))⁻¹)) := by
  have h1 := tendsto_gmmWassersteinMatrix_uniformScale_diag strictMono_example3Means hp 1
  simpa [example3Means, one_div] using h1

/-- Vanishing diagonal ratio `(G_W)_{00} / (G_W)_{11} → 0` under uniform variance scaling in
Example 3 (L565–568). -/
theorem tendsto_example3_uniformScale_ratio {p : Fin 3 → ℝ} (hp : ∀ k, 0 < p k) :
    Tendsto (fun σ ↦ gmmWassersteinMatrix p example3Means (fun _ ↦ σ) 0 0 /
        gmmWassersteinMatrix p example3Means (fun _ ↦ σ) 1 1)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
  tendsto_gmmWassersteinMatrix_uniformScale_diag_ratio strictMono_example3Means hp (by
    simp [example3Means])

/-- Variance-matched scaling factor `2 √(2π) σ³ exp(1 / (8 σ²))` in Example 3 (L588–597). -/
def example3ScalingFactor (σ : ℝ) : ℝ :=
  2 * Real.sqrt (2 * Real.pi) * σ ^ 3 * Real.exp (1 / (8 * σ ^ 2))

lemma example3ScalingFactor_def :
    example3ScalingFactor = fun σ ↦
      2 * Real.sqrt (2 * Real.pi) * σ ^ 3 * Real.exp (1 / (8 * σ ^ 2)) := by rfl

@[simp, grind =]
theorem example3ScalingFactor_apply (σ : ℝ) :
    example3ScalingFactor σ =
      2 * Real.sqrt (2 * Real.pi) * σ ^ 3 * Real.exp (1 / (8 * σ ^ 2)) := by rfl

/-- Explicit variance-matched scaling limit matrix in Example 3 (L594–597). -/
def example3LimitMatrix (p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Real.pi / (2 * Real.sqrt (p 0 * p 1))
    else if i = 1 ∧ j = 1 then
      (3 : ℝ) ^ (3 / 4 : ℝ) / ((p 1) ^ (1 / 4 : ℝ) * (p 2) ^ (3 / 4 : ℝ)) *
        Asymptotics.balanceIntegral 3
    else 0

lemma example3LimitMatrix_def (p : Fin 3 → ℝ) :
    example3LimitMatrix p =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then Real.pi / (2 * Real.sqrt (p 0 * p 1))
        else if i = 1 ∧ j = 1 then
          (3 : ℝ) ^ (3 / 4 : ℝ) / ((p 1) ^ (1 / 4 : ℝ) * (p 2) ^ (3 / 4 : ℝ)) *
            Asymptotics.balanceIntegral 3
        else 0 := by rfl

@[simp, grind =]
theorem example3LimitMatrix_apply_zero_zero (p : Fin 3 → ℝ) :
    example3LimitMatrix p 0 0 = Real.pi / (2 * Real.sqrt (p 0 * p 1)) := by
  simp [example3LimitMatrix]

@[simp, grind =]
theorem example3LimitMatrix_apply_zero_one (p : Fin 3 → ℝ) :
    example3LimitMatrix p 0 1 = 0 := by
  simp [example3LimitMatrix]

@[simp, grind =]
theorem example3LimitMatrix_apply_one_zero (p : Fin 3 → ℝ) :
    example3LimitMatrix p 1 0 = 0 := by
  simp [example3LimitMatrix]

@[simp, grind =]
theorem example3LimitMatrix_apply_one_one (p : Fin 3 → ℝ) :
    example3LimitMatrix p 1 1 =
      (3 : ℝ) ^ (3 / 4 : ℝ) / ((p 1) ^ (1 / 4 : ℝ) * (p 2) ^ (3 / 4 : ℝ)) *
        Asymptotics.balanceIntegral 3 := by
  simp [example3LimitMatrix]

/-- Equality `example3ScalingFactor = inhomogScalingFactor (1 / 2)`. -/
theorem example3ScalingFactor_eq : example3ScalingFactor = inhomogScalingFactor (1 / 2) := by
  ext σ
  rw [example3ScalingFactor_apply, inhomogScalingFactor_apply,
    show ((1 / 2 : ℝ) / σ) ^ 2 / 2 = 1 / (8 * σ ^ 2) by ring]
  ring

/-- Identification `inhomogWassersteinLimitMatrix p example3ScaleMults = example3LimitMatrix p`
for positive component weights `p`. -/
theorem inhomogWassersteinLimitMatrix_example3 {p : Fin 3 → ℝ} (hp : ∀ k, 0 < p k) :
    inhomogWassersteinLimitMatrix p example3ScaleMults = example3LimitMatrix p := by
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · change inhomogWassersteinLimitMatrix p example3ScaleMults 0 0 = example3LimitMatrix p 0 0
    rw [inhomogWassersteinLimitMatrix_apply_self, example3LimitMatrix_apply_zero_zero]
    have hcs : (0 : Fin 2).castSucc = 0 := rfl
    have hs : (0 : Fin 2).succ = 1 := rfl
    have hs0 : example3ScaleMults 0 = 1 := rfl
    have hs1 : example3ScaleMults 1 = 1 := rfl
    rw [hcs, hs, hs0, hs1, div_one, Asymptotics.balanceIntegral_one, mul_one,
      show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num]
    rw [Real.div_rpow zero_le_one (hp 1).le, Real.div_rpow zero_le_one (hp 0).le, Real.one_rpow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (hp 0).le]
    ring
  · simp
  · simp
  · change inhomogWassersteinLimitMatrix p example3ScaleMults 1 1 = example3LimitMatrix p 1 1
    rw [inhomogWassersteinLimitMatrix_apply_self, example3LimitMatrix_apply_one_one]
    have hcs : (1 : Fin 2).castSucc = 1 := rfl
    have hs : (1 : Fin 2).succ = 2 := rfl
    have hs1 : example3ScaleMults 1 = 1 := rfl
    have hs2 : example3ScaleMults 2 = 3 := rfl
    rw [hcs, hs, hs1, hs2, div_one, mul_one,
      show (3 : ℝ) / (3 + 1) = 3 / 4 by norm_num, show (1 : ℝ) / (3 + 1) = 1 / 4 by norm_num]
    rw [Real.div_rpow (by norm_num) (hp 2).le, Real.div_rpow zero_le_one (hp 1).le, Real.one_rpow]
    ring

/-- Variance-matched scaling limit for Example 3 (`Scaling.tex` L588–598). -/
theorem isScalingLimit_gmmWassersteinMatrix_example3 {p : Fin 3 → ℝ} (hp : ∀ k, 0 < p k) :
    IsScalingLimit
      (fun σ ↦ gmmWassersteinMatrix p example3Means (fun k ↦ example3ScaleMults k * σ))
      example3ScalingFactor (example3LimitMatrix p) := by
  rw [example3ScalingFactor_eq, ← inhomogWassersteinLimitMatrix_example3 hp]
  exact isScalingLimit_gmmWassersteinMatrix_inhomog isInhomogeneousMatched_example3
    (by norm_num) hp fun k ↦ by fin_cases k <;> simp [example3ScaleMults]

/-! ### 5. Theorem 4: Second-Order Scaling Wasserstein Metric -/

/-- Theorem 4 (`\label{thm:second-order-metric}`, L612–632): for every
`i j : Fin n`, `gmmWassersteinMatrix p μ (fun _ ↦ σ) i j / homogScalingFactor d σ` agrees with
the repaired second-order scaling matrix `secondOrderWassersteinMatrix p d σ i j` up to `O(σ⁴)`
as `σ → 0⁺`. -/
theorem isBigO_gmmWassersteinMatrix_secondOrder {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (i j : Fin n) :
    (fun σ ↦ gmmWassersteinMatrix p μ (fun _ ↦ σ) i j / homogScalingFactor d σ -
        secondOrderWassersteinMatrix p d σ i j) =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ 4) := by
  by_cases hij : i = j
  · subst hij
    have hdiag := isBigO_gmmWassersteinMatrix_homog_diag_sub hμ hd hp i
    have hsec := isBigO_gmmTwoCompIntegral_secondOrder hμ hd hp i
    refine (hdiag.add hsec).congr' (Eventually.of_forall fun σ ↦ ?_) EventuallyEq.rfl
    ring
  · have hzero : ∀ σ : ℝ, secondOrderWassersteinMatrix p d σ i j = 0 :=
      fun σ ↦ secondOrderWassersteinMatrix_apply_of_ne p d σ hij
    simp_rw [hzero, sub_zero]
    exact isBigO_gmmWassersteinMatrix_homog_offDiag_div hμ hd hp hij 4

/-! ### 6. Joint Non-Degenerate Scaling-Limit Witness -/

/-- Unconditional non-degenerate 3-component (`n = 2`) witnesses jointly realizing the homogeneous
Gaussian, homogeneous Laplace, and variance-matched inhomogeneous Wasserstein scaling limits. -/
theorem exists_nondegenerate_scalingLimits_homog :
    (∃ (θ : Fin 2 → ℝ) (μ : Fin 3 → ℝ),
      IsValidTheta θ ∧ IsHomogeneousMeans μ 1 ∧
        IsScalingLimit (fun σ ↦ gmmWassersteinMatrix (weightsOfTheta θ) μ (fun _ ↦ σ))
          (homogScalingFactor 1) (wassersteinLimitMatrix (weightsOfTheta θ)) ∧
        IsScalingLimit (fun σ ↦ laplaceWassersteinMatrix (weightsOfTheta θ) μ (fun _ ↦ σ))
          (laplaceScalingFactor 1) (wassersteinLimitMatrix (weightsOfTheta θ))) ∧
    (∃ (θ : Fin 2 → ℝ) (μ s : Fin 3 → ℝ),
      IsValidTheta θ ∧ IsInhomogeneousMatched μ s (1 / 2) ∧
        IsScalingLimit (fun σ ↦ gmmWassersteinMatrix (weightsOfTheta θ) μ (fun k ↦ s k * σ))
          (inhomogScalingFactor (1 / 2))
          (inhomogWassersteinLimitMatrix (weightsOfTheta θ) s)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨θ, μ, σ, hθ, hhom, hp⟩ := exists_validTheta_and_isHomogeneousGMM
    obtain ⟨_, hμ⟩ := isHomogeneousGMM_iff.mp hhom
    exact ⟨θ, μ, hθ, hμ,
      isScalingLimit_gmmWassersteinMatrix_homog_theta hθ hμ zero_lt_one,
      isScalingLimit_laplaceWassersteinMatrix_homog hμ zero_lt_one hp⟩
  · refine ⟨![3 / 4, 1 / 4], example3Means, example3ScaleMults,
      isValidTheta_iff.mpr ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num,
        fun i ↦ by fin_cases i <;> simp <;> norm_num⟩,
      isInhomogeneousMatched_example3, ?_⟩
    have hp : ∀ k : Fin 3, 0 < weightsOfTheta (![3 / 4, 1 / 4] : Fin 2 → ℝ) k := by
      intro k
      fin_cases k <;> simp [weightsOfTheta_apply, thetaExt_def] <;> norm_num
    rw [← example3ScalingFactor_eq, inhomogWassersteinLimitMatrix_example3 hp]
    exact isScalingLimit_gmmWassersteinMatrix_example3 hp

end Papers.arxiv_2309_12997

end
