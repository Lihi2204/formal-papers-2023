/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Lefèvre, Daniel Li, Hervé Queffélec,
   Luis Rodríguez-Piazza, "Characterization of weighted Hardy spaces on which all composition
   operators are bounded", arXiv:2312.03482, https://arxiv.org/abs/2312.03482, DOI:
   https://doi.org/10.2140/apde.2025.18.1921. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03482.ZorboskaFixedPoint

import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Pointwise Multipliers and Admissible Weighted Hardy Spaces

This module formalizes Section 6 (`main.tex` lines 2185–2314 and 2344–2387) of Pascal Lefèvre,
Daniel Li, Hervé Queffélec, and Luis Rodríguez-Piazza, *Characterization of weighted Hardy spaces
on which all composition operators are bounded* (`arXiv:2312.03482`):

- Contractive embedding $\mathcal{M}(H^2(\beta)) \hookrightarrow H^\infty(\mathbb{D})$.
- Characterization of $\mathcal{M}(H^2(\beta)) = H^\infty(\mathbb{D})$ (isomorphically and
  set-theoretically) by essential decreasingness of $\beta$.
- Admissible weighted Hardy spaces, the repaired admissibility
  characterization, and the explicit counterexample
  `factorialStepWeight 1` refuting the claim that essential decreasingness alone implies
  condition `(iii)` (automorphism invariance).
- Zorboska's Denjoy–Wolff interior fixed-point theorem on admissible weighted Hardy spaces
  (Theorem 6.5, lines 2344–2387), bridged to `ZorboskaFixedPoint.lean`, with positive and negative
  admissibility witnesses.

## Main declarations

- **Contractive multiplier embedding**:
  `norm_multiplierToHInfty_le_norm_multiplierCLM`, `norm_apply_le_norm_multiplierCLM_of_mem_ball`.
- **Multiplier algebra characterization**:
  `weightedMultiplier_eq_hInfty_tfae`, `forall_isWeightedMultiplier_iff_isBoundedHolomorphicOn_iff`,
  `exists_multiplierCLM_norm_le_iff_isEssentiallyDecreasing`.
- **Admissible weighted Hardy spaces**:
  `IsAdmissibleWeightedHardy`, `isAdmissibleWeightedHardy_def`,
  `isAdmissibleWeightedHardy_iff_conditions`,
  `isAdmissibleWeightedHardy_part_one_two_of_isEssentiallyDecreasing`,
  `isAdmissibleWeightedHardy_part_three_four_of_isSlowlyOscillating`,
  `factorialStepWeight_one_counterexample_prop_admissible_one`,
  `exists_isEssentiallyDecreasing_not_isAdmissibleWeightedHardy`,
  `isAdmissibleWeightedHardy_of_isEssentiallyDecreasing_of_isSlowlyOscillating`,
  `isAdmissibleWeightedHardy_iff`.
- **Zorboska Denjoy–Wolff interior fixed-point theorem (Theorem 6.5) & witnesses**:
  `zorboska_denjoyWolff_mem_ball_of_isAdmissibleWeightedHardy`,
  `exists_fixedPt_mem_ball_of_isAdmissibleWeightedHardy`,
  `isAdmissibleWeightedHardy_hardyWeight`, `not_isAdmissibleWeightedHardy_dirichletWeight`.

## Source correspondence

All anchors refer to `main.tex`:

- `\label{quinque}` (lines 2190–2201): `norm_multiplierToHInfty_le_norm_multiplierCLM`,
  `norm_apply_le_norm_multiplierCLM_of_mem_ball`.
- `\label{prop multipliers}` (lines 2204–2225): `weightedMultiplier_eq_hInfty_tfae`,
  `forall_isWeightedMultiplier_iff_isBoundedHolomorphicOn_iff`,
  `exists_multiplierCLM_norm_le_iff_isEssentiallyDecreasing`.
- `\label{defadmis}` (lines 2232–2249): `IsAdmissibleWeightedHardy`,
  `isAdmissibleWeightedHardy_def`, `isAdmissibleWeightedHardy_iff_conditions`.
- `\label{prop admissible}` (lines 2257–2314):
  `isAdmissibleWeightedHardy_part_one_two_of_isEssentiallyDecreasing`,
  `isAdmissibleWeightedHardy_part_three_four_of_isSlowlyOscillating`,
  `factorialStepWeight_one_counterexample_prop_admissible_one`,
  `exists_isEssentiallyDecreasing_not_isAdmissibleWeightedHardy`,
  `isAdmissibleWeightedHardy_of_isEssentiallyDecreasing_of_isSlowlyOscillating`,
  `isAdmissibleWeightedHardy_iff`.
- Theorem 6.5 (lines 2344–2387):
  `zorboska_denjoyWolff_mem_ball_of_isAdmissibleWeightedHardy`,
  `exists_fixedPt_mem_ball_of_isAdmissibleWeightedHardy`,
  `isAdmissibleWeightedHardy_hardyWeight`, `not_isAdmissibleWeightedHardy_dirichletWeight`.

## Formalization Notes

- In Proposition `\ref{prop admissible}` item 1 (lines 2261 and 2272–2273 of `main.tex`), the
  paper states that if $\beta$ is essentially decreasing, then conditions `(i)`, `(ii)`, and `(iii)`
  of Definition `\ref{defadmis}` hold, citing Theorem `\ref{theo CS T_a beta SO}` for `(iii)`.
  However, Theorem `\ref{theo CS T_a beta SO}` requires $\beta$ to be *slowly oscillating*, and
  essential decreasingness does not imply slow oscillation (`factorialStepWeight 1` is antitone
  and essentially decreasing, yet every nonzero disc automorphism $T_a$ fails to induce a bounded
  composition operator on $H^2(\mathrm{factorialStepWeight}\ 1)$, as shown in
  `factorialStepWeight_one_counterexample_prop_admissible_one`). Consequently, essential
  decreasingness implies `(i)` and `(ii)` (while slow oscillation implies `(iii)` and `(iv)`), and
  `WeightedHardySpace β` is admissible if and only if $\beta$ is both essentially decreasing and
  slowly oscillating (`isAdmissibleWeightedHardy_iff`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2312_03482

/-! ### Section 1: Contractive Embedding
$\mathcal{M}(H^2(\beta)) \hookrightarrow H^\infty(\mathbb{D})$ -/

/-- Contractive multiplier embedding: for every positive disc weight `β`
and every weighted multiplier `w` on `WeightedHardySpace β`, the $H^\infty(\mathbb{D})$ norm of `w`
is bounded above by the operator norm `‖WeightedHardySpace.multiplierCLM β hw‖`. -/
theorem norm_multiplierToHInfty_le_norm_multiplierCLM (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) :
    ‖WeightedHardySpace.multiplierToHInfty β hw‖ ≤ ‖WeightedHardySpace.multiplierCLM β hw‖ :=
  WeightedHardySpace.norm_multiplierToHInfty_le β hw

/-- Pointwise contractive multiplier bound: for every positive disc
weight `β`, every weighted multiplier `w` on `WeightedHardySpace β`, and every
`z ∈ Metric.ball (0 : ℂ) 1`, `‖w z‖ ≤ ‖WeightedHardySpace.multiplierCLM β hw‖`. -/
theorem norm_apply_le_norm_multiplierCLM_of_mem_ball (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖w z‖ ≤ ‖WeightedHardySpace.multiplierCLM β hw‖ :=
  WeightedHardySpace.norm_apply_le_norm_multiplierCLM β hw hz

/-! ### Section 2: Characterization of $\mathcal{M}(H^2(\beta)) = H^\infty(\mathbb{D})$ -/

private lemma exists_multiplierCLM_norm_le_of_forall_isWeightedMultiplier
    (β : ℕ → ℝ) [IsDiscWeight β]
    (hall : ∀ w : ℂ → ℂ,
      IsWeightedMultiplier β w ↔ IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) w) :
    ∃ C > (0 : ℝ), ∀ W : HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      ∃ hw : IsWeightedMultiplier β (bcfZeroExtend W.1),
        ‖WeightedHardySpace.multiplierCLM β hw‖ ≤ C * ‖W‖ := by
  have hw : ∀ W : HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      IsWeightedMultiplier β (bcfZeroExtend W.1) :=
    fun W ↦ (hall _).mpr (isBoundedHolomorphicOn_bcfZeroExtend W)
  let Φ : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →ₗ[ℂ]
      (WeightedHardySpace β →L[ℂ] WeightedHardySpace β) :=
    { toFun := fun W ↦ WeightedHardySpace.multiplierCLM β (hw W)
      map_add' := fun W₁ W₂ ↦ ContinuousLinearMap.ext fun f ↦ WeightedHardySpace.ext fun z hz ↦ by
        rw [add_apply, WeightedHardySpace.add_apply,
          WeightedHardySpace.multiplierCLM_apply_of_mem β (hw (W₁ + W₂)) f hz,
          WeightedHardySpace.multiplierCLM_apply_of_mem β (hw W₁) f hz,
          WeightedHardySpace.multiplierCLM_apply_of_mem β (hw W₂) f hz,
          bcfZeroExtend_add_of_mem W₁ W₂ hz, add_mul]
      map_smul' := fun c W ↦ ContinuousLinearMap.ext fun f ↦ WeightedHardySpace.ext fun z hz ↦ by
        rw [RingHom.id_apply, smul_apply, WeightedHardySpace.smul_apply,
          WeightedHardySpace.multiplierCLM_apply_of_mem β (hw (c • W)) f hz,
          WeightedHardySpace.multiplierCLM_apply_of_mem β (hw W) f hz,
          bcfZeroExtend_smul_of_mem c W hz, mul_assoc] }
  have hcont : Continuous Φ := Φ.continuous_of_seq_closed_graph fun u W T hu hΦu ↦ by
    refine ContinuousLinearMap.ext fun f ↦ WeightedHardySpace.ext fun z hz ↦ ?_
    have h1 : Tendsto (fun k : ℕ ↦ Φ (u k) f z) atTop (𝓝 (T f z)) := by
      have hev1 : Tendsto (fun k : ℕ ↦ Φ (u k) f) atTop (𝓝 (T f)) :=
        ((ContinuousLinearMap.apply ℂ (WeightedHardySpace β) f).continuous.tendsto T).comp hΦu
      simpa only [Function.comp_def, WeightedHardySpace.evalCLM_apply] using
        ((WeightedHardySpace.evalCLM β hz).continuous.tendsto (T f)).comp hev1
    have h2 : Tendsto (fun k : ℕ ↦ Φ (u k) f z) atTop (𝓝 (Φ W f z)) := by
      have hev2 : Tendsto (fun k : ℕ ↦ (u k).1 ⟨z, hz⟩) atTop (𝓝 (W.1 ⟨z, hz⟩)) :=
        ((BoundedContinuousFunction.evalCLM ℂ (⟨z, hz⟩ : Metric.ball (0 : ℂ) 1)).continuous.tendsto
          W.1).comp (tendsto_subtype_rng.mp hu)
      have hmul := hev2.mul_const (f z)
      have h_eq : ∀ k : ℕ, (u k).1 ⟨z, hz⟩ * f z = Φ (u k) f z := fun k ↦ by
        change (u k).1 ⟨z, hz⟩ * f z = WeightedHardySpace.multiplierCLM β (hw (u k)) f z
        rw [WeightedHardySpace.multiplierCLM_apply_of_mem β (hw (u k)) f hz,
          bcfZeroExtend_of_mem (u k).1 hz]
      have h_lim : W.1 ⟨z, hz⟩ * f z = Φ W f z := by
        change W.1 ⟨z, hz⟩ * f z = WeightedHardySpace.multiplierCLM β (hw W) f z
        rw [WeightedHardySpace.multiplierCLM_apply_of_mem β (hw W) f hz,
          bcfZeroExtend_of_mem W.1 hz]
      rwa [funext h_eq, h_lim] at hmul
    exact tendsto_nhds_unique h1 h2
  let Φc : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →L[ℂ]
      (WeightedHardySpace β →L[ℂ] WeightedHardySpace β) := ⟨Φ, hcont⟩
  exact ⟨max 1 ‖Φc‖, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun W ↦ ⟨hw W,
    (Φc.le_opNorm W).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg W))⟩⟩

private lemma isEssentiallyDecreasing_of_exists_multiplierCLM_norm_le
    (β : ℕ → ℝ) [IsDiscWeight β]
    (hW : ∃ C > (0 : ℝ), ∀ W : HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      ∃ hw : IsWeightedMultiplier β (bcfZeroExtend W.1),
        ‖WeightedHardySpace.multiplierCLM β hw‖ ≤ C * ‖W‖) :
    IsEssentiallyDecreasing β := by
  obtain ⟨C, hC_pos, hW⟩ := hW
  refine ⟨max 1 (C ^ 2), le_max_left _ _, fun n m hnm ↦ ?_⟩
  let Wd : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) := toHInftyBanachAlg
    (isBoundedHolomorphicOn_iff.mpr ⟨differentiableOn_id.pow (m - n), 1, zero_le_one,
      fun z hz ↦ by
        dsimp only [Pi.pow_apply, id_eq]; rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le⟩)
  have hWd_norm : ‖Wd‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ by
    change ‖z.1 ^ (m - n)‖ ≤ 1; rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z.1) (mem_ball_zero_iff.mp z.2).le
  obtain ⟨hw, hnorm⟩ := hW Wd
  have hmon : WeightedHardySpace.multiplierCLM β hw (WeightedHardySpace.monomial β n) =
      WeightedHardySpace.monomial β m := WeightedHardySpace.ext fun z hz ↦ by
    rw [WeightedHardySpace.multiplierCLM_apply_of_mem β hw _ hz,
      WeightedHardySpace.monomial_apply_of_mem β n hz,
      WeightedHardySpace.monomial_apply_of_mem β m hz, bcfZeroExtend_of_mem Wd.1 hz]
    change z ^ (m - n) * z ^ n = z ^ m
    rw [← pow_add, Nat.sub_add_cancel hnm]
  have hsqrt : Real.sqrt (β m) ≤ C * Real.sqrt (β n) := by
    have h1 := (WeightedHardySpace.multiplierCLM β hw).le_opNorm (WeightedHardySpace.monomial β n)
    rw [hmon, WeightedHardySpace.norm_monomial, WeightedHardySpace.norm_monomial] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (hnorm.trans (by linarith [mul_le_mul_of_nonneg_left hWd_norm hC_pos.le]))
      (Real.sqrt_nonneg _))
  calc
    β m = (Real.sqrt (β m)) ^ 2 := (Real.sq_sqrt (IsDiscWeight.nonneg m)).symm
    _ ≤ (C * Real.sqrt (β n)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    _ = C ^ 2 * β n := by rw [mul_pow, Real.sq_sqrt (IsDiscWeight.nonneg n)]
    _ ≤ max 1 (C ^ 2) * β n :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (IsDiscWeight.nonneg n)

/-- Multiplier algebra characterization: for any positive disc weight `β`, the
following three conditions are equivalent:
1. the weighted multiplier space of `WeightedHardySpace β` coincides set-theoretically with
   $H^\infty(\mathbb{D})$ (`IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1)`);
2. the canonical inclusion $H^\infty_b(\mathbb{D}) \to \mathcal{B}(H^2(\beta))$ is bounded
   (`‖M_W‖ ≤ C * ‖W‖`);
3. `β` is essentially decreasing (`Complex.IsEssentiallyDecreasing β`). -/
theorem weightedMultiplier_eq_hInfty_tfae (β : ℕ → ℝ) [IsDiscWeight β] :
    List.TFAE
      [∀ w : ℂ → ℂ, IsWeightedMultiplier β w ↔ IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) w,
       ∃ C > (0 : ℝ), ∀ W : HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
         ∃ hw : IsWeightedMultiplier β (bcfZeroExtend W.1),
           ‖WeightedHardySpace.multiplierCLM β hw‖ ≤ C * ‖W‖,
       IsEssentiallyDecreasing β] := by
  tfae_have 1 → 2 := exists_multiplierCLM_norm_le_of_forall_isWeightedMultiplier β
  tfae_have 2 → 3 := isEssentiallyDecreasing_of_exists_multiplierCLM_norm_le β
  tfae_have 3 → 2 := fun hED ↦ by
    obtain ⟨C, hC, hle⟩ := hED
    exact ⟨Real.sqrt C, Real.sqrt_pos.mpr (zero_lt_one.trans_le hC), fun W ↦
      ⟨WeightedHardySpace.isWeightedMultiplier_bcfZeroExtend_of_le_mul hC hle W,
        WeightedHardySpace.norm_multiplierCLM_bcfZeroExtend_le_of_le_mul hC hle W _⟩⟩
  tfae_have 3 → 1 := fun hED _ ↦ hED.isWeightedMultiplier_iff_isBoundedHolomorphicOn
  tfae_finish

/-- Set-theoretic multiplier algebra characterization: all weighted multipliers
on `WeightedHardySpace β` coincide with $H^\infty(\mathbb{D})$ if and only if `β` is essentially
decreasing. -/
theorem forall_isWeightedMultiplier_iff_isBoundedHolomorphicOn_iff (β : ℕ → ℝ) [IsDiscWeight β] :
    (∀ w : ℂ → ℂ, IsWeightedMultiplier β w ↔ IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) w) ↔
      IsEssentiallyDecreasing β :=
  (weightedMultiplier_eq_hInfty_tfae β).out 1 3

/-- Operator-norm multiplier algebra characterization: `HInftyBanachAlg` embeds
boundedly into multiplier operators on `WeightedHardySpace β` (`‖M_W‖ ≤ C * ‖W‖`) if and only if
`β` is essentially decreasing. -/
theorem exists_multiplierCLM_norm_le_iff_isEssentiallyDecreasing (β : ℕ → ℝ) [IsDiscWeight β] :
    (∃ C > (0 : ℝ), ∀ W : HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      ∃ hw : IsWeightedMultiplier β (bcfZeroExtend W.1),
        ‖WeightedHardySpace.multiplierCLM β hw‖ ≤ C * ‖W‖) ↔
      IsEssentiallyDecreasing β :=
  (weightedMultiplier_eq_hInfty_tfae β).out 2 3

/-! ### Section 3: Admissible Weighted Hardy Spaces
-/

/-- A weighted Hardy space `WeightedHardySpace β`
(`[IsDiscWeight β]`) is *admissible* if:
- `(i)` $H^2 = H^2(1)$ embeds continuously into $H^2(\beta)$;
- `(ii)` the multiplier algebra $\mathcal{M}(H^2(\beta))$ coincides with $H^\infty(\mathbb{D})$;
- `(iii)` every Möbius automorphism $z \mapsto u \, b_a(z)$ ($u \in S^1$, $a \in \mathbb{D}$)
  induces a bounded composition operator on $H^2(\beta)$;
- `(iv)` there exists a nondecreasing function $h : [0, \infty) \to [0, \infty)$ such that
  $\|K_a\| / \|K_b\| \le h((1 - \|b\|) / (1 - \|a\|))$ for all $a, b \in \mathbb{D}$. -/
def IsAdmissibleWeightedHardy (β : ℕ → ℝ) [IsDiscWeight β] : Prop :=
  (∃ T : WeightedHardySpace hardyWeight →L[ℂ] WeightedHardySpace β,
    ∀ f : WeightedHardySpace hardyWeight, ∀ z ∈ Metric.ball (0 : ℂ) 1, T f z = f z) ∧
  (∀ w : ℂ → ℂ, IsWeightedMultiplier β w ↔ IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) w) ∧
  (∀ (u : Circle) (a : ℂ), a ∈ Metric.ball (0 : ℂ) 1 →
    MapsToWeightedHardy β (fun z : ℂ ↦ (u : ℂ) * Complex.blaschkeFactor a z)) ∧
  (∃ h : ℝ → ℝ, MonotoneOn h (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ h t) ∧
    ∀ (a b : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) 1) (hb : b ∈ Metric.ball (0 : ℂ) 1),
      ‖WeightedHardySpace.reproducingKernel β ha‖ /
        ‖WeightedHardySpace.reproducingKernel β hb‖ ≤ h ((1 - ‖b‖) / (1 - ‖a‖)))

/-- Definitional unfolding of `IsAdmissibleWeightedHardy`. -/
theorem isAdmissibleWeightedHardy_def (β : ℕ → ℝ) [IsDiscWeight β] :
    IsAdmissibleWeightedHardy β =
      ((∃ T : WeightedHardySpace hardyWeight →L[ℂ] WeightedHardySpace β,
        ∀ f : WeightedHardySpace hardyWeight, ∀ z ∈ Metric.ball (0 : ℂ) 1, T f z = f z) ∧
      (∀ w : ℂ → ℂ, IsWeightedMultiplier β w ↔ IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) w) ∧
      (∀ (u : Circle) (a : ℂ), a ∈ Metric.ball (0 : ℂ) 1 →
        MapsToWeightedHardy β (fun z : ℂ ↦ (u : ℂ) * Complex.blaschkeFactor a z)) ∧
      (∃ h : ℝ → ℝ, MonotoneOn h (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ h t) ∧
        ∀ (a b : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) 1) (hb : b ∈ Metric.ball (0 : ℂ) 1),
          ‖WeightedHardySpace.reproducingKernel β ha‖ /
            ‖WeightedHardySpace.reproducingKernel β hb‖ ≤ h ((1 - ‖b‖) / (1 - ‖a‖)))) := rfl

/-- Four-condition unfolding equivalence for `IsAdmissibleWeightedHardy`. -/
theorem isAdmissibleWeightedHardy_iff_conditions (β : ℕ → ℝ) [IsDiscWeight β] :
    IsAdmissibleWeightedHardy β ↔
      (∃ T : WeightedHardySpace hardyWeight →L[ℂ] WeightedHardySpace β,
        ∀ f : WeightedHardySpace hardyWeight, ∀ z ∈ Metric.ball (0 : ℂ) 1, T f z = f z) ∧
      (∀ w : ℂ → ℂ, IsWeightedMultiplier β w ↔ IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) w) ∧
      (∀ (u : Circle) (a : ℂ), a ∈ Metric.ball (0 : ℂ) 1 →
        MapsToWeightedHardy β (fun z : ℂ ↦ (u : ℂ) * Complex.blaschkeFactor a z)) ∧
      (∃ h : ℝ → ℝ, MonotoneOn h (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ h t) ∧
        ∀ (a b : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) 1) (hb : b ∈ Metric.ball (0 : ℂ) 1),
          ‖WeightedHardySpace.reproducingKernel β ha‖ /
            ‖WeightedHardySpace.reproducingKernel β hb‖ ≤ h ((1 - ‖b‖) / (1 - ‖a‖))) := Iff.rfl

/-- If `β` is essentially decreasing, then admissibility conditions `(i)` and `(ii)` hold for
`WeightedHardySpace β`. -/
theorem isAdmissibleWeightedHardy_part_one_two_of_isEssentiallyDecreasing
    {β : ℕ → ℝ} [IsDiscWeight β] (hβ : IsEssentiallyDecreasing β) :
    (∃ T : WeightedHardySpace hardyWeight →L[ℂ] WeightedHardySpace β,
      ∀ f : WeightedHardySpace hardyWeight, ∀ z ∈ Metric.ball (0 : ℂ) 1, T f z = f z) ∧
    (∀ w : ℂ → ℂ, IsWeightedMultiplier β w ↔ IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) w) :=
  ⟨exists_hardyEmbeddingCLM_of_isEssentiallyDecreasing hβ,
    fun _ ↦ hβ.isWeightedMultiplier_iff_isBoundedHolomorphicOn⟩

/-- If `β` is slowly oscillating, then admissibility conditions `(iii)` and `(iv)` hold for
`WeightedHardySpace β`. -/
theorem isAdmissibleWeightedHardy_part_three_four_of_isSlowlyOscillating
    {β : ℕ → ℝ} [IsDiscWeight β] (hβ : IsSlowlyOscillating β) :
    (∀ (u : Circle) (a : ℂ), a ∈ Metric.ball (0 : ℂ) 1 →
      MapsToWeightedHardy β (fun z : ℂ ↦ (u : ℂ) * Complex.blaschkeFactor a z)) ∧
    (∃ h : ℝ → ℝ, MonotoneOn h (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ h t) ∧
      ∀ (a b : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) 1) (hb : b ∈ Metric.ball (0 : ℂ) 1),
        ‖WeightedHardySpace.reproducingKernel β ha‖ /
          ‖WeightedHardySpace.reproducingKernel β hb‖ ≤ h ((1 - ‖b‖) / (1 - ‖a‖))) := by
  refine ⟨fun u a ha ↦ ?_, ?_⟩
  · have h1 := mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating hβ
      (by simpa using ha : -a ∈ Metric.ball (0 : ℂ) 1)
    have h2 : MapsToWeightedHardy β (Complex.blaschkeFactor a) :=
      (WeightedHardySpace.mapsToWeightedHardy_congr fun z _ ↦ by
        rw [discAutMap_eq_blaschkeFactor_neg, neg_neg]).mp h1
    exact WeightedHardySpace.mapsToWeightedHardy_comp
      (fun z hz ↦ mem_ball_zero_iff.mpr
        (Complex.norm_blaschkeFactor_lt_one (mem_ball_zero_iff.mp ha) hz))
      (WeightedHardySpace.mapsToWeightedHardy_rotation β u) h2
  · obtain ⟨h, hmono, hnn, hbound⟩ := hβ.exists_monotone_norm_reproducingKernel_div_le
    exact ⟨h, hmono.monotoneOn _, hnn, hbound⟩

/-- Counterexample showing essential decreasingness does not imply admissibility:
`factorialStepWeight 1` is antitone (hence essentially decreasing), yet
`z ↦ 1 * blaschkeFactor (-1/2) z` fails `MapsToWeightedHardy`, so condition `(iii)` and
`IsAdmissibleWeightedHardy` fail. -/
theorem factorialStepWeight_one_counterexample_prop_admissible_one :
    let hdisc := (factorialStepWeight_separates zero_lt_one).1
    IsEssentiallyDecreasing (factorialStepWeight 1) ∧
      ¬ @MapsToWeightedHardy (factorialStepWeight 1) hdisc
          (fun z : ℂ ↦ ((1 : Circle) : ℂ) * Complex.blaschkeFactor (-(1 / 2 : ℂ)) z) ∧
      ¬ @IsAdmissibleWeightedHardy (factorialStepWeight 1) hdisc := by
  let hdisc := (factorialStepWeight_separates zero_lt_one).1
  have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp; norm_num
  have hnot_map : ¬ @MapsToWeightedHardy (factorialStepWeight 1) hdisc
      (fun z : ℂ ↦ ((1 : Circle) : ℂ) * Complex.blaschkeFactor (-(1 / 2 : ℂ)) z) := by
    intro hmap
    apply not_mapsToWeightedHardy_factorialStepWeight_one_discAutMap hhalf (by norm_num)
    exact (@WeightedHardySpace.mapsToWeightedHardy_congr (factorialStepWeight 1) hdisc _ _
      fun z _ ↦ by simp [discAutMap_eq_blaschkeFactor_neg]).mp hmap
  exact ⟨(factorialStepWeight_separates zero_lt_one).2.2.1, hnot_map,
    fun hadm ↦ hnot_map (hadm.2.2.1 1 (-(1 / 2 : ℂ)) (by simpa using hhalf))⟩

/-- Existence witness: there exists an essentially decreasing disc weight whose weighted Hardy space
is not admissible. -/
theorem exists_isEssentiallyDecreasing_not_isAdmissibleWeightedHardy :
    ∃ (β : ℕ → ℝ) (hdisc : IsDiscWeight β),
      IsEssentiallyDecreasing β ∧ ¬ @IsAdmissibleWeightedHardy β hdisc :=
  ⟨factorialStepWeight 1, (factorialStepWeight_separates zero_lt_one).1,
    factorialStepWeight_one_counterexample_prop_admissible_one.1,
    factorialStepWeight_one_counterexample_prop_admissible_one.2.2⟩

/-- Admissibility sufficiency: if `β` is both
essentially decreasing and slowly oscillating, then `WeightedHardySpace β` is admissible. -/
theorem isAdmissibleWeightedHardy_of_isEssentiallyDecreasing_of_isSlowlyOscillating
    {β : ℕ → ℝ} [IsDiscWeight β] (hED : IsEssentiallyDecreasing β)
    (hSO : IsSlowlyOscillating β) : IsAdmissibleWeightedHardy β :=
  ⟨(isAdmissibleWeightedHardy_part_one_two_of_isEssentiallyDecreasing hED).1,
    (isAdmissibleWeightedHardy_part_one_two_of_isEssentiallyDecreasing hED).2,
    (isAdmissibleWeightedHardy_part_three_four_of_isSlowlyOscillating hSO).1,
    (isAdmissibleWeightedHardy_part_three_four_of_isSlowlyOscillating hSO).2⟩

/-- Complete characterization of admissibility: a weighted Hardy
space `WeightedHardySpace β` (`[IsDiscWeight β]`) is admissible if and only if `β` is both
essentially decreasing and slowly oscillating. -/
@[simp, grind =]
theorem isAdmissibleWeightedHardy_iff (β : ℕ → ℝ) [IsDiscWeight β] :
    IsAdmissibleWeightedHardy β ↔ IsEssentiallyDecreasing β ∧ IsSlowlyOscillating β := by
  refine ⟨fun h ↦ ⟨(forall_isWeightedMultiplier_iff_isBoundedHolomorphicOn_iff β).mp h.2.1, ?_⟩,
    fun ⟨hED, hSO⟩ ↦
      isAdmissibleWeightedHardy_of_isEssentiallyDecreasing_of_isSlowlyOscillating hED hSO⟩
  have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp; norm_num
  exact isSlowlyOscillating_of_mapsToWeightedHardy_discAutMap hhalf (by norm_num)
    ((WeightedHardySpace.mapsToWeightedHardy_congr fun z _ ↦ by
      simp [discAutMap_eq_blaschkeFactor_neg]).mp (h.2.2.1 1 (-(1 / 2 : ℂ)) (by simpa using hhalf)))

/-! ### Section 5: Zorboska Denjoy–Wolff Interior Fixed-Point Theorem & Witnesses -/

/-- Zorboska interior Denjoy–Wolff fixed-point theorem on admissible spaces: if `WeightedHardySpace
β` is admissible and `φ` is a holomorphic disc self-map inducing a compact composition operator on
`WeightedHardySpace β`, then `φ` is not an elliptic automorphism and has a unique Denjoy–Wolff fixed
point `w ∈ Metric.ball (0 : ℂ) 1` (with `φ w = w`, `‖deriv φ w‖ < 1`, and locally uniform
convergence `φ^[n] → w` on `Metric.ball (0 : ℂ) 1`). -/
theorem zorboska_denjoyWolff_mem_ball_of_isAdmissibleWeightedHardy
    {β : ℕ → ℝ} [IsDiscWeight β] (hAdm : IsAdmissibleWeightedHardy β)
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    (hcpt : IsCompactOperator (WeightedHardySpace.compositionCLM β hφ hmap)) :
    ¬ IsEllipticAut φ ∧
      ∃! w ∈ Metric.ball (0 : ℂ) 1,
        φ w = w ∧ ‖deriv φ w‖ < 1 ∧
          TendstoLocallyUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ w)
            atTop (Metric.ball (0 : ℂ) 1) :=
  zorboska_denjoyWolff_mem_ball_of_isSlowlyOscillating
    ((isAdmissibleWeightedHardy_iff β).mp hAdm).2 hφ hmap hcpt

/-- Interior fixed-point corollary: on an admissible
weighted Hardy space `WeightedHardySpace β`, every compact composition operator has a fixed point
in `Metric.ball (0 : ℂ) 1`. -/
theorem exists_fixedPt_mem_ball_of_isAdmissibleWeightedHardy
    {β : ℕ → ℝ} [IsDiscWeight β] (hAdm : IsAdmissibleWeightedHardy β)
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    (hcpt : IsCompactOperator (WeightedHardySpace.compositionCLM β hφ hmap)) :
    ∃ w ∈ Metric.ball (0 : ℂ) 1, φ w = w := by
  obtain ⟨_, w, ⟨hw_ball, hw_fix, _⟩, _⟩ :=
    zorboska_denjoyWolff_mem_ball_of_isAdmissibleWeightedHardy hAdm hφ hmap hcpt
  exact ⟨w, hw_ball, hw_fix⟩

/-- Positive witness: the classical Hardy space `WeightedHardySpace hardyWeight` is admissible. -/
theorem isAdmissibleWeightedHardy_hardyWeight : IsAdmissibleWeightedHardy hardyWeight :=
  isAdmissibleWeightedHardy_of_isEssentiallyDecreasing_of_isSlowlyOscillating
    ⟨1, le_rfl, fun _ _ _ ↦ by simp⟩
    ⟨1 / 2, 2, by norm_num, by norm_num, by norm_num, fun _ _ _ _ ↦ by norm_num⟩

/-- Negative witness: the Dirichlet space `WeightedHardySpace dirichletWeight` is not admissible
(it is slowly oscillating, satisfying `(iii)` and `(iv)`, but unbounded above, failing `(i)` and
`(ii)`). -/
theorem not_isAdmissibleWeightedHardy_dirichletWeight :
    ¬ IsAdmissibleWeightedHardy dirichletWeight := by
  rw [isAdmissibleWeightedHardy_iff]
  rintro ⟨hED, _⟩
  obtain ⟨B, hB⟩ := hED.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hmem := hB (Set.mem_range_self n)
  rw [dirichletWeight_apply] at hmem
  linarith [Nat.cast_nonneg (α := ℝ) n]

end Papers.arxiv_2312_03482

end
