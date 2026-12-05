module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Gerd Wachsmuth,
   "Stability and Genericity of Bang-Bang Controls in Affine Problems", arXiv:2307.05418,
   https://arxiv.org/abs/2307.05418, DOI: https://doi.org/10.1137/23m1586446. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05418.Defs
public import Papers.arxiv_2307_05418.Genericity

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Papers.arxiv_2307_05418.WeakCompactness

/-!
# Stegall's Variational Principle and Genericity of Bang-Bang Controls

This module formalizes Section 3.3 of Domínguez Corella and Wachsmuth (`arXiv:2307.05418`),
proving Stegall's variational principle (`Stegallvp`), the genericity of the existence of
bang-bang strict global minimizers (`bbg`), and the existence of arbitrarily small perturbations
with a bang-bang strict global minimizer (`bbSteg`).

The proof of `Stegallvp` is completely self-contained (using standard Lean axioms only) and uses
an explicit countable family of open dense subsets $D_n \subset L^\infty(X)^m$ of linear
perturbations whose objective sublevel slices have diameter less than $1 / (n + 1)$, verifying
density by $L^2(X)^m$-norm maximization on the feasible set $\mathcal U$.

## Main declarations

* `isGenericSet_isWellPosed_perturbedObj`, `mem_residual_isWellPosed_perturbedObj`:
  Theorem `Stegallvp`, showing that linear perturbations $\xi \in L^\infty(X)^m$ for which
  $\min_{u \in \mathcal U} \{\mathcal J(u) - \langle \xi, u \rangle\}$ is Tikhonov well-posed
  form a generic (and residual) subset of $L^\infty(X)^m$.
* `isGenericSet_exists_isBangBang_isStrictGlobalMinimizer`,
  `mem_residual_exists_isBangBang_isStrictGlobalMinimizer`:
  Theorem `bbg`, showing that linear perturbations $\xi \in L^\infty(X)^m$ for which
  $\mathcal J - \xi$ admits a bang-bang strict global minimizer form a generic (and residual) set.
* `exists_norm_le_and_isBangBang_isStrictGlobalMinimizer`:
  Corollary `bbSteg`, showing that for every $\varepsilon > 0$ there exists
  $\xi \in L^\infty(X)^m$ with $\|\xi\|_{L^\infty} \le \varepsilon$ such that
  $\mathcal J - \xi$ admits a bang-bang strict global minimizer.

## Source correspondence

* `stability_bang_bang.tex` (`arXiv:2307.05418`):
  - Theorem `\label{Stegallvp}` (L466–475): `isGenericSet_isWellPosed_perturbedObj`,
    `mem_residual_isWellPosed_perturbedObj`.
  - Theorem `\label{bbg}` (L479–491):
    `isGenericSet_exists_isBangBang_isStrictGlobalMinimizer`,
    `mem_residual_exists_isBangBang_isStrictGlobalMinimizer`.
  - Corollary `\label{bbSteg}` (L492–497):
    `exists_norm_le_and_isBangBang_isStrictGlobalMinimizer`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2307_05418

section StegallHelpers

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

private lemma ae_norm_le_of_feasible {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M)
    (u : feasibleSet U μ) :
    ∀ᵐ x ∂μ, ‖(u.1 : X → EuclideanSpace ℝ (Fin m)) x‖ ≤ M := by
  filter_upwards [mem_feasibleSet_iff.mp u.2] with x hx
  exact hM _ hx

private noncomputable def toL2OfFeasible [IsFiniteMeasure μ]
    {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M) (u : feasibleSet U μ) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 μ :=
  (MemLp.of_bound (Lp.aestronglyMeasurable u.1) M
    (ae_norm_le_of_feasible hM u)).toLp (u.1 : X → EuclideanSpace ℝ (Fin m))

private theorem toL2OfFeasible_coeFn_ae [IsFiniteMeasure μ]
    {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M) (u : feasibleSet U μ) :
    (toL2OfFeasible hM u : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ]
      (u.1 : X → EuclideanSpace ℝ (Fin m)) :=
  MemLp.coeFn_toLp _

private noncomputable def toLinfOfFeasible [IsFiniteMeasure μ]
    {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M) (u : feasibleSet U μ) :
    Lp (EuclideanSpace ℝ (Fin m)) ∞ μ :=
  (MemLp.of_bound (Lp.aestronglyMeasurable u.1) M
    (ae_norm_le_of_feasible hM u)).toLp (u.1 : X → EuclideanSpace ℝ (Fin m))

private theorem toLinfOfFeasible_coeFn_ae [IsFiniteMeasure μ]
    {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M) (u : feasibleSet U μ) :
    (toLinfOfFeasible hM u : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ]
      (u.1 : X → EuclideanSpace ℝ (Fin m)) :=
  MemLp.coeFn_toLp _

private theorem norm_toLinfOfFeasible_le [IsFiniteMeasure μ]
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hM : ∀ y ∈ U, ‖y‖ ≤ M) (u : feasibleSet U μ) :
    ‖toLinfOfFeasible hM u‖ ≤ M := by
  have hae : ∀ᵐ x ∂μ, ‖(toLinfOfFeasible hM u : X → EuclideanSpace ℝ (Fin m)) x‖ ≤ M := by
    filter_upwards [toLinfOfFeasible_coeFn_ae hM u, ae_norm_le_of_feasible hM u] with x hx1 hx2
    rwa [hx1]
  have hel := eLpNorm_le_of_ae_bound (p := ∞)
    (Lp.aestronglyMeasurable (toLinfOfFeasible hM u)) hae
  simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at hel
  rw [Lp.norm_def]
  have hle : (eLpNorm (toLinfOfFeasible hM u : X → EuclideanSpace ℝ (Fin m)) ∞ μ).toReal ≤
      (ENNReal.ofReal M).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hel
  rwa [ENNReal.toReal_ofReal hM_nonneg] at hle

private theorem dualityPairing_toLinfOfFeasible [IsFiniteMeasure μ]
    {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M) (w u : feasibleSet U μ) :
    dualityPairing (toLinfOfFeasible hM w) u.1 =
      ⟪toL2OfFeasible hM w, toL2OfFeasible hM u⟫_ℝ := by
  rw [dualityPairing_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toLinfOfFeasible_coeFn_ae hM w, toL2OfFeasible_coeFn_ae hM w,
    toL2OfFeasible_coeFn_ae hM u] with x hinf h2w h2u
  rw [hinf, ← h2w, ← h2u]

private theorem norm_sub_le_sqrt_measure_mul_norm_toL2 [IsFiniteMeasure μ]
    {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M) (u w : feasibleSet U μ) :
    ‖u.1 - w.1‖ ≤
      Real.sqrt (μ Set.univ).toReal * ‖toL2OfFeasible hM u - toL2OfFeasible hM w‖ := by
  set f := toL2OfFeasible hM u - toL2OfFeasible hM w
  have hae : (⇑(u.1 - w.1) : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ]
      (f : X → EuclideanSpace ℝ (Fin m)) := by
    filter_upwards [Lp.coeFn_sub u.1 w.1,
      Lp.coeFn_sub (toL2OfFeasible hM u) (toL2OfFeasible hM w),
      toL2OfFeasible_coeFn_ae hM u, toL2OfFeasible_coeFn_ae hM w] with x hx1 hx2 h2u h2w
    rw [hx1, Pi.sub_apply, ← h2u, ← h2w, ← Pi.sub_apply, ← hx2]
  have hel : eLpNorm (⇑(u.1 - w.1) : X → EuclideanSpace ℝ (Fin m)) 1 μ =
      eLpNorm (f : X → EuclideanSpace ℝ (Fin m)) 1 μ :=
    eLpNorm_congr_ae hae
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.aestronglyMeasurable f)
  have h2_ne : eLpNorm (f : X → EuclideanSpace ℝ (Fin m)) 2 μ ≠ ∞ :=
    (Lp.memLp f).eLpNorm_lt_top.ne
  have hexp : (1 : ℝ≥0∞).toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹ = 1 / (2 : ℝ) := by norm_num
  have hμ_ne : μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ := by
    rw [one_div, one_div, hexp]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
  rw [Lp.norm_def, hel, Lp.norm_def, mul_comm]
  calc
    (eLpNorm (f : X → EuclideanSpace ℝ (Fin m)) 1 μ).toReal
      ≤ (eLpNorm (f : X → EuclideanSpace ℝ (Fin m)) 2 μ *
          μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top h2_ne hμ_ne) hcmp
    _ = (eLpNorm (f : X → EuclideanSpace ℝ (Fin m)) 2 μ).toReal *
          (μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal :=
        ENNReal.toReal_mul
    _ = (eLpNorm (f : X → EuclideanSpace ℝ (Fin m)) 2 μ).toReal *
          Real.sqrt (μ Set.univ).toReal := by
        simp only [one_div, hexp, ENNReal.toReal_rpow, Real.sqrt_eq_rpow]

private theorem norm_sq_toL2OfFeasible_le [IsFiniteMeasure μ]
    {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M) (u : feasibleSet U μ) :
    ‖toL2OfFeasible hM u‖ ^ 2 ≤ (μ Set.univ).toReal * M ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have hint_l :=
    MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (toL2OfFeasible hM u) (toL2OfFeasible hM u)
  have hint_r : Integrable (fun _ : X ↦ M ^ 2) μ := integrable_const (M ^ 2)
  have hae : ∀ᵐ x ∂μ,
      ⟪(toL2OfFeasible hM u : X → EuclideanSpace ℝ (Fin m)) x,
        (toL2OfFeasible hM u : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ ≤ M ^ 2 := by
    filter_upwards [toL2OfFeasible_coeFn_ae hM u, ae_norm_le_of_feasible hM u] with x h2 hx
    rw [h2, real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  calc
    ∫ x, ⟪(toL2OfFeasible hM u : X → EuclideanSpace ℝ (Fin m)) x,
        (toL2OfFeasible hM u : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ ∂μ
      ≤ ∫ _ : X, M ^ 2 ∂μ := integral_mono_ae hint_l hint_r hae
    _ = (μ Set.univ).toReal * M ^ 2 := by
        simp [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.Measure.real_def]

private noncomputable def wellPosedApproxSet (J : feasibleSet U μ → ℝ) (n : ℕ) :
    Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :=
  {ξ | ∃ δ : ℝ, 0 < δ ∧
    Metric.ediam ((fun u : feasibleSet U μ ↦ u.1) ''
      {u | perturbedObj J ξ u ≤ (⨅ v : feasibleSet U μ, perturbedObj J ξ v) + δ}) <
      ENNReal.ofReal (1 / ((n : ℝ) + 1))}

private theorem isOpen_wellPosedApproxSet {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) (n : ℕ) :
    IsOpen (wellPosedApproxSet J n) := by
  have : Nonempty (feasibleSet U μ) := hSA.feasibleSet_nonempty.to_subtype
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp hSA.isBounded_feasibleSet
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hC_bound : ∀ u : feasibleSet U μ, ‖u.1‖ ≤ C := fun u ↦
    (hC₀ u.1 u.2).trans (le_max_left C₀ 1)
  rw [Metric.isOpen_iff]
  rintro ξ₀ ⟨δ, hδ_pos, hδ_diam⟩
  refine ⟨δ / (4 * C), by positivity, fun ξ hξ ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hξ
  have hdiff : ∀ u : feasibleSet U μ, |perturbedObj J ξ u - perturbedObj J ξ₀ u| ≤ δ / 4 := by
    intro u
    have heq : perturbedObj J ξ u - perturbedObj J ξ₀ u = -dualityPairing (ξ - ξ₀) u.1 := by
      simp only [perturbedObj_apply, dualityPairing_sub_left]
      ring
    rw [heq, abs_neg]
    calc
      |dualityPairing (ξ - ξ₀) u.1| ≤ ‖ξ - ξ₀‖ * ‖u.1‖ := abs_dualityPairing_le (ξ - ξ₀) u.1
      _ ≤ ‖ξ - ξ₀‖ * C := mul_le_mul_of_nonneg_left (hC_bound u) (norm_nonneg _)
      _ ≤ (δ / (4 * C)) * C := mul_le_mul_of_nonneg_right hξ.le hC_pos.le
      _ = δ / 4 := by field_simp [hC_pos.ne']
  have hinf_le :
      (⨅ v : feasibleSet U μ, perturbedObj J ξ v) ≤
        (⨅ v : feasibleSet U μ, perturbedObj J ξ₀ v) + δ / 4 := by
    have hbdd : BddBelow (Set.range (perturbedObj J ξ)) := bddBelow_range_obj (hSA.perturbed ξ)
    have hle_all : ∀ v : feasibleSet U μ,
        (⨅ w : feasibleSet U μ, perturbedObj J ξ w) - δ / 4 ≤ perturbedObj J ξ₀ v := by
      intro v
      have hv1 : (⨅ w : feasibleSet U μ, perturbedObj J ξ w) ≤ perturbedObj J ξ v :=
        ciInf_le hbdd v
      have hv2 : perturbedObj J ξ v - perturbedObj J ξ₀ v ≤ δ / 4 := (abs_le.mp (hdiff v)).2
      linarith
    linarith [le_ciInf hle_all]
  refine ⟨δ / 4, by linarith, ?_⟩
  have hsub :
      {u : feasibleSet U μ |
        perturbedObj J ξ u ≤ (⨅ v : feasibleSet U μ, perturbedObj J ξ v) + δ / 4} ⊆
      {u : feasibleSet U μ |
        perturbedObj J ξ₀ u ≤ (⨅ v : feasibleSet U μ, perturbedObj J ξ₀ v) + δ} := by
    intro u hu
    have hu_diff : perturbedObj J ξ₀ u - perturbedObj J ξ u ≤ δ / 4 :=
      by linarith [(abs_le.mp (hdiff u)).1]
    change perturbedObj J ξ₀ u ≤ (⨅ v : feasibleSet U μ, perturbedObj J ξ₀ v) + δ
    change perturbedObj J ξ u ≤ (⨅ v : feasibleSet U μ, perturbedObj J ξ v) + δ / 4 at hu
    linarith
  exact (Metric.ediam_mono (Set.image_mono hsub)).trans_lt hδ_diam

private theorem dense_wellPosedApproxSet {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) (n : ℕ) :
    Dense (wellPosedApproxSet J n) := by
  have : IsFiniteMeasure μ := hSA.isFiniteMeasure
  have : Nonempty (feasibleSet U μ) := hSA.feasibleSet_nonempty.to_subtype
  rw [Metric.dense_iff]
  intro ξ₀ r hr
  set C₀ : ℝ := (μ Set.univ).toReal
  by_cases hC₀ : C₀ = 0
  · have hμ0 : μ Set.univ = 0 :=
      ((ENNReal.toReal_eq_zero_iff (μ Set.univ)).mp hC₀).resolve_right (measure_ne_top μ Set.univ)
    refine ⟨ξ₀, Metric.mem_ball_self hr, 1, one_pos, ?_⟩
    have hdiam0 :
        Metric.ediam ((fun u : feasibleSet U μ ↦ u.1) ''
          {u | perturbedObj J ξ₀ u ≤ (⨅ v : feasibleSet U μ, perturbedObj J ξ₀ v) + 1}) ≤ 0 := by
      refine Metric.ediam_le fun w₁ _ w₂ _ ↦ ?_
      have heq : w₁ = w₂ := by
        refine Lp.ext ?_
        filter_upwards [ae_iff.mpr (measure_mono_null (subset_univ _) hμ0)] with x hx
        exact absurd (mem_univ x) hx
      rw [heq, edist_self]
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact hdiam0.trans_lt hpos
  have hC₀_pos : 0 < C₀ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hC₀)
  obtain ⟨M₀, hM₀⟩ := hSA.isCompact.isBounded.exists_norm_le
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM : ∀ y ∈ U, ‖y‖ ≤ M := fun y hy ↦ (hM₀ y hy).trans (le_max_left M₀ 1)
  set lam : ℝ := r / (4 * M)
  have hlam_pos : 0 < lam := by positivity
  set eps : ℝ := 1 / (4 * ((n : ℝ) + 1))
  have heps_pos : 0 < eps := by positivity
  set eta : ℝ := eps ^ 2 / C₀
  have heta_pos : 0 < eta := by positivity
  set alpha : ℝ := lam * eta / 2
  have halpha_pos : 0 < alpha := by positivity
  set f₀ : feasibleSet U μ → ℝ := perturbedObj J ξ₀
  obtain ⟨B₀, hB₀⟩ := bddBelow_range_obj (hSA.perturbed ξ₀)
  have hf₀_bdd : ∀ u : feasibleSet U μ, B₀ ≤ f₀ u := fun u ↦ hB₀ (mem_range_self u)
  let H : feasibleSet U μ → ℝ := fun u ↦ lam * ‖toL2OfFeasible hM u‖ ^ 2 - f₀ u
  have hH_ne : (Set.range H).Nonempty := ⟨H (Classical.arbitrary _), mem_range_self _⟩
  have hH_bdd : BddAbove (Set.range H) := by
    refine ⟨lam * (C₀ * M ^ 2) - B₀, ?_⟩
    rintro _ ⟨u, rfl⟩
    have h1 := mul_le_mul_of_nonneg_left (norm_sq_toL2OfFeasible_le hM u) hlam_pos.le
    have h2 := hf₀_bdd u
    dsimp only [H]
    linarith
  set R : ℝ := sSup (Set.range H)
  obtain ⟨_, ⟨w₀, rfl⟩, hw₀_lt⟩ := (lt_csSup_iff hH_bdd hH_ne).mp (sub_lt_self R halpha_pos)
  have hH_max : ∀ u : feasibleSet U μ, H u < H w₀ + alpha := fun u ↦
    lt_of_le_of_lt (le_csSup hH_bdd (mem_range_self u)) (by linarith)
  set zeta : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ := (2 * lam) • toLinfOfFeasible hM w₀
  set ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ := ξ₀ + zeta
  have hξ_ball : ξ ∈ Metric.ball ξ₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : ξ - ξ₀ = zeta := by simp [ξ]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      2 * lam * ‖toLinfOfFeasible hM w₀‖
        ≤ 2 * lam * M :=
          mul_le_mul_of_nonneg_left (norm_toLinfOfFeasible_le hM_pos.le hM w₀) (by positivity)
      _ = r / 2 := by
          dsimp only [lam]
          field_simp [hM_pos.ne']
          ring
      _ < r := by linarith
  have hid : ∀ u : feasibleSet U μ,
      perturbedObj J ξ u - perturbedObj J ξ w₀ =
        (H w₀ - H u) + lam * ‖toL2OfFeasible hM u - toL2OfFeasible hM w₀‖ ^ 2 := by
    intro u
    have hp_u : perturbedObj J ξ u =
        f₀ u - (2 * lam) * ⟪toL2OfFeasible hM w₀, toL2OfFeasible hM u⟫_ℝ := by
      change J u - dualityPairing (ξ₀ + (2 * lam) • toLinfOfFeasible hM w₀) u.1 = _
      rw [dualityPairing_add_left, dualityPairing_smul_left, dualityPairing_toLinfOfFeasible]
      dsimp only [f₀, perturbedObj_apply]
      ring
    have hp_w : perturbedObj J ξ w₀ =
        f₀ w₀ - (2 * lam) * ‖toL2OfFeasible hM w₀‖ ^ 2 := by
      change J w₀ - dualityPairing (ξ₀ + (2 * lam) • toLinfOfFeasible hM w₀) w₀.1 = _
      rw [dualityPairing_add_left, dualityPairing_smul_left, dualityPairing_toLinfOfFeasible,
        real_inner_self_eq_norm_sq]
      dsimp only [f₀, perturbedObj_apply]
      ring
    rw [hp_u, hp_w, norm_sub_sq_real, real_inner_comm]
    dsimp only [H]
    ring
  have hξ_approx : ξ ∈ wellPosedApproxSet J n := by
    refine ⟨alpha, halpha_pos, ?_⟩
    have hbdd_ξ : BddBelow (Set.range (perturbedObj J ξ)) := bddBelow_range_obj (hSA.perturbed ξ)
    have hdist_w₀ : ∀ u : feasibleSet U μ,
        perturbedObj J ξ u ≤ (⨅ v : feasibleSet U μ, perturbedObj J ξ v) + alpha →
        ‖u.1 - w₀.1‖ ≤ eps := by
      intro u hu_slice
      have hinf_le : (⨅ v : feasibleSet U μ, perturbedObj J ξ v) ≤ perturbedObj J ξ w₀ :=
        ciInf_le hbdd_ξ w₀
      have hdiff_le : perturbedObj J ξ u - perturbedObj J ξ w₀ ≤ alpha := by linarith
      rw [hid u] at hdiff_le
      have hH_u := hH_max u
      have hl2_lt : lam * ‖toL2OfFeasible hM u - toL2OfFeasible hM w₀‖ ^ 2 < lam * eta := by
        dsimp only [alpha] at hdiff_le hH_u ⊢
        linarith
      have hl2_sq : ‖toL2OfFeasible hM u - toL2OfFeasible hM w₀‖ ^ 2 ≤ eta :=
        (mul_lt_mul_iff_right₀ hlam_pos).mp hl2_lt |>.le
      have hprod_sq :
          (Real.sqrt C₀ * ‖toL2OfFeasible hM u - toL2OfFeasible hM w₀‖) ^ 2 ≤ eps ^ 2 := by
        calc
          (Real.sqrt C₀ * ‖toL2OfFeasible hM u - toL2OfFeasible hM w₀‖) ^ 2
            = (Real.sqrt C₀) ^ 2 * ‖toL2OfFeasible hM u - toL2OfFeasible hM w₀‖ ^ 2 := by ring
          _ = C₀ * ‖toL2OfFeasible hM u - toL2OfFeasible hM w₀‖ ^ 2 := by
                rw [Real.sq_sqrt hC₀_pos.le]
          _ ≤ C₀ * eta := mul_le_mul_of_nonneg_left hl2_sq hC₀_pos.le
          _ = eps ^ 2 := by
                dsimp only [eta]
                field_simp [hC₀]
      have hprod_le :
          Real.sqrt C₀ * ‖toL2OfFeasible hM u - toL2OfFeasible hM w₀‖ ≤ eps :=
        le_of_sq_le_sq hprod_sq heps_pos.le
      exact (norm_sub_le_sqrt_measure_mul_norm_toL2 hM u w₀).trans hprod_le
    have hediam_le :
        Metric.ediam ((fun u : feasibleSet U μ ↦ u.1) ''
          {u | perturbedObj J ξ u ≤ (⨅ v : feasibleSet U μ, perturbedObj J ξ v) + alpha}) ≤
          ENNReal.ofReal (2 * eps) := by
      refine Metric.ediam_le_of_forall_dist_le ?_
      rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
      calc
        dist u₁.1 u₂.1 = ‖u₁.1 - u₂.1‖ := dist_eq_norm u₁.1 u₂.1
        _ ≤ ‖u₁.1 - w₀.1‖ + ‖w₀.1 - u₂.1‖ := norm_sub_le_norm_sub_add_norm_sub u₁.1 w₀.1 u₂.1
        _ = ‖u₁.1 - w₀.1‖ + ‖u₂.1 - w₀.1‖ := by rw [norm_sub_rev w₀.1 u₂.1]
        _ ≤ eps + eps := add_le_add (hdist_w₀ u₁ hu₁) (hdist_w₀ u₂ hu₂)
        _ = 2 * eps := by ring
    have hlt_eps : 2 * eps < 1 / ((n : ℝ) + 1) := by
      dsimp only [eps]
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith [show 2 * (1 / (4 * ((n : ℝ) + 1))) = (1 / ((n : ℝ) + 1)) / 2 by field_simp; ring]
    exact hediam_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_eps)
  exact ⟨ξ, hξ_ball, hξ_approx⟩

private theorem isWellPosed_perturbedObj_of_mem_iInter {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) {ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    (hξ : ξ ∈ ⋂ n : ℕ, wellPosedApproxSet J n) :
    IsWellPosed (perturbedObj J ξ) := by
  have : Nonempty (feasibleSet U μ) := hSA.feasibleSet_nonempty.to_subtype
  obtain ⟨uStar, huStar⟩ := exists_globalMinimizer_perturbed hSA ξ
  have hbdd : BddBelow (Set.range (perturbedObj J ξ)) := bddBelow_range_obj (hSA.perturbed ξ)
  have hinf_eq : (⨅ v : feasibleSet U μ, perturbedObj J ξ v) = perturbedObj J ξ uStar :=
    le_antisymm (ciInf_le hbdd uStar) (le_ciInf huStar)
  refine ⟨uStar, huStar, fun uSeq hlim ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨δ, hδ_pos, hδ_diam⟩ := mem_iInter.mp hξ n
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right (perturbedObj J ξ uStar) hδ_pos)))
  refine ⟨N, fun k hk ↦ ?_⟩
  have huStar_mem :
      uStar.1 ∈ (fun u : feasibleSet U μ ↦ u.1) ''
        {u | perturbedObj J ξ u ≤ (⨅ v : feasibleSet U μ, perturbedObj J ξ v) + δ} :=
    ⟨uStar, by change perturbedObj J ξ uStar ≤ _; rw [hinf_eq]; linarith, rfl⟩
  have huk_mem :
      (uSeq k).1 ∈ (fun u : feasibleSet U μ ↦ u.1) ''
        {u | perturbedObj J ξ u ≤ (⨅ v : feasibleSet U μ, perturbedObj J ξ v) + δ} :=
    ⟨uSeq k, by change perturbedObj J ξ (uSeq k) ≤ _; rw [hinf_eq]; exact (hN k hk).le, rfl⟩
  have hed : edist (uSeq k).1 uStar.1 < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    (Metric.edist_le_ediam_of_mem huk_mem huStar_mem).trans_lt hδ_diam
  rw [edist_dist] at hed
  have hdist_lt : dist (uSeq k).1 uStar.1 < 1 / ((n : ℝ) + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed
  exact hdist_lt.trans hn

end StegallHelpers

section StegallResults

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

/-- **Theorem `Stegallvp`**: under `StandingAssumption U μ J`, the set of linear perturbations
$\xi \in L^\infty(X)^m$ for which the linearly perturbed problem
$\min_{u \in \mathcal U} \{\mathcal J(u) - \langle \xi, u \rangle\}$ is Tikhonov well-posed
is generic in $L^\infty(X)^m$. -/
theorem isGenericSet_isWellPosed_perturbedObj {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) :
    IsGenericSet
      {ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ | IsWellPosed (perturbedObj J ξ)} :=
  ⟨⋂ n : ℕ, wellPosedApproxSet J n,
    ⟨wellPosedApproxSet J, isOpen_wellPosedApproxSet hSA, dense_wellPosedApproxSet hSA, rfl⟩,
    fun _ hξ ↦ isWellPosed_perturbedObj_of_mem_iInter hSA hξ⟩

/-- Direct residual-filter formulation of **Theorem `Stegallvp`**: the set of well-posed linear
perturbations belongs to `residual (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)`. -/
theorem mem_residual_isWellPosed_perturbedObj {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) :
    {ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ | IsWellPosed (perturbedObj J ξ)} ∈
      residual (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :=
  (isGenericSet_isWellPosed_perturbedObj hSA).mem_residual

/-- **Theorem `bbg`**: under `StandingAssumption U μ J`, the set of linear perturbations
$\xi \in L^\infty(X)^m$ for which $\mathcal J - \xi$ admits a bang-bang strict global minimizer
is generic in $L^\infty(X)^m$. -/
theorem isGenericSet_exists_isBangBang_isStrictGlobalMinimizer {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) :
    IsGenericSet
      {ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ |
        ∃ uStar : feasibleSet U μ,
          IsBangBang U μ uStar.1 ∧ IsStrictGlobalMinimizer (perturbedObj J ξ) uStar} :=
  (isGenericSet_isWellPosed_perturbedObj hSA).mono fun ξ hξ ↦
    (hSA.perturbed ξ).isWellPosed_iff.mp hξ

/-- Direct residual-filter formulation of **Theorem `bbg`**: the set of linear perturbations
$\xi \in L^\infty(X)^m$ for which $\mathcal J - \xi$ admits a bang-bang strict global minimizer
belongs to `residual (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)`. -/
theorem mem_residual_exists_isBangBang_isStrictGlobalMinimizer {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) :
    {ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ |
      ∃ uStar : feasibleSet U μ,
        IsBangBang U μ uStar.1 ∧ IsStrictGlobalMinimizer (perturbedObj J ξ) uStar} ∈
      residual (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :=
  (isGenericSet_exists_isBangBang_isStrictGlobalMinimizer hSA).mem_residual

/-- **Corollary `bbSteg`**: under `StandingAssumption U μ J`, for every $\varepsilon > 0$ there
exists $\xi \in L^\infty(X)^m$ with $\|\xi\|_{L^\infty} \le \varepsilon$ such that
$\mathcal J - \xi$ possesses a bang-bang strict global minimizer. -/
theorem exists_norm_le_and_isBangBang_isStrictGlobalMinimizer {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) :
    ∀ ε : ℝ, 0 < ε →
      ∃ ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ, ‖ξ‖ ≤ ε ∧
        ∃ uStar : feasibleSet U μ,
          IsBangBang U μ uStar.1 ∧ IsStrictGlobalMinimizer (perturbedObj J ξ) uStar := by
  intro ε hε
  obtain ⟨ξ, hξ_ball, hξ_mem⟩ :=
    Metric.dense_iff.mp (isGenericSet_exists_isBangBang_isStrictGlobalMinimizer hSA).dense 0 ε hε
  rw [Metric.mem_ball, dist_zero_right] at hξ_ball
  exact ⟨ξ, hξ_ball.le, hξ_mem⟩

end StegallResults

end Papers.arxiv_2307_05418
