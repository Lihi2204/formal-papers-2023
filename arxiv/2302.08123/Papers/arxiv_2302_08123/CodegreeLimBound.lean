module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "On the Limit of the
   Positive $\ell$-Degree Turán Problem", arXiv:2302.08123, https://arxiv.org/abs/2302.08123v2,
   DOI: https://doi.org/10.37236/11912. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08123.KruskalKatonaBound
public import Papers.arxiv_2302_08123.RootedHypergraphon
public import Papers.arxiv_2302_08123.StepHypergraphonCodegree

import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Semicontinuity of Minimum Positive `ℓ`-Degree Under Hypergraphon Limits

Formalizes Lemma 6 (`\label{lm:CodegLim}`) and its Section 5 minimum `ℓ`-degree counterpart
from Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem* (`arXiv:2302.08123`):

1. **Polynomial rooted-density expectation (`integral_poly_hypergraphonSubDegree`)**:
   for every polynomial `p(t) = ∑ a_i t^i` and `k`-hypergraphon `U`,
   `∫ p(deg_U(x)) dx = ∑ a_i t(⟦Edge_{k,ℓ}^i⟧, U)`, which is continuous under `TendstoGraphs`.
2. **Lemma 6 (`lemma_codeg_lim`, `\label{lm:CodegLim}`)**:
   if `(G_m)_{m ≥ 0}` converges to `W` with `|V(G_m)| → ∞`, then
   `δ_ℓ^+(W) ≥ limsup_{m → ∞} δ_ℓ^+(G_m) / (|V(G_m)| - ℓ).choose (k - ℓ)`.
3. **Section 5 counterpart (`lemma_min_codeg_lim`)**:
   under the same hypotheses,
   `δ_ℓ(W) ≥ limsup_{m → ∞} δ_ℓ(G_m) / (|V(G_m)| - ℓ).choose (k - ℓ)`.

## Main declarations

* `Papers.arxiv_2302_08123.lemma_codeg_lim`
* `Papers.arxiv_2302_08123.lemma_min_codeg_lim`

## Source correspondence

* `LimitPositiveCodegreeDensity.tex` (`arXiv:2302.08123`):
  - Section 3 & Section 4 (lines 421–426, 532–597), Lemma 6, eqs. (14), (20)–(23).
  - Section 5 (lines 645–656): `lemma_min_codeg_lim`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set TauCeti TauCeti.UniformHypergraph UniformHypergraphon
open scoped ENNReal Topology

namespace Papers.arxiv_2302_08123

section PolynomialMoments

/-- For every `0 ≤ ℓ < k`, polynomial `p : ℝ[X]`, and `k`-hypergraphon `U`,
`∫ p(deg_U(x)) dx = ∑_{i ≤ deg p} p.coeff i · t(⟦Edge_{k,ℓ}^i⟧, U)`. -/
lemma integral_poly_hypergraphonSubDegree {k ℓ : ℕ} (hℓk : ℓ < k) (p : Polynomial ℝ)
    (U : Hypergraphon k) :
    (∫ x, p.eval (hypergraphonSubDegree k ℓ U x) ∂rootCubeMeasure ℓ) =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i * U.homDensity (unlabel (rootedPow (edgeLabelled k ℓ hℓk.le) i)) := by
  have h_eq : ∀ x : BoundedSubIdx (Fin ℓ) ℓ → ℝ,
      p.eval (hypergraphonSubDegree k ℓ U x) =
        ∑ i ∈ Finset.range (p.natDegree + 1),
          p.coeff i * rootedHomDensity (rootedPow (edgeLabelled k ℓ hℓk.le) i) U x := by
    intro x
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rootedHomDensity_rootedPow hℓk, rootedHomDensity_edgeLabelled hℓk]
  simp_rw [h_eq]
  have hint : ∀ i ∈ Finset.range (p.natDegree + 1),
      Integrable (fun x : BoundedSubIdx (Fin ℓ) ℓ → ℝ ↦
        p.coeff i * rootedHomDensity (rootedPow (edgeLabelled k ℓ hℓk.le) i) U x)
        (rootCubeMeasure ℓ) := fun i _ ↦
    (Integrable.of_bound
      (measurable_rootedHomDensity (rootedPow (edgeLabelled k ℓ hℓk.le) i) U).aestronglyMeasurable
      1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (rootedHomDensity_nonneg _ U x)]
        exact rootedHomDensity_le_one _ U x)).const_mul (p.coeff i)
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, ← homDensity_unlabel hℓk]

/-- If `G m` converges to `W` with `n m → ∞`, then for every polynomial `p : ℝ[X]`,
`∫ p(deg_{W^{G_m}}(x)) dx → ∫ p(deg_W(x)) dx`. -/
lemma tendsto_integral_poly_toHypergraphon {k ℓ : ℕ} (hℓk : ℓ < k)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {G : ∀ m, UniformHypergraph k (Fin (n m))} {W : Hypergraphon k}
    (hconv : TendstoGraphs G W) (p : Polynomial ℝ) :
    Tendsto
      (fun m ↦ ∫ x, p.eval (hypergraphonSubDegree k ℓ (toHypergraphon (G m)) x) ∂rootCubeMeasure ℓ)
      atTop
      (𝓝 (∫ x, p.eval (hypergraphonSubDegree k ℓ W x) ∂rootCubeMeasure ℓ)) := by
  simp_rw [integral_poly_hypergraphonSubDegree hℓk p]
  refine tendsto_finsetSum _ fun i _ ↦ Tendsto.const_mul (p.coeff i) ?_
  let F_i := unlabel (rootedPow (edgeLabelled k ℓ hℓk.le) i)
  have hlim : Tendsto (fun m ↦ (F_i.homDensity (G m) : ℝ)) atTop (𝓝 (W.homDensity F_i)) :=
    hconv _ F_i
  refine Tendsto.congr' ?_ hlim
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with m hm
  exact (homDensity_toHypergraphon hm (G m) F_i).symm

end PolynomialMoments

section PenaltyApproximation

/-- Piecewise-linear penalty function `L(t)` on `ℝ` (`Figure 1` of Pikhurko): takes value `β`
at `t = 0` and on `[δ - ε/2, ∞)`, and `1 + β` on `[ε, δ - ε]`. -/
noncomputable def penaltyPiecewise (ε δ β t : ℝ) : ℝ :=
  β + min (max 0 (min 1 (t / ε))) (max 0 (min 1 ((δ - ε / 2 - t) / (ε / 2))))

lemma continuous_penaltyPiecewise (ε δ β : ℝ) : Continuous (penaltyPiecewise ε δ β) := by
  change Continuous (fun t ↦ penaltyPiecewise ε δ β t)
  dsimp only [penaltyPiecewise]
  fun_prop

lemma penaltyPiecewise_zero (ε δ β : ℝ) :
    penaltyPiecewise ε δ β 0 = β := by
  dsimp only [penaltyPiecewise]
  simp [zero_div]

lemma penaltyPiecewise_eq_one_add {ε δ β t : ℝ} (hε : 0 < ε) (ht1 : ε ≤ t) (ht2 : t ≤ δ - ε) :
    penaltyPiecewise ε δ β t = 1 + β := by
  dsimp only [penaltyPiecewise]
  have h1 : 1 ≤ t / ε := (one_le_div hε).mpr ht1
  have h2 : 1 ≤ (δ - ε / 2 - t) / (ε / 2) := by
    rw [one_le_div (half_pos hε)]
    linarith
  have hm1 : max (0 : ℝ) (min 1 (t / ε)) = 1 := by
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hm2 : max (0 : ℝ) (min 1 ((δ - ε / 2 - t) / (ε / 2))) = 1 := by
    rw [min_eq_left h2, max_eq_right zero_le_one]
  rw [hm1, hm2, min_self]
  ring

lemma penaltyPiecewise_eq_beta_of_ge {ε δ β t : ℝ} (hε : 0 < ε) (ht : δ - ε / 2 ≤ t) :
    penaltyPiecewise ε δ β t = β := by
  dsimp only [penaltyPiecewise]
  have h2 : (δ - ε / 2 - t) / (ε / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hε).le
  have hm2 : max (0 : ℝ) (min 1 ((δ - ε / 2 - t) / (ε / 2))) = 0 := by
    rw [min_eq_right (h2.trans zero_le_one), max_eq_left h2]
  have hm1 : 0 ≤ max (0 : ℝ) (min 1 (t / ε)) := le_max_left _ _
  rw [hm2, min_eq_right hm1, add_zero]

lemma penaltyPiecewise_mem_Icc (ε δ β t : ℝ) :
    penaltyPiecewise ε δ β t ∈ Set.Icc β (1 + β) := by
  dsimp only [penaltyPiecewise]
  have hm1_nonneg : 0 ≤ max (0 : ℝ) (min 1 (t / ε)) := le_max_left _ _
  have hm2_nonneg : 0 ≤ max (0 : ℝ) (min 1 ((δ - ε / 2 - t) / (ε / 2))) := le_max_left _ _
  have hm1_le : max (0 : ℝ) (min 1 (t / ε)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hmin_nonneg : 0 ≤ min (max (0 : ℝ) (min 1 (t / ε)))
      (max (0 : ℝ) (min 1 ((δ - ε / 2 - t) / (ε / 2)))) := le_min hm1_nonneg hm2_nonneg
  have hmin_le : min (max (0 : ℝ) (min 1 (t / ε)))
      (max (0 : ℝ) (min 1 ((δ - ε / 2 - t) / (ε / 2)))) ≤ 1 := (min_le_left _ _).trans hm1_le
  exact ⟨by linarith, by linarith⟩

/-- One-sided piecewise-linear penalty function for Section 5 (`lemma_min_codeg_lim`):
takes value `1 + β` on `(-∞, δ - ε]` and `β` on `[δ - ε/2, ∞)`. -/
noncomputable def penaltyDownPiecewise (ε δ β t : ℝ) : ℝ :=
  β + max 0 (min 1 ((δ - ε / 2 - t) / (ε / 2)))

lemma continuous_penaltyDownPiecewise (ε δ β : ℝ) : Continuous (penaltyDownPiecewise ε δ β) := by
  change Continuous (fun t ↦ penaltyDownPiecewise ε δ β t)
  dsimp only [penaltyDownPiecewise]
  fun_prop

lemma penaltyDownPiecewise_eq_one_add {ε δ β t : ℝ} (hε : 0 < ε) (ht : t ≤ δ - ε) :
    penaltyDownPiecewise ε δ β t = 1 + β := by
  dsimp only [penaltyDownPiecewise]
  have h2 : 1 ≤ (δ - ε / 2 - t) / (ε / 2) := by
    rw [one_le_div (half_pos hε)]
    linarith
  rw [min_eq_left h2, max_eq_right zero_le_one]
  ring

lemma penaltyDownPiecewise_eq_beta_of_ge {ε δ β t : ℝ} (hε : 0 < ε) (ht : δ - ε / 2 ≤ t) :
    penaltyDownPiecewise ε δ β t = β := by
  dsimp only [penaltyDownPiecewise]
  have h2 : (δ - ε / 2 - t) / (ε / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hε).le
  rw [min_eq_right (h2.trans zero_le_one), max_eq_left h2, add_zero]

lemma penaltyDownPiecewise_mem_Icc (ε δ β t : ℝ) :
    penaltyDownPiecewise ε δ β t ∈ Set.Icc β (1 + β) := by
  dsimp only [penaltyDownPiecewise]
  refine ⟨by linarith [le_max_left (0 : ℝ) (min 1 ((δ - ε / 2 - t) / (ε / 2)))],
    by linarith [max_le zero_le_one (min_le_left (1 : ℝ) ((δ - ε / 2 - t) / (ε / 2)))]⟩

/-- Uniform polynomial approximation of any continuous `f : ℝ → ℝ` on `[0, 1]`. -/
lemma exists_poly_approx_on_Icc {f : ℝ → ℝ} (hf : Continuous f) {β : ℝ} (hβ : 0 < β) :
    ∃ p : Polynomial ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval t - f t| ≤ β := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn β hβ
  exact ⟨p, fun t ht ↦ (hp t ht).le⟩

end PenaltyApproximation

section CodegLimProofs

private lemma one_sub_mul_le_pow_real' {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    push_cast
    nlinarith

private lemma choose_factorial_div_pow_ge {k ℓ N : ℕ} (hℓk : ℓ ≤ k) (hkN : k ≤ N) :
    1 - ((k : ℝ) ^ 2) / (N : ℝ) ≤
      (((N - ℓ).choose (k - ℓ) : ℕ) : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ) / ((N : ℝ) ^ (k - ℓ)) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hdesc : ((N - ℓ).choose (k - ℓ)) * (k - ℓ).factorial = (N - ℓ).descFactorial (k - ℓ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  rw [← Nat.cast_mul, hdesc]
  have hprod : (((N - ℓ).descFactorial (k - ℓ) : ℕ) : ℝ) =
      ∏ j ∈ Finset.range (k - ℓ), ((N - ℓ - j : ℕ) : ℝ) := by
    induction (k - ℓ) with
    | zero => simp
    | succ m ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih, mul_comm]
  have hpowN : (N : ℝ) ^ (k - ℓ) = ∏ _j ∈ Finset.range (k - ℓ), (N : ℝ) := by simp
  rw [hprod, hpowN, ← Finset.prod_div_distrib]
  have hfac_ge : ∀ j ∈ Finset.range (k - ℓ),
      1 - (k : ℝ) / (N : ℝ) ≤ ((N - ℓ - j : ℕ) : ℝ) / (N : ℝ) := by
    intro j hj
    have hj_lt : j < k - ℓ := Finset.mem_range.mp hj
    have hsub : ((N - ℓ - j : ℕ) : ℝ) = (N : ℝ) - ((ℓ + j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add]
      ring
    rw [hsub, sub_div, div_self hN_pos.ne']
    have hj_le : ((ℓ + j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show ℓ + j ≤ k by omega)
    have h1 := div_le_div_of_nonneg_right hj_le hN_pos.le
    linarith
  have hprod_ge : (1 - (k : ℝ) / (N : ℝ)) ^ (k - ℓ) ≤
      ∏ j ∈ Finset.range (k - ℓ), ((N - ℓ - j : ℕ) : ℝ) / (N : ℝ) := by
    have hpow1 : (1 - (k : ℝ) / (N : ℝ)) ^ (k - ℓ) =
        ∏ _j ∈ Finset.range (k - ℓ), (1 - (k : ℝ) / (N : ℝ)) := by simp
    rw [hpow1]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr ((div_le_one hN_pos).mpr
      (Nat.cast_le.mpr hkN))) hfac_ge
  have hbern := one_sub_mul_le_pow_real' ((div_le_one hN_pos).mpr
    (Nat.cast_le.mpr hkN)) (k - ℓ)
  have hkl_le : ((k - ℓ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show k - ℓ ≤ k by omega)
  have hmul_le : ((k - ℓ : ℕ) : ℝ) * ((k : ℝ) / (N : ℝ)) ≤ (k : ℝ) ^ 2 / (N : ℝ) := by
    calc ((k - ℓ : ℕ) : ℝ) * ((k : ℝ) / (N : ℝ))
        ≤ (k : ℝ) * ((k : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hkl_le (by positivity)
      _ = (k : ℝ) ^ 2 / (N : ℝ) := by ring
  linarith

private lemma posDegRootSet_ne_zero_of_limsup_pos {k ℓ : ℕ} (hℓk : ℓ < k)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {G : ∀ m, UniformHypergraph k (Fin (n m))} {W : Hypergraphon k}
    (hconv : TendstoGraphs G W)
    (hlim_pos : 0 < Filter.limsup
      (fun m : ℕ ↦ (minPosCodegree ℓ (G m) : ℝ) / ((n m - ℓ).choose (k - ℓ) : ℝ)) atTop) :
    rootCubeMeasure ℓ (posDegRootSet k ℓ W) ≠ 0 := by
  let ratio : ℕ → ℝ := fun m ↦ (minPosCodegree ℓ (G m) : ℝ) / ((n m - ℓ).choose (k - ℓ) : ℝ)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop ratio :=
    ⟨0, fun a ha ↦ by
      rcases (eventually_map.mp ha).exists with ⟨m, hm⟩
      exact (by dsimp only [ratio]; positivity : (0 : ℝ) ≤ ratio m).trans hm⟩
  let δ₀ : ℝ := Filter.limsup ratio atTop / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hlim_pos
  have hfreq := frequently_lt_of_lt_limsup hcobdd (show δ₀ < Filter.limsup ratio atTop by
    dsimp only [δ₀]; linarith)
  let F₀ := unlabel (edgeLabelled k ℓ hℓk.le)
  let c₀ : ℝ := (δ₀ / 2) ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) / ((k.factorial : ℕ) : ℝ)
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    have hfac : (0 : ℝ) < ((k.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact div_pos (Real.rpow_pos_of_pos (half_pos hδ₀_pos) _) hfac
  -- Show `W.homDensity F₀ ≥ c₀ > 0` by finding large `m` with `F₀.homDensity (G m) ≥ c₀`
  have hW_F₀_ge : c₀ ≤ W.homDensity F₀ := by
    refine ge_of_tendsto_of_frequently (hconv _ F₀) ?_
    rw [Filter.tendsto_atTop_atTop] at hn
    rw [frequently_atTop]
    intro M₀
    obtain ⟨M₁, hM₁⟩ := hn (k + 1)
    obtain ⟨M₂, hM₂⟩ := hn (Nat.ceil ((k : ℝ) ^ 2 / (1 / 2)) + 1)
    obtain ⟨m, hm_ge, hm_gt⟩ := frequently_atTop.mp hfreq (max M₀ (max M₁ M₂))
    refine ⟨m, le_trans (le_max_left _ _) hm_ge, ?_⟩
    have hn_k : k + 1 ≤ n m := hM₁ m ((le_max_left _ _).trans ((le_max_right _ _).trans hm_ge))
    have hn_N : Nat.ceil ((k : ℝ) ^ 2 / (1 / 2)) + 1 ≤ n m :=
      hM₂ m ((le_max_right _ _).trans ((le_max_right _ _).trans hm_ge))
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast (show 0 < n m by omega)
    have hch_pos : (0 : ℝ) < (((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hmin_gt : δ₀ * (((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ) < (minPosCodegree ℓ (G m) : ℝ) := by
      dsimp only [ratio] at hm_gt
      exact (lt_div_iff₀ hch_pos).mp hm_gt
    have hmin_pos : 0 < minPosCodegree ℓ (G m) := Nat.cast_pos.mp
      (lt_trans (mul_pos hδ₀_pos hch_pos) hmin_gt)
    have hG_ne : (G m).edges.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hG0 : G m = UniformHypergraph.empty k (Fin (n m)) := by
        ext e; simp [hemp]
      rw [hG0, minPosCodegree_empty] at hmin_pos
      exact Nat.lt_irrefl 0 hmin_pos
    have hfac_kl_pos : (0 : ℝ) < (((k - ℓ).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k - ℓ)
    have hpow_kl_pos : (0 : ℝ) < (n m : ℝ) ^ (k - ℓ) := pow_pos hn_pos _
    have hratio_ge_half : 1 / 2 ≤
        (((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ) /
          ((n m : ℝ) ^ (k - ℓ)) := by
      have hb := choose_factorial_div_pow_ge (k := k) (ℓ := ℓ) (N := n m) hℓk.le (by omega)
      have hceil : (k : ℝ) ^ 2 / (1 / 2) ≤ (n m : ℝ) := by
        have h1 : ((Nat.ceil ((k : ℝ) ^ 2 / (1 / 2)) : ℕ) : ℝ) ≤ (n m : ℝ) := by
          exact_mod_cast (show Nat.ceil ((k : ℝ) ^ 2 / (1 / 2)) ≤ n m by omega)
        exact (Nat.le_ceil _).trans h1
      have hdiv_le : (k : ℝ) ^ 2 / (n m : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hn_pos]
        have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 / 2)).mp hceil
        linarith
      linarith
    have hdeg_kk : (δ₀ / 2) * ((n m : ℝ) ^ (k - ℓ)) / (((k - ℓ).factorial : ℕ) : ℝ) ≤
        (minPosCodegree ℓ (G m) : ℝ) := by
      rw [div_le_iff₀ hfac_kl_pos]
      calc (δ₀ / 2) * ((n m : ℝ) ^ (k - ℓ))
          = δ₀ * ((1 / 2) * ((n m : ℝ) ^ (k - ℓ))) := by ring
        _ ≤ δ₀ * ((((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hδ₀_pos.le
            have h1 := (le_div_iff₀ hpow_kl_pos).mp hratio_ge_half
            linarith
        _ = (δ₀ * (((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ)) * (((k - ℓ).factorial : ℕ) : ℝ) := by ring
        _ ≤ (minPosCodegree ℓ (G m) : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hmin_gt.le hfac_kl_pos.le
    have hkk := lemma_kk hℓk (by positivity : 0 ≤ δ₀ / 2) (G m) (Finset.Nonempty.card_pos hG_ne)
      (by simpa using hdeg_kk)
    simp only [Fintype.card_fin] at hkk
    -- Lower bound `F₀.homCount (G m)` by `#(G m).edges`
    let numU := (edgeLabelled k ℓ hℓk.le).numUnlabelled
    have hnumU : ℓ + numU = k := Nat.add_sub_of_le hℓk.le
    have hhom_ge : #(G m).edges ≤ F₀.homCount (G m) := by
      rw [homCount_def]
      -- Map each `e ∈ (G m).edges` to an injective homomorphism
      -- `Fin (ℓ + numU) → Fin (n m)` onto `e`
      let toHom (e : (G m).edges) : Fin (ℓ + numU) → Fin (n m) :=
        fun i ↦ ((Fintype.equivFinOfCardEq ((Fintype.card_coe e.1).trans
          ((G m).edge_card e.1 e.2 |>.trans hnumU.symm))).symm i).1
      refine (Finset.card_attach (s := (G m).edges)).symm.trans_le ?_
      refine Finset.card_le_card_of_injOn toHom (fun e _ ↦ ?_) (fun e₁ _ e₂ _ hEq ↦ ?_)
      · refine Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isHom_iff.mpr fun edge hedge ↦ ?_⟩)
        have hedge_univ : edge = Finset.univ := Finset.mem_singleton.mp hedge
        subst hedge_univ
        have himg : Finset.univ.image (toHom e) = e.1 := by
          ext v
          simp only [toHom, Finset.mem_image, Finset.mem_univ, true_and]
          let eqE := (Fintype.equivFinOfCardEq ((Fintype.card_coe e.1).trans
            ((G m).edge_card e.1 e.2 |>.trans hnumU.symm))).symm
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eqE i).2, fun hv ↦ ⟨eqE.symm ⟨v, hv⟩, by simp [eqE]⟩⟩
        change Finset.univ.image (toHom e) ∈ (G m).edges
        rw [himg]
        exact e.2
      · have himg₁ : Finset.univ.image (toHom e₁) = e₁.1 := by
          ext v; simp only [toHom, Finset.mem_image, Finset.mem_univ, true_and]
          let eqE := (Fintype.equivFinOfCardEq ((Fintype.card_coe e₁.1).trans
            ((G m).edge_card e₁.1 e₁.2 |>.trans hnumU.symm))).symm
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eqE i).2, fun hv ↦ ⟨eqE.symm ⟨v, hv⟩, by simp [eqE]⟩⟩
        have himg₂ : Finset.univ.image (toHom e₂) = e₂.1 := by
          ext v; simp only [toHom, Finset.mem_image, Finset.mem_univ, true_and]
          let eqE := (Fintype.equivFinOfCardEq ((Fintype.card_coe e₂.1).trans
            ((G m).edge_card e₂.1 e₂.2 |>.trans hnumU.symm))).symm
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eqE i).2, fun hv ↦ ⟨eqE.symm ⟨v, hv⟩, by simp [eqE]⟩⟩
        exact Subtype.ext (by rw [← himg₁, ← himg₂, hEq])
    rw [homDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_natCast]
    simp only [Fintype.card_fin]
    change c₀ ≤ ((F₀.homCount (G m) : ℝ)) / ((n m : ℝ) ^ (ℓ + numU))
    have hpow_eq : ((n m : ℝ) ^ (ℓ + numU)) = (n m : ℝ) ^ k := congrArg ((n m : ℝ) ^ ·) hnumU
    rw [hpow_eq]
    have hpow_k_pos : (0 : ℝ) < (n m : ℝ) ^ k := pow_pos hn_pos k
    rw [le_div_iff₀ hpow_k_pos]
    calc c₀ * (n m : ℝ) ^ k
        = (δ₀ / 2) ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) * (n m : ℝ) ^ k / ((k.factorial : ℕ) : ℝ) := by
          dsimp only [c₀]; ring
      _ ≤ (#(G m).edges : ℝ) := hkk
      _ ≤ (F₀.homCount (G m) : ℝ) := by exact_mod_cast hhom_ge
  -- Now deduce `rootCubeMeasure ℓ (posDegRootSet k ℓ W) ≠ 0`
  intro hzero
  have hae0 : hypergraphonSubDegree k ℓ W =ᵐ[rootCubeMeasure ℓ] 0 := by
    filter_upwards [ae_iff.mpr (by
      have heq : {x | ¬ (hypergraphonSubDegree k ℓ W x = 0)} = posDegRootSet k ℓ W := by
        ext x
        rw [mem_posDegRootSet_iff]
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun h ↦ lt_of_le_of_ne (hypergraphonSubDegree_nonneg k ℓ W x) (Ne.symm h),
          fun h ↦ h.ne'⟩
      rw [heq]; exact hzero)] with x hx
    exact hx
  have hint0 : (∫ x, hypergraphonSubDegree k ℓ W x ∂rootCubeMeasure ℓ) = 0 := by
    rw [integral_congr_ae hae0]; simp
  have hF₀_eq : W.homDensity F₀ = ∫ x, hypergraphonSubDegree k ℓ W x ∂rootCubeMeasure ℓ := by
    rw [homDensity_unlabel hℓk (edgeLabelled k ℓ hℓk.le) W]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ rootedHomDensity_edgeLabelled hℓk W x)
  linarith

/-- **Lemma 6 (`\label{lm:CodegLim}` in Pikhurko, `arXiv:2302.08123`)**: for `0 ≤ ℓ < k` and any
sequence `(G_m)_{m ≥ 0}` of `k`-uniform hypergraphs with `|V(G_m)| → ∞` converging to a
`k`-hypergraphon `W`,
`limsup_{m → ∞} δ_ℓ^+(G_m) / (|V(G_m)| - ℓ).choose (k - ℓ) ≤ δ_ℓ^+(W)`. -/
theorem lemma_codeg_lim {k ℓ : ℕ} (hℓk : ℓ < k)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {G : ∀ m, UniformHypergraph k (Fin (n m))} {W : Hypergraphon k}
    (hconv : TendstoGraphs G W) :
    Filter.limsup
      (fun m : ℕ ↦ (minPosCodegree ℓ (G m) : ℝ) / ((n m - ℓ).choose (k - ℓ) : ℝ))
      atTop ≤ hypergraphonMinPosCodegree k ℓ W := by
  by_contra hlt
  push Not at hlt
  let ratio : ℕ → ℝ := fun m ↦ (minPosCodegree ℓ (G m) : ℝ) / ((n m - ℓ).choose (k - ℓ) : ℝ)
  have hratio_nonneg : ∀ m, 0 ≤ ratio m := fun _ ↦ by dsimp only [ratio]; positivity
  have hratio_le_one : ∀ m, ratio m ≤ 1 := fun m ↦ by
    dsimp only [ratio]
    by_cases h0 : (((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ) = 0
    · simp [h0]
    · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
      exact_mod_cast (by simpa using minPosCodegree_le_choose ℓ (G m) :
        minPosCodegree ℓ (G m) ≤ (n m - ℓ).choose (k - ℓ))
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop ratio := ⟨0, fun a ha ↦ by
    rcases (eventually_map.mp ha).exists with ⟨m, hm⟩; exact (hratio_nonneg m).trans hm⟩
  have hlimsup_pos : 0 < Filter.limsup ratio atTop :=
    lt_of_le_of_lt (hypergraphonMinPosCodegree_nonneg k ℓ W) hlt
  have hpos_ne : rootCubeMeasure ℓ (posDegRootSet k ℓ W) ≠ 0 :=
    posDegRootSet_ne_zero_of_limsup_pos hℓk hn hconv hlimsup_pos
  let δ : ℝ := (hypergraphonMinPosCodegree k ℓ W + Filter.limsup ratio atTop) / 2
  have hδ_gt_W : hypergraphonMinPosCodegree k ℓ W < δ := by dsimp only [δ]; linarith
  have hδ_lt_lim : δ < Filter.limsup ratio atTop := by dsimp only [δ]; linarith
  have hδ_pos : 0 < δ := lt_of_le_of_lt (hypergraphonMinPosCodegree_nonneg k ℓ W) hδ_gt_W
  have hlim_le_one : Filter.limsup ratio atTop ≤ 1 :=
    Filter.limsup_le_of_le hcobdd (Eventually.of_forall hratio_le_one)
  have hδ_lt_one : δ < 1 := lt_of_lt_of_le hδ_lt_lim hlim_le_one
  -- `X := {x | 0 < deg_W(x) ∧ deg_W(x) < δ}` has positive measure
  let X : Set (BoundedSubIdx (Fin ℓ) ℓ → ℝ) :=
    {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < δ}
  have hX_ne_zero : rootCubeMeasure ℓ X ≠ 0 := by
    intro h0
    have hdef : hypergraphonMinPosCodegree k ℓ W =
        sSup {c : ℝ | rootCubeMeasure ℓ
          {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < c} = 0} := by
      rw [hypergraphonMinPosCodegree_def]
      simp [hpos_ne]
    have hle : δ ≤ hypergraphonMinPosCodegree k ℓ W := by
      rw [hdef]
      exact le_csSup (hypergraphonMinPosCodegree_bddAbove k ℓ W hpos_ne) h0
    linarith
  -- By countable additivity, there exists `ε > 0` (`ε < δ / 2`) with `rootCubeMeasure ℓ X_ε ≥ ε`
  let X_step (r : ℕ) : Set (BoundedSubIdx (Fin ℓ) ℓ → ℝ) :=
    {x | 1 / ((r + 1 : ℕ) : ℝ) < hypergraphonSubDegree k ℓ W x ∧
      hypergraphonSubDegree k ℓ W x < δ - 1 / ((r + 1 : ℕ) : ℝ)}
  have hX_union : X ⊆ ⋃ r : ℕ, X_step r := by
    intro x hx
    simp only [X, X_step, Set.mem_iUnion, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨r₁, hr₁⟩ := exists_nat_gt (1 / hypergraphonSubDegree k ℓ W x)
    obtain ⟨r₂, hr₂⟩ := exists_nat_gt (1 / (δ - hypergraphonSubDegree k ℓ W x))
    let r := max r₁ r₂
    refine ⟨r, ?_, ?_⟩
    · have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hr_pos]
      have h1 : 1 < (r₁ : ℝ) * hypergraphonSubDegree k ℓ W x := (div_lt_iff₀ hx.1).mp hr₁
      have hr₁_le : (r₁ : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_left r₁ r₂
      push_cast
      nlinarith
    · have hdiff : 0 < δ - hypergraphonSubDegree k ℓ W x := by linarith [hx.2]
      have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hinv : 1 / ((r + 1 : ℕ) : ℝ) < δ - hypergraphonSubDegree k ℓ W x := by
        rw [div_lt_iff₀ hr_pos]
        have h1 : 1 < (r₂ : ℝ) * (δ - hypergraphonSubDegree k ℓ W x) := (div_lt_iff₀ hdiff).mp hr₂
        have hr₂_le : (r₂ : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_right r₁ r₂
        push_cast
        nlinarith
      linarith
  have hex_r : ∃ r : ℕ, rootCubeMeasure ℓ (X_step r) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hX_ne_zero (measure_mono_null hX_union (measure_iUnion_null hall))
  obtain ⟨r₀, hr₀⟩ := hex_r
  let X_r₀ := X_step r₀
  have hXr₀_real_pos : 0 < (rootCubeMeasure ℓ).real X_r₀ := by
    dsimp only [Measure.real]
    exact ENNReal.toReal_pos hr₀ (measure_ne_top _ _)
  let ε : ℝ := min (1 / ((r₀ + 1 : ℕ) : ℝ)) ((rootCubeMeasure ℓ).real X_r₀)
  have hε_pos : 0 < ε := lt_min (by positivity) hXr₀_real_pos
  have hε_le_inv : ε ≤ 1 / ((r₀ + 1 : ℕ) : ℝ) := min_le_left _ _
  have hε_le_meas : ε ≤ (rootCubeMeasure ℓ).real X_r₀ := min_le_right _ _
  let X_ε : Set (BoundedSubIdx (Fin ℓ) ℓ → ℝ) :=
    {x | ε < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < δ - ε}
  have hXr₀_sub_Xε : X_r₀ ⊆ X_ε := fun x hx ↦
    ⟨lt_of_le_of_lt hε_le_inv hx.1, lt_of_lt_of_le hx.2 (by linarith)⟩
  have hXε_meas_ge : ε ≤ (rootCubeMeasure ℓ).real X_ε :=
    hε_le_meas.trans (measureReal_mono hXr₀_sub_Xε (measure_ne_top _ _))
  have hXε_ne : X_ε.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hXε_meas_ge
    linarith
  obtain ⟨x₀, hx₀⟩ := hXε_ne
  have hεδ : ε < δ / 2 := by linarith [hx₀.1, hx₀.2]
  -- Choose `β := ε / 4` and polynomial `p` approximating `penaltyPiecewise ε δ β` within `β`
  let β : ℝ := ε / 4
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  obtain ⟨p, hp⟩ := exists_poly_approx_on_Icc (continuous_penaltyPiecewise ε δ β) hβ_pos
  have hp_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval t := fun t ht ↦ by
    have h1 := (abs_sub_le_iff.mp (hp t ht)).2
    have h2 := (penaltyPiecewise_mem_Icc ε δ β t).1
    linarith
  have hp_small_zero : p.eval 0 ≤ 2 * β := by
    have h1 := (abs_sub_le_iff.mp (hp 0 ⟨le_rfl, zero_le_one⟩)).1
    rw [penaltyPiecewise_zero] at h1
    linarith
  have hp_small_high : ∀ t ∈ Set.Icc (δ - ε / 2) 1, p.eval t ≤ 2 * β := fun t ht ↦ by
    have h1 := (abs_sub_le_iff.mp (hp t ⟨by linarith [ht.1], ht.2⟩)).1
    rw [penaltyPiecewise_eq_beta_of_ge hε_pos ht.1] at h1
    linarith
  have hp_large : ∀ t ∈ Set.Icc ε (δ - ε), 1 ≤ p.eval t := fun t ht ↦ by
    have h1 := (abs_sub_le_iff.mp (hp t ⟨by linarith [ht.1], by linarith [ht.2, hδ_lt_one]⟩)).2
    rw [penaltyPiecewise_eq_one_add hε_pos ht.1 ht.2] at h1
    linarith
  -- Lower bound `Q_W ≥ ε`
  have hQW_ge : ε ≤ ∫ x, p.eval (hypergraphonSubDegree k ℓ W x) ∂rootCubeMeasure ℓ := by
    have hXε_meas : MeasurableSet X_ε :=
      ((measurable_hypergraphonSubDegree k ℓ W) measurableSet_Ioi).inter
        ((measurable_hypergraphonSubDegree k ℓ W) measurableSet_Iio)
    have hint_W : Integrable (fun x ↦ p.eval (hypergraphonSubDegree k ℓ W x)) (rootCubeMeasure ℓ) :=
      Integrable.of_bound
        ((p.continuous.measurable).comp
          (measurable_hypergraphonSubDegree k ℓ W)).aestronglyMeasurable
        (1 + 2 * β)
        (Eventually.of_forall fun x ↦ by
          have hmem : hypergraphonSubDegree k ℓ W x ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨hypergraphonSubDegree_nonneg k ℓ W x, hypergraphonSubDegree_le_one k ℓ W x⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg _ hmem)]
          have h1 := (abs_sub_le_iff.mp (hp _ hmem)).1
          have h2 := (penaltyPiecewise_mem_Icc ε δ β (hypergraphonSubDegree k ℓ W x)).2
          linarith)
    calc ε ≤ (rootCubeMeasure ℓ).real X_ε := hXε_meas_ge
      _ = ∫ _x in X_ε, (1 : ℝ) ∂rootCubeMeasure ℓ := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ x in X_ε, p.eval (hypergraphonSubDegree k ℓ W x) ∂rootCubeMeasure ℓ := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            hint_W.integrableOn hXε_meas fun x hx ↦ ?_
          exact hp_large _ ⟨hx.1.le, hx.2.le⟩
      _ ≤ ∫ x, p.eval (hypergraphonSubDegree k ℓ W x) ∂rootCubeMeasure ℓ :=
          setIntegral_le_integral hint_W (Eventually.of_forall fun x ↦
            hp_nonneg _
              ⟨hypergraphonSubDegree_nonneg k ℓ W x, hypergraphonSubDegree_le_one k ℓ W x⟩)
  -- Show there are arbitrarily large `m` with `Q_{U_m} ≤ 2 * β`, contradicting `Q_{U_m} → Q_W ≥ ε`
  have hQ_lim := tendsto_integral_poly_toHypergraphon hℓk hn hconv p
  have hle_2b : ∫ x, p.eval (hypergraphonSubDegree k ℓ W x) ∂rootCubeMeasure ℓ ≤ 2 * β := by
    refine le_of_tendsto_of_frequently hQ_lim ?_
    rw [Filter.tendsto_atTop_atTop] at hn
    rw [frequently_atTop]
    intro M₀
    obtain ⟨M₁, hM₁⟩ := hn (k + 1)
    let thresh : ℝ := (k : ℝ) ^ 2 / (ε / (2 * δ))
    obtain ⟨M₂, hM₂⟩ := hn (Nat.ceil thresh + 1)
    have hfreq_δ := frequently_lt_of_lt_limsup hcobdd hδ_lt_lim
    obtain ⟨m, hm_ge, hm_gt⟩ := frequently_atTop.mp hfreq_δ (max M₀ (max M₁ M₂))
    refine ⟨m, le_trans (le_max_left _ _) hm_ge, ?_⟩
    have hn_k : k + 1 ≤ n m := hM₁ m ((le_max_left _ _).trans ((le_max_right _ _).trans hm_ge))
    have hn_N : Nat.ceil thresh + 1 ≤ n m :=
      hM₂ m ((le_max_right _ _).trans ((le_max_right _ _).trans hm_ge))
    have hn_pos_nat : 0 < n m := by omega
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hn_pos_nat
    have hch_pos : (0 : ℝ) < (((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hmin_gt : δ * (((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ) < (minPosCodegree ℓ (G m) : ℝ) := by
      dsimp only [ratio] at hm_gt
      exact (lt_div_iff₀ hch_pos).mp hm_gt
    have hfac_kl_pos : (0 : ℝ) < (((k - ℓ).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k - ℓ)
    have hpow_kl_pos : (0 : ℝ) < (n m : ℝ) ^ (k - ℓ) := pow_pos hn_pos _
    have hratio_ge : 1 - ε / (2 * δ) ≤
        (((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ) /
          ((n m : ℝ) ^ (k - ℓ)) := by
      have hb := choose_factorial_div_pow_ge (k := k) (ℓ := ℓ) (N := n m) hℓk.le (by omega)
      have hceil : thresh ≤ (n m : ℝ) := by
        have h1 : ((Nat.ceil thresh : ℕ) : ℝ) ≤ (n m : ℝ) := by
          exact_mod_cast (show Nat.ceil thresh ≤ n m by omega)
        exact (Nat.le_ceil _).trans h1
      have hdiv_le : (k : ℝ) ^ 2 / (n m : ℝ) ≤ ε / (2 * δ) := by
        rw [div_le_iff₀ hn_pos]
        have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / (2 * δ))).mp hceil
        linarith
      linarith
    have hscale_gt : δ - ε / 2 ≤
        (minPosCodegree ℓ (G m) : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ) / ((n m : ℝ) ^ (k - ℓ)) := by
      rw [le_div_iff₀ hpow_kl_pos]
      calc (δ - ε / 2) * ((n m : ℝ) ^ (k - ℓ))
          = δ * ((1 - ε / (2 * δ)) * ((n m : ℝ) ^ (k - ℓ))) := by field_simp [hδ_pos.ne']
        _ ≤ δ * ((((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
            have h1 := (le_div_iff₀ hpow_kl_pos).mp hratio_ge
            linarith
        _ = (δ * (((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ)) * (((k - ℓ).factorial : ℕ) : ℝ) := by ring
        _ ≤ (minPosCodegree ℓ (G m) : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hmin_gt.le hfac_kl_pos.le
    have hptwise : ∀ x : BoundedSubIdx (Fin ℓ) ℓ → ℝ,
        p.eval (hypergraphonSubDegree k ℓ (toHypergraphon (G m)) x) ≤ 2 * β := by
      intro x
      rw [hypergraphonSubDegree_toHypergraphon hℓk hn_pos_nat (G m) x]
      split_ifs with hv_inj
      · let L := Finset.univ.image
          (fun j : Fin ℓ ↦
            cellIndexFin hn_pos_nat (x ⟨{j}, by simp, by have := j.isLt; simp; omega⟩))
        by_cases hdeg0 : subDegree (G m) L = 0
        · change p.eval ((subDegree (G m) L : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ) /
              ((n m : ℝ) ^ (k - ℓ))) ≤ 2 * β
          rw [hdeg0]
          simp [hp_small_zero]
        · have hL_card : #L = ℓ := by
            rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
          have hle_deg : (minPosCodegree ℓ (G m) : ℝ) ≤ (subDegree (G m) L : ℝ) := by
            exact_mod_cast minPosCodegree_le_subDegree hL_card (Nat.pos_of_ne_zero hdeg0)
          have hval_ge : δ - ε / 2 ≤
              (subDegree (G m) L : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ) / ((n m : ℝ) ^ (k - ℓ)) := by
            refine hscale_gt.trans ?_
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hle_deg hfac_kl_pos.le) hpow_kl_pos.le
          have hval_le_one :
              (subDegree (G m) L : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ) /
                ((n m : ℝ) ^ (k - ℓ)) ≤ 1 := by
            have h1 := hypergraphonSubDegree_le_one k ℓ (toHypergraphon (G m)) x
            rw [hypergraphonSubDegree_toHypergraphon hℓk hn_pos_nat (G m) x] at h1
            simpa [hv_inj, L] using h1
          exact hp_small_high _ ⟨hval_ge, hval_le_one⟩
      · exact hp_small_zero
    calc ∫ x, p.eval (hypergraphonSubDegree k ℓ (toHypergraphon (G m)) x) ∂rootCubeMeasure ℓ
        ≤ ∫ _x, 2 * β ∂rootCubeMeasure ℓ := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun x ↦ hp_nonneg _
              ⟨hypergraphonSubDegree_nonneg k ℓ (toHypergraphon (G m)) x,
                hypergraphonSubDegree_le_one k ℓ (toHypergraphon (G m)) x⟩)
            (integrable_const _) (Eventually.of_forall hptwise)
      _ = 2 * β := by rw [rootCubeMeasure_def]; simp
  dsimp only [β] at hle_2b
  linarith

/-- **Section 5 counterpart of Lemma 6**: for `0 ≤ ℓ < k` and any sequence `(G_m)_{m ≥ 0}` of
`k`-uniform hypergraphs with `|V(G_m)| → ∞` converging to a `k`-hypergraphon `W`,
`limsup_{m → ∞} δ_ℓ(G_m) / (|V(G_m)| - ℓ).choose (k - ℓ) ≤ δ_ℓ(W)`. -/
theorem lemma_min_codeg_lim {k ℓ : ℕ} (hℓk : ℓ < k)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {G : ∀ m, UniformHypergraph k (Fin (n m))} {W : Hypergraphon k}
    (hconv : TendstoGraphs G W) :
    Filter.limsup
      (fun m : ℕ ↦ (minCodegree ℓ (G m) : ℝ) / ((n m - ℓ).choose (k - ℓ) : ℝ))
      atTop ≤ hypergraphonMinCodegree k ℓ W := by
  by_cases hℓ0 : ℓ = 0
  · -- For `ℓ = 0`, `minCodegree 0 G = minPosCodegree 0 G` when `G.edges.Nonempty`, else `0`
    subst hℓ0
    have hmin_eq : ∀ m, minCodegree 0 (G m) ≤ minPosCodegree 0 (G m) := fun m ↦
      minCodegree_le_minPosCodegree 0 (G m)
    have hW_eq : hypergraphonMinPosCodegree k 0 W ≤ hypergraphonMinCodegree k 0 W := by
      have hsub_u : ∀ x y : BoundedSubIdx (Fin 0) 0 → ℝ, x = y :=
        fun _ _ ↦ funext fun S ↦ absurd S.2.1 (by have := S.2.2; omega)
      -- On `Fin 0 → ℝ`, `rootCubeMeasure 0` is a Dirac mass at the unique point `default`, so
      -- `hypergraphonSubDegree k 0 W` is constant; if `0` then both are `0`, else equal!
      by_cases h0 : hypergraphonSubDegree k 0 W default = 0
      · have hemp : posDegRootSet k 0 W = ∅ := by
          ext x
          have hx : x = default := hsub_u x default
          simp only [mem_posDegRootSet_iff, Set.mem_empty_iff_false, iff_false, not_lt]
          rw [hx, h0]
        rw [hypergraphonMinPosCodegree_def, hemp]
        simp [hypergraphonMinCodegree_nonneg]
      · have hpos : 0 < hypergraphonSubDegree k 0 W default :=
          lt_of_le_of_ne (hypergraphonSubDegree_nonneg k 0 W default) (Ne.symm h0)
        have hpos_set : posDegRootSet k 0 W = Set.univ := by
          ext x
          have hx : x = default := hsub_u x default
          rw [mem_posDegRootSet_iff, hx]
          exact ⟨fun _ ↦ trivial, fun _ ↦ hpos⟩
        have hpos_ne : rootCubeMeasure 0 (posDegRootSet k 0 W) ≠ 0 := by
          rw [hpos_set, rootCubeMeasure_def]
          simp
        have heq_sets : ∀ c : ℝ,
            {x | 0 < hypergraphonSubDegree k 0 W x ∧ hypergraphonSubDegree k 0 W x < c} =
            {x | hypergraphonSubDegree k 0 W x < c} := fun c ↦ by
          ext x
          have hx : x = default := hsub_u x default
          simp only [Set.mem_ofPred_eq]
          rw [hx]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hpos, h⟩⟩
        rw [hypergraphonMinPosCodegree_def, hypergraphonMinCodegree_def]
        simp [hpos_ne, heq_sets]
    have hlim_le :
        Filter.limsup
          (fun m : ℕ ↦ (minCodegree 0 (G m) : ℝ) / ((n m - 0).choose (k - 0) : ℝ)) atTop ≤
        Filter.limsup
          (fun m : ℕ ↦ (minPosCodegree 0 (G m) : ℝ) / ((n m - 0).choose (k - 0) : ℝ)) atTop := by
      refine Filter.limsup_le_limsup (Eventually.of_forall fun m ↦ ?_)
        ⟨0, fun a ha ↦ by
          rcases (eventually_map.mp ha).exists with ⟨m, hm⟩
          exact (by positivity :
            (0 : ℝ) ≤ (minCodegree 0 (G m) : ℝ) / ((n m - 0).choose (k - 0) : ℝ)).trans hm⟩
        ⟨1, eventually_map.mpr (Eventually.of_forall fun m ↦ by
          dsimp only
          by_cases h0 : (((n m - 0).choose (k - 0) : ℕ) : ℝ) = 0
          · rw [h0, div_zero]; exact zero_le_one
          · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
            exact_mod_cast (by simpa using minPosCodegree_le_choose 0 (G m) :
              minPosCodegree 0 (G m) ≤ (n m - 0).choose (k - 0)))⟩
      gcongr
      exact hmin_eq m
    exact hlim_le.trans ((lemma_codeg_lim hℓk hn hconv).trans hW_eq)
  · -- For `ℓ ≥ 1`, either `δ_ℓ(G_m) = 0` eventually (in which case `limsup = 0 ≤ δ_ℓ(W)`),
    -- or `limsup > 0`, where diagonal cells have measure `≤ ℓ^2 / n m → 0`
    by_contra hlt
    push Not at hlt
    let ratio : ℕ → ℝ := fun m ↦ (minCodegree ℓ (G m) : ℝ) / ((n m - ℓ).choose (k - ℓ) : ℝ)
    have hratio_nonneg : ∀ m, 0 ≤ ratio m := fun _ ↦ by dsimp only [ratio]; positivity
    have hratio_le_one : ∀ m, ratio m ≤ 1 := fun m ↦ by
      dsimp only [ratio]
      by_cases h0 : (((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ) = 0
      · simp [h0]
      · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
        exact_mod_cast (minCodegree_le_minPosCodegree ℓ (G m)).trans
          (by simpa using minPosCodegree_le_choose ℓ (G m) :
            minPosCodegree ℓ (G m) ≤ (n m - ℓ).choose (k - ℓ))
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop ratio := ⟨0, fun a ha ↦ by
      rcases (eventually_map.mp ha).exists with ⟨m, hm⟩; exact (hratio_nonneg m).trans hm⟩
    let δ : ℝ := (hypergraphonMinCodegree k ℓ W + Filter.limsup ratio atTop) / 2
    have hδ_gt_W : hypergraphonMinCodegree k ℓ W < δ := by dsimp only [δ]; linarith
    have hδ_lt_lim : δ < Filter.limsup ratio atTop := by dsimp only [δ]; linarith
    have hδ_pos : 0 < δ := lt_of_le_of_lt (hypergraphonMinCodegree_nonneg k ℓ W) hδ_gt_W
    have hlim_le_one : Filter.limsup ratio atTop ≤ 1 :=
      Filter.limsup_le_of_le hcobdd (Eventually.of_forall hratio_le_one)
    have hδ_lt_one : δ < 1 := lt_of_lt_of_le hδ_lt_lim hlim_le_one
    let X : Set (BoundedSubIdx (Fin ℓ) ℓ → ℝ) := {x | hypergraphonSubDegree k ℓ W x < δ}
    have hX_ne_zero : rootCubeMeasure ℓ X ≠ 0 := by
      intro h0
      have hle : δ ≤ hypergraphonMinCodegree k ℓ W :=
        le_csSup (hypergraphonMinCodegree_bddAbove k ℓ W) h0
      linarith
    let X_step (r : ℕ) : Set (BoundedSubIdx (Fin ℓ) ℓ → ℝ) :=
      {x | hypergraphonSubDegree k ℓ W x < δ - 1 / ((r + 1 : ℕ) : ℝ)}
    have hX_union : X ⊆ ⋃ r : ℕ, X_step r := by
      intro x hx
      simp only [X, X_step, Set.mem_iUnion, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨r, hr⟩ := exists_nat_gt (1 / (δ - hypergraphonSubDegree k ℓ W x))
      have hdiff : 0 < δ - hypergraphonSubDegree k ℓ W x := by linarith
      refine ⟨r, ?_⟩
      have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hinv : 1 / ((r + 1 : ℕ) : ℝ) < δ - hypergraphonSubDegree k ℓ W x := by
        rw [div_lt_iff₀ hr_pos]
        have h1 : 1 < (r : ℝ) * (δ - hypergraphonSubDegree k ℓ W x) := (div_lt_iff₀ hdiff).mp hr
        push_cast
        nlinarith
      linarith
    obtain ⟨r₀, hr₀⟩ : ∃ r : ℕ, rootCubeMeasure ℓ (X_step r) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hX_ne_zero (measure_mono_null hX_union (measure_iUnion_null hall))
    have hXr₀_real_pos : 0 < (rootCubeMeasure ℓ).real (X_step r₀) := by
      dsimp only [Measure.real]; exact ENNReal.toReal_pos hr₀ (measure_ne_top _ _)
    let ε : ℝ := min (min (1 / ((r₀ + 1 : ℕ) : ℝ)) ((rootCubeMeasure ℓ).real (X_step r₀))) (δ / 2)
    have hε_pos : 0 < ε := lt_min (lt_min (by positivity) hXr₀_real_pos) (half_pos hδ_pos)
    have hε_le_inv : ε ≤ 1 / ((r₀ + 1 : ℕ) : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
    have hε_le_meas : ε ≤ (rootCubeMeasure ℓ).real (X_step r₀) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hε_le_half : ε ≤ δ / 2 := min_le_right _ _
    let X_ε : Set (BoundedSubIdx (Fin ℓ) ℓ → ℝ) := {x | hypergraphonSubDegree k ℓ W x < δ - ε}
    have hXε_meas_ge : ε ≤ (rootCubeMeasure ℓ).real X_ε :=
      hε_le_meas.trans (measureReal_mono
        (fun x (hx : hypergraphonSubDegree k ℓ W x < δ - 1 / ((r₀ + 1 : ℕ) : ℝ)) ↦
          lt_of_lt_of_le hx (sub_le_sub_left hε_le_inv δ))
        (measure_ne_top _ _))
    let β : ℝ := ε / 8
    have hβ_pos : 0 < β := by dsimp only [β]; linarith
    obtain ⟨p, hp⟩ := exists_poly_approx_on_Icc (continuous_penaltyDownPiecewise ε δ β) hβ_pos
    have hp_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval t := fun t ht ↦ by
      have h1 := (abs_sub_le_iff.mp (hp t ht)).2
      have h2 := (penaltyDownPiecewise_mem_Icc ε δ β t).1
      linarith
    have hp_le_max : ∀ t ∈ Set.Icc (0 : ℝ) 1, p.eval t ≤ 1 + 2 * β := fun t ht ↦ by
      have h1 := (abs_sub_le_iff.mp (hp t ht)).1
      have h2 := (penaltyDownPiecewise_mem_Icc ε δ β t).2
      linarith
    have hp_small_high : ∀ t ∈ Set.Icc (δ - ε / 2) 1, p.eval t ≤ 2 * β := fun t ht ↦ by
      have h1 := (abs_sub_le_iff.mp (hp t ⟨by linarith [ht.1, hε_le_half], ht.2⟩)).1
      rw [penaltyDownPiecewise_eq_beta_of_ge hε_pos ht.1] at h1
      linarith
    have hp_large : ∀ t ∈ Set.Icc (0 : ℝ) (δ - ε), 1 ≤ p.eval t := fun t ht ↦ by
      have h1 := (abs_sub_le_iff.mp (hp t ⟨ht.1, by linarith [ht.2, hδ_lt_one]⟩)).2
      rw [penaltyDownPiecewise_eq_one_add hε_pos ht.2] at h1
      linarith
    have hQW_ge : ε ≤ ∫ x, p.eval (hypergraphonSubDegree k ℓ W x) ∂rootCubeMeasure ℓ := by
      have hXε_meas : MeasurableSet X_ε :=
        (measurable_hypergraphonSubDegree k ℓ W) measurableSet_Iio
      have hint_W :
          Integrable (fun x ↦ p.eval (hypergraphonSubDegree k ℓ W x)) (rootCubeMeasure ℓ) :=
        Integrable.of_bound
          ((p.continuous.measurable).comp
            (measurable_hypergraphonSubDegree k ℓ W)).aestronglyMeasurable
          (1 + 2 * β)
          (Eventually.of_forall fun x ↦ by
            have hmem : hypergraphonSubDegree k ℓ W x ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨hypergraphonSubDegree_nonneg k ℓ W x, hypergraphonSubDegree_le_one k ℓ W x⟩
            rw [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg _ hmem)]
            exact hp_le_max _ hmem)
      calc ε ≤ (rootCubeMeasure ℓ).real X_ε := hXε_meas_ge
        _ = ∫ _x in X_ε, (1 : ℝ) ∂rootCubeMeasure ℓ := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ x in X_ε, p.eval (hypergraphonSubDegree k ℓ W x) ∂rootCubeMeasure ℓ := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              hint_W.integrableOn hXε_meas fun x hx ↦ ?_
            exact hp_large _ ⟨hypergraphonSubDegree_nonneg k ℓ W x, hx.le⟩
        _ ≤ ∫ x, p.eval (hypergraphonSubDegree k ℓ W x) ∂rootCubeMeasure ℓ :=
            setIntegral_le_integral hint_W (Eventually.of_forall fun x ↦
              hp_nonneg _
                ⟨hypergraphonSubDegree_nonneg k ℓ W x, hypergraphonSubDegree_le_one k ℓ W x⟩)
    -- Bound `Q_{U_m}` by `2 * β + (1 + 2 * β) * (ℓ^2 / n m) ≤ 4 * β = ε / 2` for large `m`
    have hQ_lim := tendsto_integral_poly_toHypergraphon hℓk hn hconv p
    have hle_4b : ∫ x, p.eval (hypergraphonSubDegree k ℓ W x) ∂rootCubeMeasure ℓ ≤ 4 * β := by
      refine le_of_tendsto_of_frequently hQ_lim ?_
      rw [Filter.tendsto_atTop_atTop] at hn
      rw [frequently_atTop]
      intro M₀
      obtain ⟨M₁, hM₁⟩ := hn (k + 1)
      let thresh₁ : ℝ := (k : ℝ) ^ 2 / (ε / (2 * δ))
      let thresh₂ : ℝ := (1 + 2 * β) * ((ℓ : ℝ) ^ 2) / (2 * β)
      obtain ⟨M₂, hM₂⟩ := hn (Nat.ceil thresh₁ + 1)
      obtain ⟨M₃, hM₃⟩ := hn (Nat.ceil thresh₂ + 1)
      have hfreq_δ := frequently_lt_of_lt_limsup hcobdd hδ_lt_lim
      obtain ⟨m, hm_ge, hm_gt⟩ := frequently_atTop.mp hfreq_δ (max M₀ (max M₁ (max M₂ M₃)))
      refine ⟨m, le_trans (le_max_left _ _) hm_ge, ?_⟩
      have hn_k : k + 1 ≤ n m :=
        hM₁ m ((le_max_left _ _).trans ((le_max_right _ _).trans hm_ge))
      have hn_N₁ : Nat.ceil thresh₁ + 1 ≤ n m :=
        hM₂ m ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm_ge)))
      have hn_N₂ : Nat.ceil thresh₂ + 1 ≤ n m :=
        hM₃ m ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm_ge)))
      have hn_pos_nat : 0 < n m := by omega
      have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hn_pos_nat
      have hch_pos : (0 : ℝ) < (((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hmin_gt : δ * (((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ) < (minCodegree ℓ (G m) : ℝ) := by
        dsimp only [ratio] at hm_gt
        exact (lt_div_iff₀ hch_pos).mp hm_gt
      have hfac_kl_pos : (0 : ℝ) < (((k - ℓ).factorial : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (k - ℓ)
      have hpow_kl_pos : (0 : ℝ) < (n m : ℝ) ^ (k - ℓ) := pow_pos hn_pos _
      have hratio_ge : 1 - ε / (2 * δ) ≤
          (((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ) /
            ((n m : ℝ) ^ (k - ℓ)) := by
        have hb := choose_factorial_div_pow_ge (k := k) (ℓ := ℓ) (N := n m) hℓk.le (by omega)
        have hceil : thresh₁ ≤ (n m : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil thresh₁ ≤ n m by omega))
        have hdiv_le : (k : ℝ) ^ 2 / (n m : ℝ) ≤ ε / (2 * δ) := by
          rw [div_le_iff₀ hn_pos]
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / (2 * δ))).mp hceil
          linarith
        linarith
      have hscale_gt : δ - ε / 2 ≤
          (minCodegree ℓ (G m) : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ) / ((n m : ℝ) ^ (k - ℓ)) := by
        rw [le_div_iff₀ hpow_kl_pos]
        calc (δ - ε / 2) * ((n m : ℝ) ^ (k - ℓ))
            = δ * ((1 - ε / (2 * δ)) * ((n m : ℝ) ^ (k - ℓ))) := by field_simp [hδ_pos.ne']
          _ ≤ δ * ((((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
              have h1 := (le_div_iff₀ hpow_kl_pos).mp hratio_ge
              linarith
          _ = (δ * (((n m - ℓ).choose (k - ℓ) : ℕ) : ℝ)) * (((k - ℓ).factorial : ℕ) : ℝ) := by ring
          _ ≤ (minCodegree ℓ (G m) : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hmin_gt.le hfac_kl_pos.le
      -- Split `[0,1]^{r([ℓ])}` into injective vertex-index tuples `D_inj` and diagonal `D_injᶜ`
      let vIdx (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) : Fin ℓ → Fin (n m) :=
        fun j ↦ cellIndexFin hn_pos_nat (x ⟨{j}, by simp, by have := j.isLt; simp; omega⟩)
      let D_inj : Set (BoundedSubIdx (Fin ℓ) ℓ → ℝ) := {x | Function.Injective (vIdx x)}
      have hD_meas : MeasurableSet D_inj := by
        have heq : D_inj = ⋂ (j₁ : Fin ℓ), ⋂ (j₂ : Fin ℓ),
            if j₁ = j₂ then Set.univ else {x | vIdx x j₁ ≠ vIdx x j₂} := by
          ext x
          simp only [D_inj, Function.Injective, Set.mem_ofPred_eq, Set.mem_iInter]
          constructor
          · intro hinj j₁ j₂
            split_ifs with h12
            · trivial
            · intro hEq; exact h12 (hinj hEq)
          · intro hall j₁ j₂ hEq
            by_contra h12
            have h1 := hall j₁ j₂
            simp only [h12, ↓reduceIte, Set.mem_ofPred_eq] at h1
            exact h1 hEq
        rw [heq]
        refine MeasurableSet.iInter fun j₁ ↦ MeasurableSet.iInter fun j₂ ↦ ?_
        split_ifs
        · exact MeasurableSet.univ
        · refine MeasurableSet.compl (measurableSet_eq_fun ?_ ?_)
          · exact (measurable_cellIndexFin hn_pos_nat).comp (measurable_pi_apply _)
          · exact (measurable_cellIndexFin hn_pos_nat).comp (measurable_pi_apply _)
      -- Measure of diagonal `D_injᶜ` is at most `ℓ^2 / n m`
      have hdiag_meas : (rootCubeMeasure ℓ).real D_injᶜ ≤ ((ℓ : ℝ) ^ 2) / (n m : ℝ) := by
        let singR (j : Fin ℓ) : BoundedSubIdx (Fin ℓ) ℓ :=
          ⟨{j}, by simp, by have := j.isLt; simp; omega⟩
        have hsing_inj : Function.Injective singR := fun a b h ↦
          Finset.singleton_injective (congrArg Subtype.val h)
        have hsub_pair : D_injᶜ ⊆ ⋃ p : Fin ℓ × Fin ℓ,
            if p.1 = p.2 then ∅ else {x | vIdx x p.1 = vIdx x p.2} := by
          intro x hx
          simp only [D_inj, Function.Injective, Set.mem_compl_iff, Set.mem_ofPred_eq,
            not_forall] at hx
          rcases hx with ⟨j₁, j₂, hEq, hne⟩
          exact Set.mem_iUnion.mpr ⟨(j₁, j₂), by simp [hne, hEq]⟩
        have hpair_meas : ∀ p : Fin ℓ × Fin ℓ,
            (rootCubeMeasure ℓ).real
              (if p.1 = p.2 then ∅ else {x | vIdx x p.1 = vIdx x p.2}) ≤ 1 / (n m : ℝ) := by
          rintro ⟨j₁, j₂⟩
          split_ifs with h12
          · simp
          · have hunion_a : {x : BoundedSubIdx (Fin ℓ) ℓ → ℝ | vIdx x j₁ = vIdx x j₂} ⊆
                ⋃ a : Fin (n m), ({x | vIdx x j₁ = a} ∩ {x | vIdx x j₂ = a}) := fun x hx ↦
              Set.mem_iUnion.mpr ⟨vIdx x j₁, rfl, hx.symm⟩
            have heach_a : ∀ a : Fin (n m),
                rootCubeMeasure ℓ ({x | vIdx x j₁ = a} ∩ {x | vIdx x j₂ = a}) =
                  ENNReal.ofReal ((1 / (n m : ℝ)) ^ 2) := fun a ↦ by
              let s : BoundedSubIdx (Fin ℓ) ℓ → Set ℝ := fun S ↦
                if S = singR j₁ ∨ S = singR j₂ then
                  cellIndexFin hn_pos_nat ⁻¹' ({a} : Set (Fin (n m)))
                else Set.univ
              have hpre : {x | vIdx x j₁ = a} ∩ {x | vIdx x j₂ = a} = Set.univ.pi s := by
                ext x
                simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi, s, vIdx, singR]
                constructor
                · rintro ⟨h1, h2⟩ S
                  split_ifs with hS
                  · rcases hS with rfl | rfl <;> simp [h1, h2]
                  · trivial
                · intro h
                  exact ⟨by simpa using h ⟨{j₁}, by simp, by have := j₁.isLt; simp; omega⟩,
                    by simpa using h ⟨{j₂}, by simp, by have := j₂.isLt; simp; omega⟩⟩
              rw [hpre, Measure.pi_pi (fun _ ↦ unitIntervalMeasure) s]
              have hne_s : singR j₁ ≠ singR j₂ := fun h ↦ h12 (hsing_inj h)
              have hprod : (∏ S : BoundedSubIdx (Fin ℓ) ℓ, unitIntervalMeasure (s S)) =
                  unitIntervalMeasure (s (singR j₁)) * unitIntervalMeasure (s (singR j₂)) := by
                rw [← Finset.prod_subset (Finset.subset_univ ({singR j₁, singR j₂} :
                    Finset (BoundedSubIdx (Fin ℓ) ℓ)))]
                · rw [Finset.prod_pair hne_s]
                · intro S _ hnot
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                  simp [s, hnot.1, hnot.2]
              rw [hprod]
              have h1 : unitIntervalMeasure (s (singR j₁)) = ENNReal.ofReal (1 / (n m : ℝ)) := by
                simp only [s, true_or, ↓reduceIte]
                exact unitIntervalMeasure_preimage_cellIndexFin hn_pos_nat a
              have h2 : unitIntervalMeasure (s (singR j₂)) = ENNReal.ofReal (1 / (n m : ℝ)) := by
                simp only [s, or_true, ↓reduceIte]
                exact unitIntervalMeasure_preimage_cellIndexFin hn_pos_nat a
              rw [h1, h2, ← ENNReal.ofReal_mul (by positivity), sq]
            have hsum_a :
                rootCubeMeasure ℓ {x | vIdx x j₁ = vIdx x j₂} ≤
                  ENNReal.ofReal ((n m : ℝ) * ((1 / (n m : ℝ)) ^ 2)) := by
              calc rootCubeMeasure ℓ {x | vIdx x j₁ = vIdx x j₂}
                  ≤ rootCubeMeasure ℓ
                      (⋃ a : Fin (n m), ({x | vIdx x j₁ = a} ∩ {x | vIdx x j₂ = a})) :=
                    measure_mono hunion_a
                _ ≤ ∑ a : Fin (n m),
                      rootCubeMeasure ℓ ({x | vIdx x j₁ = a} ∩ {x | vIdx x j₂ = a}) :=
                    measure_iUnion_fintype_le (rootCubeMeasure ℓ) _
                _ = ∑ _a : Fin (n m), ENNReal.ofReal ((1 / (n m : ℝ)) ^ 2) :=
                    Finset.sum_congr rfl fun a _ ↦ heach_a a
                _ = ENNReal.ofReal ((n m : ℝ) * ((1 / (n m : ℝ)) ^ 2)) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                      ENNReal.ofReal_mul (by positivity)]
                    simp
            dsimp only [Measure.real]
            refine (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hsum_a).trans ?_
            rw [ENNReal.toReal_ofReal (by positivity)]
            have hsimp : (n m : ℝ) * ((1 / (n m : ℝ)) ^ 2) = 1 / (n m : ℝ) := by
              field_simp [hn_pos.ne']
            linarith
        calc (rootCubeMeasure ℓ).real D_injᶜ
            ≤ (rootCubeMeasure ℓ).real (⋃ p : Fin ℓ × Fin ℓ,
                if p.1 = p.2 then ∅ else {x | vIdx x p.1 = vIdx x p.2}) :=
              measureReal_mono hsub_pair (measure_ne_top _ _)
          _ ≤ ∑ p : Fin ℓ × Fin ℓ, (rootCubeMeasure ℓ).real
                (if p.1 = p.2 then ∅ else {x | vIdx x p.1 = vIdx x p.2}) :=
              measureReal_iUnion_fintype_le _
          _ ≤ ∑ _p : Fin ℓ × Fin ℓ, (1 / (n m : ℝ)) :=
              Finset.sum_le_sum fun p _ ↦ hpair_meas p
          _ = ((ℓ : ℝ) ^ 2) / (n m : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_mul]
              ring
      have hint_Gm : Integrable
          (fun x ↦ p.eval (hypergraphonSubDegree k ℓ (toHypergraphon (G m)) x))
          (rootCubeMeasure ℓ) :=
        Integrable.of_bound
          ((p.continuous.measurable).comp
            (measurable_hypergraphonSubDegree k ℓ (toHypergraphon (G m)))).aestronglyMeasurable
          (1 + 2 * β)
          (Eventually.of_forall fun x ↦ by
            have hmem : hypergraphonSubDegree k ℓ (toHypergraphon (G m)) x ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨hypergraphonSubDegree_nonneg k ℓ (toHypergraphon (G m)) x,
                hypergraphonSubDegree_le_one k ℓ (toHypergraphon (G m)) x⟩
            rw [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg _ hmem)]
            exact hp_le_max _ hmem)
      have hsplit_int :
          (∫ x, p.eval (hypergraphonSubDegree k ℓ (toHypergraphon (G m)) x) ∂rootCubeMeasure ℓ) =
          (∫ x in D_inj,
            p.eval (hypergraphonSubDegree k ℓ (toHypergraphon (G m)) x) ∂rootCubeMeasure ℓ) +
          (∫ x in D_injᶜ,
            p.eval (hypergraphonSubDegree k ℓ (toHypergraphon (G m)) x) ∂rootCubeMeasure ℓ) :=
        (integral_add_compl hD_meas hint_Gm).symm
      have hint_inj :
          (∫ x in D_inj,
            p.eval (hypergraphonSubDegree k ℓ (toHypergraphon (G m)) x) ∂rootCubeMeasure ℓ) ≤
          2 * β := by
        calc (∫ x in D_inj,
              p.eval (hypergraphonSubDegree k ℓ (toHypergraphon (G m)) x) ∂rootCubeMeasure ℓ)
            ≤ ∫ _x in D_inj, (2 * β) ∂rootCubeMeasure ℓ := by
              refine setIntegral_mono_on hint_Gm.integrableOn
                (integrableOn_const (measure_ne_top _ _)) hD_meas fun x hx ↦ ?_
              rw [hypergraphonSubDegree_toHypergraphon hℓk hn_pos_nat (G m) x]
              have hv_inj : Function.Injective (vIdx x) := hx
              simp only [vIdx] at hv_inj
              simp only [hv_inj, ↓reduceIte]
              let L := Finset.univ.image
                (fun j : Fin ℓ ↦ cellIndexFin hn_pos_nat
                  (x ⟨{j}, by simp, by have := j.isLt; simp; omega⟩))
              have hL_card : #L = ℓ := by
                rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
              have hle_deg : (minCodegree ℓ (G m) : ℝ) ≤ (subDegree (G m) L : ℝ) := by
                rw [minCodegree_def]
                have hLsub : L ∈ (Finset.univ : Finset (Fin (n m))).powersetCard ℓ :=
                  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL_card⟩
                have hsub : ((Finset.univ : Finset (Fin (n m))).powersetCard ℓ).Nonempty :=
                  ⟨L, hLsub⟩
                simp only [hsub, ↓reduceDIte]
                exact_mod_cast Finset.min'_le _ _ (Finset.mem_image_of_mem _ hLsub)
              have hval_ge : δ - ε / 2 ≤
                  (subDegree (G m) L : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ) /
                    ((n m : ℝ) ^ (k - ℓ)) := by
                refine hscale_gt.trans ?_
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hle_deg hfac_kl_pos.le) hpow_kl_pos.le
              have hval_le_one :
                  (subDegree (G m) L : ℝ) * (((k - ℓ).factorial : ℕ) : ℝ) /
                    ((n m : ℝ) ^ (k - ℓ)) ≤ 1 := by
                have h1 := hypergraphonSubDegree_le_one k ℓ (toHypergraphon (G m)) x
                rw [hypergraphonSubDegree_toHypergraphon hℓk hn_pos_nat (G m) x] at h1
                simpa [hv_inj, L] using h1
              exact hp_small_high _ ⟨hval_ge, hval_le_one⟩
          _ = (2 * β) * (rootCubeMeasure ℓ).real D_inj := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ (2 * β) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact measureReal_le_one
          _ = 2 * β := mul_one _
      have hint_compl :
          (∫ x in D_injᶜ,
            p.eval (hypergraphonSubDegree k ℓ (toHypergraphon (G m)) x) ∂rootCubeMeasure ℓ) ≤
          2 * β := by
        have hceil : thresh₂ ≤ (n m : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil thresh₂ ≤ n m by omega))
        have hterm_le : (1 + 2 * β) * (((ℓ : ℝ) ^ 2) / (n m : ℝ)) ≤ 2 * β := by
          rw [← mul_div_assoc, div_le_iff₀ hn_pos]
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * β)).mp hceil
          linarith
        calc (∫ x in D_injᶜ,
              p.eval (hypergraphonSubDegree k ℓ (toHypergraphon (G m)) x) ∂rootCubeMeasure ℓ)
            ≤ ∫ _x in D_injᶜ, (1 + 2 * β) ∂rootCubeMeasure ℓ := by
              refine setIntegral_mono_on hint_Gm.integrableOn
                (integrableOn_const (measure_ne_top _ _)) hD_meas.compl fun x _ ↦ ?_
              exact hp_le_max _ ⟨hypergraphonSubDegree_nonneg k ℓ (toHypergraphon (G m)) x,
                hypergraphonSubDegree_le_one k ℓ (toHypergraphon (G m)) x⟩
          _ = (1 + 2 * β) * (rootCubeMeasure ℓ).real D_injᶜ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ (1 + 2 * β) * (((ℓ : ℝ) ^ 2) / (n m : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiag_meas (by positivity)
          _ ≤ 2 * β := hterm_le
      linarith
    dsimp only [β] at hle_4b
    linarith

end CodegLimProofs

end Papers.arxiv_2302_08123
