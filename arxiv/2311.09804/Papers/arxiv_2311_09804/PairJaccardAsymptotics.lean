module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qunqiang Feng, Shuai Guo, Zhishui Hu,
   "Average Jaccard index of random graphs", arXiv:2311.09804, https://arxiv.org/abs/2311.09804,
   DOI: https://doi.org/10.1017/jpr.2023.112. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2311_09804.Basic

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import PaperLib.Probability.Distributions.PoissonFactorialLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Moments.Chebyshev

/-!
# Asymptotic Distributions of the Pairwise Jaccard Index in Random Graphs

This module formalizes the complete five-regime asymptotic distribution theory for the pairwise
Jaccard index $J_{ij}^{(n)} = S_{ij}^{(n)} / T_{ij}^{(n)}$ (with fallback `p / (2 - p)` when
$T_{ij}^{(n)} = 0$) in the Erdős–Rényi random graph `G(Fin n, p n)`, proved in Lean with standard
axioms.

## Main declarations

- **Union-neighborhood ratio concentration**: `tendsto_prob_pairUnionCount_div`,
  `tendsto_prob_pairUnionCount_eq_zero`, and `tendsto_prob_div_pairUnionCount`, proving that
  $T_{ij}^{(n)} / ((n - 2) p (2 - p)) \to 1$ and its reciprocal converge to `1` in probability
  whenever $n p \to \infty$, while $\mathbb{P}(T_{ij}^{(n)} = 0) \to 0$.
- **Five asymptotic regimes**:
  - `theorem1_part_i`: when $n p^2 (1 - p) \to \infty$,
    $\sqrt{n (2 - p)^3 / (2 (1 - p))} (J_{ij}^{(n)} - p / (2 - p)) \to_D \mathcal{N}(0, 1)$.
  - `theorem1_part_ii`: when $n p^2 \to \lambda > 0$,
    $2 n p J_{ij}^{(n)} \to_D \mathrm{Poi}(\lambda)$.
  - `theorem1_part_iii`: when $n p^2 \to 0$,
    $n p J_{ij}^{(n)} \to_P 0$.
  - `theorem1_part_iv`: when $n (1 - p) \to c > 0$,
    $n (1 - J_{ij}^{(n)}) \to_D \mathrm{Poi}(2c)$.
  - `theorem1_part_v`: when $n (1 - p) \to 0$,
    $n (1 - J_{ij}^{(n)}) \to_P 0$.

## Source correspondence

`main.tex`:
- Eq. `(12)`: `tendsto_prob_pairUnionCount_div`,
  `tendsto_prob_div_pairUnionCount`.
- Theorem 1:
  - Part (i): `theorem1_part_i`.
  - Part (ii): `theorem1_part_ii`.
  - Part (iii): `theorem1_part_iii`.
  - Part (iv): `theorem1_part_iv`.
  - Part (v): `theorem1_part_v`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09804

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Complex ENNReal Finset NNReal ProbabilityTheory SimpleGraph Topology

/-! ### 1. Private helper lemmas -/

section Helpers

private lemma coe_sq_unitInterval (p : unitInterval) :
    ((p ^ 2 : unitInterval) : ℝ) = (p : ℝ) ^ 2 := by
  rw [sq, sq]; rfl

private lemma two_sub_coe_pos (p : unitInterval) : 0 < 2 - (p : ℝ) := by
  linarith [p.2.2]

private lemma two_sub_coe_ge_one (p : unitInterval) : 1 ≤ 2 - (p : ℝ) := by
  linarith [p.2.2]

private lemma card_subtype_ne_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Fintype.card {k : Fin n // k ≠ i ∧ k ≠ j} = n - 2 := by
  let e : {k : Fin n // k ≠ i ∧ k ≠ j} ≃
      {k : Fin n // k ∈ Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j} :=
    { toFun := fun k ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
      invFun := fun k ↦ ⟨k.1, (Finset.mem_filter.mp k.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, card_filter_ne_ne hij]

private lemma sum_filter_ne_ne_eq_sum_subtype {n : ℕ} {i j : Fin n} (f : Fin n → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j), f k =
      ∑ k : {k : Fin n // k ≠ i ∧ k ≠ j}, f k.1 := by
  rw [← Finset.sum_coe_sort (Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j)]
  let e : {k : Fin n // k ≠ i ∧ k ≠ j} ≃
      {k : Fin n // k ∈ Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j} :=
    { toFun := fun k ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
      invFun := fun k ↦ ⟨k.1, (Finset.mem_filter.mp k.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

private lemma tendsto_sub_two_div_self :
    Tendsto (fun n : ℕ ↦ ((n - 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 - 2 * (n : ℝ)⁻¹) atTop (𝓝 (1 - 2 * 0)) :=
    tendsto_const_nhds.sub
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul 2)
  rw [mul_zero, sub_zero] at hinv
  refine hinv.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hn]
  push_cast
  field_simp [hn0]

private lemma tendsto_self_div_sub_two :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
  simpa using tendsto_sub_two_div_self.inv₀ one_ne_zero

private lemma tendsto_np_of_np_sq_mul_one_sub {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) hp
  have hp0 : 0 ≤ (p n : ℝ) := (p n).2.1
  have hp1 : (p n : ℝ) ≤ 1 := (p n).2.2
  have h1p0 : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr hp1
  have h1p1 : 1 - (p n : ℝ) ≤ 1 := sub_le_self 1 hp0
  have hsq : (p n : ℝ) ^ 2 ≤ (p n : ℝ) := by nlinarith
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  calc (n : ℝ) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ))
      ≤ (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hn0) h1p0
    _ ≤ (n : ℝ) * (p n : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h1p1 (mul_nonneg hn0 hp0)
    _ = (n : ℝ) * (p n : ℝ) := mul_one _

private lemma tendsto_p_zero_and_np_of_np_sq {p : ℕ → unitInterval} {lam : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2) atTop (𝓝 lam)) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop := by
  have hp_sq0 : Tendsto (fun n : ℕ ↦ (p n : ℝ) ^ 2) atTop (𝓝 0) := by
    have h := hp.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h
    refine h.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only [Function.comp_apply]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0]
  have hp0 : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hp_sq0
    rw [Real.sqrt_zero] at hs
    exact hs.congr fun n ↦ Real.sqrt_sq (p n).2.1
  refine ⟨hp0, tendsto_atTop.mpr fun M ↦ ?_⟩
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have h1 := hp.eventually (lt_mem_nhds (half_lt_self hlam))
  have h2 := hp0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < lam / (2 * M')))
  filter_upwards [h1, h2] with n hn1 hn2
  have hp_pos : 0 < (p n : ℝ) := by
    by_contra hp_le
    have hp_zero : (p n : ℝ) = 0 := le_antisymm (not_lt.mp hp_le) (p n).2.1
    simp only [hp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hn1
    linarith
  have hlt : M' < (n : ℝ) * (p n : ℝ) := by
    have h1 : lam / 2 / (lam / (2 * M')) < (n : ℝ) * (p n : ℝ) ^ 2 / (lam / (2 * M')) :=
      div_lt_div_of_pos_right hn1 (by positivity)
    have h2 : (n : ℝ) * (p n : ℝ) ^ 2 / (lam / (2 * M')) ≤
        (n : ℝ) * (p n : ℝ) ^ 2 / (p n : ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) hp_pos hn2.le
    have hdiv : lam / 2 / (lam / (2 * M')) < (n : ℝ) * (p n : ℝ) ^ 2 / (p n : ℝ) :=
      lt_of_lt_of_le h1 h2
    have hlhs : lam / 2 / (lam / (2 * M')) = M' := by
      field_simp [hlam.ne', hM'.ne']
    have hrhs : (n : ℝ) * (p n : ℝ) ^ 2 / (p n : ℝ) = (n : ℝ) * (p n : ℝ) := by
      field_simp [hp_pos.ne']
    linarith
  exact (le_max_left M 1).trans hlt.le

private lemma tendsto_p_one_and_np_of_n_one_sub {p : ℕ → unitInterval} {c : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop := by
  have h1p0 : Tendsto (fun n : ℕ ↦ 1 - (p n : ℝ)) atTop (𝓝 0) := by
    have h := hp.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h
    refine h.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only [Function.comp_apply]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0]
  have hp1 : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h1p0
    rw [sub_zero] at h
    exact h.congr fun n ↦ by ring
  refine ⟨hp1, tendsto_atTop_mono' atTop ?_
    ((tendsto_natCast_atTop_atTop).atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))⟩
  filter_upwards [hp1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
  exact mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg n)

private lemma tendsto_prob_const_mul_sub_one {p : ℕ → unitInterval}
    {a : ℕ → ℝ} {S : ∀ {n : ℕ}, SimpleGraph (Fin n) → ℝ}
    (ha : Tendsto a atTop (𝓝 1))
    (hS : ∀ ε > 0, Tendsto (fun n ↦ (G(Fin n, p n)).real {G | ε ≤ |S G - 1|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (G(Fin n, p n)).real {G | ε ≤ |a n * S G - 1|}) atTop (𝓝 0) := by
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hS (ε / 4) (by positivity))
  filter_upwards [ha.eventually (Metric.ball_mem_nhds 1
      (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε))),
    ha.eventually (Metric.ball_mem_nhds 1 zero_lt_one)] with n ha1 ha2
  refine measureReal_mono fun G hG ↦ ?_
  simp only [Set.mem_ofPred_eq] at hG ⊢
  rw [Real.dist_eq] at ha1 ha2
  have ha_le : |a n| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (a n) 1
    rw [abs_one] at this
    linarith
  have ha_eps : |a n - 1| < ε / 2 := lt_of_lt_of_le ha1 (min_le_right _ _)
  have hsplit : a n * S G - 1 = a n * (S G - 1) + (a n - 1) := by ring
  have htri : |a n * S G - 1| ≤ |a n| * |S G - 1| + |a n - 1| := by
    rw [hsplit, ← abs_mul]
    exact abs_add_le _ _
  have hprod : ε / 2 ≤ 2 * |S G - 1| := by
    have h1 : ε / 2 < |a n| * |S G - 1| := by linarith
    have h2 : |a n| * |S G - 1| ≤ 2 * |S G - 1| := mul_le_mul_of_nonneg_right ha_le (abs_nonneg _)
    linarith
  linarith

private lemma tendsto_prob_const_sub {p : ℕ → unitInterval} {a : ℕ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 c)) :
    ∀ ε > 0, Tendsto (fun n ↦ (G(Fin n, p n)).real {_G : SimpleGraph (Fin n) | ε ≤ |a n - c|})
      atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ha.eventually (Metric.ball_mem_nhds c hε)] with n hn
  rw [Real.dist_eq] at hn
  have hemp : {_G : SimpleGraph (Fin n) | ε ≤ |a n - c|} = ∅ := by
    ext _
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hn
  simp [hemp]

end Helpers

/-! ### 2. Union-neighborhood concentration in probability -/

section UnionConcentration

/-- Under $n p_n \to \infty$, the ratio $T_{ij}^{(n)} / ((n - 2) p_n (2 - p_n))$ converges to `1` in
`G(Fin n, p n)`-probability. -/
theorem tendsto_prob_pairUnionCount_div {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop)
    (i j : ∀ {n : ℕ}, 2 ≤ n → Fin n) (hij : ∀ {n} (hn : 2 ≤ n), i hn ≠ j hn) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ∃ hn : 2 ≤ n, ε ≤ |(pairUnionCount G (i hn) (j hn) : ℝ) /
          (((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ))) - 1|})
        atTop (𝓝 0) := by
  intro ε hε
  let μ : ℕ → ℝ := fun n ↦ ((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ))
  have hμ_top : Tendsto μ atTop atTop := by
    have hhalf : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (p n : ℝ)) / 2) atTop atTop :=
      hp.atTop_div_const (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hhalf
    filter_upwards [eventually_ge_atTop 4] with n hn4
    have hn2_ge : (n : ℝ) / 2 ≤ ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    have h2p : (1 : ℝ) ≤ 2 - (p n : ℝ) := two_sub_coe_ge_one (p n)
    calc ((n : ℝ) * (p n : ℝ)) / 2
        = ((n : ℝ) / 2) * (p n : ℝ) * 1 := by ring
      _ ≤ ((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hn2_ge (p n).2.1) h2p zero_le_one ?_
          exact mul_nonneg (Nat.cast_nonneg _) (p n).2.1
  have hbound : Tendsto (fun n ↦ 1 / (ε ^ 2 * μ n)) atTop (𝓝 0) := by
    have hden : Tendsto (fun n ↦ ε ^ 2 * μ n) atTop atTop :=
      hμ_top.const_mul_atTop (sq_pos_of_pos hε)
    refine (tendsto_inv_atTop_zero.comp hden).congr fun n ↦ ?_
    simp [one_div]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound
  filter_upwards [hμ_top.eventually_gt_atTop 0, eventually_ge_atTop 3] with n hμ_pos hn3
  have hn2 : 2 ≤ n := by omega
  let T : SimpleGraph (Fin n) → ℝ := fun G ↦ (pairUnionCount G (i hn2) (j hn2) : ℝ)
  let Y : SimpleGraph (Fin n) → ℝ := fun G ↦ T G / μ n - 1
  have hY_mem : MemLp Y 2 G(Fin n, p n) := memLp_two_binomialRandom_fun (p n) Y
  have hT_mem : MemLp T 2 G(Fin n, p n) := memLp_two_binomialRandom_fun (p n) T
  have hT_int : ∫ G, T G ∂G(Fin n, p n) = μ n := integral_pairUnionCount (p n) (hij hn2)
  have hY_sq : ∫ G, ‖Y G‖ ^ 2 ∂G(Fin n, p n) ≤ 1 / μ n := by
    have hrew : (fun G ↦ ‖Y G‖ ^ 2) = fun G ↦ (μ n)⁻¹ ^ 2 * (T G - μ n) ^ 2 := by
      ext G
      rw [Real.norm_eq_abs, sq_abs]
      dsimp only [Y]
      field_simp [hμ_pos.ne']
    have hvar_int : ∫ G, (T G - μ n) ^ 2 ∂G(Fin n, p n) = Var[T; G(Fin n, p n)] := by
      rw [← hT_int, ← variance_eq_integral hT_mem.aemeasurable]
    have hvar : Var[T; G(Fin n, p n)] =
        (p n : ℝ) * (2 - (p n : ℝ)) * (1 - (p n : ℝ)) ^ 2 * ((n - 2 : ℕ) : ℝ) :=
      variance_pairUnionCount (p n) (hij hn2)
    rw [hrew, integral_const_mul, hvar_int, hvar]
    have h1p : (1 - (p n : ℝ)) ^ 2 ≤ 1 := by
      have hp0 : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
      have hp1 : 1 - (p n : ℝ) ≤ 1 := sub_le_self 1 (p n).2.1
      nlinarith
    have heq : (μ n)⁻¹ ^ 2 * ((p n : ℝ) * (2 - (p n : ℝ)) * (1 - (p n : ℝ)) ^ 2 *
        ((n - 2 : ℕ) : ℝ)) = (1 - (p n : ℝ)) ^ 2 / μ n := by
      dsimp only [μ]
      field_simp [hμ_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right h1p hμ_pos.le
  have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hY_mem.norm.integrable_sq hε
  have hsub : {G : SimpleGraph (Fin n) |
      ∃ hn : 2 ≤ n, ε ≤ |(pairUnionCount G (i hn) (j hn) : ℝ) / μ n - 1|} =
      {G : SimpleGraph (Fin n) | ε ≤ ‖Y G‖} := by
    ext G
    simp only [Set.mem_ofPred_eq, Y, T, Real.norm_eq_abs]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hn2, h⟩⟩
  rw [hsub, Measure.real]
  have hle : (G(Fin n, p n) {G | ε ≤ ‖Y G‖}).toReal ≤
      (ENNReal.ofReal ((∫ G, ‖Y G‖ ^ 2 ∂G(Fin n, p n)) / ε ^ 2)).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  have hint_nn : 0 ≤ (∫ G, ‖Y G‖ ^ 2 ∂G(Fin n, p n)) / ε ^ 2 :=
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg ε)
  rw [ENNReal.toReal_ofReal hint_nn] at hle
  calc (G(Fin n, p n) {G | ε ≤ ‖Y G‖}).toReal
      ≤ (∫ G, ‖Y G‖ ^ 2 ∂G(Fin n, p n)) / ε ^ 2 := hle
    _ ≤ (1 / μ n) / ε ^ 2 := div_le_div_of_nonneg_right hY_sq (sq_nonneg ε)
    _ = 1 / (ε ^ 2 * μ n) := by rw [div_div, mul_comm (μ n)]

/-- Under $n p_n \to \infty$, the probability of an empty union neighborhood
$T_{ij}^{(n)} = 0$ tends to `0`. -/
theorem tendsto_prob_pairUnionCount_eq_zero {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop)
    (i j : ∀ {n : ℕ}, 2 ≤ n → Fin n) (hij : ∀ {n} (hn : 2 ≤ n), i hn ≠ j hn) :
    Tendsto (fun n ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
      ∃ hn : 2 ≤ n, pairUnionCount G (i hn) (j hn) = 0}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun G hG ↦ ?_)
    (tendsto_prob_pairUnionCount_div hp i j hij 1 zero_lt_one)
  rcases hG with ⟨hn, hT⟩
  refine ⟨hn, ?_⟩
  simp [hT]

/-- Under $n p_n \to \infty$, the reciprocal ratio $((n - 2) p_n (2 - p_n)) / T_{ij}^{(n)}$
converges to `1` in `G(Fin n, p n)`-probability. -/
theorem tendsto_prob_div_pairUnionCount {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop)
    (i j : ∀ {n : ℕ}, 2 ≤ n → Fin n) (hij : ∀ {n} (hn : 2 ≤ n), i hn ≠ j hn) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ∃ hn : 2 ≤ n, ε ≤ |(((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ))) /
          (pairUnionCount G (i hn) (j hn) : ℝ) - 1|})
        atTop (𝓝 0) := by
  intro ε hε
  let δ : ℝ := min (1 / 2 : ℝ) (ε / 2)
  have hδ : 0 < δ := lt_min (by positivity) (half_pos hε)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_prob_pairUnionCount_div hp i j hij δ hδ)
  filter_upwards [hp.eventually_gt_atTop 2] with n hn_gt
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hn_le : (n : ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
    have hnp_le : (n : ℝ) * (p n : ℝ) ≤ (n : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg n) (p n).2.2
    linarith
  have hp_pos : 0 < (p n : ℝ) := by
    by_contra hp_le
    have hp0 : (p n : ℝ) = 0 := le_antisymm (not_lt.mp hp_le) (p n).2.1
    simp only [hp0, mul_zero] at hn_gt
    linarith
  have hμ_pos : 0 < ((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hp_pos) (two_sub_coe_pos (p n))
  refine measureReal_mono fun G ⟨hn, hG⟩ ↦ ⟨hn, ?_⟩
  by_contra! hlt
  set μ : ℝ := ((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ))
  set T : ℝ := (pairUnionCount G (i hn) (j hn) : ℝ)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / 2 := min_le_right _ _
  have h_low : 1 / 2 < T / μ := by linarith [(abs_lt.mp hlt).1]
  have hT_pos : 0 < T := by
    have := mul_lt_mul_of_pos_right h_low hμ_pos
    rw [div_mul_cancel₀ _ hμ_pos.ne'] at this
    linarith
  have hTμ_pos : 0 < T / μ := div_pos hT_pos hμ_pos
  have h_id : |μ / T - 1| = |T / μ - 1| / (T / μ) := by
    have heq : μ / T - 1 = -(T / μ - 1) / (T / μ) := by
      field_simp [hμ_pos.ne', hT_pos.ne']
      ring
    rw [heq, abs_div, abs_neg, abs_of_pos hTμ_pos]
  have hdiv_lt : |T / μ - 1| / (T / μ) < ε := by
    have h1 : |T / μ - 1| < ε / 2 := lt_of_lt_of_le hlt hδ2
    have h2 : |T / μ - 1| / (T / μ) < (ε / 2) / (1 / 2) := by
      have hnum : |T / μ - 1| / (T / μ) ≤ |T / μ - 1| / (1 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h_low.le
      have hden : |T / μ - 1| / (1 / 2) < (ε / 2) / (1 / 2) :=
        div_lt_div_of_pos_right h1 (by positivity)
      exact lt_of_le_of_lt hnum hden
    linarith
  linarith [h_id, hdiv_lt]

end UnionConcentration

/-! ### 3. Main asymptotic distribution theorems -/

section MainTheorems

/-- Asymptotic normality of the pairwise Jaccard index in the regime
$n p_n^2 (1 - p_n) \to \infty$. -/
theorem theorem1_part_i {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop)
    (i j : ∀ {n : ℕ}, 2 ≤ n → Fin n) (hij : ∀ {n} (hn : 2 ≤ n), i hn ≠ j hn)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        if hn : 2 ≤ n then
          Real.sqrt ((n : ℝ) * (2 - (p n : ℝ)) ^ 3 / (2 * (1 - (p n : ℝ)))) *
            (pairJaccardIndex (p n) G (i hn) (j hn) - (p n : ℝ) / (2 - (p n : ℝ)))
        else 0)
      atTop Z (fun n ↦ G(Fin n, p n)) P' := by
  classical
  have hp_np : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop :=
    tendsto_np_of_np_sq_mul_one_sub hp
  let k : ℕ → ℕ := fun n ↦ if 2 ≤ n then n - 2 else 0
  let v : ℕ → ℝ := fun n ↦
    2 * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) * (2 - (p n : ℝ))
  let sd : ℕ → ℝ := fun n ↦ Real.sqrt (((n - 2 : ℕ) : ℝ) * v n)
  let e : ∀ n (hn : 2 ≤ n), Fin (n - 2) ≃ {w : Fin n // w ≠ i hn ∧ w ≠ j hn} :=
    fun n hn ↦ (Fintype.equivFinOfCardEq (card_subtype_ne_ne (hij hn))).symm
  let X : (n : ℕ) → ℕ → SimpleGraph (Fin n) → ℝ := fun n m G ↦
    if hn : 2 ≤ n then
      if hm : m < n - 2 then
        centeredPairContrib (p n) G (i hn) (j hn) (e n hn ⟨m, hm⟩).1 / sd n
      else 0
    else 0
  have hX_mem : ∀ n m, MemLp (X n m) 2 G(Fin n, p n) := fun n m ↦
    memLp_two_binomialRandom_fun (p n) (X n m)
  have hsd_top : Tendsto sd atTop atTop := by
    have hsdsq_top : Tendsto (fun n : ℕ ↦ ((n - 2 : ℕ) : ℝ) * v n) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hp
      filter_upwards [eventually_ge_atTop 4] with n hn4
      have hn2_ge : (n : ℝ) / 2 ≤ ((n - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith
      have hp0 : 0 ≤ (p n : ℝ) := (p n).2.1
      have h1p0 : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
      have h2p : (1 : ℝ) ≤ 2 - (p n : ℝ) := two_sub_coe_ge_one (p n)
      calc (n : ℝ) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ))
          = ((n : ℝ) / 2) * (2 * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) * 1) := by ring
        _ ≤ ((n - 2 : ℕ) : ℝ) * v n := by
            refine mul_le_mul hn2_ge ?_
              (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) h1p0) zero_le_one)
              (Nat.cast_nonneg _)
            dsimp only [v]
            exact mul_le_mul_of_nonneg_left h2p
              (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) h1p0)
    exact Real.tendsto_sqrt_atTop.comp hsdsq_top
  have hLindeberg : IsLindebergArray X k (fun n ↦ G(Fin n, p n)) := by
    rw [isLindebergArray_iff]
    refine ⟨fun n m _ ↦ hX_mem n m, fun ε hε ↦ ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsd_top.eventually_gt_atTop (2 / ε)] with n hnsd
    have hsd_pos : 0 < sd n := lt_trans (div_pos two_pos hε) hnsd
    symm
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hemp : {G : SimpleGraph (Fin n) | ε < |X n m G|} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      dsimp only [X]
      split_ifs with hn hm
      · rw [abs_div, abs_of_pos hsd_pos, div_le_iff₀ hsd_pos]
        have hlt : 2 < ε * sd n := (div_lt_iff₀' hε).mp hnsd
        exact (abs_centeredPairContrib_le (p n) G (i hn) (j hn) _).trans hlt.le
      · simp [hε.le]
      · simp [hε.le]
    simp [hemp]
  have hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) G(Fin n, p n) := by
    intro n
    by_cases hn : 2 ≤ n
    · have hk : k n = n - 2 := by simp [k, hn]
      let idx : Finset.range (k n) → {w : Fin n // w ≠ i hn ∧ w ≠ j hn} := fun m ↦
        e n hn ⟨m.1, hk ▸ Finset.mem_range.mp m.2⟩
      have hidx : Function.Injective idx := by
        intro m₁ m₂ hm
        have hfin : (⟨m₁.1, hk ▸ Finset.mem_range.mp m₁.2⟩ : Fin (n - 2)) =
            ⟨m₂.1, hk ▸ Finset.mem_range.mp m₂.2⟩ := (e n hn).injective hm
        exact Subtype.ext (congrArg Fin.val hfin)
      have hbase :=
        ((iIndepFun_centeredPairContrib_binomialRandom (p n) (i hn) (j hn)).precomp hidx).comp
          (fun _ x ↦ x / sd n) (fun _ ↦ measurable_id.div_const _)
      have heq : (fun m : Finset.range (k n) ↦
          (fun x ↦ x / sd n) ∘ fun G ↦ centeredPairContrib (p n) G (i hn) (j hn) (idx m).1) =
          (Finset.range (k n)).restrict (X n) := by
        ext m G
        have hm : m.1 < n - 2 := hk ▸ Finset.mem_range.mp m.2
        simp [Finset.restrict, X, hn, hm, idx]
      rwa [heq] at hbase
    · have hk : k n = 0 := by simp [k, hn]
      have : Subsingleton (Finset.range (k n)) := by
        rw [hk, Finset.range_zero]
        infer_instance
      exact iIndepFun.of_subsingleton
  have hmean : ∀ n, ∀ m < k n, ∫ G, X n m G ∂G(Fin n, p n) = 0 := by
    intro n m hm
    have hn : 2 ≤ n := by
      by_contra hnot
      simp [k, hnot] at hm
    have hm' : m < n - 2 := by
      simpa [k, hn] using hm
    simp only [X, hn, hm', ↓reduceDIte]
    rw [integral_div, integral_centeredPairContrib (p n) (hij hn)
      (e n hn ⟨m, hm'⟩).2.1 (e n hn ⟨m, hm'⟩).2.2, zero_div]
  have hvar :
      Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n), ∫ G, X n m G ^ 2 ∂G(Fin n, p n))
        atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsd_top.eventually_gt_atTop 0, eventually_ge_atTop 3] with n hsd_pos hn3
    have hn : 2 ≤ n := by omega
    have hk : k n = n - 2 := by simp [k, hn]
    have hsdsq_pos : 0 < ((n - 2 : ℕ) : ℝ) * v n := by
      by_contra hle
      have h0 : sd n = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle)
      linarith
    have hterm : ∀ m ∈ Finset.range (k n),
        ∫ G, X n m G ^ 2 ∂G(Fin n, p n) = (((n - 2 : ℕ) : ℝ))⁻¹ := fun m hm ↦ by
      have hm' : m < n - 2 := hk ▸ Finset.mem_range.mp hm
      have hrew : (fun G ↦ X n m G ^ 2) =
          fun G ↦ (sd n)⁻¹ ^ 2 * centeredPairContrib (p n) G (i hn) (j hn)
            (e n hn ⟨m, hm'⟩).1 ^ 2 := by
        ext G
        simp [X, hn, hm', div_eq_inv_mul, mul_pow]
      rw [hrew, integral_const_mul, integral_sq_centeredPairContrib (p n) (hij hn)
        (e n hn ⟨m, hm'⟩).2.1 (e n hn ⟨m, hm'⟩).2.2]
      have hsq : sd n ^ 2 = ((n - 2 : ℕ) : ℝ) * v n := Real.sq_sqrt hsdsq_pos.le
      dsimp only [v] at hsq hsdsq_pos ⊢
      rw [inv_pow, hsq]
      have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hv_ne : v n ≠ 0 := fun hv0 ↦ by simp [v, hv0] at hsdsq_pos
      have hp_ne : (p n : ℝ) ≠ 0 := fun h0 ↦ hv_ne (by simp [v, h0])
      have h1p_ne : 1 - (p n : ℝ) ≠ 0 := fun h1 ↦ hv_ne (by simp [v, h1])
      have h2p_ne : 2 - (p n : ℝ) ≠ 0 := (two_sub_coe_pos (p n)).ne'
      field_simp [hn2_pos.ne', hp_ne, h1p_ne, h2p_ne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, hk, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_pos.mpr (by omega)).ne', NNReal.coe_one]
  have hU_dist :
      TendstoInDistribution (fun n G ↦ ∑ m ∈ Finset.range (k n), X n m G)
        atTop Z (fun n ↦ G(Fin n, p n)) P' :=
    hLindeberg.tendstoInDistribution_sum hindep hmean hvar hZ
  let W : ∀ {n : ℕ}, SimpleGraph (Fin n) → ℝ := fun {n} G ↦
    if hn : 2 ≤ n then
      Real.sqrt ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) *
        (((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)) /
          (pairUnionCount G (i hn) (j hn) : ℝ))
    else 1
  have hW_prob : ∀ ε > 0,
      Tendsto (fun n ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ε ≤ |W G - 1|})
        atTop (𝓝 0) := by
    have hsqrt_tend :
        Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n - 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto 1).comp tendsto_self_div_sub_two
    have hW_core := tendsto_prob_const_mul_sub_one
      (p := p) (S := fun {n} G ↦
        if hn : 2 ≤ n then
          ((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)) /
            (pairUnionCount G (i hn) (j hn) : ℝ)
        else 1)
      hsqrt_tend (fun ε hε ↦ ?_)
    · intro ε hε
      refine (hW_core ε hε).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      refine congrArg (G(Fin n, p n)).real (Set.ext fun G ↦ ?_)
      simp [W, hn]
    · refine (tendsto_prob_div_pairUnionCount hp_np i j hij ε hε).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      refine congrArg (G(Fin n, p n)).real (Set.ext fun G ↦ ?_)
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hn', h⟩ ↦ by simpa [hn'] using h, fun h ↦ ⟨hn, by simpa [hn] using h⟩⟩
  have hUW_dist :
      TendstoInDistribution (fun n G ↦ (∑ m ∈ Finset.range (k n), X n m G) * W G)
        atTop Z (fun n ↦ G(Fin n, p n)) P' := by
    have hprod := hU_dist.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (c := (1 : ℝ)) (g := fun q : ℝ × ℝ ↦ q.1 * q.2) (by fun_prop)
      (fun n ↦ (SimpleGraph.measurable_of_fintype_simpleGraph _).aemeasurable)
      (fun ε hε ↦ by simpa only [Real.dist_eq] using hW_prob ε hε)
    simpa only [mul_one] using hprod
  have hY_aem : ∀ n, AEMeasurable (fun G : SimpleGraph (Fin n) ↦
      if hn : 2 ≤ n then
        Real.sqrt ((n : ℝ) * (2 - (p n : ℝ)) ^ 3 / (2 * (1 - (p n : ℝ)))) *
          (pairJaccardIndex (p n) G (i hn) (j hn) - (p n : ℝ) / (2 - (p n : ℝ)))
      else 0) G(Fin n, p n) := fun n ↦
    (SimpleGraph.measurable_of_fintype_simpleGraph _).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hUW_dist hY_aem fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hp.eventually_gt_atTop 0, eventually_ge_atTop 3] with n hpos hn3
  have hn : 2 ≤ n := by omega
  have hp_pos : 0 < (p n : ℝ) := by
    by_contra hle
    have h0 : (p n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (p n).2.1
    simp [h0] at hpos
  have h1p_pos : 0 < 1 - (p n : ℝ) := by
    by_contra hle
    have h1 : 1 - (p n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (sub_nonneg.mpr (p n).2.2)
    simp [h1] at hpos
  have h2p_pos : 0 < 2 - (p n : ℝ) := two_sub_coe_pos (p n)
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsd_pos : 0 < sd n := Real.sqrt_pos.mpr (by dsimp [sd, v]; positivity)
  have heq_fn : ∀ G : SimpleGraph (Fin n),
      (if hn' : 2 ≤ n then
        Real.sqrt ((n : ℝ) * (2 - (p n : ℝ)) ^ 3 / (2 * (1 - (p n : ℝ)))) *
          (pairJaccardIndex (p n) G (i hn') (j hn') - (p n : ℝ) / (2 - (p n : ℝ)))
      else 0) = (∑ m ∈ Finset.range (k n), X n m G) * W G := by
    intro G
    simp only [hn, ↓reduceDIte]
    have hsum_X : ∑ m ∈ Finset.range (k n), X n m G =
        ((2 - (p n : ℝ)) * (pairCommonCount G (i hn) (j hn) : ℝ) -
          (p n : ℝ) * (pairUnionCount G (i hn) (j hn) : ℝ)) / sd n := by
      have hk : k n = n - 2 := by simp [k, hn]
      rw [hk, ← Finset.sum_coe_sort (Finset.range (n - 2))]
      have hcoe : (∑ m : Finset.range (n - 2), X n m.1 G) =
          (∑ m : Finset.range (n - 2),
            centeredPairContrib (p n) G (i hn) (j hn)
              (e n hn ⟨m.1, Finset.mem_range.mp m.2⟩).1) / sd n := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm : m.1 < n - 2 := Finset.mem_range.mp m.2
        simp [X, hn, hm]
      rw [hcoe]
      congr 1
      rw [← sum_centeredPairContrib (p n) G (i hn) (j hn), sum_filter_ne_ne_eq_sum_subtype]
      let eR : {m : ℕ // m ∈ Finset.range (n - 2)} ≃ {w : Fin n // w ≠ i hn ∧ w ≠ j hn} :=
        { toFun := fun m ↦ e n hn ⟨m.1, Finset.mem_range.mp m.2⟩
          invFun := fun w ↦ ⟨((e n hn).symm w).1, Finset.mem_range.mpr ((e n hn).symm w).2⟩
          left_inv := fun m ↦ by ext; simp
          right_inv := fun w ↦ by simp }
      exact Fintype.sum_equiv eR _ _ fun _ ↦ rfl
    rw [hsum_X, pairJaccardIndex_sub_eq]
    dsimp only [W]
    simp only [hn, ↓reduceDIte]
    by_cases hT0 : pairUnionCount G (i hn) (j hn) = 0
    · simp [hT0]
    · have hT_pos : (0 : ℝ) < (pairUnionCount G (i hn) (j hn) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
      have hsqrt_id :
          Real.sqrt ((n : ℝ) * (2 - (p n : ℝ)) ^ 3 / (2 * (1 - (p n : ℝ)))) / (2 - (p n : ℝ)) =
            Real.sqrt ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) *
              (((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ))) / sd n := by
        have hlhs_nn : 0 ≤ Real.sqrt ((n : ℝ) * (2 - (p n : ℝ)) ^ 3 / (2 * (1 - (p n : ℝ)))) /
            (2 - (p n : ℝ)) := by positivity
        have hrhs_nn : 0 ≤ Real.sqrt ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) *
            (((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ))) / sd n := by positivity
        refine (sq_eq_sq₀ hlhs_nn hrhs_nn).mp ?_
        rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        have hsdsq : sd n ^ 2 = ((n - 2 : ℕ) : ℝ) * v n :=
          Real.sq_sqrt (by dsimp [v]; positivity)
        rw [hsdsq]
        dsimp only [v]
        field_simp [h2p_pos.ne', h1p_pos.ne', hn2_pos.ne', hp_pos.ne']
      set D : ℝ := (2 - (p n : ℝ)) * (pairCommonCount G (i hn) (j hn) : ℝ) -
          (p n : ℝ) * (pairUnionCount G (i hn) (j hn) : ℝ)
      set T : ℝ := (pairUnionCount G (i hn) (j hn) : ℝ)
      calc Real.sqrt ((n : ℝ) * (2 - (p n : ℝ)) ^ 3 / (2 * (1 - (p n : ℝ)))) *
            (D / ((2 - (p n : ℝ)) * T))
          = (Real.sqrt ((n : ℝ) * (2 - (p n : ℝ)) ^ 3 / (2 * (1 - (p n : ℝ)))) /
              (2 - (p n : ℝ))) * (D / T) := by field_simp [h2p_pos.ne', hT_pos.ne']
        _ = (Real.sqrt ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) *
              (((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ))) / sd n) * (D / T) := by
            rw [hsqrt_id]
        _ = (D / sd n) * (Real.sqrt ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) *
              (((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)) / T)) := by ring
  rw [show {ω : SimpleGraph (Fin n) | ε ≤ dist (if hn' : 2 ≤ n then
        Real.sqrt ((n : ℝ) * (2 - (p n : ℝ)) ^ 3 / (2 * (1 - (p n : ℝ)))) *
          (pairJaccardIndex (p n) ω (i hn') (j hn') - (p n : ℝ) / (2 - (p n : ℝ)))
      else 0) ((∑ m ∈ Finset.range (k n), X n m ω) * W ω)} = ∅ from by
    ext G
    simp only [Set.mem_ofPred_eq, heq_fn G, _root_.dist_self, hε.not_ge,
      Set.mem_empty_iff_false]]
  simp

/-- Poisson limit of the rescaled pairwise Jaccard index in the regime $n p_n^2 \to \lambda > 0$. -/
theorem theorem1_part_ii {p : ℕ → unitInterval} {lam : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2) atTop (𝓝 lam)) (hlam : 0 < lam)
    (i j : ∀ {n : ℕ}, 2 ≤ n → Fin n) (hij : ∀ {n} (hn : 2 ≤ n), i hn ≠ j hn)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z ((poissonMeasure ⟨lam, hlam.le⟩).map Nat.cast) P') :
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        if hn : 2 ≤ n then
          2 * (n : ℝ) * (p n : ℝ) * pairJaccardIndex (p n) G (i hn) (j hn)
        else 0)
      atTop Z (fun n ↦ G(Fin n, p n)) P' := by
  obtain ⟨hp0, hp_np⟩ := tendsto_p_zero_and_np_of_np_sq hp hlam
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  let q : ℕ → unitInterval := fun m ↦ p (m + 2) ^ 2
  have hq_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) * (q m : ℝ)) atTop (𝓝 (lamNN : ℝ)) := by
    have hshift : Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * (p (m + 2) : ℝ) ^ 2) atTop (𝓝 lam) :=
      hp.comp (tendsto_add_atTop_nat 2)
    have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m + 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
      have h := tendsto_sub_two_div_self.comp (tendsto_add_atTop_nat 2)
      simpa only [Function.comp_def, Nat.add_sub_cancel] using h
    have hmul := hratio.mul hshift
    rw [one_mul] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨1, fun m _ ↦ ?_⟩)
    dsimp only [q]
    rw [coe_sq_unitInterval]
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm2]
  have hbin_lim := tendsto_binomial_poissonMeasure hq_lim
  have hbin_sub :
      Tendsto (fun n : ℕ ↦ (binomial (n - 2) (p n ^ 2)).toProbabilityMeasure)
        atTop (𝓝 (poissonMeasure lamNN).toProbabilityMeasure) := by
    have hsub_top : Tendsto (fun n : ℕ ↦ n - 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 2, fun n hn ↦ by omega⟩
    have hcomp := hbin_lim.comp hsub_top
    refine hcomp.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    dsimp only [Function.comp_def, q]
    simp only [Nat.sub_add_cancel hn]
  let S : (n : ℕ) → SimpleGraph (Fin n) → ℝ := fun n G ↦
    if hn : 2 ≤ n then (pairCommonCount G (i hn) (j hn) : ℝ) else 0
  have hS_dist : TendstoInDistribution S atTop Z (fun n ↦ G(Fin n, p n)) P' := by
    have hmap_lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n ↦ (binomial (n - 2) (p n ^ 2)).toProbabilityMeasure)
      (poissonMeasure lamNN).toProbabilityMeasure hbin_sub
      (continuous_of_discreteTopology : Continuous (Nat.cast : ℕ → ℝ))
    refine ⟨fun n ↦ (SimpleGraph.measurable_of_fintype_simpleGraph _).aemeasurable,
      hZ.aemeasurable, ?_⟩
    rw [show (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
        (poissonMeasure lamNN).toProbabilityMeasure.map (Nat.cast : ℕ → ℝ) from
      Subtype.ext hZ.map_eq]
    refine hmap_lim.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    refine Subtype.ext ?_
    have hlaw : HasLaw (S n) Bin(ℝ, n - 2, p n ^ 2) G(Fin n, p n) := by
      have heq : S n = fun G ↦ (pairCommonCount G (i hn) (j hn) : ℝ) := by
        ext G; simp [S, hn]
      rw [heq]
      exact hasLaw_cast_pairCommonCount_binomial (p n) (hij hn)
    exact hlaw.map_eq.symm
  let W : ∀ {n : ℕ}, SimpleGraph (Fin n) → ℝ := fun {n} G ↦
    if hn : 2 ≤ n then 2 * (n : ℝ) * (p n : ℝ) / (pairUnionCount G (i hn) (j hn) : ℝ) else 1
  have hW_prob : ∀ ε > 0,
      Tendsto (fun n ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ε ≤ |W G - 1|})
        atTop (𝓝 0) := by
    let a : ℕ → ℝ := fun n ↦ 2 * (n : ℝ) / (((n - 2 : ℕ) : ℝ) * (2 - (p n : ℝ)))
    have ha : Tendsto a atTop (𝓝 1) := by
      have h2p : Tendsto (fun n : ℕ ↦ 2 - (p n : ℝ)) atTop (𝓝 (2 - 0)) :=
        tendsto_const_nhds.sub hp0
      rw [sub_zero] at h2p
      have h := (tendsto_self_div_sub_two.const_mul 2).div h2p (by norm_num)
      rw [mul_one, div_self (by norm_num)] at h
      refine h.congr fun n ↦ ?_
      dsimp only [a, Pi.div_apply]
      rw [← mul_div_assoc, div_div, mul_comm ((n - 2 : ℕ) : ℝ) (2 - (p n : ℝ))]
    have hW_core := tendsto_prob_const_mul_sub_one
      (p := p) (S := fun {n} G ↦
        if hn : 2 ≤ n then
          ((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)) /
            (pairUnionCount G (i hn) (j hn) : ℝ)
        else 1)
      ha (fun ε hε ↦ ?_)
    · intro ε hε
      refine (hW_core ε hε).congr' ?_
      filter_upwards [hp_np.eventually_gt_atTop 2, eventually_ge_atTop 3] with n hnp hn3
      have hn : 2 ≤ n := by omega
      have hp_pos : 0 < (p n : ℝ) := by
        by_contra hle
        have h0 : (p n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (p n).2.1
        simp only [h0, mul_zero] at hnp
        linarith
      have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2p_pos : 0 < 2 - (p n : ℝ) := two_sub_coe_pos (p n)
      refine congrArg (G(Fin n, p n)).real (Set.ext fun G ↦ ?_)
      simp only [Set.mem_ofPred_eq, W, hn, ↓reduceDIte]
      have hfac : a n * (((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)) /
          (pairUnionCount G (i hn) (j hn) : ℝ)) =
          2 * (n : ℝ) * (p n : ℝ) / (pairUnionCount G (i hn) (j hn) : ℝ) := by
        dsimp only [a]
        field_simp [hn2_pos.ne', h2p_pos.ne']
      rw [hfac]
    · refine (tendsto_prob_div_pairUnionCount hp_np i j hij ε hε).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      refine congrArg (G(Fin n, p n)).real (Set.ext fun G ↦ ?_)
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hn', h⟩ ↦ by simpa [hn'] using h, fun h ↦ ⟨hn, by simpa [hn] using h⟩⟩
  have hSW_dist :
      TendstoInDistribution (fun n G ↦ S n G * W G) atTop Z (fun n ↦ G(Fin n, p n)) P' := by
    have hprod := hS_dist.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (c := (1 : ℝ)) (g := fun q : ℝ × ℝ ↦ q.1 * q.2) (by fun_prop)
      (fun n ↦ (SimpleGraph.measurable_of_fintype_simpleGraph _).aemeasurable)
      (fun ε hε ↦ by simpa only [Real.dist_eq] using hW_prob ε hε)
    simpa only [mul_one] using hprod
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hSW_dist
    (fun n ↦ (SimpleGraph.measurable_of_fintype_simpleGraph _).aemeasurable) fun ε hε ↦ ?_
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun G hG ↦ ?_)
    (tendsto_prob_pairUnionCount_eq_zero hp_np i j hij)
  simp only [Set.mem_ofPred_eq] at hG ⊢
  by_cases hn : 2 ≤ n
  · refine ⟨hn, ?_⟩
    by_contra hT0
    have heq : (if hn' : 2 ≤ n then
          2 * (n : ℝ) * (p n : ℝ) * pairJaccardIndex (p n) G (i hn') (j hn') else 0) =
        S n G * W G := by
      simp only [hn, ↓reduceDIte, S, W, pairJaccardIndex_of_pairUnionCount_ne_zero (p n) hT0]
      ring
    rw [heq, _root_.dist_self] at hG
    exact hε.not_ge hG
  · exfalso
    have heq : (if hn' : 2 ≤ n then
          2 * (n : ℝ) * (p n : ℝ) * pairJaccardIndex (p n) G (i hn') (j hn') else 0) =
        S n G * W G := by
      simp [hn, S, W]
    rw [heq, _root_.dist_self] at hG
    exact hε.not_ge hG

/-- Convergence in probability of $n p_n J_{ij}^{(n)}$ to `0` when $n p_n^2 \to 0$. -/
theorem theorem1_part_iii {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2) atTop (𝓝 0))
    (i j : ∀ {n : ℕ}, 2 ≤ n → Fin n) (hij : ∀ {n} (hn : 2 ≤ n), i hn ≠ j hn)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ∃ _hn : 2 ≤ n, ε < |if hn' : 2 ≤ n then
          (n : ℝ) * (p n : ℝ) * pairJaccardIndex (p n) G (i hn') (j hn') else 0|})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hp
  filter_upwards [hp.eventually (gt_mem_nhds hε), eventually_ge_atTop 2] with n hn_eps hn2
  have hsub : {G : SimpleGraph (Fin n) |
      ∃ _hn : 2 ≤ n, ε < |if hn' : 2 ≤ n then
        (n : ℝ) * (p n : ℝ) * pairJaccardIndex (p n) G (i hn') (j hn') else 0|} ⊆
      {G : SimpleGraph (Fin n) | 1 ≤ (pairCommonCount G (i hn2) (j hn2) : ℝ)} := by
    intro G ⟨hn, hG⟩
    simp only [Set.mem_ofPred_eq, hn, ↓reduceDIte] at hG ⊢
    have hnn : 0 ≤ (n : ℝ) * (p n : ℝ) * pairJaccardIndex (p n) G (i hn) (j hn) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (p n).2.1)
        (pairJaccardIndex_nonneg (p n) G (i hn) (j hn))
    rw [abs_of_nonneg hnn] at hG
    by_contra hlt
    rw [not_le] at hlt
    have hS0 : pairCommonCount G (i hn2) (j hn2) = 0 := by
      have hnat : pairCommonCount G (i hn2) (j hn2) < 1 := by exact_mod_cast hlt
      omega
    have hle : (n : ℝ) * (p n : ℝ) * pairJaccardIndex (p n) G (i hn2) (j hn2) ≤
        (n : ℝ) * (p n : ℝ) ^ 2 := by
      by_cases hT0 : pairUnionCount G (i hn2) (j hn2) = 0
      · rw [pairJaccardIndex_of_pairUnionCount_eq_zero (p n) hT0]
        have hdiv : (p n : ℝ) / (2 - (p n : ℝ)) ≤ (p n : ℝ) :=
          div_le_self (p n).2.1 (two_sub_coe_ge_one (p n))
        calc (n : ℝ) * (p n : ℝ) * ((p n : ℝ) / (2 - (p n : ℝ)))
            ≤ (n : ℝ) * (p n : ℝ) * (p n : ℝ) :=
              mul_le_mul_of_nonneg_left hdiv (mul_nonneg (Nat.cast_nonneg n) (p n).2.1)
          _ = (n : ℝ) * (p n : ℝ) ^ 2 := by ring
      · rw [pairJaccardIndex_of_pairUnionCount_ne_zero (p n) hT0, hS0]
        simp only [Nat.cast_zero, zero_div, mul_zero]
        exact mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := G(Fin n, p n)) (f := fun G ↦ (pairCommonCount G (i hn2) (j hn2) : ℝ))
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    (integrable_binomialRandom_fun (p n) _) 1
  rw [one_mul, integral_pairCommonCount (p n) (hij hn2)] at hmarkov
  have hcast : ((n - 2 : ℕ) : ℝ) * (p n : ℝ) ^ 2 ≤ (n : ℝ) * (p n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 2)) (sq_nonneg _)
  exact (measureReal_mono hsub).trans (hmarkov.trans hcast)

/-- Poisson limit of $n (1 - J_{ij}^{(n)})$ in the dense regime $n (1 - p_n) \to c > 0$. -/
theorem theorem1_part_iv {p : ℕ → unitInterval} {c : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop (𝓝 c)) (hc : 0 < c)
    (i j : ∀ {n : ℕ}, 2 ≤ n → Fin n) (hij : ∀ {n} (hn : 2 ≤ n), i hn ≠ j hn)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z ((poissonMeasure ⟨2 * c, by positivity⟩).map Nat.cast) P') :
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        if hn : 2 ≤ n then (n : ℝ) * (1 - pairJaccardIndex (p n) G (i hn) (j hn)) else 0)
      atTop Z (fun n ↦ G(Fin n, p n)) P' := by
  obtain ⟨hp1, hp_np⟩ := tendsto_p_one_and_np_of_n_one_sub hp
  let U : (n : ℕ) → SimpleGraph (Fin n) → ℝ := fun n G ↦
    if hn : 2 ≤ n then
      -(2 - (p n : ℝ)) * (pairCommonCount G (i hn) (j hn) : ℝ) +
        (p n : ℝ) * (pairUnionCount G (i hn) (j hn) : ℝ)
    else 0
  let f : ℕ → ℝ → ℂ := fun n t ↦
    (p n : ℂ) ^ 2 * Complex.exp (-2 * (1 - (p n : ℂ)) * (t : ℂ) * Complex.I) +
      2 * (p n : ℂ) * (1 - (p n : ℂ)) * Complex.exp ((p n : ℂ) * (t : ℂ) * Complex.I) +
      (1 - (p n : ℂ)) ^ 2
  have hchar_eq : ∀ {n : ℕ} (hn : 2 ≤ n) (t : ℝ),
      charFun ((G(Fin n, p n)).map (U n)) t = f n t ^ (n - 2) := by
    intro n hn t
    let W := {k : Fin n // k ≠ i hn ∧ k ≠ j hn}
    let V : W → SimpleGraph (Fin n) → ℝ := fun k G ↦
      -centeredPairContrib (p n) G (i hn) (j hn) k.1
    have hU_sum : U n = fun G ↦ ∑ k : W, V k G := by
      ext G
      dsimp only [U, V]
      simp only [hn, ↓reduceDIte, Finset.sum_neg_distrib]
      rw [← sum_filter_ne_ne_eq_sum_subtype, sum_centeredPairContrib]
      ring
    have hind : iIndepFun V G(Fin n, p n) :=
      (iIndepFun_centeredPairContrib_binomialRandom (p n) (i hn) (j hn)).comp
        (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
    have hmeas : ∀ k : W, AEMeasurable (V k) G(Fin n, p n) := fun _ ↦
      (SimpleGraph.measurable_of_fintype_simpleGraph _).aemeasurable
    have hprod := congr_fun (hind.charFun_map_fun_sum_eq_prod hmeas) t
    rw [hU_sum, hprod, Finset.prod_apply]
    have hterm : ∀ k : W, charFun ((G(Fin n, p n)).map (V k)) t = f n t := fun k ↦ by
      rw [charFun_apply_real, integral_map (hmeas k) (by fun_prop)]
      let f_edge : ℝ → ℝ → ℂ := fun a b ↦
        Complex.exp ((t : ℂ) * (-((2 - (p n : ℂ)) * ((a : ℂ) * (b : ℂ)) -
          (p n : ℂ) * ((max a b : ℝ) : ℂ))) * Complex.I)
      have heq : (fun G : SimpleGraph (Fin n) ↦ Complex.exp ((t : ℂ) * (V k G : ℂ) * Complex.I)) =
          fun G ↦ f_edge (edgeInd G (i hn) k.1) (edgeInd G (j hn) k.1) := by
        ext G
        dsimp only [f_edge]
        simp only [V, centeredPairContrib_def]
        push_cast
        ring
      rw [heq, integral_pair_edgeInd (p n) (hij hn) k.2.1 k.2.2]
      dsimp only [f_edge, f]
      simp only [Complex.real_smul, mul_one, mul_zero, max_self,
        max_eq_left (zero_le_one' ℝ), max_eq_right (zero_le_one' ℝ),
        sub_zero, neg_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
        Complex.ofReal_one]
      push_cast
      rw [show (t : ℂ) * -((2 - (p n : ℂ)) - (p n : ℂ)) * Complex.I =
            -2 * (1 - (p n : ℂ)) * (t : ℂ) * Complex.I by ring,
          show (t : ℂ) * -(0 - (p n : ℂ)) * Complex.I =
            (p n : ℂ) * (t : ℂ) * Complex.I by ring]
      ring
    rw [Finset.prod_congr rfl (fun k _ ↦ hterm k), Finset.prod_const, Finset.card_univ,
      card_subtype_ne_ne (hij hn)]
  have hU_char : ∀ t : ℝ,
      Tendsto (fun n ↦ charFun ((G(Fin n, p n)).map (U n)) t) atTop
        (𝓝 (charFun (P'.map (fun ω' ↦ Z ω' - 2 * c)) t)) := by
    intro t
    have hZ_sub : charFun (P'.map (fun ω' ↦ Z ω' - 2 * c)) t =
        Complex.exp (2 * (c : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) -
          (t : ℂ) * Complex.I - 1)) := by
      have hfn : (fun ω' ↦ Z ω' - 2 * c) = (fun x ↦ x + (-2 * c)) ∘ Z := by
        ext ω'; dsimp only [Function.comp_apply]; ring
      have hcomp : P'.map (fun ω' ↦ Z ω' - 2 * c) = (P'.map Z).map (· + (-2 * c)) := by
        rw [hfn, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable]
      have hZ_char : charFun (P'.map Z) t =
          Complex.exp (2 * (c : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) - 1)) := by
        rw [hZ.map_eq]
        refine (charFun_map_cast_poissonMeasure ⟨2 * c, by positivity⟩ t).trans ?_
        congr 2
        change ((2 * c : ℝ) : ℂ) = 2 * (c : ℂ)
        push_cast
        ring
      rw [hcomp, charFun_map_add_const, hZ_char]
      simp only [Real.inner_apply, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
        ← Complex.exp_add]
      congr 1
      ring
    rw [hZ_sub]
    by_cases ht : t = 0
    · subst ht
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero, sub_self, mul_zero]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have : IsProbabilityMeasure ((G(Fin n, p n)).map (U n)) :=
        (Measure.isProbabilityMeasure_map_iff
          (SimpleGraph.measurable_of_fintype_simpleGraph _).aemeasurable).mpr inferInstance
      rw [charFun_zero, probReal_univ, Complex.ofReal_one]
    · have hp1C : Tendsto (fun n : ℕ ↦ (p n : ℂ)) atTop (𝓝 1) := by
        have h := (Complex.continuous_ofReal.tendsto 1).comp hp1
        rw [Complex.ofReal_one] at h
        exact h.congr fun _ ↦ rfl
      have hnpC : Tendsto (fun n : ℕ ↦ (n : ℂ) * (1 - (p n : ℂ))) atTop (𝓝 (c : ℂ)) := by
        refine ((Complex.continuous_ofReal.tendsto c).comp hp).congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        push_cast
        rfl
      have hlim_ng : Tendsto (fun n : ℕ ↦ (n : ℂ) * (f n t - 1)) atTop
          (𝓝 (2 * (c : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) -
            (t : ℂ) * Complex.I - 1))) := by
        have hid : ∀ n : ℕ, (n : ℂ) * (f n t - 1) =
            (p n : ℂ) ^ 2 * ((n : ℂ) *
              (Complex.exp (-2 * (1 - (p n : ℂ)) * (t : ℂ) * Complex.I) - 1)) +
              2 * (p n : ℂ) * ((n : ℂ) * (1 - (p n : ℂ))) *
                (Complex.exp ((p n : ℂ) * (t : ℂ) * Complex.I) - 1) := fun n ↦ by
          dsimp only [f]
          ring
        simp_rw [hid]
        let z : ℕ → ℂ := fun n ↦ -2 * (1 - (p n : ℂ)) * (t : ℂ) * Complex.I
        have hz0 : Tendsto z atTop (𝓝 0) := by
          have h := ((tendsto_const_nhds (x := (1 : ℂ))).sub hp1C).const_mul (-2 : ℂ)
          have h' := (h.mul_const (t : ℂ)).mul_const Complex.I
          simpa [z] using h'
        have hz_ne : ∀ᶠ n in atTop, z n ≠ 0 := by
          filter_upwards [hp.eventually (lt_mem_nhds hc)] with n hn0
          have h1p_ne : 1 - (p n : ℂ) ≠ 0 := by
            intro h0
            have h1pR : 1 - (p n : ℝ) = 0 := by
              have hre := congrArg Complex.re h0
              simpa using hre
            simp only [h1pR, mul_zero] at hn0
            linarith
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1p_ne)
            (Complex.ofReal_ne_zero.mpr ht)) Complex.I_ne_zero
        have hz_within : Tendsto z atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hz0, hz_ne⟩
        have hslope : Tendsto (fun n ↦ (z n)⁻¹ * (Complex.exp (z n) - 1)) atTop (𝓝 1) := by
          have hs := (Complex.hasDerivAt_exp 0).tendsto_slope_zero
          simp only [zero_add, Complex.exp_zero, smul_eq_mul] at hs
          exact hs.comp hz_within
        have hnz : Tendsto (fun n : ℕ ↦ (n : ℂ) * z n) atTop
            (𝓝 (-2 * (c : ℂ) * (t : ℂ) * Complex.I)) := by
          have h := ((hnpC.const_mul (-2 : ℂ)).mul_const (t : ℂ)).mul_const Complex.I
          refine h.congr fun n ↦ ?_
          dsimp only [z]
          ring
        have hterm1 : Tendsto (fun n : ℕ ↦
            (p n : ℂ) ^ 2 * ((n : ℂ) * (Complex.exp (z n) - 1))) atTop
            (𝓝 (1 ^ 2 * (-2 * (c : ℂ) * (t : ℂ) * Complex.I * 1))) := by
          refine (hp1C.pow 2).mul ((hnz.mul hslope).congr' (hz_ne.mono fun n hn ↦ ?_))
          field_simp [hn]
        have hterm2 : Tendsto (fun n : ℕ ↦
            2 * (p n : ℂ) * ((n : ℂ) * (1 - (p n : ℂ))) *
              (Complex.exp ((p n : ℂ) * (t : ℂ) * Complex.I) - 1)) atTop
            (𝓝 (2 * 1 * (c : ℂ) * (Complex.exp (1 * (t : ℂ) * Complex.I) - 1))) := by
          have hexp_lim : Tendsto (fun n ↦ Complex.exp ((p n : ℂ) * (t : ℂ) * Complex.I) - 1)
              atTop (𝓝 (Complex.exp (1 * (t : ℂ) * Complex.I) - 1)) :=
            ((Complex.continuous_exp.comp
              ((continuous_id.mul continuous_const).mul continuous_const)).sub
                continuous_const).tendsto 1 |>.comp hp1C
          exact (((hp1C.const_mul 2).mul hnpC).mul hexp_lim)
        have hsum := hterm1.add hterm2
        rw [show (1 : ℂ) ^ 2 * (-2 * (c : ℂ) * (t : ℂ) * Complex.I * 1) +
            2 * 1 * (c : ℂ) * (Complex.exp (1 * (t : ℂ) * Complex.I) - 1) =
            2 * (c : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) - (t : ℂ) * Complex.I - 1) by
              rw [one_mul]; ring] at hsum
        exact hsum
      have hpow_n : Tendsto (fun n : ℕ ↦ f n t ^ n) atTop
          (𝓝 (Complex.exp (2 * (c : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) -
            (t : ℂ) * Complex.I - 1)))) := by
        simpa using Complex.tendsto_one_add_pow_exp_of_tendsto hlim_ng
      have hf1 : Tendsto (fun n : ℕ ↦ f n t) atTop (𝓝 1) := by
        have hcont : Continuous (fun q : ℂ ↦
            q ^ 2 * Complex.exp (-2 * (1 - q) * (t : ℂ) * Complex.I) +
              2 * q * (1 - q) * Complex.exp (q * (t : ℂ) * Complex.I) + (1 - q) ^ 2) := by
          fun_prop
        have hlim := (hcont.tendsto 1).comp hp1C
        have h1 : (1 : ℂ) ^ 2 * Complex.exp (-2 * (1 - 1) * (t : ℂ) * Complex.I) +
            2 * 1 * (1 - 1) * Complex.exp (1 * (t : ℂ) * Complex.I) + (1 - 1) ^ 2 = 1 := by
          simp
        rw [h1] at hlim
        exact hlim.congr fun _ ↦ rfl
      have hpow_sub : Tendsto (fun n : ℕ ↦ f n t ^ (n - 2)) atTop
          (𝓝 (Complex.exp (2 * (c : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) -
            (t : ℂ) * Complex.I - 1)))) := by
        have hdiv := hpow_n.div (hf1.pow 2) (by norm_num)
        rw [one_pow, div_one] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [eventually_ge_atTop 2,
          hf1.eventually_ne one_ne_zero] with n hn hfne
        dsimp only [Pi.div_apply]
        have hpow : f n t ^ n = f n t ^ (n - 2) * f n t ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hn]
        rw [hpow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hfne)]
      refine hpow_sub.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
      exact (hchar_eq hn t).symm
  have hU_dist : TendstoInDistribution U atTop (fun ω' ↦ Z ω' - 2 * c)
      (fun n ↦ G(Fin n, p n)) P' :=
    TendstoInDistribution.of_tendsto_charFun
      (fun n ↦ (SimpleGraph.measurable_of_fintype_simpleGraph _).aemeasurable)
      (hZ.aemeasurable.sub_const (2 * c)) hU_char
  let b : ∀ {n : ℕ}, SimpleGraph (Fin n) → ℝ := fun {n} G ↦
    if hn : 2 ≤ n then
      ((n : ℝ) / (((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)) ^ 2)) *
        (((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)) /
          (pairUnionCount G (i hn) (j hn) : ℝ))
    else 1
  let a : ℕ → ℝ := fun n ↦ 2 * (n : ℝ) * (1 - (p n : ℝ)) / (2 - (p n : ℝ))
  have hb_prob : ∀ ε > 0,
      Tendsto (fun n ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ε ≤ |b G - 1|})
        atTop (𝓝 0) := by
    let d : ℕ → ℝ := fun n ↦
      (n : ℝ) / (((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)) ^ 2)
    have hd : Tendsto d atTop (𝓝 1) := by
      have h2p : Tendsto (fun n : ℕ ↦ 2 - (p n : ℝ)) atTop (𝓝 (2 - 1)) :=
        tendsto_const_nhds.sub hp1
      rw [show (2 : ℝ) - 1 = 1 by norm_num] at h2p
      have hden : Tendsto (fun n : ℕ ↦ (p n : ℝ) * (2 - (p n : ℝ)) ^ 2) atTop
          (𝓝 (1 * 1 ^ 2)) := hp1.mul (h2p.pow 2)
      rw [one_pow, mul_one] at hden
      have h := tendsto_self_div_sub_two.div hden one_ne_zero
      rw [div_one] at h
      refine h.congr fun n ↦ ?_
      dsimp only [d, Pi.div_apply]
      rw [div_div, mul_assoc ((n - 2 : ℕ) : ℝ)]
    have hb_core := tendsto_prob_const_mul_sub_one
      (p := p) (S := fun {n} G ↦
        if hn : 2 ≤ n then
          ((n - 2 : ℕ) : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)) /
            (pairUnionCount G (i hn) (j hn) : ℝ)
        else 1)
      hd (fun ε hε ↦ ?_)
    · intro ε hε
      refine (hb_core ε hε).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      refine congrArg (G(Fin n, p n)).real (Set.ext fun G ↦ ?_)
      simp [b, d, hn]
    · refine (tendsto_prob_div_pairUnionCount hp_np i j hij ε hε).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      refine congrArg (G(Fin n, p n)).real (Set.ext fun G ↦ ?_)
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hn', h⟩ ↦ by simpa [hn'] using h, fun h ↦ ⟨hn, by simpa [hn] using h⟩⟩
  have hUb_dist : TendstoInDistribution (fun n G ↦ U n G * b G) atTop
      (fun ω' ↦ Z ω' - 2 * c) (fun n ↦ G(Fin n, p n)) P' := by
    have hprod := hU_dist.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (c := (1 : ℝ)) (g := fun q : ℝ × ℝ ↦ q.1 * q.2) (by fun_prop)
      (fun n ↦ (SimpleGraph.measurable_of_fintype_simpleGraph _).aemeasurable)
      (fun ε hε ↦ by simpa only [Real.dist_eq] using hb_prob ε hε)
    simpa only [mul_one] using hprod
  have ha : Tendsto a atTop (𝓝 (2 * c)) := by
    have h2p : Tendsto (fun n : ℕ ↦ 2 - (p n : ℝ)) atTop (𝓝 (2 - 1)) :=
      tendsto_const_nhds.sub hp1
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at h2p
    have h := (hp.const_mul 2).div h2p one_ne_zero
    rw [div_one] at h
    refine h.congr fun n ↦ ?_
    dsimp only [a, Pi.div_apply]
    ring
  have hUba_dist : TendstoInDistribution (fun n G ↦ U n G * b G + a n) atTop
      Z (fun n ↦ G(Fin n, p n)) P' := by
    have hsum := hUb_dist.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (W := fun n _ ↦ a n) (c := 2 * c) (g := fun q : ℝ × ℝ ↦ q.1 + q.2) (by fun_prop)
      (fun _ ↦ aemeasurable_const)
      (fun ε hε ↦ by simpa only [Real.dist_eq] using tendsto_prob_const_sub ha ε hε)
    simpa only [sub_add_cancel] using hsum
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hUba_dist
    (fun n ↦ (SimpleGraph.measurable_of_fintype_simpleGraph _).aemeasurable) fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hp1.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 3] with n hp_pos hn3
  have hn : 2 ≤ n := by omega
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2p_pos : 0 < 2 - (p n : ℝ) := two_sub_coe_pos (p n)
  have heq_fn : ∀ G : SimpleGraph (Fin n),
      (if hn' : 2 ≤ n then (n : ℝ) * (1 - pairJaccardIndex (p n) G (i hn') (j hn')) else 0) =
        U n G * b G + a n := by
    intro G
    simp only [hn, ↓reduceDIte]
    have h1j : 1 - pairJaccardIndex (p n) G (i hn) (j hn) =
        2 * (1 - (p n : ℝ)) / (2 - (p n : ℝ)) -
          (pairJaccardIndex (p n) G (i hn) (j hn) - (p n : ℝ) / (2 - (p n : ℝ))) := by
      have h2p : 2 - (p n : ℝ) ≠ 0 := h2p_pos.ne'
      field_simp [h2p]
      ring
    rw [h1j, pairJaccardIndex_sub_eq]
    dsimp only [U, b, a]
    simp only [hn, ↓reduceDIte]
    by_cases hT0 : pairUnionCount G (i hn) (j hn) = 0
    · simp only [hT0, Nat.cast_zero, div_zero, mul_zero, sub_zero, zero_add]
      ring
    · have hT_pos : (0 : ℝ) < (pairUnionCount G (i hn) (j hn) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
      field_simp [hn2_pos.ne', hp_pos.ne', h2p_pos.ne', hT_pos.ne']
      ring
  rw [show {ω : SimpleGraph (Fin n) | ε ≤ dist (if hn' : 2 ≤ n then
        (n : ℝ) * (1 - pairJaccardIndex (p n) ω (i hn') (j hn')) else 0)
        (U n ω * b ω + a n)} = ∅ from by
    ext G
    simp only [Set.mem_ofPred_eq, heq_fn G, _root_.dist_self, hε.not_ge,
      Set.mem_empty_iff_false]]
  simp

/-- Convergence in probability of $n (1 - J_{ij}^{(n)})$ to `0` when $n (1 - p_n) \to 0$. -/
theorem theorem1_part_v {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop (𝓝 0))
    (i j : ∀ {n : ℕ}, 2 ≤ n → Fin n) (hij : ∀ {n} (hn : 2 ≤ n), i hn ≠ j hn)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ∃ _hn : 2 ≤ n, ε < |if hn' : 2 ≤ n then
          (n : ℝ) * (1 - pairJaccardIndex (p n) G (i hn') (j hn')) else 0|})
      atTop (𝓝 0) := by
  have h2hp : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) * (1 - (p n : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hp.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h2hp
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn2 : 2 ≤ n := by omega
  have hsub : {G : SimpleGraph (Fin n) |
      ∃ _hn : 2 ≤ n, ε < |if hn' : 2 ≤ n then
        (n : ℝ) * (1 - pairJaccardIndex (p n) G (i hn') (j hn')) else 0|} ⊆
      {G : SimpleGraph (Fin n) |
        1 ≤ ((n - 2 : ℕ) : ℝ) - (pairCommonCount G (i hn2) (j hn2) : ℝ)} := by
    intro G ⟨hn, hG⟩
    simp only [Set.mem_ofPred_eq, hn, ↓reduceDIte] at hG ⊢
    by_contra hlt
    rw [not_le] at hlt
    have hS_le : pairCommonCount G (i hn2) (j hn2) ≤ n - 2 :=
      (pairCommonCount_le_pairUnionCount G (i hn2) (j hn2)).trans (pairUnionCount_le G (hij hn2))
    have hS_eq : pairCommonCount G (i hn2) (j hn2) = n - 2 := by
      have hcast : ((n - 2 : ℕ) : ℝ) - (pairCommonCount G (i hn2) (j hn2) : ℝ) < 1 := hlt
      have hnat : n - 2 - pairCommonCount G (i hn2) (j hn2) < 1 := by
        have hleR : ((n - 2 - pairCommonCount G (i hn2) (j hn2) : ℕ) : ℝ) < 1 := by
          rwa [Nat.cast_sub hS_le]
        exact_mod_cast hleR
      omega
    have hT_eq : pairUnionCount G (i hn2) (j hn2) = n - 2 :=
      le_antisymm (pairUnionCount_le G (hij hn2))
        (hS_eq ▸ pairCommonCount_le_pairUnionCount G (i hn2) (j hn2))
    have hT_ne : pairUnionCount G (i hn2) (j hn2) ≠ 0 := by omega
    have hJ1 : pairJaccardIndex (p n) G (i hn2) (j hn2) = 1 := by
      rw [pairJaccardIndex_of_pairUnionCount_ne_zero (p n) hT_ne, hS_eq, hT_eq, div_self]
      exact (Nat.cast_pos.mpr (by omega)).ne'
    simp [hJ1] at hG
    linarith
  have hD_nn : ∀ G : SimpleGraph (Fin n),
      0 ≤ ((n - 2 : ℕ) : ℝ) - (pairCommonCount G (i hn2) (j hn2) : ℝ) := fun G ↦ by
    have hle := (pairCommonCount_le_pairUnionCount G (i hn2) (j hn2)).trans
      (pairUnionCount_le G (hij hn2))
    have : (pairCommonCount G (i hn2) (j hn2) : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := G(Fin n, p n))
    (f := fun G ↦ ((n - 2 : ℕ) : ℝ) - (pairCommonCount G (i hn2) (j hn2) : ℝ))
    (Eventually.of_forall hD_nn) (integrable_binomialRandom_fun (p n) _) 1
  rw [one_mul, integral_sub (integrable_const _) (integrable_binomialRandom_fun (p n) _),
    integral_const, probReal_univ, one_smul, integral_pairCommonCount (p n) (hij hn2)] at hmarkov
  have hbound : ((n - 2 : ℕ) : ℝ) - ((n - 2 : ℕ) : ℝ) * (p n : ℝ) ^ 2 ≤
      2 * ((n : ℝ) * (1 - (p n : ℝ))) := by
    have hfac : ((n - 2 : ℕ) : ℝ) - ((n - 2 : ℕ) : ℝ) * (p n : ℝ) ^ 2 =
        ((n - 2 : ℕ) : ℝ) * (1 + (p n : ℝ)) * (1 - (p n : ℝ)) := by ring
    rw [hfac]
    have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
    have h1p_le : 1 + (p n : ℝ) ≤ 2 := by linarith [(p n).2.2]
    have h1mp_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
    have hprod : ((n - 2 : ℕ) : ℝ) * (1 + (p n : ℝ)) ≤ 2 * (n : ℝ) := by
      have h1p_nn : 0 ≤ 1 + (p n : ℝ) := by linarith [(p n).2.1]
      nlinarith
    calc ((n - 2 : ℕ) : ℝ) * (1 + (p n : ℝ)) * (1 - (p n : ℝ))
        ≤ (2 * (n : ℝ)) * (1 - (p n : ℝ)) := mul_le_mul_of_nonneg_right hprod h1mp_nn
      _ = 2 * ((n : ℝ) * (1 - (p n : ℝ))) := by ring
  exact (measureReal_mono hsub).trans (hmarkov.trans hbound)

end MainTheorems

end Papers.arxiv_2311_09804
