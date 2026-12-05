module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import Papers.arxiv_2307_03732.ConstantStepCliques

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Large Cliques for General Decreasing Edge-Step Functions

Formalizes the polynomial lower bound on normalization ratios $\phi(s_1) / \phi(n)$ under uniform
upper bounds $f \le p$ and Theorem 1 (`\label{t:largecliques}`) establishing high-probability
clique growth of order $F(t^{(1 - \delta) / 2}) / \log t$ for arbitrary decreasing edge-step
functions from Alves, Ribeiro, and Sanchis, *Clustering and Cliques in P.A random graphs with
edge insertion* (`arXiv:2307.03732v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2307.03732».paPhi_div_paPhi_ge_rpow_of_le`: polynomial lower bound
  $\phi(s_1) / \phi(n) \ge (s_1 / n)^{1 - p / 2}$ when $f(k + 1) \le p$ on $[n, s_1)$.
- `Papers.«arxiv-2307.03732».expectedVertexSum_floor_eq_integral`: identity
  $F(r) = \mathbb{E}[|V(G_{\lfloor r \rfloor}(f))|]$ for $r \ge 1$.
- `Papers.«arxiv-2307.03732».exists_paMeasure_real_clique_ge_expectedVertexSum`: Theorem 1
  (`\label{t:largecliques}`), lower tail bound for $\omega(G_t(f))$ in terms of $F$.
- `Papers.«arxiv-2307.03732».exists_paMeasure_real_clique_ge_integral_vertexCount`:
  expectation-form correspondence of Theorem 1 written directly with
  $\mathbb{E}[|V(G_{\lfloor \cdot \rfloor}(f))|]$.

## Source correspondence

Corresponds to `{intro,large_cliques}.tex` (`arXiv:2307.03732v1`):
Theorem 1 (`\label{t:largecliques}`, `intro.tex:87-93`).
-/

public section

namespace Papers.arxiv_2307_03732

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph MeasureTheory ProbabilityTheory Topology

/-! ### 1. Normalization Product Ratio Bound and Expected Vertex Sum Identity -/

/-- Polynomial lower bound $\phi(s_1) / \phi(n) \ge (s_1 / n)^{1 - p / 2}$ when
$f(k + 1) \le p$ for all $n \le k < s_1$ ($1 \le n \le s_1$, $p \in [0, 1)$). -/
theorem paPhi_div_paPhi_ge_rpow_of_le {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {p : ℝ}
    (hp : p ∈ Ico (0 : ℝ) 1) {n s₁ : ℕ} (hn : 1 ≤ n) (hns₁ : n ≤ s₁)
    (hf_le : ∀ k ∈ Finset.Ico n s₁, f ((k : ℝ) + 1) ≤ p) :
    ((s₁ : ℝ) / (n : ℝ)) ^ (1 - p / 2) ≤ paPhi f s₁ / paPhi f n := by
  let β : ℝ := 1 - p / 2
  have hβ0 : 0 < β := by dsimp only [β]; linarith [hp.2]
  have hβ1 : β ≤ 1 := by dsimp only [β]; linarith [hp.1]
  have hrpow_amgm : ∀ z : ℝ, 0 ≤ z → z ^ β ≤ 1 - β + β * z := fun z hz ↦ by
    simpa using Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hβ1) hβ0.le
      zero_le_one hz (sub_add_cancel 1 β)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hphi_n_pos : 0 < paPhi f n := hf.paPhi_pos n
  induction s₁, hns₁ using Nat.le_induction with
  | base =>
    rw [div_self hn_pos.ne', Real.one_rpow, div_self hphi_n_pos.ne']
  | succ k hk ih =>
    have ih' := ih fun j hj ↦ hf_le j (Finset.Ico_subset_Ico_right (Nat.le_succ k) hj)
    have hk1 : 1 ≤ k := hn.trans hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hfk : f ((k : ℝ) + 1) ≤ p := hf_le k (Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_self k⟩)
    have hstep_fac : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ β ≤
        1 + 1 / (k : ℝ) - f ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
      have hz := hrpow_amgm (((k : ℝ) + 1) / (k : ℝ)) (by positivity)
      have halg : 1 - β + β * (((k : ℝ) + 1) / (k : ℝ)) =
          1 + 1 / (k : ℝ) - p / (2 * (k : ℝ)) := by
        dsimp only [β]; field_simp [hk_pos.ne']; ring
      have hdiv_le : f ((k : ℝ) + 1) / (2 * (k : ℝ)) ≤ p / (2 * (k : ℝ)) :=
        div_le_div_of_nonneg_right hfk (by positivity)
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hfac_nn : 0 ≤ 1 + 1 / (k : ℝ) - f ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
      have hle1 : f ((k : ℝ) + 1) ≤ 1 := hf.le_one (by positivity)
      have hdiv1 : f ((k : ℝ) + 1) / (2 * (k : ℝ)) ≤ 1 / (2 * (k : ℝ)) :=
        div_le_div_of_nonneg_right hle1 (by positivity)
      have h1k : 1 / (2 * (k : ℝ)) ≤ 1 / (k : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one hk_pos (by linarith)
      linarith
    calc (((k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ β
        = ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) * ((k : ℝ) / (n : ℝ))) ^ β := by
          rw [div_mul_div_cancel₀ hk_pos.ne']
      _ = (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ β * ((k : ℝ) / (n : ℝ)) ^ β :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (1 + 1 / (k : ℝ) - f ((k : ℝ) + 1) / (2 * (k : ℝ))) * (paPhi f k / paPhi f n) :=
          mul_le_mul hstep_fac ih' (Real.rpow_nonneg (by positivity) β) hfac_nn
      _ = paPhi f (k + 1) / paPhi f n := by
          rw [paPhi_succ f hk1]; ring

/-- For any edge-step function $f$ and $r \ge 1$, `expectedVertexSum f r` equals the expected
vertex count $\mathbb{E}[|V(G_{\lfloor r \rfloor}(f))|]$. -/
theorem expectedVertexSum_floor_eq_integral {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {r : ℝ}
    (hr : 1 ≤ r) :
    expectedVertexSum f r = ∫ ω, (vertexCount f ⌊r⌋₊ ω : ℝ) ∂paMeasure := by
  rw [expectedVertexSum_eq_floor f hr,
    integral_vertexCount_eq_expectedVertexSum hf (Nat.le_floor (by exact_mod_cast hr))]

/-! ### 2. Asymptotic and Small-$t$ Helpers -/

private lemma expectedVertexSum_nonneg {f : ℝ → ℝ} (hf : IsEdgeStepFun f) (r : ℝ) :
    0 ≤ expectedVertexSum f r := by
  by_cases hr : r < 1
  · rw [expectedVertexSum_of_lt_one f hr]
  · exact zero_le_one.trans
      ((expectedVertexSum_one f).symm.trans_le (hf.monotone_expectedVertexSum (not_lt.mp hr)))

private lemma expectedVertexSum_le_natCast {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {n : ℕ}
    (hn : 1 ≤ n) : expectedVertexSum f (n : ℝ) ≤ n := by
  rw [expectedVertexSum_natCast f hn]
  have hle := Finset.sum_le_sum fun s (hs : s ∈ Finset.Icc 2 n) ↦
    hf.le_one (Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le (Finset.mem_Icc.mp hs).1))
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
    show n + 1 - 2 = n - 1 by omega, Nat.cast_sub hn, Nat.cast_one] at hle
  linarith

private lemma one_lt_log_of_three_le {t : ℕ} (ht3 : 3 ≤ t) : 1 < Real.log (t : ℝ) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  rw [Real.lt_log_iff_exp_lt ht_pos]
  linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ t by exact_mod_cast ht3]

private lemma two_div_sq_le_two_div_log {t : ℕ} (ht2 : 2 ≤ t) :
    2 / (t : ℝ) ^ 2 ≤ 2 / Real.log (t : ℝ) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hlog_le : Real.log (t : ℝ) ≤ (t : ℝ) ^ 2 := by
    have h1 : Real.log (t : ℝ) ≤ (t : ℝ) - 1 := Real.log_le_sub_one_of_pos ht_pos
    nlinarith
  exact div_le_div_of_nonneg_left zero_le_two hlog_pos hlog_le

private lemma tendsto_rpow_mul_log_div_natCast_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ) / (t : ℝ))
      atTop (𝓝 0) := by
  have hr : 0 < (1 + δ) / 2 := by positivity
  have h1 : Tendsto (fun x : ℝ ↦ x ^ ((1 - δ) / 2) * Real.log x / x) atTop (𝓝 0) := by
    have hbd := (isLittleO_log_rpow_atTop (half_pos hr)).bound zero_lt_one
    refine squeeze_zero' ?_ ?_ (tendsto_rpow_neg_atTop (half_pos hr))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)
        (Real.log_nonneg hx)) (zero_le_one.trans hx)
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hbd] with x hx hle
      have hx_pos : 0 < x := zero_lt_one.trans_le hx
      rw [Real.norm_of_nonneg (Real.log_nonneg hx), one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hle
      calc x ^ ((1 - δ) / 2) * Real.log x / x
          ≤ x ^ ((1 - δ) / 2) * x ^ ((1 + δ) / 2 / 2) / x := by gcongr
        _ = x ^ (-((1 + δ) / 2 / 2)) := by
            rw [← Real.rpow_add hx_pos, div_eq_mul_inv, ← Real.rpow_neg_one x,
              ← Real.rpow_add hx_pos]
            congr 1; ring
  exact h1.comp tendsto_natCast_atTop_atTop

private lemma tendsto_rpow_mul_log_atTop {δ : ℝ} (hδ1 : δ < 1) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)) atTop atTop := by
  have hr : 0 < (1 - δ) / 2 := by linarith
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3] with t ht3
  have hlog : 1 ≤ Real.log (t : ℝ) := (one_lt_log_of_three_le ht3).le
  simpa using mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (Nat.cast_nonneg t) ((1 - δ) / 2))

private lemma tendsto_log_sq_div_rpow_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℕ ↦ (Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x ^ r) atTop (𝓝 0) := by
    have hbd := (isLittleO_log_rpow_atTop (by positivity : 0 < r / 4)).bound zero_lt_one
    refine squeeze_zero' ?_ ?_ (tendsto_rpow_neg_atTop (half_pos hr))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hx) r)
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hbd] with x hx hle
      have hx_pos : 0 < x := zero_lt_one.trans_le hx
      rw [Real.norm_of_nonneg (Real.log_nonneg hx), one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hle
      have hsq : (Real.log x) ^ 2 ≤ x ^ (r / 2) := by
        calc (Real.log x) ^ 2 ≤ (x ^ (r / 4)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg hx) hle 2
          _ = x ^ (r / 2) := by
              rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]
              congr 1; push_cast; ring
      refine (div_le_div_of_nonneg_right hsq (Real.rpow_nonneg hx_pos.le r)).trans_eq ?_
      rw [← Real.rpow_sub hx_pos]; congr 1; ring
  exact h1.comp tendsto_natCast_atTop_atTop

private lemma tendsto_rpow_mul_exp_neg_mul_rpow_atTop (a : ℝ) {b c : ℝ} (hb : 0 < b)
    (hc : 0 < c) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ a * Real.exp (-c * (t : ℝ) ^ b)) atTop (𝓝 0) := by
  let k : ℕ := ⌈max a 0 / b⌉₊ + 1
  have ha_le : a ≤ (k : ℝ) * b := by
    have h1 : max a 0 ≤ (⌈max a 0 / b⌉₊ : ℝ) * b := (div_le_iff₀ hb).mp (Nat.le_ceil _)
    have h2 : (⌈max a 0 / b⌉₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    exact (le_max_left a 0).trans (h1.trans (mul_le_mul_of_nonneg_right h2 hb.le))
  let y : ℕ → ℝ := fun t ↦ c * (t : ℝ) ^ b
  have hy_top : Tendsto y atTop atTop :=
    ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hlim : Tendsto (fun t : ℕ ↦ (c⁻¹) ^ k * ((y t) ^ k * Real.exp (-(y t)))) atTop (𝓝 0) := by
    simpa using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hy_top).const_mul ((c⁻¹) ^ k)
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun t ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg t) a) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have ht_pos : (0 : ℝ) < t := zero_lt_one.trans_le ht1
    have hpow : (t : ℝ) ^ a ≤ (c⁻¹) ^ k * (y t) ^ k := by
      refine (Real.rpow_le_rpow_of_exponent_le ht1 ha_le).trans_eq ?_
      rw [mul_comm (k : ℝ) b, Real.rpow_mul ht_pos.le, Real.rpow_natCast, ← mul_pow]
      dsimp only [y]; rw [inv_mul_cancel_left₀ hc.ne']
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-c * (t : ℝ) ^ b)).le).trans_eq
      (by dsimp only [y]; ring)

private lemma one_sub_two_div_log_two_sub_exp_nonpos (x : ℝ) :
    1 - 2 / Real.log ((2 : ℕ) : ℝ) - Real.exp x ≤ 0 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hlog2_lt1 : Real.log (2 : ℝ) < 1 :=
    (Real.log_lt_log two_pos hexp1).trans_eq (Real.log_exp 1)
  have hdiv_gt2 : 2 < 2 / Real.log (2 : ℝ) := (lt_div_iff₀ hlog2_pos).mpr (by linarith)
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  push_cast
  linarith

private lemma largeCliques_of_three_le_le {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {δ : ℝ}
    (hδ1 : δ < 1) {t t₀ : ℕ} (ht3 : 3 ≤ t) (htt₀ : t ≤ t₀) {c₂ : ℝ}
    (hc₂_le : c₂ ≤ 1 / (4 * max 1 (expectedVertexSum f
      ((t₀ : ℝ) ^ ((1 - δ) / 2) * Real.log (t₀ : ℝ))))) :
    1 - 2 / Real.log (t : ℝ) -
      Real.exp (-c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) *
        Real.log (t : ℝ)) / (4 * Real.log (t : ℝ))) ≤
      paMeasure.real {ω : PASample |
        c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2)) / Real.log (t : ℝ) ≤
          (multigraphCliqueNum (paGraph f t ω) : ℝ)} := by
  have ht1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hlog_gt1 : 1 < Real.log (t : ℝ) := one_lt_log_of_three_le ht3
  have hlog_pos : 0 < Real.log (t : ℝ) := zero_lt_one.trans hlog_gt1
  have hB_le : (t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ) ≤
      (t₀ : ℝ) ^ ((1 - δ) / 2) * Real.log (t₀ : ℝ) :=
    mul_le_mul (Real.rpow_le_rpow ht_pos.le (Nat.cast_le.mpr htt₀) (by linarith))
      (Real.log_le_log ht_pos (Nat.cast_le.mpr htt₀))
      (Real.log_nonneg (by exact_mod_cast ht1)) (Real.rpow_nonneg (Nat.cast_nonneg t₀) _)
  set M₀ : ℝ := max 1 (expectedVertexSum f ((t₀ : ℝ) ^ ((1 - δ) / 2) * Real.log (t₀ : ℝ)))
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hFB_le : expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)) ≤ M₀ :=
    (hf.monotone_expectedVertexSum hB_le).trans (le_max_right _ _)
  have hFB_nn : 0 ≤ expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)) :=
    expectedVertexSum_nonneg hf _
  have hprod_le : c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)) ≤
      1 / 4 := by
    calc c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ))
        ≤ (1 / (4 * M₀)) * M₀ := mul_le_mul hc₂_le hFB_le hFB_nn (by positivity)
      _ = 1 / 4 := by field_simp [hM₀_pos.ne']
  set x : ℝ := c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)) /
    (4 * Real.log (t : ℝ))
  have hx_le : x ≤ 2 / Real.log (t : ℝ) := by
    have h1 : x ≤ (1 / 4) / (4 * Real.log (t : ℝ)) :=
      div_le_div_of_nonneg_right hprod_le (by positivity)
    have h2 : (1 / 4) / (4 * Real.log (t : ℝ)) ≤ 2 / Real.log (t : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hlog_pos]
      linarith
    exact h1.trans h2
  have hexp_ge : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hneg_eq : -c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)) /
      (4 * Real.log (t : ℝ)) = -x := by
    dsimp only [x]; ring
  rw [hneg_eq]
  linarith [measureReal_nonneg (μ := paMeasure) (s := {ω : PASample |
    c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2)) / Real.log (t : ℝ) ≤
      (multigraphCliqueNum (paGraph f t ω) : ℝ)})]

private lemma largeCliques_of_sub_one {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {δ : ℝ} {t : ℕ}
    (ht3 : 3 ≤ t) {c₂ : ℝ} (hc₂_pos : 0 < c₂)
    (hlt1 : c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)) /
      Real.log (t : ℝ) < 1) :
    1 - 2 / Real.log (t : ℝ) -
      Real.exp (-c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) *
        Real.log (t : ℝ)) / (4 * Real.log (t : ℝ))) ≤
      paMeasure.real {ω : PASample |
        c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2)) / Real.log (t : ℝ) ≤
          (multigraphCliqueNum (paGraph f t ω) : ℝ)} := by
  have hlog_gt1 : 1 < Real.log (t : ℝ) := one_lt_log_of_three_le ht3
  have hlog_pos : 0 < Real.log (t : ℝ) := zero_lt_one.trans hlog_gt1
  have hA_le_B : (t : ℝ) ^ ((1 - δ) / 2) ≤ (t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hlog_gt1.le
      (Real.rpow_nonneg (Nat.cast_nonneg t) ((1 - δ) / 2))
  have hFA_le_FB : expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2)) ≤
      expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)) :=
    hf.monotone_expectedVertexSum hA_le_B
  have hA_lt1 : c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2)) / Real.log (t : ℝ) < 1 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFA_le_FB hc₂_pos.le)
      hlog_pos.le).trans_lt hlt1
  have huniv : {ω : PASample |
      c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2)) / Real.log (t : ℝ) ≤
        (multigraphCliqueNum (paGraph f t ω) : ℝ)} = univ :=
    eq_univ_of_forall fun ω ↦ by
      have h1 : (1 : ℝ) ≤ (multigraphCliqueNum (paGraph f t ω) : ℝ) := by
        exact_mod_cast one_le_multigraphCliqueNum_paGraph f t ω
      exact hA_lt1.le.trans h1
  rw [huniv, probReal_univ]
  have hdiv_nn : 0 ≤ 2 / Real.log (t : ℝ) := by positivity
  have hexp_nn : 0 ≤ Real.exp (-c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) *
      Real.log (t : ℝ)) / (4 * Real.log (t : ℝ))) := (Real.exp_pos _).le
  linarith

private lemma exp_neg_rho_mul_sub_le {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {p δ : ℝ}
    (hp : p ∈ Ico (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) 1) (hp_le : p ≤ δ / 2)
    {t : ℕ} (ht4 : 4 ≤ t) (hlog_sq : (Real.log (t : ℝ)) ^ 2 ≤ (t : ℝ) ^ (δ / 4))
    (hf_le : ∀ k ∈ Finset.Ico ⌊(t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)⌋₊ (t / 2),
      f ((k : ℝ) + 1) ≤ p)
    (hn1 : 1 ≤ ⌊(t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)⌋₊)
    (hns₁ : ⌊(t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)⌋₊ ≤ t / 2) :
    let n := ⌊(t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)⌋₊
    let s₁ := t / 2
    let L := (1 / 2) * (paPhi f s₁ / paPhi f n)
    let ρ := (1 - p) * L ^ 2 / (4 * (t : ℝ) ^ 2)
    let c_ρ := (1 - p) * ((1 / 2) * (1 / 4) ^ (1 - p / 2)) ^ 2 / 8
    (t : ℝ) ^ 4 * Real.exp (-ρ * ((t - s₁ : ℕ) : ℝ)) ≤
      (t : ℝ) ^ (4 : ℝ) * Real.exp (-c_ρ * (t : ℝ) ^ (δ / 4)) := by
  dsimp only
  let B : ℝ := (t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)
  let n : ℕ := ⌊B⌋₊
  let s₁ : ℕ := t / 2
  let β : ℝ := 1 - p / 2
  let c_L : ℝ := (1 / 2) * (1 / 4) ^ β
  let L : ℝ := (1 / 2) * (paPhi f s₁ / paPhi f n)
  let ρ : ℝ := (1 - p) * L ^ 2 / (4 * (t : ℝ) ^ 2)
  let c_ρ : ℝ := (1 - p) * c_L ^ 2 / 8
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hlog_gt1 : 1 < Real.log (t : ℝ) := one_lt_log_of_three_le (by omega)
  have hlog_pos : 0 < Real.log (t : ℝ) := zero_lt_one.trans hlog_gt1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hB_nn : 0 ≤ B := mul_nonneg (Real.rpow_nonneg ht_pos.le _) hlog_pos.le
  have hn_le_B : (n : ℝ) ≤ B := Nat.floor_le hB_nn
  have hs₁_ge : (t : ℝ) / 4 ≤ (s₁ : ℝ) := by
    have : (t : ℝ) ≤ 4 * (s₁ : ℝ) := by exact_mod_cast (by omega : t ≤ 4 * (t / 2))
    linarith
  have hdiff_ge : (t : ℝ) / 2 ≤ ((t - s₁ : ℕ) : ℝ) := by
    have : (t : ℝ) ≤ 2 * ((t - s₁ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : t ≤ 2 * (t - t / 2))
    linarith
  have hβ0 : 0 < β := by dsimp only [β]; linarith [hp.2]
  have hβ1 : β ≤ 1 := by dsimp only [β]; linarith [hp.1]
  have hexp_ge : 1 / 2 + δ / 4 ≤ ((1 + δ) / 2) * β := by
    have h1 : (1 + δ) / 2 * (1 - δ / 4) - (1 / 2 + δ / 4) = δ * (1 - δ) / 8 := by ring
    have h2 : 0 ≤ δ * (1 - δ) / 8 := by nlinarith [hδ.1, hδ.2]
    have h3 : 1 - δ / 4 ≤ β := by dsimp only [β]; linarith
    nlinarith [hδ.1]
  have hphi_rat : ((s₁ : ℝ) / (n : ℝ)) ^ β ≤ paPhi f s₁ / paPhi f n :=
    paPhi_div_paPhi_ge_rpow_of_le hf hp hn1 hns₁ hf_le
  have hrat_ge : ((t : ℝ) / 4) / B ≤ (s₁ : ℝ) / (n : ℝ) :=
    div_le_div₀ (by positivity) hs₁_ge hn_pos hn_le_B
  have hrat_eq : ((t : ℝ) / 4) / B = (1 / 4) * ((t : ℝ) ^ ((1 + δ) / 2) / Real.log (t : ℝ)) := by
    have htsplit : (t : ℝ) = (t : ℝ) ^ ((1 + δ) / 2) * (t : ℝ) ^ ((1 - δ) / 2) := by
      rw [← Real.rpow_add ht_pos, show (1 + δ) / 2 + (1 - δ) / 2 = 1 by ring, Real.rpow_one]
    have hrp_ne : (t : ℝ) ^ ((1 - δ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    calc ((t : ℝ) / 4) / B
        = ((t : ℝ) ^ ((1 + δ) / 2) * (t : ℝ) ^ ((1 - δ) / 2) / 4) /
            ((t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)) := by
          dsimp only [B]; nth_rw 1 [htsplit]
      _ = (1 / 4) * ((t : ℝ) ^ ((1 + δ) / 2) / Real.log (t : ℝ)) := by
          field_simp [hrp_ne, hlog_pos.ne']
  have hL_ge : c_L * (t : ℝ) ^ (1 / 2 + δ / 4) / Real.log (t : ℝ) ≤ L := by
    have hpow_le : (((t : ℝ) / 4) / B) ^ β ≤ ((s₁ : ℝ) / (n : ℝ)) ^ β :=
      Real.rpow_le_rpow (by positivity) hrat_ge hβ0.le
    have hpow_eq : (((t : ℝ) / 4) / B) ^ β =
        (1 / 4) ^ β * ((t : ℝ) ^ (((1 + δ) / 2) * β) / (Real.log (t : ℝ)) ^ β) := by
      rw [hrat_eq, Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow (Real.rpow_nonneg ht_pos.le _) hlog_pos.le, ← Real.rpow_mul ht_pos.le]
    have hnum_le : (t : ℝ) ^ (1 / 2 + δ / 4) ≤ (t : ℝ) ^ (((1 + δ) / 2) * β) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 hexp_ge
    have hden_le : (Real.log (t : ℝ)) ^ β ≤ Real.log (t : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hlog_gt1.le hβ1).trans_eq (Real.rpow_one _)
    have hfrac_le : (t : ℝ) ^ (1 / 2 + δ / 4) / Real.log (t : ℝ) ≤
        (t : ℝ) ^ (((1 + δ) / 2) * β) / (Real.log (t : ℝ)) ^ β :=
      div_le_div₀ (by positivity) hnum_le (Real.rpow_pos_of_pos hlog_pos β) hden_le
    have hmul := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hfrac_le (by positivity)).trans
        (hpow_eq ▸ hpow_le.trans hphi_rat))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine hmul.trans_eq' ?_
    dsimp only [c_L]; ring
  have hL2_ge : c_L ^ 2 * (t : ℝ) ^ (1 + δ / 4) ≤ L ^ 2 := by
    have hsq1 : (c_L * (t : ℝ) ^ (1 / 2 + δ / 4) / Real.log (t : ℝ)) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (by positivity) hL_ge 2
    have hsq2 : (c_L * (t : ℝ) ^ (1 / 2 + δ / 4) / Real.log (t : ℝ)) ^ 2 =
        c_L ^ 2 * (t : ℝ) ^ (1 + δ / 2) / (Real.log (t : ℝ)) ^ 2 := by
      rw [div_pow, mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul ht_pos.le]
      congr 2; push_cast; ring
    have hdiv_le : c_L ^ 2 * (t : ℝ) ^ (1 + δ / 2) / (t : ℝ) ^ (δ / 4) ≤
        c_L ^ 2 * (t : ℝ) ^ (1 + δ / 2) / (Real.log (t : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlog_pos) hlog_sq
    have hpow_sub : c_L ^ 2 * (t : ℝ) ^ (1 + δ / 2) / (t : ℝ) ^ (δ / 4) =
        c_L ^ 2 * (t : ℝ) ^ (1 + δ / 4) := by
      rw [mul_div_assoc, ← Real.rpow_sub ht_pos]; congr 2; ring
    linarith
  have hρ_diff_ge : c_ρ * (t : ℝ) ^ (δ / 4) ≤ ρ * ((t - s₁ : ℕ) : ℝ) := by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
    have hρ_ge : c_ρ * 2 * (t : ℝ) ^ (δ / 4 - 1) ≤ ρ := by
      have hpow_eq : (t : ℝ) ^ (1 + δ / 4) / (t : ℝ) ^ 2 = (t : ℝ) ^ (δ / 4 - 1) := by
        rw [← Real.rpow_natCast (t : ℝ) 2, ← Real.rpow_sub ht_pos]; congr 1; ring
      calc c_ρ * 2 * (t : ℝ) ^ (δ / 4 - 1)
          = (1 - p) * (c_L ^ 2 * (t : ℝ) ^ (1 + δ / 4)) / (4 * (t : ℝ) ^ 2) := by
            dsimp only [c_ρ]; rw [← hpow_eq]; ring
        _ ≤ (1 - p) * L ^ 2 / (4 * (t : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL2_ge h1p) (by positivity)
    calc c_ρ * (t : ℝ) ^ (δ / 4)
        = (c_ρ * 2 * (t : ℝ) ^ (δ / 4 - 1)) * ((t : ℝ) / 2) := by
          rw [show (t : ℝ) ^ (δ / 4) = (t : ℝ) ^ (δ / 4 - 1) * (t : ℝ) by
            conv_lhs => rw [show δ / 4 = (δ / 4 - 1) + 1 by ring]
            rw [Real.rpow_add ht_pos, Real.rpow_one]]
          ring
      _ ≤ ρ * ((t - s₁ : ℕ) : ℝ) :=
          mul_le_mul hρ_ge hdiff_ge (by positivity) (by positivity)
  rw [← Real.rpow_natCast (t : ℝ) 4]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  dsimp only [c_ρ, c_L, β, ρ, L, s₁, n, B] at hρ_diff_ge ⊢
  linarith

private lemma largeCliques_of_one_le {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {p δ c_deg c₂ : ℝ}
    (hp : p ∈ Ico (0 : ℝ) 1) (hδ1 : δ < 1) (hc_deg : 0 < c_deg) (hc₂_pos : 0 < c₂)
    (hc₂_cm : c₂ ≤ 1 / (16 * (4 / c_deg + 1))) (hc₂_eighth : c₂ ≤ 1 / 8)
    (hblocks : ∀ {n s₁ t m K : ℕ}, 1 ≤ n → n ≤ s₁ → s₁ ≤ t → 1 ≤ m → 1 ≤ K →
      ∀ {p_max : ℝ}, p_max ∈ Ico (0 : ℝ) 1 → (∀ s ∈ Finset.Icc (s₁ + 1) t, f (s : ℝ) ≤ p_max) →
      let L : ℝ := (1 / 2) * (paPhi f s₁ / paPhi f n)
      let ρ : ℝ := (1 - p_max) * L ^ 2 / (4 * (t : ℝ) ^ 2)
      paMeasure.real {ω : PASample |
        K * m ≤ vertexCount f n ω ∧ multigraphCliqueNum (paGraph f t ω) < K} ≤
        (K : ℝ) * Real.exp (-c_deg * (m : ℝ)) + (n : ℝ) ^ 2 * Real.exp (-ρ * ((t - s₁ : ℕ) : ℝ)))
    {t : ℕ} (ht4 : 4 ≤ t) (hn1 : 1 ≤ ⌊(t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)⌋₊)
    (hns₁ : ⌊(t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)⌋₊ ≤ t / 2)
    (hf_le : ∀ s ∈ Finset.Icc (t / 2 + 1) t, f (s : ℝ) ≤ p)
    (hρ_bd : let n := ⌊(t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)⌋₊
      let s₁ := t / 2
      let L := (1 / 2) * (paPhi f s₁ / paPhi f n)
      let ρ := (1 - p) * L ^ 2 / (4 * (t : ℝ) ^ 2)
      (t : ℝ) ^ 4 * Real.exp (-ρ * ((t - s₁ : ℕ) : ℝ)) ≤ 1)
    (hge1 : 1 ≤ c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)) /
      Real.log (t : ℝ)) :
    1 - 2 / Real.log (t : ℝ) -
      Real.exp (-c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) *
        Real.log (t : ℝ)) / (4 * Real.log (t : ℝ))) ≤
      paMeasure.real {ω : PASample |
        c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2)) / Real.log (t : ℝ) ≤
          (multigraphCliqueNum (paGraph f t ω) : ℝ)} := by
  let A : ℝ := (t : ℝ) ^ ((1 - δ) / 2)
  let B : ℝ := A * Real.log (t : ℝ)
  let n : ℕ := ⌊B⌋₊
  let s₁ : ℕ := t / 2
  let m : ℕ := ⌈(4 / c_deg) * Real.log (t : ℝ)⌉₊
  let C_m : ℝ := 4 / c_deg + 1
  let y : ℝ := c₂ * expectedVertexSum f B / Real.log (t : ℝ)
  let K : ℕ := ⌈y⌉₊
  have ht1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hlog_gt1 : 1 < Real.log (t : ℝ) := one_lt_log_of_three_le (by omega)
  have hlog_pos : 0 < Real.log (t : ℝ) := zero_lt_one.trans hlog_gt1
  have hA_le_B : A ≤ B := by
    simpa [B] using mul_le_mul_of_nonneg_left hlog_gt1.le (Real.rpow_nonneg ht_pos.le _)
  have hB_ge1 : 1 ≤ B := (Real.one_le_rpow ht_ge1 (by linarith)).trans hA_le_B
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hK1 : 1 ≤ K :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (zero_lt_one.trans_le hge1)).ne'
  have hs₁_le_t : s₁ ≤ t := Nat.div_le_self t 2
  have hFB_eq : expectedVertexSum f B = expectedVertexSum f (n : ℝ) :=
    expectedVertexSum_eq_floor f hB_ge1
  have hFB_nn : 0 ≤ expectedVertexSum f B := expectedVertexSum_nonneg hf B
  have hFB_le_t : expectedVertexSum f B ≤ (t : ℝ) := by
    rw [hFB_eq]
    exact (expectedVertexSum_le_natCast hf hn1).trans (Nat.cast_le.mpr (hns₁.trans hs₁_le_t))
  have hK_le : (K : ℝ) ≤ 2 * y := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ y)).le
    linarith
  have hK_le_t : (K : ℝ) ≤ (t : ℝ) := by
    have hy_le : y ≤ c₂ * (t : ℝ) := by
      have hdiv := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hFB_le_t hc₂_pos.le) zero_lt_one hlog_gt1.le
      simpa [y] using hdiv
    nlinarith
  have hm_le : (m : ℝ) ≤ C_m * Real.log (t : ℝ) := by
    have := (Nat.ceil_lt_add_one (a := (4 / c_deg) * Real.log (t : ℝ)) (by positivity)).le
    dsimp only [C_m]
    linarith
  have hKm_le : ((K * m : ℕ) : ℝ) ≤ (1 - 1 / 2) * expectedVertexSum f (n : ℝ) := by
    rw [Nat.cast_mul, ← hFB_eq]
    have h1 : (K : ℝ) * (m : ℝ) ≤ (2 * y) * (C_m * Real.log (t : ℝ)) :=
      mul_le_mul hK_le hm_le (Nat.cast_nonneg _) (by positivity)
    have h2 : (2 * y) * (C_m * Real.log (t : ℝ)) = (2 * c₂ * C_m) * expectedVertexSum f B := by
      dsimp only [y]; field_simp [hlog_pos.ne']
    have h3 : 2 * c₂ * C_m ≤ 1 / 8 := by
      have hCm_pos : 0 < C_m := by dsimp only [C_m]; positivity
      have hmul := mul_le_mul_of_nonneg_right hc₂_cm hCm_pos.le
      have hdiv : 1 / (16 * C_m) * C_m = 1 / 16 := by field_simp [hCm_pos.ne']
      linarith
    have h4 : (2 * c₂ * C_m) * expectedVertexSum f B ≤ (1 / 8) * expectedVertexSum f B :=
      mul_le_mul_of_nonneg_right h3 hFB_nn
    linarith
  have hterm1 : paMeasure.real {ω : PASample | vertexCount f n ω < K * m} ≤
      Real.exp (-c₂ * expectedVertexSum f B / (4 * Real.log (t : ℝ))) := by
    have hsub_vc : {ω : PASample | vertexCount f n ω < K * m} ⊆
        {ω : PASample | (vertexCount f n ω : ℝ) ≤
          (1 - 1 / 2) * expectedVertexSum f (n : ℝ)} := fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢
      exact ((Nat.cast_le (α := ℝ)).mpr hω.le).trans hKm_le
    have hch := (measureReal_mono hsub_vc (measure_ne_top paMeasure _)).trans
      (paMeasure_real_vertexCount_le_one_sub_mul_le hf hn1 (η := 1 / 2) (by norm_num))
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    rw [← hFB_eq]
    have hdiv_le : c₂ * expectedVertexSum f B / (4 * Real.log (t : ℝ)) ≤
        (1 / 8) * expectedVertexSum f B / 4 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc₂_eighth hFB_nn)
        (by norm_num) (by linarith)
    have hre1 : -expectedVertexSum f B * (1 / 2) ^ 2 / 2 =
        -(expectedVertexSum f B * (1 / 2) ^ 2 / 2) := by ring
    have hre2 : -c₂ * expectedVertexSum f B / (4 * Real.log (t : ℝ)) =
        -(c₂ * expectedVertexSum f B / (4 * Real.log (t : ℝ))) := by ring
    rw [hre1, hre2]
    linarith
  let L : ℝ := (1 / 2) * (paPhi f s₁ / paPhi f n)
  let ρ : ℝ := (1 - p) * L ^ 2 / (4 * (t : ℝ) ^ 2)
  have hterm2_1 : (K : ℝ) * Real.exp (-c_deg * (m : ℝ)) ≤ 1 / (t : ℝ) ^ 2 := by
    have hm_ge : (4 / c_deg) * Real.log (t : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hcm : 4 * Real.log (t : ℝ) ≤ c_deg * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm_ge hc_deg.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hc_deg.ne'] at this
    have hexp_m : Real.exp (-c_deg * (m : ℝ)) ≤ ((t : ℝ) ^ 4)⁻¹ := by
      have hexp_le : Real.exp (-c_deg * (m : ℝ)) ≤ Real.exp (-(4 * Real.log (t : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      refine hexp_le.trans_eq ?_
      rw [Real.exp_neg,
        show 4 * Real.log (t : ℝ) = ((4 : ℕ) : ℝ) * Real.log (t : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log ht_pos]
    calc (K : ℝ) * Real.exp (-c_deg * (m : ℝ))
        ≤ (t : ℝ) * ((t : ℝ) ^ 4)⁻¹ :=
          mul_le_mul hK_le_t hexp_m (Real.exp_pos _).le ht_pos.le
      _ = 1 / (t : ℝ) ^ 3 := by field_simp [ht_pos.ne']
      _ ≤ 1 / (t : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos ht_pos) (by nlinarith)
  have hterm2_2 : (n : ℝ) ^ 2 * Real.exp (-ρ * ((t - s₁ : ℕ) : ℝ)) ≤ 1 / (t : ℝ) ^ 2 := by
    have hn2_le : (n : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.cast_le.mpr (hns₁.trans hs₁_le_t)) 2
    refine (mul_le_mul_of_nonneg_right hn2_le (Real.exp_pos _).le).trans ?_
    refine (le_div_iff₀ (sq_pos_of_pos ht_pos)).mpr ?_
    calc (t : ℝ) ^ 2 * Real.exp (-ρ * ((t - s₁ : ℕ) : ℝ)) * (t : ℝ) ^ 2
        = (t : ℝ) ^ 4 * Real.exp (-ρ * ((t - s₁ : ℕ) : ℝ)) := by ring
      _ ≤ 1 := hρ_bd
  have hterm2 : paMeasure.real {ω : PASample |
      K * m ≤ vertexCount f n ω ∧ multigraphCliqueNum (paGraph f t ω) < K} ≤
      2 / Real.log (t : ℝ) := by
    have hb_app := hblocks hn1 hns₁ hs₁_le_t hm1 hK1 hp hf_le
    have hsum : (K : ℝ) * Real.exp (-c_deg * (m : ℝ)) +
        (n : ℝ) ^ 2 * Real.exp (-ρ * ((t - s₁ : ℕ) : ℝ)) ≤ 2 / (t : ℝ) ^ 2 := by
      linarith [show (1 : ℝ) / (t : ℝ) ^ 2 + 1 / (t : ℝ) ^ 2 = 2 / (t : ℝ) ^ 2 by ring]
    exact hb_app.trans (hsum.trans (two_div_sq_le_two_div_log (by omega)))
  let E : Set PASample := {ω : PASample |
    c₂ * expectedVertexSum f A / Real.log (t : ℝ) ≤ (multigraphCliqueNum (paGraph f t ω) : ℝ)}
  have hE_meas : MeasurableSet E := by
    change MeasurableSet (paGraph f t ⁻¹'
      {G : Graph ℕ ℕ | c₂ * expectedVertexSum f A / Real.log (t : ℝ) ≤
        (multigraphCliqueNum G : ℝ)})
    exact (measurable_paGraph f t) trivial
  have hsub_ev : Eᶜ ⊆ {ω : PASample | vertexCount f n ω < K * m} ∪
      {ω : PASample | K * m ≤ vertexCount f n ω ∧ multigraphCliqueNum (paGraph f t ω) < K} := by
    intro ω hω
    simp only [E, mem_compl_iff, mem_ofPred_eq, not_le, mem_union] at hω ⊢
    by_cases hvc : vertexCount f n ω < K * m
    · exact Or.inl hvc
    · refine Or.inr ⟨not_lt.mp hvc, ?_⟩
      have hFA_le_FB : expectedVertexSum f A ≤ expectedVertexSum f B :=
        hf.monotone_expectedVertexSum hA_le_B
      have hA_le_y : c₂ * expectedVertexSum f A / Real.log (t : ℝ) ≤ y :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFA_le_FB hc₂_pos.le) hlog_pos.le
      have hlt_K : (multigraphCliqueNum (paGraph f t ω) : ℝ) < (K : ℝ) :=
        hω.trans_le (hA_le_y.trans (Nat.le_ceil y))
      exact_mod_cast hlt_K
  have hEc_le : paMeasure.real Eᶜ ≤
      Real.exp (-c₂ * expectedVertexSum f B / (4 * Real.log (t : ℝ))) + 2 / Real.log (t : ℝ) :=
    (measureReal_mono hsub_ev (measure_ne_top paMeasure _)).trans
      ((measureReal_union_le _ _).trans (add_le_add hterm1 hterm2))
  have hcomp := measureReal_compl (μ := paMeasure) hE_meas
  rw [probReal_univ] at hcomp
  linarith

/-! ### 3. Main Theorem: Existence of Large Cliques for Decreasing Edge-Step Functions -/

/-- Lower-tail bound for the clique number $\omega(G_t(f))$ of a preferential attachment
multigraph with edge insertion driven by a decreasing edge-step function $f$: for every
$\delta \in (0, 1)$, there exists $c_2 > 0$ depending on $f$ and $\delta$ only such that for all
$t \ge 2$,
$$\mathbb{P}\left(\omega(G_t(f)) \ge \frac{c_2 F(t^{(1 - \delta) / 2})}{\log t}\right) \ge
  1 - \frac{2}{\log t} -
  \exp\left\{-\frac{c_2 F(t^{(1 - \delta) / 2} \log t)}{4 \log t}\right\}.$$ -/
theorem exists_paMeasure_real_clique_ge_expectedVertexSum {f : ℝ → ℝ}
    (hf : IsDecreasingEdgeStep f) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ c₂ > 0, ∀ t : ℕ, 2 ≤ t →
      1 - 2 / Real.log (t : ℝ) -
        Real.exp (-c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)) /
          (4 * Real.log (t : ℝ))) ≤
        paMeasure.real {ω : PASample |
          c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2)) / Real.log (t : ℝ) ≤
            (multigraphCliqueNum (paGraph f t ω) : ℝ)} := by
  let p : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have hp_pos : 0 < p := lt_min (by norm_num) (half_pos hδ.1)
  have hp_lt1 : p < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hp : p ∈ Ico (0 : ℝ) 1 := ⟨hp_pos.le, hp_lt1⟩
  have hp_le_half : p ≤ δ / 2 := min_le_right _ _
  obtain ⟨c_deg, hc_deg_pos, hblocks⟩ := paMeasure_real_multigraphCliqueNum_ge_of_blocks hf.1
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hf.2.2.eventually (Iio_mem_nhds hp_pos))
  let T₀ : ℕ := max 1 ⌈X₀⌉₊
  have hT₀_1 : 1 ≤ T₀ := le_max_left 1 _
  have hf_T₀ : ∀ x : ℝ, (T₀ : ℝ) ≤ x → f x ≤ p := fun x hx ↦
    (hX₀ x ((Nat.le_ceil X₀).trans ((Nat.cast_le.mpr (le_max_right 1 _)).trans hx))).le
  let c_ρ : ℝ := (1 - p) * ((1 / 2) * (1 / 4) ^ (1 - p / 2)) ^ 2 / 8
  have hc_ρ_pos : 0 < c_ρ := by
    have h1p : 0 < 1 - p := sub_pos.mpr hp_lt1
    have hpow : 0 < (1 / 4 : ℝ) ^ (1 - p / 2) := Real.rpow_pos_of_pos (by norm_num) _
    dsimp only [c_ρ]
    positivity
  have hδ4_pos : 0 < δ / 4 := by linarith [hδ.1]
  have hlim_B : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)) atTop atTop :=
    tendsto_rpow_mul_log_atTop hδ.2
  have hlim_Bs : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ) / (t : ℝ))
      atTop (𝓝 0) :=
    tendsto_rpow_mul_log_div_natCast_atTop hδ.1
  have hlim_log : Tendsto (fun t : ℕ ↦ (Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ (δ / 4))
      atTop (𝓝 0) :=
    tendsto_log_sq_div_rpow_atTop hδ4_pos
  have hlim_exp : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (4 : ℝ) * Real.exp (-c_ρ * (t : ℝ) ^ (δ / 4)))
      atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_rpow_atTop (4 : ℝ) hδ4_pos hc_ρ_pos
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop 4).and <|
    (hlim_B.eventually_ge_atTop (T₀ : ℝ)).and <|
    (hlim_Bs.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and <|
    (hlim_log.eventually (Iic_mem_nhds zero_lt_one)).and <|
    (hlim_exp.eventually (Iic_mem_nhds zero_lt_one))
  let t₀ : ℕ := max 4 t₁
  let C_m : ℝ := 4 / c_deg + 1
  let M₀ : ℝ := max 1 (expectedVertexSum f ((t₀ : ℝ) ^ ((1 - δ) / 2) * Real.log (t₀ : ℝ)))
  let c₂ : ℝ := min (1 / (16 * C_m)) (min (1 / (4 * M₀)) (1 / 8))
  have hc₂_pos : 0 < c₂ := by
    have hCm_pos : 0 < C_m := by dsimp only [C_m]; positivity
    have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le (le_max_left _ _)
    have h1 : 0 < 1 / (16 * C_m) := by positivity
    have h2 : 0 < 1 / (4 * M₀) := by positivity
    exact lt_min h1 (lt_min h2 (by norm_num))
  refine ⟨c₂, hc₂_pos, fun t ht2 ↦ ?_⟩
  rcases eq_or_lt_of_le ht2 with rfl | ht3
  · exact (one_sub_two_div_log_two_sub_exp_nonpos _).trans measureReal_nonneg
  · rcases le_or_gt t t₀ with htt₀ | htt₀
    · exact largeCliques_of_three_le_le hf.1 hδ.2 ht3 htt₀
        ((min_le_right _ _).trans (min_le_left _ _))
    · by_cases hlt1 : c₂ * expectedVertexSum f ((t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)) /
          Real.log (t : ℝ) < 1
      · exact largeCliques_of_sub_one hf.1 ht3 hc₂_pos hlt1
      · obtain ⟨ht4, hB_T₀, hBs_le, hlog_bd, hexp_bd⟩ := ht₁ t ((le_max_right 4 t₁).trans htt₀.le)
        have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
        have hT₀_le_n : T₀ ≤ ⌊(t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)⌋₊ := Nat.le_floor hB_T₀
        have hn1 : 1 ≤ ⌊(t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)⌋₊ := hT₀_1.trans hT₀_le_n
        have hns₁ : ⌊(t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)⌋₊ ≤ t / 2 := by
          have hB_nn : 0 ≤ (t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ) :=
            mul_nonneg (Real.rpow_nonneg ht_pos.le _)
              (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t)))
          have hfl := Nat.floor_le hB_nn
          have hB_t : (t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ) ≤ (t : ℝ) / 4 := by
            have := (div_le_iff₀ ht_pos).mp hBs_le
            linarith
          have hs₁_ge : (t : ℝ) / 4 ≤ ((t / 2 : ℕ) : ℝ) := by
            have : (t : ℝ) ≤ 4 * ((t / 2 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : t ≤ 4 * (t / 2))
            linarith
          exact Nat.cast_le.mp (hfl.trans (hB_t.trans hs₁_ge))
        have hlog_sq : (Real.log (t : ℝ)) ^ 2 ≤ (t : ℝ) ^ (δ / 4) := by
          have := (div_le_iff₀ (Real.rpow_pos_of_pos ht_pos (δ / 4))).mp hlog_bd
          linarith
        have hf_Ico : ∀ k ∈ Finset.Ico ⌊(t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)⌋₊ (t / 2),
            f ((k : ℝ) + 1) ≤ p := fun k hk ↦ by
          have hk_ge : T₀ ≤ k := hT₀_le_n.trans (Finset.mem_Ico.mp hk).1
          exact hf_T₀ ((k : ℝ) + 1) (by exact_mod_cast (by omega : T₀ ≤ k + 1))
        have hf_Icc : ∀ s ∈ Finset.Icc (t / 2 + 1) t, f (s : ℝ) ≤ p := fun s hs ↦ by
          have hs_mem := (Finset.mem_Icc.mp hs).1
          have hs_ge : T₀ ≤ s := (hT₀_le_n.trans hns₁).trans (by omega)
          exact hf_T₀ (s : ℝ) (by exact_mod_cast hs_ge)
        have hρ_bd := (exp_neg_rho_mul_sub_le hf.1 hp hδ hp_le_half ht4 hlog_sq hf_Ico hn1
          hns₁).trans hexp_bd
        exact largeCliques_of_one_le hf.1 hp hδ.2 hc_deg_pos hc₂_pos (min_le_left _ _)
          ((min_le_right _ _).trans (min_le_right _ _)) hblocks ht4 hn1 hns₁ hf_Icc hρ_bd
          (not_lt.mp hlt1)

/-- Expectation-form variant of the decreasing edge-step clique lower bound written directly
with $\mathbb{E}[|V(G_{\lfloor \cdot \rfloor}(f))|]$. -/
theorem exists_paMeasure_real_clique_ge_integral_vertexCount {f : ℝ → ℝ}
    (hf : IsDecreasingEdgeStep f) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ c₂ > 0, ∀ t : ℕ, 2 ≤ t →
      1 - 2 / Real.log (t : ℝ) -
        Real.exp (-c₂ * (∫ ω',
            (vertexCount f ⌊(t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ)⌋₊ ω' : ℝ) ∂paMeasure) /
          (4 * Real.log (t : ℝ))) ≤
        paMeasure.real {ω : PASample |
          c₂ * (∫ ω', (vertexCount f ⌊(t : ℝ) ^ ((1 - δ) / 2)⌋₊ ω' : ℝ) ∂paMeasure) /
            Real.log (t : ℝ) ≤ (multigraphCliqueNum (paGraph f t ω) : ℝ)} := by
  obtain ⟨c₂, hc₂_pos, hmain⟩ := exists_paMeasure_real_clique_ge_expectedVertexSum hf hδ
  refine ⟨c₂, hc₂_pos, fun t ht2 ↦ ?_⟩
  rcases eq_or_lt_of_le ht2 with rfl | ht3
  · exact (one_sub_two_div_log_two_sub_exp_nonpos _).trans measureReal_nonneg
  · have ht1 : 1 ≤ t := by omega
    have hlog_gt1 : 1 < Real.log (t : ℝ) := one_lt_log_of_three_le ht3
    have hA_ge1 : 1 ≤ (t : ℝ) ^ ((1 - δ) / 2) :=
      Real.one_le_rpow (by exact_mod_cast ht1) (by linarith [hδ.2])
    have hB_ge1 : 1 ≤ (t : ℝ) ^ ((1 - δ) / 2) * Real.log (t : ℝ) := by
      simpa using mul_le_mul hA_ge1 hlog_gt1.le zero_le_one (zero_le_one.trans hA_ge1)
    rw [← expectedVertexSum_floor_eq_integral hf.1 hA_ge1,
      ← expectedVertexSum_floor_eq_integral hf.1 hB_ge1]
    exact hmain t ht2

end Papers.arxiv_2307_03732
