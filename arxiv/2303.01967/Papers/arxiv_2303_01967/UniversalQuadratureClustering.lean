module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Huybrechs, Lloyd N. Trefethen,
   "Sigmoid functions and multiscale resolution of singularities", arXiv:2303.01967 (v1),
   https://arxiv.org/abs/2303.01967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Necessary Exponential Node Clustering for Universal Power-Function Quadrature

This module formalizes the necessary exponential node-clustering theorem near $x = 0$ for
universal quadrature rules on $[0, 1]$ accurate across $\{x^\alpha : \alpha \in [0, 1]\}$ from
Section 3 of Daan Huybrechs and Lloyd N. Trefethen, *Sigmoid functions and multiscale resolution
of singularities* (`arXiv:2303.01967v1`), under standard Lean axioms.

Using $k$-th forward differences in the exponent $\alpha$ with step $h = 1 / k$, we show that any
unit quadrature rule with nonnegative weights in $[0, 1]$ achieving uniform error
$\varepsilon \le \frac{1}{4 \cdot 8^k}$ across $\alpha \in [0, 1]$ must place at least one positive
node in $(0, e^{-k / 16}]$. Consequently, a sequence of rules with uniform error
$O(\exp(-c \sqrt{N}))$ must cluster positive nodes down to $O(\exp(-(c / 48) \sqrt{N}))$.

## Main declarations

* `Papers.arxiv_2303_01967.universalPowerQuadError`,
  `Papers.arxiv_2303_01967.universalPowerQuadError_def`,
  `Papers.arxiv_2303_01967.universalPowerQuadError_apply`: uniform quadrature error
  $\lvert Q(x \mapsto x^\alpha) - \frac{1}{\alpha + 1}\rvert$ on $[0, 1]$.
* `Papers.arxiv_2303_01967.exists_pos_node_le_of_universalPowerQuadError`: necessary exponential
  node clustering $x_j \in (0, e^{-k / 16}]$ whenever $\varepsilon \le \frac{1}{4 \cdot 8^k}$.
* `Papers.arxiv_2303_01967.exists_pos_node_le_exp_sqrt_of_universal`: root-exponential node
  clustering $x_j \le \exp(-(c / 48) \sqrt{N})$ under $O(\exp(-c \sqrt{N}))$ uniform error.

## Source correspondence

From Section 3 (`p.tex:264-273`) of `arXiv:2303.01967v1`:
* Generalized Gauss / universal quadrature node clustering (`p.tex:264-273`):
  `universalPowerQuadError`, `exists_pos_node_le_of_universalPowerQuadError`,
  `exists_pos_node_le_exp_sqrt_of_universal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01967

open Filter MeasureTheory Set
open scoped BigOperators Topology Real

/-! ### Generalized Gauss / Universal Quadrature Node Clustering -/

section UniversalQuadrature

/-- Uniform quadrature error $\lvert Q(x \mapsto x^\alpha) - \frac{1}{\alpha + 1}\rvert$ on
$[0, 1]$ for a unit quadrature rule $Q$. -/
noncomputable def universalPowerQuadError {n : ℕ} (Q : Quadrature.UnitRule n) (α : ℝ) : ℝ :=
  |Q.eval (fun x ↦ x ^ α) - 1 / (α + 1)|

theorem universalPowerQuadError_def {n : ℕ} (Q : Quadrature.UnitRule n) (α : ℝ) :
    universalPowerQuadError Q α = |Q.eval (fun x ↦ x ^ α) - 1 / (α + 1)| := by rfl

@[simp, grind =]
theorem universalPowerQuadError_apply {n : ℕ} (Q : Quadrature.UnitRule n) (α : ℝ) :
    universalPowerQuadError Q α = |Q.eval (fun x ↦ x ^ α) - 1 / (α + 1)| := by rfl

private noncomputable def fwdDiff (h : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, φ, α => φ α
  | m + 1, φ, α => fwdDiff h m φ (α + h) - fwdDiff h m φ α

private lemma fwdDiff_sub (h : ℝ) (m : ℕ) (φ ψ : ℝ → ℝ) (α : ℝ) :
    fwdDiff h m (fun β ↦ φ β - ψ β) α = fwdDiff h m φ α - fwdDiff h m ψ α := by
  induction m generalizing α with
  | zero => rfl
  | succ m ih => simp only [fwdDiff, ih]; ring

private lemma fwdDiff_const_mul (h c : ℝ) (m : ℕ) (φ : ℝ → ℝ) (α : ℝ) :
    fwdDiff h m (fun β ↦ c * φ β) α = c * fwdDiff h m φ α := by
  induction m generalizing α with
  | zero => rfl
  | succ m ih => simp only [fwdDiff, ih]; ring

private lemma fwdDiff_sum {ι : Type*} (s : Finset ι) (h : ℝ) (m : ℕ)
    (f : ι → ℝ → ℝ) (α : ℝ) :
    fwdDiff h m (fun β ↦ ∑ j ∈ s, f j β) α = ∑ j ∈ s, fwdDiff h m (f j) α := by
  induction m generalizing α with
  | zero => rfl
  | succ m ih => simp only [fwdDiff, ih, Finset.sum_sub_distrib]

private lemma abs_fwdDiff_le (h : ℝ) (m : ℕ) (φ : ℝ → ℝ) (α ε : ℝ)
    (hε : ∀ i ≤ m, |φ (α + (i : ℝ) * h)| ≤ ε) :
    |fwdDiff h m φ α| ≤ 2 ^ m * ε := by
  induction m generalizing α with
  | zero => simpa [fwdDiff] using hε 0 le_rfl
  | succ m ih =>
    have h1 : |fwdDiff h m φ (α + h)| ≤ 2 ^ m * ε := ih (α + h) fun i hi ↦ by
      rw [show (α + h) + (i : ℝ) * h = α + ((i + 1 : ℕ) : ℝ) * h by push_cast; ring]
      exact hε (i + 1) (Nat.succ_le_succ hi)
    have h2 : |fwdDiff h m φ α| ≤ 2 ^ m * ε := ih α fun i hi ↦ hε i (Nat.le_succ_of_le hi)
    rw [fwdDiff]
    calc |fwdDiff h m φ (α + h) - fwdDiff h m φ α|
        ≤ |fwdDiff h m φ (α + h)| + |fwdDiff h m φ α| := abs_sub _ _
      _ ≤ 2 ^ m * ε + 2 ^ m * ε := add_le_add h1 h2
      _ = 2 ^ (m + 1) * ε := by ring

private lemma fwdDiff_rpow_of_pos (h : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < x) (α : ℝ) :
    fwdDiff h m (fun β : ℝ ↦ x ^ β) α = x ^ α * (x ^ h - 1) ^ m := by
  induction m generalizing α with
  | zero => simp [fwdDiff]
  | succ m ih => rw [fwdDiff, ih (α + h), ih α, Real.rpow_add hx, pow_succ]; ring

private lemma fwdDiff_zero_rpow_of_pos {h : ℝ} (hh : 0 < h) (m : ℕ) {α : ℝ} (hα : 0 < α) :
    fwdDiff h m (fun β : ℝ ↦ (0 : ℝ) ^ β) α = 0 := by
  induction m generalizing α with
  | zero => simp [fwdDiff, Real.zero_rpow hα.ne']
  | succ m ih => rw [fwdDiff, ih (add_pos hα hh), ih hα, sub_zero]

private lemma abs_fwdDiff_zero_rpow_zero {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 1 ≤ m) :
    |fwdDiff h m (fun β : ℝ ↦ (0 : ℝ) ^ β) 0| = 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp [fwdDiff, Real.zero_rpow hh.ne']
  | succ m hm ih =>
    rw [fwdDiff, fwdDiff_zero_rpow_of_pos hh m (by simpa using hh), zero_sub, abs_neg, ih]

private lemma intervalIntegrable_fwdDiff_rpow {h : ℝ} (hh : 0 < h) (m : ℕ)
    {α : ℝ} (hα : 0 ≤ α) :
    IntervalIntegrable (fun t : ℝ ↦ fwdDiff h m (fun β : ℝ ↦ t ^ β) α) volume 0 1 := by
  induction m generalizing α with
  | zero => simpa [fwdDiff] using intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α)
  | succ m ih => simp only [fwdDiff]; exact (ih (add_nonneg hα hh.le)).sub (ih hα)

private lemma fwdDiff_integral_rpow {h : ℝ} (hh : 0 < h) (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    fwdDiff h m (fun β : ℝ ↦ ∫ t in (0 : ℝ)..1, t ^ β) α =
      ∫ t in (0 : ℝ)..1, fwdDiff h m (fun β : ℝ ↦ t ^ β) α := by
  induction m generalizing α with
  | zero => rfl
  | succ m ih =>
    simp only [fwdDiff]
    rw [ih (add_nonneg hα hh.le), ih hα, ← intervalIntegral.integral_sub
      (intervalIntegrable_fwdDiff_rpow hh m (add_nonneg hα hh.le))
      (intervalIntegrable_fwdDiff_rpow hh m hα)]

private lemma abs_fwdDiff_inv_add_one_ge {k : ℕ} (hk : 1 ≤ k) :
    (1 / 4 : ℝ) ^ k ≤ |fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ 1 / (β + 1)) 0| := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hh_pos : 0 < 1 / (k : ℝ) := div_pos one_pos hk_pos
  have heq_fun : ∀ β : ℝ, 0 ≤ β → 1 / (β + 1) = ∫ t in (0 : ℝ)..1, t ^ β := fun β hβ ↦ by
    rw [integral_rpow (Or.inl (by linarith : -1 < β)), Real.one_rpow,
      Real.zero_rpow (by linarith : β + 1 ≠ 0), sub_zero]
  have hf_eq : fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ 1 / (β + 1)) 0 =
      fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ ∫ t in (0 : ℝ)..1, t ^ β) 0 := by
    have hcongr : ∀ m : ℕ, ∀ α : ℝ, 0 ≤ α →
        fwdDiff (1 / (k : ℝ)) m (fun β : ℝ ↦ 1 / (β + 1)) α =
          fwdDiff (1 / (k : ℝ)) m (fun β : ℝ ↦ ∫ t in (0 : ℝ)..1, t ^ β) α := by
      intro m
      induction m with
      | zero => exact fun α hα ↦ heq_fun α hα
      | succ m ih =>
        intro α hα
        simp only [fwdDiff, ih (α + 1 / (k : ℝ)) (add_nonneg hα hh_pos.le), ih α hα]
    exact hcongr k 0 le_rfl
  rw [hf_eq, fwdDiff_integral_rpow hh_pos k le_rfl]
  have hint_eq : (∫ t in (0 : ℝ)..1, fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ t ^ β) 0) =
      (-1 : ℝ) ^ k * ∫ t in (0 : ℝ)..1, (1 - t ^ (1 / (k : ℝ))) ^ k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht_mem ↦ ?_)
    rw [uIoc_of_le zero_le_one] at ht_mem
    have ht_pos : 0 < t := ht_mem.1
    rw [fwdDiff_rpow_of_pos (1 / (k : ℝ)) k ht_pos 0, Real.rpow_zero, one_mul,
      show t ^ (1 / (k : ℝ)) - 1 = -(1 - t ^ (1 / (k : ℝ))) by ring, neg_pow]
  rw [hint_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  let δ : ℝ := (1 / 2 : ℝ) ^ k
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 := by dsimp [δ]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hint_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 - t ^ (1 / (k : ℝ))) ^ k := fun t ht ↦
    pow_nonneg (sub_nonneg.mpr (Real.rpow_le_one ht.1 ht.2 hh_pos.le)) k
  have hint_cont : ContinuousOn (fun t : ℝ ↦ (1 - t ^ (1 / (k : ℝ))) ^ k) (Set.Icc 0 1) :=
    ((continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hh_pos.le)).pow k)
  have hint_int1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ (1 / (k : ℝ))) ^ k) volume 0 δ :=
    (hint_cont.mono (Set.Icc_subset_Icc le_rfl hδ_le)).intervalIntegrable_of_Icc hδ_pos.le
  have hint_int2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ (1 / (k : ℝ))) ^ k) volume δ 1 :=
    (hint_cont.mono (Set.Icc_subset_Icc hδ_pos.le le_rfl)).intervalIntegrable_of_Icc hδ_le
  have hsplit : (∫ t in (0 : ℝ)..1, (1 - t ^ (1 / (k : ℝ))) ^ k) =
      (∫ t in (0 : ℝ)..δ, (1 - t ^ (1 / (k : ℝ))) ^ k) +
        (∫ t in δ..1, (1 - t ^ (1 / (k : ℝ))) ^ k) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_int1 hint_int2).symm
  have hpart2 : 0 ≤ ∫ t in δ..1, (1 - t ^ (1 / (k : ℝ))) ^ k :=
    intervalIntegral.integral_nonneg hδ_le fun t ht ↦
      hint_pos t ⟨hδ_pos.le.trans ht.1, ht.2⟩
  have hpart1 : (1 / 4 : ℝ) ^ k ≤ ∫ t in (0 : ℝ)..δ, (1 - t ^ (1 / (k : ℝ))) ^ k := by
    have hlow : ∀ t ∈ Set.Icc (0 : ℝ) δ, (1 / 2 : ℝ) ^ k ≤ (1 - t ^ (1 / (k : ℝ))) ^ k := by
      intro t ht
      have htrpow : t ^ (1 / (k : ℝ)) ≤ 1 / 2 := by
        calc t ^ (1 / (k : ℝ)) ≤ δ ^ (1 / (k : ℝ)) :=
              Real.rpow_le_rpow ht.1 ht.2 hh_pos.le
          _ = ((1 / 2 : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)) := by
              dsimp [δ]; rw [Real.rpow_natCast]
          _ = 1 / 2 := by
              rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) k
    have hmono := intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const
      hint_int1 hlow
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have heq4 : δ * (1 / 2 : ℝ) ^ k = (1 / 4 : ℝ) ^ k := by
      dsimp [δ]; rw [← mul_pow]; norm_num
    linarith
  have h4k_nn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
  have habs_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (1 - t ^ (1 / (k : ℝ))) ^ k := by linarith
  rw [abs_of_nonneg habs_nn]
  linarith

private lemma zero_node_weight_le_two_mul {n : ℕ} (Q : Quadrature.UnitRule n)
    (hin : Q.IsInUnitInterval) {ε : ℝ}
    (hunif : ∀ α ∈ Set.Icc (0 : ℝ) 1, universalPowerQuadError Q α ≤ ε) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ Q.nodes j = 0), Q.weights j) ≤ 2 * ε ∧
      (∑ j : Fin n, Q.weights j) ≤ 1 + ε := by
  let W : ℝ := ∑ j : Fin n, Q.weights j
  let s₀ : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ Q.nodes j = 0)
  let s₁ : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ ¬ Q.nodes j = 0)
  let W₀ : ℝ := ∑ j ∈ s₀, Q.weights j
  let W₁ : ℝ := ∑ j ∈ s₁, Q.weights j
  have hW_eq : Q.eval (fun x ↦ x ^ (0 : ℝ)) = W := by
    simp [Quadrature.UnitRule.eval_apply, smul_eq_mul, W]
  have hW_err : |W - 1| ≤ ε := by
    have h0 := hunif 0 ⟨le_rfl, zero_le_one⟩
    rw [universalPowerQuadError_apply, hW_eq] at h0
    simpa using h0
  have hW_le : W ≤ 1 + ε := by linarith [(abs_le.mp hW_err).2]
  have heval_pos : ∀ α : ℝ, 0 < α →
      Q.eval (fun x ↦ x ^ α) = ∑ j ∈ s₁, Q.weights j * (Q.nodes j) ^ α := by
    intro α hα
    rw [Quadrature.UnitRule.eval_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n ↦ Q.nodes j = 0)]
    have hzero : ∑ j ∈ s₀, Q.weights j • (Q.nodes j) ^ α = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [(Finset.mem_filter.mp hj).2, Real.zero_rpow hα.ne', smul_zero]
    rw [hzero, zero_add]
    rfl
  have hlim_eval : Tendsto (fun α : ℝ ↦ Q.eval (fun x ↦ x ^ α)) (𝓝[>] (0 : ℝ)) (𝓝 W₁) := by
    have hlim_sum : Tendsto (fun α : ℝ ↦ ∑ j ∈ s₁, Q.weights j * (Q.nodes j) ^ α)
        (𝓝[>] (0 : ℝ)) (𝓝 W₁) := by
      have hsum_tendsto : ∀ s : Finset (Fin n),
          (∀ j ∈ s, Tendsto (fun α : ℝ ↦ Q.weights j * (Q.nodes j) ^ α)
            (𝓝[>] (0 : ℝ)) (𝓝 (Q.weights j))) →
          Tendsto (fun α : ℝ ↦ ∑ j ∈ s, Q.weights j * (Q.nodes j) ^ α)
            (𝓝[>] (0 : ℝ)) (𝓝 (∑ j ∈ s, Q.weights j)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro h
          simp only [Finset.sum_insert ha]
          exact (h a (Finset.mem_insert_self a s)).add
            (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
      refine hsum_tendsto s₁ fun j hj ↦ ?_
      have hj_pos : 0 < Q.nodes j :=
        lt_of_le_of_ne (hin j).1 (Ne.symm (Finset.mem_filter.mp hj).2)
      have hterm : (fun α : ℝ ↦ Q.weights j * (Q.nodes j) ^ α) =
          fun α : ℝ ↦ Q.weights j * Real.exp (Real.log (Q.nodes j) * α) := by
        ext α; rw [Real.rpow_def_of_pos hj_pos]
      rw [hterm]
      have hc : ContinuousAt (fun α : ℝ ↦ Q.weights j * Real.exp (Real.log (Q.nodes j) * α)) 0 :=
        continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul continuousAt_id))
      simpa using hc.continuousWithinAt.tendsto
    refine hlim_sum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact (heval_pos α hα).symm
  have hlim_inv : Tendsto (fun α : ℝ ↦ (1 : ℝ) / (α + 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun α : ℝ ↦ (1 : ℝ) / (α + 1)) 0 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num)
    simpa using hc.continuousWithinAt.tendsto
  have hW₁_err : |W₁ - 1| ≤ ε := by
    refine le_of_tendsto (hlim_eval.sub hlim_inv).abs ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with α hα
    exact hunif α ⟨hα.1.le, hα.2.le⟩
  have hW_split : W = W₀ + W₁ :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ Q.nodes j = 0)
      Q.weights).symm
  have hW₀_le : W₀ ≤ 2 * ε := by
    have hdiff : W₀ = (W - 1) - (W₁ - 1) := by linarith
    calc W₀ ≤ |W₀| := le_abs_self W₀
      _ = |(W - 1) - (W₁ - 1)| := by rw [hdiff]
      _ ≤ |W - 1| + |W₁ - 1| := abs_sub _ _
      _ ≤ ε + ε := add_le_add hW_err hW₁_err
      _ = 2 * ε := by ring
  exact ⟨hW₀_le, hW_le⟩

/-- **Necessary exponential node clustering for universal quadrature**: any unit quadrature rule
with nonnegative weights in $[0, 1]$ integrating all $x^\alpha$ ($\alpha \in [0, 1]$) within
$\varepsilon \le \frac{1}{4 \cdot 8^k}$ ($k \ge 1$) must place at least one positive node
$x_j \in (0, e^{-k / 16}]$. -/
theorem exists_pos_node_le_of_universalPowerQuadError
    {n : ℕ} (Q : Quadrature.UnitRule n)
    (hnonneg : ∀ j : Fin n, 0 ≤ Q.weights j) (hin : Q.IsInUnitInterval)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : ε ≤ 1 / (4 * 8 ^ k))
    (hunif : ∀ α ∈ Set.Icc (0 : ℝ) 1, universalPowerQuadError Q α ≤ ε) :
    ∃ j : Fin n, 0 < Q.nodes j ∧ Q.nodes j ≤ Real.exp (-(k : ℝ) / 16) := by
  by_contra! hno
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hh_pos : 0 < 1 / (k : ℝ) := div_pos one_pos hk_pos
  obtain ⟨hW₀_le, hW_le⟩ := zero_node_weight_le_two_mul Q hin hunif
  have hε_nonneg : 0 ≤ ε := (abs_nonneg _).trans (hunif 0 ⟨le_rfl, zero_le_one⟩)
  have hnode_bound : ∀ j : Fin n, Q.nodes j ≠ 0 →
      |fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ (Q.nodes j) ^ β) 0| ≤ (1 / 16 : ℝ) ^ k := by
    intro j hj0
    have hj_pos : 0 < Q.nodes j := lt_of_le_of_ne (hin j).1 hj0.symm
    have hj_gt : Real.exp (-(k : ℝ) / 16) < Q.nodes j := hno j hj_pos
    rw [fwdDiff_rpow_of_pos (1 / (k : ℝ)) k hj_pos 0, Real.rpow_zero, one_mul, abs_pow]
    have hpow_le : (Q.nodes j) ^ (1 / (k : ℝ)) ≤ 1 :=
      Real.rpow_le_one hj_pos.le (hin j).2 hh_pos.le
    have hlog_lt : Real.log (1 / Q.nodes j) / (k : ℝ) < 1 / 16 := by
      have hinv_lt : 1 / Q.nodes j < Real.exp ((k : ℝ) / 16) := by
        calc 1 / Q.nodes j < 1 / Real.exp (-(k : ℝ) / 16) :=
              one_div_lt_one_div_of_lt (Real.exp_pos _) hj_gt
          _ = Real.exp ((k : ℝ) / 16) := by
              rw [one_div, ← Real.exp_neg, neg_div, neg_neg]
      have hlog : Real.log (1 / Q.nodes j) < (k : ℝ) / 16 :=
        (Real.log_lt_iff_lt_exp (div_pos one_pos hj_pos)).mpr hinv_lt
      rw [div_lt_iff₀ hk_pos]
      linarith
    have hone_sub : 1 - (Q.nodes j) ^ (1 / (k : ℝ)) ≤ Real.log (1 / Q.nodes j) / (k : ℝ) := by
      have hexp : (Q.nodes j) ^ (1 / (k : ℝ)) =
          Real.exp (-(Real.log (1 / Q.nodes j) / (k : ℝ))) := by
        rw [show (1 : ℝ) / Q.nodes j = (Q.nodes j)⁻¹ from one_div _,
          Real.log_inv, neg_div, neg_neg, Real.rpow_def_of_pos hj_pos, mul_one_div]
      rw [hexp]
      linarith [Real.one_sub_le_exp_neg (Real.log (1 / Q.nodes j) / (k : ℝ))]
    have habs_le : |(Q.nodes j) ^ (1 / (k : ℝ)) - 1| ≤ 1 / 16 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hpow_le)]; linarith
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le k
  have hQ_fwd : |fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ Q.eval (fun x ↦ x ^ β)) 0| ≤
      2 * ε + (1 + ε) * (1 / 16 : ℝ) ^ k := by
    have heval_fn : (fun β : ℝ ↦ Q.eval (fun x ↦ x ^ β)) =
        fun β : ℝ ↦ ∑ j : Fin n, Q.weights j * (Q.nodes j) ^ β := by
      ext β; simp [Quadrature.UnitRule.eval_apply, smul_eq_mul]
    rw [heval_fn, fwdDiff_sum]
    calc |∑ j : Fin n, fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ Q.weights j * (Q.nodes j) ^ β) 0|
        ≤ ∑ j : Fin n, |fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ Q.weights j * (Q.nodes j) ^ β) 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n,
            Q.weights j * |fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ (Q.nodes j) ^ β) 0| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [fwdDiff_const_mul, abs_mul, abs_of_nonneg (hnonneg j)]
      _ ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ Q.nodes j = 0),
            Q.weights j * |fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ (Q.nodes j) ^ β) 0|) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ Q.nodes j = 0),
            Q.weights j * |fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ (Q.nodes j) ^ β) 0|) := by
          rw [Finset.sum_filter_add_sum_filter_not]
      _ ≤ 2 * ε + (1 + ε) * (1 / 16 : ℝ) ^ k := by
          have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ Q.nodes j = 0),
              Q.weights j * |fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ (Q.nodes j) ^ β) 0|) ≤
              2 * ε := by
            have hcongr : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ Q.nodes j = 0),
                Q.weights j * |fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ (Q.nodes j) ^ β) 0|) =
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ Q.nodes j = 0), Q.weights j :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [(Finset.mem_filter.mp hj).2, abs_fwdDiff_zero_rpow_zero hh_pos hk, mul_one]
            linarith
          have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ Q.nodes j = 0),
              Q.weights j * |fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ (Q.nodes j) ^ β) 0|) ≤
              (1 + ε) * (1 / 16 : ℝ) ^ k := by
            calc (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ Q.nodes j = 0),
                  Q.weights j * |fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ (Q.nodes j) ^ β) 0|)
                ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ Q.nodes j = 0),
                    Q.weights j * (1 / 16 : ℝ) ^ k :=
                  Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
                    (hnode_bound j (Finset.mem_filter.mp hj).2) (hnonneg j)
              _ = (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ Q.nodes j = 0), Q.weights j) *
                    (1 / 16 : ℝ) ^ k := (Finset.sum_mul _ _ _).symm
              _ ≤ (1 + ε) * (1 / 16 : ℝ) ^ k :=
                  mul_le_mul_of_nonneg_right
                    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      fun j _ _ ↦ hnonneg j).trans hW_le) (by positivity)
          exact add_le_add h1 h2
  have herr_fwd : |fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ Q.eval (fun x ↦ x ^ β)) 0 -
      fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ 1 / (β + 1)) 0| ≤ 2 ^ k * ε := by
    rw [← fwdDiff_sub]
    refine abs_fwdDiff_le (1 / (k : ℝ)) k _ 0 ε fun i hi ↦ ?_
    have hi_mem : 0 + (i : ℝ) * (1 / (k : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [zero_add, mul_one_div, div_le_one hk_pos]; exact Nat.cast_le.mpr hi⟩
    simpa [universalPowerQuadError_apply] using hunif (0 + (i : ℝ) * (1 / (k : ℝ))) hi_mem
  have hI_le : (1 / 4 : ℝ) ^ k ≤ (2 + 2 ^ k) * ε + (1 + ε) * (1 / 16 : ℝ) ^ k := by
    have htri := abs_sub_le (fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ 1 / (β + 1)) 0)
      (fwdDiff (1 / (k : ℝ)) k (fun β : ℝ ↦ Q.eval (fun x ↦ x ^ β)) 0) 0
    simp only [sub_zero] at htri
    rw [abs_sub_comm] at herr_fwd
    linarith [abs_fwdDiff_inv_add_one_ge hk]
  have h2_le : (2 : ℝ) ≤ 2 ^ k := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hk : 2 ^ 1 ≤ 2 ^ k)
  have hterm1 : (2 + 2 ^ k) * ε ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
    calc (2 + 2 ^ k) * ε ≤ (2 ^ k + 2 ^ k) * (1 / (4 * 8 ^ k)) :=
          mul_le_mul (by linarith) hε hε_nonneg (by positivity)
      _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
          rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow, one_div_pow]
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h2k, h4k]; ring
  have hε_le_32 : ε ≤ 1 / 32 := by
    refine hε.trans ?_
    have h8 : (8 : ℝ) ^ 1 ≤ 8 ^ k := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h4k_le : (1 / 4 : ℝ) ^ k ≤ 1 / 4 := by
    simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1) hk
  have hterm2 : (1 + ε) * (1 / 16 : ℝ) ^ k ≤ (33 / 128 : ℝ) * (1 / 4 : ℝ) ^ k := by
    rw [show (1 / 16 : ℝ) ^ k = (1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k by rw [← mul_pow]; norm_num]
    calc (1 + ε) * ((1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k)
        ≤ (1 + 1 / 32) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) := by gcongr
      _ = (33 / 128 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
  have h4k_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
  linarith

/-- **Root-exponential node clustering corollary**: if a sequence of unit quadrature rules with
nonnegative weights in $[0, 1]$ achieves uniform error $O(\exp(-c \sqrt{N}))$ across
$\{x^\alpha : \alpha \in [0, 1]\}$ ($c > 0$), then eventually $Q_N$ has a positive node
$x_j \le \exp(-(c / 48) \sqrt{N})$. -/
theorem exists_pos_node_le_exp_sqrt_of_universal
    {m : ℕ → ℕ} (Q : ∀ N : ℕ, Quadrature.UnitRule (m N))
    (hnonneg : ∀ N j, 0 ≤ (Q N).weights j) (hin : ∀ N, (Q N).IsInUnitInterval)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hunif : ∀ N : ℕ, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      universalPowerQuadError (Q N) α ≤ C * Real.exp (-c * Real.sqrt (N : ℝ))) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ j : Fin (m N), 0 < (Q N).nodes j ∧
        (Q N).nodes j ≤ Real.exp (-(c / 48) * Real.sqrt (N : ℝ)) := by
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp two_pos]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hrate_neg : c * (Real.log 2 - 1) < 0 := mul_neg_of_pos_of_neg hc (by linarith)
  have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      |>.congr fun N ↦ (Real.sqrt_eq_rpow (N : ℝ)).symm
  have hlim1 : Tendsto (fun N : ℕ ↦ (c / 3) * Real.sqrt (N : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos hc (by norm_num)) hsqrt_top
  have hlim2 : Tendsto (fun N : ℕ ↦ 32 * C * Real.exp (c * (Real.log 2 - 1) * Real.sqrt (N : ℝ)))
      Filter.atTop (𝓝 0) := by
    have hexp : Tendsto (fun N : ℕ ↦ Real.exp (c * (Real.log 2 - 1) * Real.sqrt (N : ℝ)))
        Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (neg_pos.mpr hrate_neg) hsqrt_top)).congr
        fun N ↦ by dsimp only [Function.comp_apply]; ring)
    simpa using hexp.const_mul (32 * C)
  filter_upwards [hlim1.eventually (eventually_ge_atTop (1 : ℝ)),
    hlim2.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with N hN1 hN2
  let k : ℕ := Nat.ceil ((c / 3) * Real.sqrt (N : ℝ))
  have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.mpr (by linarith)
  have hk_ge : (c / 3) * Real.sqrt (N : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < (c / 3) * Real.sqrt (N : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
  have h8k : (4 : ℝ) * 8 ^ k ≤ 32 * Real.exp (c * Real.log 2 * Real.sqrt (N : ℝ)) := by
    have h8_eq : (8 : ℝ) ^ k = Real.exp ((k : ℝ) * (3 * Real.log 2)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    have hexp_le : Real.exp ((k : ℝ) * (3 * Real.log 2)) ≤
        8 * Real.exp (c * Real.log 2 * Real.sqrt (N : ℝ)) := by
      have h8_exp : (8 : ℝ) = Real.exp (3 * Real.log 2) := by
        rw [show (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) by
            rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
        norm_num
      rw [h8_exp, ← Real.exp_add, Real.exp_le_exp]
      have hmul := mul_le_mul_of_nonneg_right hk_lt.le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Real.log_nonneg one_le_two))
      linarith [show ((c / 3) * Real.sqrt (N : ℝ) + 1) * (3 * Real.log 2) =
        3 * Real.log 2 + c * Real.log 2 * Real.sqrt (N : ℝ) by ring]
    rw [h8_eq]
    linarith
  have hε : C * Real.exp (-c * Real.sqrt (N : ℝ)) ≤ 1 / (4 * 8 ^ k) := by
    rw [le_div_iff₀ (by positivity)]
    calc C * Real.exp (-c * Real.sqrt (N : ℝ)) * (4 * 8 ^ k)
        ≤ C * Real.exp (-c * Real.sqrt (N : ℝ)) *
            (32 * Real.exp (c * Real.log 2 * Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_left h8k (by positivity)
      _ = 32 * C * Real.exp (c * (Real.log 2 - 1) * Real.sqrt (N : ℝ)) := by
          rw [show C * Real.exp (-c * Real.sqrt (N : ℝ)) *
                (32 * Real.exp (c * Real.log 2 * Real.sqrt (N : ℝ))) =
              32 * C * (Real.exp (-c * Real.sqrt (N : ℝ)) *
                Real.exp (c * Real.log 2 * Real.sqrt (N : ℝ))) by ring,
            ← Real.exp_add]
          congr 2; ring
      _ ≤ 1 := hN2
  obtain ⟨j, hj_pos, hj_le⟩ := exists_pos_node_le_of_universalPowerQuadError
    (Q N) (hnonneg N) (hin N) hk1 hε (hunif N)
  refine ⟨j, hj_pos, hj_le.trans (Real.exp_le_exp.mpr ?_)⟩
  linarith

end UniversalQuadrature

end Papers.arxiv_2303_01967
