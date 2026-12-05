module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangmin Jiao, "Optimal Solutions of
   Well-Posed Linear Systems via Low-Precision Right-Preconditioned GMRES with Forward and
   Backward Stabilization", arXiv:2303.04251, https://arxiv.org/abs/2303.04251. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04251.RandsvdBasic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic `randsvd` Conditioning Bounds (`exa:random`)

Formalization of the monotonicity and asymptotic regimes of `exa:random` from Section 2.2 of
Xiangmin Jiao, *Optimal Solutions of Well-Posed Linear Systems via Low-Precision
Right-Preconditioned GMRES with Forward and Backward Stabilization* (`arXiv:2303.04251v1`),
built on `Papers.«arxiv-2303.04251».RandsvdBasic` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2303.04251».randsvd_condRhs_mono_r`: monotonicity of `κ_{δb}` in `r > 0`.
- `Papers.«arxiv-2303.04251».randsvd_condRhs_r_one_le_sqrt_log`: `O(√α)` and `O(log κ(A))`
  upper bounds at `r = 1`.
- `Papers.«arxiv-2303.04251».randsvd_condRhs_tendsto_r_zero`: `O(1)` limit as `r → 0⁺`.
- `Papers.«arxiv-2303.04251».randsvd_condRhs_large_n_r_sq_ge`: quantitative large-`(n, r)` lower
  bound for `n ≥ 10^{2α}` and `r ≥ n ^ 2`.
- `Papers.«arxiv-2303.04251».randsvd_condRhs_tendsto_r_atTop_atTop`: `κ_{δb} → 10^α = κ(A)` as
  `n → ∞` with `r n / n → ∞`.

## Source correspondence

- `fbsmr.tex` (`arXiv:2303.04251v1`), `\label{exa:random}`
  (lines 646–673): asymptotic regimes (lines 658–667).
-/

public section

namespace Papers.arxiv_2303_04251

open Filter Matrix
open scoped BigOperators InnerProductSpace Topology

section RandsvdAsymptotics

/-- Monotonicity of `κ_{δb}` in `r`: if `0 < r₁ ≤ r₂`, then `κ_{δb}` at `r₁` is `≤ κ_{δb}` at
`r₂`. -/
theorem randsvd_condRhs_mono_r {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {A₁ A₂ : Matrix (Fin n) (Fin n) 𝕜} {U₁ V₁ U₂ V₂ : unitaryGroup (Fin n) 𝕜}
    {α r₁ r₂ : ℝ} (hα : 0 ≤ α) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (hSVD₁ : IsMatrixSVD A₁ U₁ V₁ (randsvdSigma n α r₁))
    (hSVD₂ : IsMatrixSVD A₂ U₂ V₂ (randsvdSigma n α r₂))
    {b₁ b₂ : EuclideanSpace 𝕜 (Fin n)} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {c₁ c₂ : Fin n → 𝕜} (hc₁ : b₁ = (‖b₁‖ : 𝕜) • ∑ i : Fin n, c₁ i • svdVec U₁ i)
    (hc₂ : b₂ = (‖b₂‖ : 𝕜) • ∑ i : Fin n, c₂ i • svdVec U₂ i)
    (hcn₁ : ∀ i : Fin n, ‖c₁ i‖ = (Real.sqrt (n : ℝ))⁻¹)
    (hcn₂ : ∀ i : Fin n, ‖c₂ i‖ = (Real.sqrt (n : ℝ))⁻¹) :
    linearIntrinsicCondRhs A₁ b₁ ≤ linearIntrinsicCondRhs A₂ b₂ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr
  rw [randsvd_condRhs_eq hn hα hr₁ hSVD₁ hb₁ hc₁ hcn₁,
    randsvd_condRhs_eq hn hα hr₂ hSVD₂ hb₂ hc₂ hcn₂]
  refine Real.sqrt_le_sqrt ?_
  have hden_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsum_le :
      ∑ i : Fin n, (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r₂)) ≤
      ∑ i : Fin n, (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r₁)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hi_nn : 0 ≤ (i.1 : ℝ) / ((n : ℝ) - 1) := by positivity
    have hi_le : (i.1 : ℝ) / ((n : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hden_pos]
      have : i.1 ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
      have hsub : (i.1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hsub
    have hrpow : ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r₂ ≤ ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r₁ := by
      rcases eq_or_lt_of_le hi_nn with h0 | hpos
      · rw [← h0, Real.zero_rpow hr₁.ne', Real.zero_rpow hr₂.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hi_le hr
    nlinarith
  have hsum₂_pos : 0 < ∑ i : Fin n,
      (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r₂)) := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (by norm_num) _) hne
  exact div_le_div_of_nonneg_left (by positivity) hsum₂_pos hsum_le

/-- Logarithmic `O(√α)` and `O(log κ(A))` upper bound for `r = 1`: for every `n ≥ 2` and
`α ≥ 1`, `κ_{δb} ≤ √(8 ln 10 · α)` and `κ_{δb} ≤ √(8 / ln 10) · ln κ(A)`. -/
theorem randsvd_condRhs_r_one_le_sqrt_log {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {U V : unitaryGroup (Fin n) 𝕜} {α : ℝ} (hα : 1 ≤ α)
    (hSVD : IsMatrixSVD A U V (randsvdSigma n α 1)) {b : EuclideanSpace 𝕜 (Fin n)}
    (hb : b ≠ 0) {c : Fin n → 𝕜} (hc : b = (‖b‖ : 𝕜) • ∑ i : Fin n, c i • svdVec U i)
    (hcnorm : ∀ i : Fin n, ‖c i‖ = (Real.sqrt (n : ℝ))⁻¹) :
    linearIntrinsicCondRhs A b ≤ Real.sqrt (8 * Real.log 10 * α) ∧
      linearIntrinsicCondRhs A b ≤ Real.sqrt (8 / Real.log 10) * Real.log A.l2CondNumber := by
  have hα_pos : 0 < α := by linarith
  rw [randsvd_condRhs_r_one_eq hn hα_pos hSVD hb hc hcnorm]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden_pos : 0 < (n : ℝ) - 1 := by linarith
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  let x : ℝ := 2 * α * Real.log 10 / ((n : ℝ) - 1)
  have hnum_le : 1 - (10 : ℝ) ^ (-2 * α / ((n : ℝ) - 1)) ≤ x := by
    have hpow : (10 : ℝ) ^ (-2 * α / ((n : ℝ) - 1)) = Real.exp (-x) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      dsimp [x]; ring
    have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    linarith
  have hden_ge : 1 / 2 ≤ 1 - (10 : ℝ) ^ (-2 * α * ((n : ℝ) / ((n : ℝ) - 1))) := by
    have hle1 : -2 * α * ((n : ℝ) / ((n : ℝ) - 1)) ≤ -2 := by
      have h1 : 1 ≤ (n : ℝ) / ((n : ℝ) - 1) := (one_le_div hden_pos).mpr (by linarith)
      nlinarith
    have hpow_le : (10 : ℝ) ^ (-2 * α * ((n : ℝ) / ((n : ℝ) - 1))) ≤ (10 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
    have h10 : (10 : ℝ) ^ (-2 : ℝ) = 1 / 100 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    linarith
  have hratio_le : (n : ℝ) * (1 - (10 : ℝ) ^ (-2 * α / ((n : ℝ) - 1))) /
      (1 - (10 : ℝ) ^ (-2 * α * ((n : ℝ) / ((n : ℝ) - 1)))) ≤ 8 * Real.log 10 * α := by
    have hden_pos' : 0 < 1 - (10 : ℝ) ^ (-2 * α * ((n : ℝ) / ((n : ℝ) - 1))) := by linarith
    have hfrac : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := (div_le_iff₀ hden_pos).mpr (by linarith)
    calc (n : ℝ) * (1 - (10 : ℝ) ^ (-2 * α / ((n : ℝ) - 1))) /
          (1 - (10 : ℝ) ^ (-2 * α * ((n : ℝ) / ((n : ℝ) - 1))))
        ≤ ((n : ℝ) * x) / (1 / 2) := by
          gcongr
      _ = ((n : ℝ) / ((n : ℝ) - 1)) * (4 * Real.log 10 * α) := by
          dsimp [x]; ring
      _ ≤ 2 * (4 * Real.log 10 * α) := by
          exact mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = 8 * Real.log 10 * α := by ring
  have hub1 : Real.sqrt ((n : ℝ) * (1 - (10 : ℝ) ^ (-2 * α / ((n : ℝ) - 1))) /
      (1 - (10 : ℝ) ^ (-2 * α * ((n : ℝ) / ((n : ℝ) - 1))))) ≤
      Real.sqrt (8 * Real.log 10 * α) := Real.sqrt_le_sqrt hratio_le
  have hcond_eq : A.l2CondNumber = (10 : ℝ) ^ α :=
    (randsvd_l2CondNumber hn hα_pos.le zero_lt_one hSVD).2.2.2
  have hlog_eq : Real.log A.l2CondNumber = α * Real.log 10 := by
    rw [hcond_eq, Real.log_rpow (by norm_num)]
  have hub2 : Real.sqrt (8 * Real.log 10 * α) ≤
      Real.sqrt (8 / Real.log 10) * Real.log A.l2CondNumber := by
    have hsqrt_le : Real.sqrt α ≤ α := by
      have : α ≤ α ^ 2 := by nlinarith
      simpa [Real.sqrt_sq hα_pos.le] using Real.sqrt_le_sqrt this
    calc Real.sqrt (8 * Real.log 10 * α)
        = Real.sqrt (8 / Real.log 10) * (Real.log 10 * Real.sqrt α) := by
          rw [show 8 * Real.log 10 * α = (8 / Real.log 10) * (Real.log 10 ^ 2 * α) by
            field_simp [hlog10.ne'],
            Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlog10.le]
      _ ≤ Real.sqrt (8 / Real.log 10) * (Real.log 10 * α) := by
          gcongr
      _ = Real.sqrt (8 / Real.log 10) * Real.log A.l2CondNumber := by
          rw [hlog_eq]; ring
  exact ⟨hub1, hub1.trans hub2⟩

/-- As `r → 0⁺`, for fixed `n ≥ 2` and `α ≥ 0`, `linearIntrinsicCondRhs` for a `randsvd`
matrix converges to `√(n / (n - 1 + 10^{-2α})) ≤ √2` (`O(1)`). -/
theorem randsvd_condRhs_tendsto_r_zero {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {α : ℝ} (hα : 0 ≤ α)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕜) (U V : ℝ → unitaryGroup (Fin n) 𝕜)
    (b : ℝ → EuclideanSpace 𝕜 (Fin n)) (c : ℝ → Fin n → 𝕜)
    (hSVD : ∀ r : ℝ, 0 < r → IsMatrixSVD (A r) (U r) (V r) (randsvdSigma n α r))
    (hb : ∀ r : ℝ, 0 < r → b r ≠ 0)
    (hc : ∀ r : ℝ, 0 < r → b r = (‖b r‖ : 𝕜) • ∑ i : Fin n, c r i • svdVec (U r) i)
    (hcnorm : ∀ r : ℝ, 0 < r → ∀ i : Fin n, ‖c r i‖ = (Real.sqrt (n : ℝ))⁻¹) :
    Tendsto (fun r ↦ linearIntrinsicCondRhs (A r) (b r)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1 + (10 : ℝ) ^ (-2 * α))))) ∧
      Real.sqrt ((n : ℝ) / ((n : ℝ) - 1 + (10 : ℝ) ^ (-2 * α))) ≤ Real.sqrt 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden_pos : 0 < (n : ℝ) - 1 := by linarith
  have hterm : ∀ i : Fin n,
      Tendsto (fun r : ℝ ↦ (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r)))
        (𝓝[>] (0 : ℝ)) (𝓝 (if i.1 = 0 then (10 : ℝ) ^ (-2 * α) else 1)) := by
    intro i
    by_cases hi0 : i.1 = 0
    · simp only [hi0, Nat.cast_zero, zero_div, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with r (hr : 0 < r)
      rw [Real.zero_rpow hr.ne', sub_zero, mul_one]
    · simp only [hi0, ↓reduceIte]
      have hi_pos : 0 < (i.1 : ℝ) / ((n : ℝ) - 1) :=
        div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)) hden_pos
      have hr_pow : Tendsto (fun r : ℝ ↦ ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r)
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hcont : Continuous (fun r : ℝ ↦
            Real.exp (Real.log ((i.1 : ℝ) / ((n : ℝ) - 1)) * r)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        have hlim : Tendsto (fun r : ℝ ↦
            Real.exp (Real.log ((i.1 : ℝ) / ((n : ℝ) - 1)) * r))
            (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        exact hlim.congr fun r ↦ (Real.rpow_def_of_pos hi_pos r).symm
      have hexp : Tendsto (fun r : ℝ ↦ -2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := (tendsto_const_nhds (x := -2 * α)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hr_pow)
        simpa [mul_sub, sub_self] using h
      have h10 : Tendsto (fun t : ℝ ↦ (10 : ℝ) ^ t) (𝓝 0) (𝓝 1) := by
        have hcont : Continuous (fun t : ℝ ↦ Real.exp (Real.log 10 * t)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        have hlim : Tendsto (fun t : ℝ ↦ Real.exp (Real.log 10 * t)) (𝓝 0) (𝓝 1) := by
          simpa using hcont.tendsto 0
        exact hlim.congr fun t ↦ (Real.rpow_def_of_pos (by norm_num) t).symm
      exact h10.comp hexp
  have hsum_lim :
      Tendsto (fun r : ℝ ↦ ∑ i : Fin n,
          (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℝ) - 1 + (10 : ℝ) ^ (-2 * α))) := by
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
    have heq : (∑ i : Fin n, if i.1 = 0 then (10 : ℝ) ^ (-2 * α) else 1) =
        (n : ℝ) - 1 + (10 : ℝ) ^ (-2 * α) := by
      let i0 : Fin n := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have h0 : (if i0.1 = 0 then (10 : ℝ) ^ (-2 * α) else 1) = (10 : ℝ) ^ (-2 * α) := by
        simp [i0]
      have hrest : (∑ i ∈ Finset.univ.erase i0,
          if i.1 = 0 then (10 : ℝ) ^ (-2 * α) else (1 : ℝ)) = (n : ℝ) - 1 := by
        have h1 : ∀ i ∈ Finset.univ.erase i0,
            (if i.1 = 0 then (10 : ℝ) ^ (-2 * α) else (1 : ℝ)) = 1 := by
          intro i hi
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          have hval : i.1 ≠ 0 := fun hv ↦ hne (Fin.ext hv)
          simp [hval]
        rw [Finset.sum_congr rfl h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [h0, hrest, add_comm]
    rwa [heq] at hsum
  have hlim_pos : 0 < (n : ℝ) - 1 + (10 : ℝ) ^ (-2 * α) := by
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) (-2 * α)]
  have hdiv_lim : Tendsto
      (fun r : ℝ ↦ (n : ℝ) / ∑ i : Fin n,
        (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℝ) / ((n : ℝ) - 1 + (10 : ℝ) ^ (-2 * α)))) :=
    tendsto_const_nhds.div hsum_lim hlim_pos.ne'
  have hsqrt_lim : Tendsto
      (fun r : ℝ ↦ Real.sqrt ((n : ℝ) / ∑ i : Fin n,
        (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r))))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1 + (10 : ℝ) ^ (-2 * α))))) :=
    (Real.continuous_sqrt.tendsto _).comp hdiv_lim
  refine ⟨hsqrt_lim.congr' ?_, Real.sqrt_le_sqrt ?_⟩
  · filter_upwards [eventually_mem_nhdsWithin] with r (hr : 0 < r)
    exact (randsvd_condRhs_eq hn hα hr (hSVD r hr) (hb r hr) (hc r hr) (hcnorm r hr)).symm
  · have hpos_10 : 0 < (10 : ℝ) ^ (-2 * α) := Real.rpow_pos_of_pos (by norm_num) _
    calc (n : ℝ) / ((n : ℝ) - 1 + (10 : ℝ) ^ (-2 * α))
        ≤ (n : ℝ) / ((n : ℝ) - 1) := div_le_div_of_nonneg_left hn_pos.le hden_pos (by linarith)
      _ ≤ 2 := (div_le_iff₀ hden_pos).mpr (by linarith)

private lemma rpow_le_exp_neg_div_sub_one {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {i : Fin n} (hi : i.1 < n - 1) :
    ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r ≤ Real.exp (-(r / ((n : ℝ) - 1))) := by
  have hden_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hi_le : (i.1 : ℝ) ≤ (n : ℝ) - 2 := by
    have : i.1 ≤ n - 2 := by omega
    have hcast : (i.1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub hn, Nat.cast_ofNat] at hcast
  have hfrac_le : (i.1 : ℝ) / ((n : ℝ) - 1) ≤ 1 - 1 / ((n : ℝ) - 1) := by
    have heq : 1 - 1 / ((n : ℝ) - 1) = ((n : ℝ) - 2) / ((n : ℝ) - 1) := by
      field_simp [hden_pos.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_right hi_le hden_pos.le
  have hexp_le : 1 - 1 / ((n : ℝ) - 1) ≤ Real.exp (-(1 / ((n : ℝ) - 1))) := by
    linarith [Real.add_one_le_exp (-(1 / ((n : ℝ) - 1)))]
  have hbase_nn : 0 ≤ (i.1 : ℝ) / ((n : ℝ) - 1) := by positivity
  have hrpow := Real.rpow_le_rpow hbase_nn (hfrac_le.trans hexp_le) hr.le
  have hrexp : (Real.exp (-(1 / ((n : ℝ) - 1)))) ^ r = Real.exp (-(r / ((n : ℝ) - 1))) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1; ring
  exact hrpow.trans_eq hrexp

/-- Quantitative large-`(n, r)` lower bound for `exa:random`: when `n ≥ 10^{2α}` (`n ≥ 2`)
and `r ≥ n ^ 2`, `κ_{δb} ≥ 10^α / √(10^{2α exp(-n)} + 1)`. -/
theorem randsvd_condRhs_large_n_r_sq_ge {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {U V : unitaryGroup (Fin n) 𝕜} {α r : ℝ} (hα : 0 ≤ α)
    (hnα : (10 : ℝ) ^ (2 * α) ≤ (n : ℝ)) (hr : (n : ℝ) ^ 2 ≤ r)
    (hSVD : IsMatrixSVD A U V (randsvdSigma n α r)) {b : EuclideanSpace 𝕜 (Fin n)}
    (hb : b ≠ 0) {c : Fin n → 𝕜} (hc : b = (‖b‖ : 𝕜) • ∑ i : Fin n, c i • svdVec U i)
    (hcnorm : ∀ i : Fin n, ‖c i‖ = (Real.sqrt (n : ℝ))⁻¹) :
    (10 : ℝ) ^ α / Real.sqrt ((10 : ℝ) ^ (2 * α * Real.exp (-(n : ℝ))) + 1) ≤
      linearIntrinsicCondRhs A b := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hden_pos : 0 < (n : ℝ) - 1 := by linarith
  rw [randsvd_condRhs_eq hn hα hr_pos hSVD hb hc hcnorm]
  have hfactor : (n : ℝ) / ∑ i : Fin n,
      (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r)) =
      ((10 : ℝ) ^ (2 * α)) / ((1 / (n : ℝ)) *
        ∑ i : Fin n, (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r)) := by
    have hsum_eq : ∑ i : Fin n, (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r)) =
        (10 : ℝ) ^ (-2 * α) *
          ∑ i : Fin n, (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
      congr 1; ring
    have hneg : (10 : ℝ) ^ (-2 * α) = ((10 : ℝ) ^ (2 * α))⁻¹ := by
      rw [show (-2 : ℝ) * α = -(2 * α) by ring, Real.rpow_neg (by norm_num)]
    rw [hsum_eq, hneg, mul_comm (((10 : ℝ) ^ (2 * α))⁻¹), ← div_div, div_inv_eq_mul,
      div_mul_eq_mul_div, mul_comm (1 / (n : ℝ)), one_div, ← div_div, div_inv_eq_mul,
      div_mul_eq_mul_div, mul_comm ((10 : ℝ) ^ (2 * α))]
  rw [hfactor, Real.sqrt_div (Real.rpow_pos_of_pos (by norm_num) _).le,
    show (10 : ℝ) ^ (2 * α) = ((10 : ℝ) ^ α) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      congr 1; ring,
    Real.sqrt_sq (Real.rpow_pos_of_pos (by norm_num) _).le]
  let last : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  have hden_ub : (1 / (n : ℝ)) *
      ∑ i : Fin n, (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r) ≤
      (10 : ℝ) ^ (2 * α * Real.exp (-(n : ℝ))) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
    have hlast_term : (10 : ℝ) ^ (2 * α * ((last.1 : ℝ) / ((n : ℝ) - 1)) ^ r) =
        (10 : ℝ) ^ (2 * α) := by
      have hnum : ((last.1 : ℝ) / ((n : ℝ) - 1)) = 1 := by
        dsimp [last]
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, div_self hden_pos.ne']
      rw [hnum, Real.one_rpow, mul_one]
    have hrest : ∑ i ∈ Finset.univ.erase last,
        (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r) ≤
        ((n : ℝ) - 1) * (10 : ℝ) ^ (2 * α * Real.exp (-(n : ℝ))) := by
      have hterm : ∀ i ∈ Finset.univ.erase last,
          (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r) ≤
            (10 : ℝ) ^ (2 * α * Real.exp (-(n : ℝ))) := by
        intro i hi
        have hne : i ≠ last := (Finset.mem_erase.mp hi).1
        have hlt : i.1 < n - 1 := by
          have : i.1 ≠ n - 1 := fun hval ↦ hne (Fin.ext hval)
          omega
        have hr_div : (n : ℝ) ≤ r / ((n : ℝ) - 1) := by
          rw [le_div_iff₀ hden_pos]
          nlinarith
        have hpow_le := (rpow_le_exp_neg_div_sub_one hn hr_pos hlt).trans
          (Real.exp_le_exp.mpr (show -(r / ((n : ℝ) - 1)) ≤ -(n : ℝ) by linarith))
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
      calc ∑ i ∈ Finset.univ.erase last,
            (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r)
          ≤ ∑ _i ∈ Finset.univ.erase last, (10 : ℝ) ^ (2 * α * Real.exp (-(n : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = ((n : ℝ) - 1) * (10 : ℝ) ^ (2 * α * Real.exp (-(n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hlast_term, mul_add]
    have h1 : (1 / (n : ℝ)) * (10 : ℝ) ^ (2 * α) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one hn_pos]
      exact hnα
    have h2 : (1 / (n : ℝ)) * ∑ i ∈ Finset.univ.erase last,
        (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r) ≤
        (10 : ℝ) ^ (2 * α * Real.exp (-(n : ℝ))) := by
      calc (1 / (n : ℝ)) * ∑ i ∈ Finset.univ.erase last,
            (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r)
          ≤ (1 / (n : ℝ)) * (((n : ℝ) - 1) * (10 : ℝ) ^ (2 * α * Real.exp (-(n : ℝ)))) :=
            mul_le_mul_of_nonneg_left hrest (by positivity)
        _ ≤ 1 * (10 : ℝ) ^ (2 * α * Real.exp (-(n : ℝ))) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos (by norm_num) _).le
            rw [one_div_mul_eq_div, div_le_one hn_pos]
            linarith
        _ = (10 : ℝ) ^ (2 * α * Real.exp (-(n : ℝ))) := one_mul _
    linarith
  have hden_pos' : 0 < (1 / (n : ℝ)) *
      ∑ i : Fin n, (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r) := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨last, Finset.mem_univ _⟩
    exact mul_pos (one_div_pos.mpr hn_pos)
      (Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (by norm_num) _) hne)
  exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos (by norm_num) _).le
    (Real.sqrt_pos.mpr hden_pos') (Real.sqrt_le_sqrt hden_ub)

/-- As `n → ∞` with `r n` growing superlinearly (`r n / n → ∞`), `κ_{δb} → 10^α = κ(A)`
(`fbsmr.tex` lines 665–667). -/
theorem randsvd_condRhs_tendsto_r_atTop_atTop {𝕜 : Type*} [RCLike 𝕜] {α : ℝ} (hα : 0 ≤ α)
    (r : ℕ → ℝ) (hr_pos : ∀ᶠ n in atTop, 0 < r n)
    (hr_fast : Tendsto (fun n : ℕ ↦ r n / (n : ℝ)) atTop atTop)
    (A : ∀ n : ℕ, Matrix (Fin n) (Fin n) 𝕜) (U V : ∀ n : ℕ, unitaryGroup (Fin n) 𝕜)
    (b : ∀ n : ℕ, EuclideanSpace 𝕜 (Fin n)) (c : ∀ n : ℕ, Fin n → 𝕜)
    (hSVD : ∀ n : ℕ, 2 ≤ n → IsMatrixSVD (A n) (U n) (V n) (randsvdSigma n α (r n)))
    (hb : ∀ n : ℕ, 2 ≤ n → b n ≠ 0)
    (hc : ∀ n : ℕ, 2 ≤ n → b n = (‖b n‖ : 𝕜) • ∑ i : Fin n, c n i • svdVec (U n) i)
    (hcnorm : ∀ n : ℕ, 2 ≤ n → ∀ i : Fin n, ‖c n i‖ = (Real.sqrt (n : ℝ))⁻¹) :
    Tendsto (fun n ↦ linearIntrinsicCondRhs (A n) (b n)) atTop (𝓝 ((10 : ℝ) ^ α)) := by
  let S : ℕ → ℝ := fun n ↦ (1 / (n : ℝ)) *
    ∑ i : Fin n, (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ (r n))
  have hS_lb : ∀ᶠ n : ℕ in atTop, ((n : ℝ) - 1) / (n : ℝ) ≤ S n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hden_pos : 0 < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    let last : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
    have hsum_ge : (n : ℝ) - 1 ≤ ∑ i : Fin n,
        (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ (r n)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
      have hge1 : ∀ i ∈ Finset.univ.erase last,
          (1 : ℝ) ≤ (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ (r n)) := by
        intro i _
        refine Real.one_le_rpow (by norm_num) ?_
        positivity
      have hsum_rest := Finset.sum_le_sum hge1
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one] at hsum_rest
      have hlast_nn : 0 ≤ (10 : ℝ) ^ (2 * α * ((last.1 : ℝ) / ((n : ℝ) - 1)) ^ (r n)) :=
        (Real.rpow_pos_of_pos (by norm_num) _).le
      linarith
    dsimp [S]
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum_ge hn_pos.le
  have hS_ub : ∀ᶠ n : ℕ in atTop, S n ≤
      (10 : ℝ) ^ (2 * α * Real.exp (-(r n / (n : ℝ)))) + (10 : ℝ) ^ (2 * α) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hr_pos] with n hn hrn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hden_pos : 0 < (n : ℝ) - 1 := by linarith
    let last : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
    dsimp [S]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last), mul_add]
    have hlast_term : (10 : ℝ) ^ (2 * α * ((last.1 : ℝ) / ((n : ℝ) - 1)) ^ (r n)) =
        (10 : ℝ) ^ (2 * α) := by
      have hnum : ((last.1 : ℝ) / ((n : ℝ) - 1)) = 1 := by
        dsimp [last]
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, div_self hden_pos.ne']
      rw [hnum, Real.one_rpow, mul_one]
    have hrest : ∑ i ∈ Finset.univ.erase last,
        (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ (r n)) ≤
        ((n : ℝ) - 1) * (10 : ℝ) ^ (2 * α * Real.exp (-(r n / (n : ℝ)))) := by
      have hterm : ∀ i ∈ Finset.univ.erase last,
          (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ (r n)) ≤
            (10 : ℝ) ^ (2 * α * Real.exp (-(r n / (n : ℝ)))) := by
        intro i hi
        have hne : i ≠ last := (Finset.mem_erase.mp hi).1
        have hlt : i.1 < n - 1 := by
          have : i.1 ≠ n - 1 := fun hval ↦ hne (Fin.ext hval)
          omega
        have hr_le : r n / (n : ℝ) ≤ r n / ((n : ℝ) - 1) :=
          div_le_div_of_nonneg_left hrn.le hden_pos (by linarith)
        have hpow_le := (rpow_le_exp_neg_div_sub_one hn hrn hlt).trans
          (Real.exp_le_exp.mpr
            (show -(r n / ((n : ℝ) - 1)) ≤ -(r n / (n : ℝ)) by linarith))
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
      calc ∑ i ∈ Finset.univ.erase last,
            (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ (r n))
          ≤ ∑ _i ∈ Finset.univ.erase last,
              (10 : ℝ) ^ (2 * α * Real.exp (-(r n / (n : ℝ)))) :=
            Finset.sum_le_sum hterm
        _ = ((n : ℝ) - 1) * (10 : ℝ) ^ (2 * α * Real.exp (-(r n / (n : ℝ)))) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have h1 : (1 / (n : ℝ)) * ∑ i ∈ Finset.univ.erase last,
        (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ (r n)) ≤
        (10 : ℝ) ^ (2 * α * Real.exp (-(r n / (n : ℝ)))) := by
      calc (1 / (n : ℝ)) * ∑ i ∈ Finset.univ.erase last,
            (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ (r n))
          ≤ (1 / (n : ℝ)) *
              (((n : ℝ) - 1) * (10 : ℝ) ^ (2 * α * Real.exp (-(r n / (n : ℝ))))) :=
            mul_le_mul_of_nonneg_left hrest (by positivity)
        _ ≤ 1 * (10 : ℝ) ^ (2 * α * Real.exp (-(r n / (n : ℝ)))) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos (by norm_num) _).le
            rw [one_div_mul_eq_div, div_le_one hn_pos]
            linarith
        _ = (10 : ℝ) ^ (2 * α * Real.exp (-(r n / (n : ℝ)))) := one_mul _
    rw [hlast_term, one_div_mul_eq_div]
    linarith
  have hlb_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
    have heq : ∀ᶠ n : ℕ in atTop, 1 - ((n : ℝ))⁻¹ = ((n : ℝ) - 1) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    refine Tendsto.congr' heq ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hub_lim : Tendsto
      (fun n : ℕ ↦
        (10 : ℝ) ^ (2 * α * Real.exp (-(r n / (n : ℝ)))) + (10 : ℝ) ^ (2 * α) / (n : ℝ))
      atTop (𝓝 1) := by
    have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(r n / (n : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hr_fast)
    have hpow_lim : Tendsto (fun n : ℕ ↦ (10 : ℝ) ^ (2 * α * Real.exp (-(r n / (n : ℝ)))))
        atTop (𝓝 1) := by
      have h10 : Tendsto (fun t : ℝ ↦ (10 : ℝ) ^ t) (𝓝 0) (𝓝 1) := by
        have hcont : Continuous (fun t : ℝ ↦ Real.exp (Real.log 10 * t)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        have hlim : Tendsto (fun t : ℝ ↦ Real.exp (Real.log 10 * t)) (𝓝 0) (𝓝 1) := by
          simpa using hcont.tendsto 0
        exact hlim.congr fun t ↦ (Real.rpow_def_of_pos (by norm_num) t).symm
      have harg : Tendsto (fun n : ℕ ↦ 2 * α * Real.exp (-(r n / (n : ℝ)))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * α)).mul hexp_lim
      exact h10.comp harg
    have hinv_lim : Tendsto (fun n : ℕ ↦ (10 : ℝ) ^ (2 * α) / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (10 : ℝ) ^ (2 * α))).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa using hpow_lim.add hinv_lim
  have hS_lim : Tendsto S atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim hub_lim hS_lb hS_ub
  have hκ_lim :
      Tendsto (fun n : ℕ ↦ (10 : ℝ) ^ α / Real.sqrt (S n)) atTop (𝓝 ((10 : ℝ) ^ α)) := by
    have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (S n)) atTop (𝓝 1) := by
      have hsqrt1 : Tendsto Real.sqrt (𝓝 1) (𝓝 1) := by
        simpa [Real.sqrt_one] using Real.continuous_sqrt.tendsto 1
      exact hsqrt1.comp hS_lim
    have hdiv := (tendsto_const_nhds (x := (10 : ℝ) ^ α)).div hsqrt_lim one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine hκ_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hr_pos] with n hn hrn
  rw [randsvd_condRhs_eq hn hα hrn (hSVD n hn) (hb n hn) (hc n hn) (hcnorm n hn)]
  have hfactor : (n : ℝ) / ∑ i : Fin n,
      (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ (r n))) =
      ((10 : ℝ) ^ (2 * α)) / S n := by
    dsimp [S]
    have hsum_eq : ∑ i : Fin n,
        (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ (r n))) =
        (10 : ℝ) ^ (-2 * α) *
          ∑ i : Fin n, (10 : ℝ) ^ (2 * α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ (r n)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
      congr 1; ring
    have hneg : (10 : ℝ) ^ (-2 * α) = ((10 : ℝ) ^ (2 * α))⁻¹ := by
      rw [show (-2 : ℝ) * α = -(2 * α) by ring, Real.rpow_neg (by norm_num)]
    rw [hsum_eq, hneg, mul_comm (((10 : ℝ) ^ (2 * α))⁻¹), ← div_div, div_inv_eq_mul,
      div_mul_eq_mul_div, mul_comm (1 / (n : ℝ)), one_div, ← div_div, div_inv_eq_mul,
      div_mul_eq_mul_div, mul_comm ((10 : ℝ) ^ (2 * α))]
  rw [hfactor, Real.sqrt_div (Real.rpow_pos_of_pos (by norm_num) _).le,
    show (10 : ℝ) ^ (2 * α) = ((10 : ℝ) ^ α) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      congr 1; ring,
    Real.sqrt_sq (Real.rpow_pos_of_pos (by norm_num) _).le]

end RandsvdAsymptotics

end Papers.arxiv_2303_04251
