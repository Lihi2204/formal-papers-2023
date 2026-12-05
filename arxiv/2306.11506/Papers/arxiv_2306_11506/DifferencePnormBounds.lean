module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taylor Brysiewicz, Jonathan D. Hauenstein, and Caroline Hills,
"Max-convolution through numerics and tropical geometry", arXiv:2306.11506,
https://arxiv.org/abs/2306.11506. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_11506.Bounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Difference-Approximation, $p$-Norm, and Multiplicity Error Bounds

This module formalizes the remaining quantitative bounds from Sections 3.1 and 3.2 of Taylor
Brysiewicz, Jonathan D. Hauenstein, and Caroline Hills, *Max-convolution through numerics and
tropical geometry* (`arXiv:2306.11506`): finite-difference approximation bounds (`diffApprox`),
normalized $p$-norm bounds (`pNorm`), and maximum-multiplicity recovery (`maxMult`).

## Main declarations

- **Difference approximation error bounds**:
  `diffKernel_critical_point_iff`, `dtBounds`, `dtBounds_rat`, `dtBounds_int`,
  `ceil_diffApprox_int_eq`, `tendsto_dtThreshold_one`, `tendsto_dtCutoff_one`.
- **Normalized $p$-norm bounds**:
  `pNorm_eq_zero_of_vecMax_eq_zero`, `maxFromPnormBound`.
- **Multiplicity limit and recovery**: `tendsto_rpow_logApprox_sub_vecMax_atTop`, `ltMultBounds`,
  `ltMultBounds_floor`, and Example 3.10 (`ex32Vec1_mult_mem`, `ex32Vec2_mult_mem`).

## Source correspondence

- Theorem 3.6: `diffKernel_critical_point_iff`, `dtBounds`,
  `dtBounds_rat`, `dtBounds_int`, `ceil_diffApprox_int_eq`, `tendsto_dtThreshold_one`,
  `tendsto_dtCutoff_one`.
- Theorem 3.7: `pNorm_eq_zero_of_vecMax_eq_zero`,
  `maxFromPnormBound`.
- Equation (14) and Theorem 3.9:
  `tendsto_rpow_logApprox_sub_vecMax_atTop`, `ltMultBounds`, `ltMultBounds_floor`.
- Example 3.10: `ex32Vec1_mult_mem`, `ex32Vec2_mult_mem`.

## Formalization Notes

- In Theorem 3.6, the second gap `g_2 = M - w_2` in exponents `1 / g_2`
  requires at least two distinct entries (`2 ≤ numDistinct v`, ensuring `g_2 > 0`); when
  `numDistinct v = 1`, `D_v(t, α) = M` identically for all `t > 0`, `α > 0`, `α ≠ 1`.
- In Theorem 3.7, the definition `Δ = log(1 + δ / M)` requires
  `M > 0` (when `M = 0`, all entries vanish so `‖v‖_u = M = 0`). Moreover, the source proof
  applies `L_{\log |v|}` directly to `log |v|` (which is undefined if some `v_i = 0`, and has
  second gap `log(M) - log(w_2)` rather than `g_2 = M - w_2`); the bound nonetheless holds for
  all `v ∈ [0, 1]^n` with `M > 0` because `log(M / w_2) ≥ M - w_2` whenever `0 < w_2 < M ≤ 1`.
-/

@[expose] public section

open Asymptotics Filter Topology

namespace Papers.arxiv_2306_11506

section HelperLemmas

private lemma card_filter_lt_vecMax_real {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    ((Finset.univ.filter fun i ↦ v i < vecMax v).card : ℝ) = n - maxMult v := by
  have hle : maxMult v ≤ n := maxMult_le v
  rw [card_filter_lt_vecMax v, Nat.cast_sub hle]

private lemma sum_filter_lt_rpow_le {n : ℕ} [NeZero n] (v : Fin n → ℝ)
    {t : ℝ} (ht : 1 < t) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) ≤
      (n - maxMult v : ℝ) * t ^ (-secondGap v) := by
  calc
    ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v)
      ≤ ∑ _i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (-secondGap v) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hlt : v i < vecMax v := (Finset.mem_filter.mp hi).2
        have hgap := secondGap_le_vecMax_sub v hlt
        exact Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
    _ = (n - maxMult v : ℝ) * t ^ (-secondGap v) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_filter_lt_vecMax_real]

private lemma sum_filter_lt_pos {n : ℕ} [NeZero n] (v : Fin n → ℝ)
    (hv2 : 2 ≤ numDistinct v) {f : Fin n → ℝ}
    (hf : ∀ i, v i < vecMax v → 0 < f i) :
    0 < ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), f i := by
  obtain ⟨i₀, hi₀⟩ := (two_le_numDistinct_iff_exists_lt v).mp hv2
  exact Finset.sum_pos (fun i hi ↦ hf i (Finset.mem_filter.mp hi).2)
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩

private lemma maxMult_add_filter_pos {n : ℕ} [NeZero n] (v : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    0 < (maxMult v : ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) := by
  have h1 : (0 : ℝ) < (maxMult v : ℝ) := Nat.cast_pos.mpr (maxMult_pos v)
  have h2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) :=
    Finset.sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos ht _).le
  linarith

private lemma exp_sub_one_le_mul_of_pos (g : ℝ) :
    g ≤ Real.exp (g - 1) := by
  linarith [Real.add_one_le_exp (g - 1)]

private lemma diffApprox_eq_vecMax_of_numDistinct_eq_one {n : ℕ} [NeZero n]
    (v : Fin n → ℝ) (h1 : numDistinct v = 1) {t α : ℝ} (ht : 0 < t)
    (hα : 0 < α) (hα1 : α ≠ 1) :
    diffApprox v t α = vecMax v := by
  have hall : ∀ i : Fin n, v i = vecMax v := (numDistinct_eq_one_iff v).mp h1
  have hfilt : (Finset.univ.filter fun i ↦ v i < vecMax v) = ∅ := by
    ext i
    simp [hall i]
  have hsub := vecMax_sub_diffApprox_eq v ht hα hα1
  rw [hfilt, Finset.sum_empty, zero_div, add_zero, Real.log_one, zero_div] at hsub
  linarith

private lemma quadratic_root_gt_one_of_int {n : ℕ} [NeZero n] (v : Fin n → ℤ)
    {t : ℝ}
    (ht : ((maxMult (fun i ↦ (v i : ℝ)) : ℝ) +
      Real.sqrt ((maxMult (fun i ↦ (v i : ℝ)) : ℝ) ^ 2 +
        4 * ((n : ℝ) - (maxMult (fun i ↦ (v i : ℝ)) : ℝ)))) / 2 < t) :
    1 < t := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have hμ1 : (1 : ℝ) ≤ (maxMult vr : ℝ) := Nat.one_le_cast.mpr (maxMult_pos vr)
  have hle : (maxMult vr : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (maxMult_le vr)
  have hsq : (maxMult vr : ℝ) ≤
      Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ))) := by
    have hnonneg : (0 : ℝ) ≤ maxMult vr := by positivity
    have hrad : (maxMult vr : ℝ) ^ 2 ≤ (maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ)) := by
      linarith
    calc (maxMult vr : ℝ) = Real.sqrt ((maxMult vr : ℝ) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ))) :=
          Real.sqrt_le_sqrt hrad
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hμn : maxMult vr = n := by exact_mod_cast heq
    by_cases hn1 : n = 1
    · have h1 : ((maxMult vr : ℝ) +
          Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ)))) / 2 = 1 := by
        rw [hμn, hn1]
        norm_num
      linarith
    · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
        have : 2 ≤ n := by have := NeZero.pos n; omega
        exact_mod_cast this
      have hge2 : 2 ≤ ((maxMult vr : ℝ) +
          Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ)))) / 2 := by
        rw [hμn]
        have hsqrt : (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + 4 * ((n : ℝ) - (n : ℝ))) := by
          rw [sub_self, mul_zero, add_zero, Real.sqrt_sq (by positivity)]
        linarith
      linarith
  · have hstrict : 2 < (maxMult vr : ℝ) +
        Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ))) := by
      have hgap : (1 : ℕ) ≤ n - maxMult vr := by
        have hlt_nat : maxMult vr < n := by exact_mod_cast hlt
        omega
      have hsub1 : (1 : ℝ) ≤ (n : ℝ) - (maxMult vr : ℝ) := by
        rw [← Nat.cast_sub (maxMult_le vr)]
        exact_mod_cast hgap
      have hrad : (1 : ℝ) <
          Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ))) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      linarith
    linarith

private lemma ex32Vec1_vecMax : vecMax (fun i ↦ (ex32Vec1 i : ℝ)) = 7 := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> norm_num [ex32Vec1]
  · calc (7 : ℝ) = (ex32Vec1 6 : ℝ) := by norm_num [ex32Vec1]
      _ ≤ vecMax (fun i ↦ (ex32Vec1 i : ℝ)) := le_vecMax (fun i ↦ (ex32Vec1 i : ℝ)) 6

private lemma ex32Vec1_maxMult : maxMult (fun i ↦ (ex32Vec1 i : ℝ)) = 1 := by
  rw [maxMult_def, mult_def, ex32Vec1_vecMax, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ex32Vec1, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

private lemma ex32Vec2_vecMax : vecMax (fun i ↦ (ex32Vec2 i : ℝ)) = 7 := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> norm_num [ex32Vec2]
  · calc (7 : ℝ) = (ex32Vec2 6 : ℝ) := by norm_num [ex32Vec2]
      _ ≤ vecMax (fun i ↦ (ex32Vec2 i : ℝ)) := le_vecMax (fun i ↦ (ex32Vec2 i : ℝ)) 6

private lemma ex32Vec2_maxMult : maxMult (fun i ↦ (ex32Vec2 i : ℝ)) = 5 := by
  rw [maxMult_def, mult_def, ex32Vec2_vecMax, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ex32Vec2, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

private lemma ex32Vec1_root_lt {t : ℝ} (ht : 3 < t) :
    ((maxMult (fun i ↦ (ex32Vec1 i : ℝ)) : ℝ) +
      Real.sqrt ((maxMult (fun i ↦ (ex32Vec1 i : ℝ)) : ℝ) ^ 2 +
        4 * ((7 : ℝ) - (maxMult (fun i ↦ (ex32Vec1 i : ℝ)) : ℝ)))) / 2 < t := by
  rw [ex32Vec1_maxMult, show ((1 : ℕ) : ℝ) = 1 by norm_num,
    show (1 : ℝ) ^ 2 + 4 * (7 - 1) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

private lemma ex32Vec2_root_lt {t : ℝ} (ht : 6 < t) :
    ((maxMult (fun i ↦ (ex32Vec2 i : ℝ)) : ℝ) +
      Real.sqrt ((maxMult (fun i ↦ (ex32Vec2 i : ℝ)) : ℝ) ^ 2 +
        4 * ((11 : ℝ) - (maxMult (fun i ↦ (ex32Vec2 i : ℝ)) : ℝ)))) / 2 < t := by
  rw [ex32Vec2_maxMult, show ((5 : ℕ) : ℝ) = 5 by norm_num,
    show (5 : ℝ) ^ 2 + 4 * (11 - 5) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

end HelperLemmas

/-! ### Difference approximation bounds -/

section DtBounds

private lemma diffKernel_hasDerivAt {t α : ℝ} (ht : 0 < t) (hα : 0 < α) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ t ^ (-y) * (1 - α ^ (-y)) / Real.log α)
      (((-Real.log t * Real.exp (-x * Real.log t) +
        Real.log (α * t) * Real.exp (-x * Real.log (α * t)))) / Real.log α) x := by
  have hαt : 0 < α * t := mul_pos hα ht
  have heq : (fun y : ℝ ↦ t ^ (-y) * (1 - α ^ (-y)) / Real.log α) =
      fun y ↦ (Real.exp (-y * Real.log t) - Real.exp (-y * Real.log (α * t))) / Real.log α := by
    ext y
    have hmul : Real.exp (Real.log t * -y) * Real.exp (Real.log α * -y) =
        Real.exp (-y * Real.log (α * t)) := by
      rw [← Real.exp_add, Real.log_mul hα.ne' ht.ne']
      congr 1
      ring
    have ht_eq : Real.exp (Real.log t * -y) = Real.exp (-y * Real.log t) := by rw [mul_comm]
    rw [Real.rpow_def_of_pos ht, Real.rpow_def_of_pos hα, mul_sub, mul_one, hmul, ht_eq]
  have hd : ∀ z : ℝ, HasDerivAt
      (fun y : ℝ ↦ (Real.exp (-y * Real.log t) - Real.exp (-y * Real.log (α * t))) / Real.log α)
      (((-Real.log t * Real.exp (-z * Real.log t) +
        Real.log (α * t) * Real.exp (-z * Real.log (α * t)))) / Real.log α) z := by
    intro z
    have h1 : HasDerivAt (fun y : ℝ ↦ -y * Real.log t) (-Real.log t) z := by
      simpa using ((hasDerivAt_id z).neg).mul_const (Real.log t)
    have h2 : HasDerivAt (fun y : ℝ ↦ -y * Real.log (α * t)) (-Real.log (α * t)) z := by
      simpa using ((hasDerivAt_id z).neg).mul_const (Real.log (α * t))
    refine (((h1.exp).sub (h2.exp)).div_const (Real.log α)).congr_deriv ?_
    ring
  rw [heq]
  exact hd x

/-- Critical point of the worst-case difference-approximation kernel
`x ↦ t ^ (-x) * (1 - α ^ (-x)) / log α` on `ℝ_{>0}` (`t > 1`, `α > 1`). -/
theorem diffKernel_critical_point_iff {t α x : ℝ} (ht : 1 < t) (hα : 1 < α) :
    deriv (fun y : ℝ ↦ t ^ (-y) * (1 - α ^ (-y)) / Real.log α) x = 0 ↔
      x = (Real.log (Real.log (α * t)) - Real.log (Real.log t)) / Real.log α := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hαt : 1 < α * t := by nlinarith
  have hlogt : 0 < Real.log t := Real.log_pos ht
  have hlogα : 0 < Real.log α := Real.log_pos hα
  have hlogαt : 0 < Real.log (α * t) := Real.log_pos hαt
  rw [(diffKernel_hasDerivAt ht0 hα0 x).deriv, div_eq_zero_iff, or_iff_left hlogα.ne']
  have hexp : -Real.log t * Real.exp (-x * Real.log t) +
      Real.log (α * t) * Real.exp (-x * Real.log (α * t)) = 0 ↔
      Real.exp (x * Real.log α) = Real.log (α * t) / Real.log t := by
    have hsplit : Real.exp (-x * Real.log (α * t)) =
        Real.exp (-x * Real.log t) * Real.exp (-x * Real.log α) := by
      rw [← Real.exp_add, Real.log_mul hα0.ne' ht0.ne']
      congr 1
      ring
    rw [hsplit]
    have hexpt : Real.exp (-x * Real.log t) ≠ 0 := Real.exp_ne_zero _
    have hexpα : Real.exp (-x * Real.log α) ≠ 0 := Real.exp_ne_zero _
    have hinv : Real.exp (x * Real.log α) = (Real.exp (-x * Real.log α))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    constructor
    · intro h
      have h1 : Real.log t = Real.log (α * t) * Real.exp (-x * Real.log α) := by
        have : (Real.log (α * t) * Real.exp (-x * Real.log α) - Real.log t) *
            Real.exp (-x * Real.log t) = 0 := by linarith
        rcases mul_eq_zero.mp this with hsub | hz
        · linarith
        · exact absurd hz hexpt
      rw [hinv, eq_div_iff hlogt.ne']
      calc (Real.exp (-x * Real.log α))⁻¹ * Real.log t
          = (Real.exp (-x * Real.log α))⁻¹ * (Real.log (α * t) * Real.exp (-x * Real.log α)) := by
              rw [h1]
        _ = Real.log (α * t) := by field_simp [hexpα]
    · intro h
      rw [hinv, eq_div_iff hlogt.ne'] at h
      have h1 : Real.log t = Real.log (α * t) * Real.exp (-x * Real.log α) := by
        calc Real.log t
            = Real.exp (-x * Real.log α) * ((Real.exp (-x * Real.log α))⁻¹ * Real.log t) := by
              field_simp [hexpα]
          _ = Real.log (α * t) * Real.exp (-x * Real.log α) := by rw [h]; ring
      calc -Real.log t * Real.exp (-x * Real.log t) +
            Real.log (α * t) * (Real.exp (-x * Real.log t) * Real.exp (-x * Real.log α))
          = (Real.log (α * t) * Real.exp (-x * Real.log α) - Real.log t) *
              Real.exp (-x * Real.log t) := by ring
        _ = 0 := by rw [← h1, sub_self, zero_mul]
  rw [hexp]
  constructor
  · intro h
    have hlog := congrArg Real.log h
    rw [Real.log_exp, Real.log_div hlogαt.ne' hlogt.ne'] at hlog
    exact eq_div_of_mul_eq hlogα.ne' hlog
  · intro h
    rw [h, div_mul_cancel₀ _ hlogα.ne', ← Real.log_div hlogαt.ne' hlogt.ne',
      Real.exp_log (div_pos hlogαt hlogt)]

private lemma diffKernel_antitoneOn {t α g : ℝ} (ht1 : 1 < t) (hα : 1 < α) (hg : 0 < g)
    (ht_alpha : α ^ (α ^ (-g) / (1 - α ^ (-g))) < t) :
    AntitoneOn (fun y : ℝ ↦ t ^ (-y) * (1 - α ^ (-y)) / Real.log α) (Set.Ici g) := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hlogt : 0 < Real.log t := Real.log_pos ht1
  have hlogα : 0 < Real.log α := Real.log_pos hα
  have h1αg : α ^ (-g) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα (neg_lt_zero.mpr hg)
  have hcond_log : Real.log α * (α ^ (-g) / (1 - α ^ (-g))) < Real.log t := by
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hα0 _) ht_alpha
    rwa [Real.log_rpow hα0, mul_comm] at hlog
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici g) ?_
    (fun x _ ↦ (diffKernel_hasDerivAt ht0 hα0 x).hasDerivWithinAt) ?_
  · refine ContinuousOn.div_const ?_ _
    refine ContinuousOn.mul ?_ (continuousOn_const.sub ?_)
    · exact (Continuous.rpow continuous_const continuous_neg fun _ ↦ Or.inl ht0.ne').continuousOn
    · exact (Continuous.rpow continuous_const continuous_neg fun _ ↦ Or.inl hα0.ne').continuousOn
  · intro x hx
    have hxg : g < x := by simpa [interior_Ici] using hx
    refine div_nonpos_of_nonpos_of_nonneg ?_ hlogα.le
    have h1αx : α ^ (-x) ≤ α ^ (-g) :=
      Real.rpow_le_rpow_of_exponent_le hα.le (neg_le_neg hxg.le)
    have hnum_split : -Real.log t * Real.exp (-x * Real.log t) +
        Real.log (α * t) * Real.exp (-x * Real.log (α * t)) =
        Real.exp (-x * Real.log t) *
          (Real.log α * α ^ (-x) - Real.log t * (1 - α ^ (-x))) := by
      have hexpα : Real.exp (-x * Real.log (α * t)) =
          Real.exp (-x * Real.log t) * α ^ (-x) := by
        rw [Real.rpow_def_of_pos hα0, ← Real.exp_add, Real.log_mul hα0.ne' ht0.ne']
        congr 1
        ring
      rw [hexpα, Real.log_mul hα0.ne' ht0.ne']
      ring
    rw [hnum_split]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have h1subx : 0 < 1 - α ^ (-x) := by linarith
    have hratio : α ^ (-x) / (1 - α ^ (-x)) ≤ α ^ (-g) / (1 - α ^ (-g)) := by
      rw [div_le_div_iff₀ h1subx (by linarith)]
      nlinarith
    have hlt_log : Real.log α * (α ^ (-x) / (1 - α ^ (-x))) < Real.log t :=
      (mul_le_mul_of_nonneg_left hratio hlogα.le).trans_lt hcond_log
    have hlt_mul : Real.log α * α ^ (-x) < Real.log t * (1 - α ^ (-x)) := by
      rwa [mul_div_assoc', div_lt_iff₀ h1subx] at hlt_log
    linarith

private lemma vecMax_sub_diffApprox_lt_of_threshold {n : ℕ} [NeZero n] (v : Fin n → ℝ)
    (hv2 : 2 ≤ numDistinct v) {α t : ℝ} (hα : 1 < α) (ht1 : 1 < t)
    (ht_alpha : α ^ (α ^ (-secondGap v) / (1 - α ^ (-secondGap v))) < t) :
    0 ≤ vecMax v - diffApprox v t α ∧
      vecMax v - diffApprox v t α <
        ((n - maxMult v : ℝ) / (maxMult v : ℝ)) *
          ((1 - α ^ (-secondGap v)) / Real.log α) * t ^ (-secondGap v) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hg2 : 0 < secondGap v := secondGap_pos v hv2
  have hlogα : 0 < Real.log α := Real.log_pos hα
  refine ⟨sub_nonneg.mpr (diffApprox_le_vecMax v ht0 hα), ?_⟩
  rw [vecMax_sub_diffApprox_eq v ht0 hα0 hα.ne']
  set s := Finset.univ.filter fun i ↦ v i < vecMax v
  set num := ∑ i ∈ s, t ^ (v i - vecMax v) * (1 - α ^ (v i - vecMax v))
  set den := (maxMult v : ℝ) + ∑ i ∈ s, (α * t) ^ (v i - vecMax v)
  have hnum_pos : 0 < num := by
    refine sum_filter_lt_pos v hv2 fun i hi ↦ mul_pos (Real.rpow_pos_of_pos ht0 _) ?_
    have hlt1 : α ^ (v i - vecMax v) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hα (sub_neg.mpr hi)
    linarith
  have hden_gt : (maxMult v : ℝ) < den := by
    linarith [sum_filter_lt_pos v hv2 fun i _ ↦
      Real.rpow_pos_of_pos (mul_pos hα0 ht0) (v i - vecMax v)]
  have hμ_pos : (0 : ℝ) < (maxMult v : ℝ) := Nat.cast_pos.mpr (maxMult_pos v)
  have hanti := diffKernel_antitoneOn ht1 hα hg2 ht_alpha
  have hnum_div_le : num / Real.log α ≤
      (n - maxMult v : ℝ) * (t ^ (-secondGap v) * (1 - α ^ (-secondGap v)) / Real.log α) := by
    rw [Finset.sum_div]
    calc
      ∑ i ∈ s, t ^ (v i - vecMax v) * (1 - α ^ (v i - vecMax v)) / Real.log α
        ≤ ∑ _i ∈ s, t ^ (-secondGap v) * (1 - α ^ (-secondGap v)) / Real.log α := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hlt : v i < vecMax v := (Finset.mem_filter.mp hi).2
          have hmem : vecMax v - v i ∈ Set.Ici (secondGap v) := secondGap_le_vecMax_sub v hlt
          have hle := hanti Set.self_mem_Ici hmem hmem
          simpa [neg_sub] using hle
      _ = (n - maxMult v : ℝ) * (t ^ (-secondGap v) * (1 - α ^ (-secondGap v)) / Real.log α) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_filter_lt_vecMax_real]
  have hlog_le : Real.log (1 + num / den) ≤ num / den := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + num / den)
    linarith
  calc
    Real.log (1 + num / den) / Real.log α
      ≤ (num / den) / Real.log α := div_le_div_of_nonneg_right hlog_le hlogα.le
    _ = (num / Real.log α) / den := by ring
    _ < (num / Real.log α) / (maxMult v : ℝ) :=
        div_lt_div_of_pos_left (div_pos hnum_pos hlogα) hμ_pos hden_gt
    _ ≤ ((n - maxMult v : ℝ) *
          (t ^ (-secondGap v) * (1 - α ^ (-secondGap v)) / Real.log α)) / (maxMult v : ℝ) :=
        div_le_div_of_nonneg_right hnum_div_le hμ_pos.le
    _ = ((n - maxMult v : ℝ) / (maxMult v : ℝ)) *
          ((1 - α ^ (-secondGap v)) / Real.log α) * t ^ (-secondGap v) := by ring

/-- Quantitative error bound for the difference approximation `diffApprox v t α` on a real vector
with at least two distinct entries. -/
theorem dtBounds {n : ℕ} [NeZero n] (v : Fin n → ℝ) (hv2 : 2 ≤ numDistinct v)
    {δ α t : ℝ} (hδ : 0 < δ) (hα : 1 < α)
    (ht_exp : Real.exp (1 / secondGap v) < t)
    (ht_alpha : α ^ (α ^ (-secondGap v) / (1 - α ^ (-secondGap v))) < t)
    (ht_bound : (((n - maxMult v : ℝ) / (δ * maxMult v)) *
      ((1 - α ^ (-secondGap v)) / Real.log α)) ^ (1 / secondGap v) < t) :
    0 ≤ vecMax v - diffApprox v t α ∧ vecMax v - diffApprox v t α < δ := by
  have hg2 : 0 < secondGap v := secondGap_pos v hv2
  have h1exp : 1 < Real.exp (1 / secondGap v) := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hg2)
  have ht1 : 1 < t := h1exp.trans ht_exp
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hmain := vecMax_sub_diffApprox_lt_of_threshold v hv2 hα ht1 ht_alpha
  refine ⟨hmain.1, hmain.2.trans_le ?_⟩
  have hμ_pos : (0 : ℝ) < (maxMult v : ℝ) := Nat.cast_pos.mpr (maxMult_pos v)
  have hlogα : 0 < Real.log α := Real.log_pos hα
  have h1αg : 0 < 1 - α ^ (-secondGap v) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg hα (neg_lt_zero.mpr hg2)]
  have hn_gt : (maxMult v : ℝ) < (n : ℝ) := by
    exact_mod_cast (two_le_numDistinct_iff_maxMult_lt v).mp hv2
  have hbase_pos : 0 < ((n - maxMult v : ℝ) / (δ * maxMult v)) *
      ((1 - α ^ (-secondGap v)) / Real.log α) := by positivity
  have hpow : ((n - maxMult v : ℝ) / (δ * maxMult v)) *
      ((1 - α ^ (-secondGap v)) / Real.log α) ≤ t ^ secondGap v := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) ht_bound.le hg2.le
    rwa [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hg2.ne', Real.rpow_one] at hr
  have htg2_pos : 0 < t ^ secondGap v := Real.rpow_pos_of_pos ht0 _
  rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, div_le_iff₀ htg2_pos]
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos (mul_pos hδ hμ_pos) hlogα)] at hpow
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hμ_pos hlogα)]
  linarith

/-- Rational-vector specialization of `dtBounds`. -/
theorem dtBounds_rat {n : ℕ} [NeZero n] (v : Fin n → ℚ)
    (hv2 : 2 ≤ numDistinct (fun i ↦ (v i : ℝ))) {δ α t : ℝ} (hδ : 0 < δ) (hα : 1 < α)
    (ht_exp : Real.exp (1 / secondGap (fun i ↦ (v i : ℝ))) < t)
    (ht_alpha : α ^ (α ^ (-secondGap (fun i ↦ (v i : ℝ))) /
      (1 - α ^ (-secondGap (fun i ↦ (v i : ℝ))))) < t)
    (ht_bound : (((n - maxMult (fun i ↦ (v i : ℝ)) : ℝ) /
      (δ * maxMult (fun i ↦ (v i : ℝ)))) *
      ((1 - α ^ (-secondGap (fun i ↦ (v i : ℝ)))) / Real.log α)) ^
        (1 / secondGap (fun i ↦ (v i : ℝ))) < t) :
    0 ≤ vecMax (fun i ↦ (v i : ℝ)) - diffApprox (fun i ↦ (v i : ℝ)) t α ∧
      vecMax (fun i ↦ (v i : ℝ)) - diffApprox (fun i ↦ (v i : ℝ)) t α < δ :=
  dtBounds (fun i ↦ (v i : ℝ)) hv2 hδ hα ht_exp ht_alpha ht_bound

/-- Integer `δ = 1` bound for `diffApprox`: for any `v : Fin n → ℤ`, `α > 1`, and
`t > max e ((n - μ_M) / μ_M)`, we have `0 ≤ M - D_v(t, α) < 1`. -/
theorem dtBounds_int {n : ℕ} [NeZero n] (v : Fin n → ℤ) {α t : ℝ} (hα : 1 < α)
    (ht : max (Real.exp 1) ((n - maxMult (fun i ↦ (v i : ℝ)) : ℝ) /
      (maxMult (fun i ↦ (v i : ℝ)) : ℝ)) < t) :
    0 ≤ vecMax (fun i ↦ (v i : ℝ)) - diffApprox (fun i ↦ (v i : ℝ)) t α ∧
      vecMax (fun i ↦ (v i : ℝ)) - diffApprox (fun i ↦ (v i : ℝ)) t α < 1 := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have hte : Real.exp 1 < t := (le_max_left _ _).trans_lt ht
  have htr : (n - maxMult vr : ℝ) / (maxMult vr : ℝ) < t := (le_max_right _ _).trans_lt ht
  have ht1 : 1 < t := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hte
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hα0 : 0 < α := zero_lt_one.trans hα
  by_cases h2 : 2 ≤ numDistinct vr
  · have hg2_ge : (1 : ℝ) ≤ secondGap vr := one_le_secondGap_int v h2
    have hg2_pos : 0 < secondGap vr := by linarith
    have hlogα : 0 < Real.log α := Real.log_pos hα
    have ht_exp : Real.exp (1 / secondGap vr) < t := by
      have h1g : 1 / secondGap vr ≤ 1 := div_le_self zero_le_one hg2_ge
      exact (Real.exp_le_exp.mpr h1g).trans_lt hte
    have ht_alpha : α ^ (α ^ (-secondGap vr) / (1 - α ^ (-secondGap vr))) < t := by
      have hlt_e : α ^ (α ^ (-secondGap vr) / (1 - α ^ (-secondGap vr))) <
          Real.exp (1 / secondGap vr) := by
        rw [Real.rpow_def_of_pos hα0, Real.exp_lt_exp]
        set y := secondGap vr * Real.log α
        have hy : 0 < y := mul_pos hg2_pos hlogα
        have hey : y < Real.exp y - 1 := by
          have := Real.add_one_lt_exp hy.ne'
          linarith
        have hαg : α ^ (secondGap vr) = Real.exp y := by
          rw [Real.rpow_def_of_pos hα0, mul_comm]
        have hrew : Real.log α * (α ^ (-secondGap vr) / (1 - α ^ (-secondGap vr))) =
            (1 / secondGap vr) * (y / (Real.exp y - 1)) := by
          rw [Real.rpow_neg hα0.le, hαg]
          have hene : Real.exp y ≠ 0 := Real.exp_ne_zero y
          have hesub : Real.exp y - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)).ne'
          have hlog_eq : Real.log α * secondGap vr = y := by simp [y, mul_comm]
          field_simp [hg2_pos.ne', hene, hesub]
          rw [← hlog_eq]
        rw [hrew]
        have hfrac : y / (Real.exp y - 1) < 1 := (div_lt_one (by linarith)).mpr hey
        simpa using mul_lt_mul_of_pos_left hfrac (one_div_pos.mpr hg2_pos)
      exact hlt_e.trans ht_exp
    have hmain := vecMax_sub_diffApprox_lt_of_threshold vr h2 hα ht1 ht_alpha
    refine ⟨hmain.1, hmain.2.trans_le ?_⟩
    have hμ_pos : (0 : ℝ) < (maxMult vr : ℝ) := Nat.cast_pos.mpr (maxMult_pos vr)
    have h1αg_le : (1 - α ^ (-secondGap vr)) / Real.log α ≤ secondGap vr := by
      rw [div_le_iff₀ hlogα]
      have hpow : Real.exp (-secondGap vr * Real.log α) = α ^ (-secondGap vr) := by
        rw [Real.rpow_def_of_pos hα0, mul_comm]
      have hadd := Real.add_one_le_exp (-secondGap vr * Real.log α)
      rw [hpow] at hadd
      linarith
    have hpow_g : secondGap vr ≤ t ^ (secondGap vr - 1) := by
      calc secondGap vr ≤ Real.exp (secondGap vr - 1) := exp_sub_one_le_mul_of_pos (secondGap vr)
        _ = (Real.exp 1) ^ (secondGap vr - 1) := by rw [← Real.exp_mul, one_mul]
        _ ≤ t ^ (secondGap vr - 1) :=
            Real.rpow_le_rpow (Real.exp_pos 1).le hte.le (sub_nonneg.mpr hg2_ge)
    have htg : ((n - maxMult vr : ℝ) / (maxMult vr : ℝ)) *
        ((1 - α ^ (-secondGap vr)) / Real.log α) ≤ t ^ secondGap vr := by
      have hnonneg : 0 ≤ (n - maxMult vr : ℝ) / (maxMult vr : ℝ) :=
        div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (maxMult_le vr))) hμ_pos.le
      calc ((n - maxMult vr : ℝ) / (maxMult vr : ℝ)) *
            ((1 - α ^ (-secondGap vr)) / Real.log α)
          ≤ ((n - maxMult vr : ℝ) / (maxMult vr : ℝ)) * secondGap vr :=
            mul_le_mul_of_nonneg_left h1αg_le hnonneg
        _ ≤ t * t ^ (secondGap vr - 1) := mul_le_mul htr.le hpow_g hg2_pos.le ht0.le
        _ = t ^ secondGap vr := by
            have hr : t ^ (1 : ℝ) * t ^ (secondGap vr - 1) = t ^ (1 + (secondGap vr - 1)) :=
              (Real.rpow_add ht0 _ _).symm
            rw [Real.rpow_one, add_sub_cancel] at hr
            exact hr
    have htg2_pos : 0 < t ^ secondGap vr := Real.rpow_pos_of_pos ht0 _
    rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, div_le_one htg2_pos]
    exact htg
  · have h1 : numDistinct vr = 1 := by
      have hpos : 1 ≤ numDistinct vr :=
        Finset.card_pos.mpr ⟨vecMax vr, vecMax_mem_distinctVals vr⟩
      omega
    rw [diffApprox_eq_vecMax_of_numDistinct_eq_one vr h1 ht0 hα0 hα.ne', sub_self]
    exact ⟨le_rfl, zero_lt_one⟩

/-- Ceiling recovery for `diffApprox` on integer vectors: for `v : Fin n → ℤ`, `α > 1`, and
`t > max e ((n - μ_M) / μ_M)`, `⌈D_v(t, α)⌉ = M`. -/
theorem ceil_diffApprox_int_eq {n : ℕ} [NeZero n] (v : Fin n → ℤ) {α t : ℝ} (hα : 1 < α)
    (ht : max (Real.exp 1) ((n - maxMult (fun i ↦ (v i : ℝ)) : ℝ) /
      (maxMult (fun i ↦ (v i : ℝ)) : ℝ)) < t) :
    Int.ceil (diffApprox (fun i ↦ (v i : ℝ)) t α) =
      Finset.univ.sup' Finset.univ_nonempty v := by
  have h := dtBounds_int v hα ht
  rw [vecMax_intCast] at h
  rw [Int.ceil_eq_iff]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma tendsto_one_sub_exp_neg_div_nhdsNE_zero :
    Tendsto (fun y : ℝ ↦ (1 - Real.exp (-y)) / y) (𝓝[≠] 0) (𝓝 1) := by
  have hderiv : HasDerivAt (fun y : ℝ ↦ -Real.exp (-y)) 1 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).neg.exp.neg
    convert h using 1
    · ext y; simp
    · simp
  have hslope := hderiv.tendsto_slope
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y _hy
  simp only [slope_def_field, Real.exp_zero, sub_zero, neg_zero]
  ring

private lemma tendsto_mul_log_nhdsNE_zero {g : ℝ} (hg : 0 < g) :
    Tendsto (fun α : ℝ ↦ g * Real.log α) (𝓝[>] 1) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hlog : Tendsto Real.log (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := g)).mul hlog
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
    exact (mul_pos hg (Real.log_pos hα)).ne'

private lemma rpow_neg_eq_exp_neg_mul_log {α g : ℝ} (hα : 0 < α) :
    Real.exp (-(g * Real.log α)) = α ^ (-g) := by
  rw [Real.rpow_def_of_pos hα]; congr 1; ring

/-- Limit as `α → 1^+` of the `diffApprox` monotonicity threshold
`α ^ (α ^ (-g) / (1 - α ^ (-g)))`. -/
theorem tendsto_dtThreshold_one {g : ℝ} (hg : 0 < g) :
    Tendsto (fun α : ℝ ↦ α ^ (α ^ (-g) / (1 - α ^ (-g)))) (𝓝[>] 1) (𝓝 (Real.exp (1 / g))) := by
  have hsub : Tendsto (fun α : ℝ ↦ Real.log α * (α ^ (-g) / (1 - α ^ (-g)))) (𝓝[>] 1)
      (𝓝 (1 / g)) := by
    have hfrac : Tendsto (fun y : ℝ ↦ (1 / g) * ((1 - Real.exp (-y)) / y)⁻¹ * Real.exp (-y))
        (𝓝[≠] 0) (𝓝 ((1 / g) * 1⁻¹ * Real.exp (-0))) := by
      have hexp0 : Tendsto (fun y : ℝ ↦ Real.exp (-y)) (𝓝[≠] 0) (𝓝 (Real.exp (-0))) :=
        ((Real.continuous_exp.comp continuous_neg).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      exact (tendsto_const_nhds.mul (tendsto_one_sub_exp_neg_div_nhdsNE_zero.inv₀ one_ne_zero)).mul
        hexp0
    have hcomp := hfrac.comp (tendsto_mul_log_nhdsNE_zero hg)
    simp only [inv_one, mul_one, neg_zero, Real.exp_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
    have hlogα : Real.log α ≠ 0 := (Real.log_pos hα).ne'
    have h1αg : 1 - α ^ (-g) ≠ 0 :=
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hα (neg_lt_zero.mpr hg))).ne'
    simp only [Function.comp_apply, rpow_neg_eq_exp_neg_mul_log (zero_lt_one.trans hα)]
    field_simp [hg.ne', hlogα, h1αg]
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hsub
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
  have hα0 : 0 < α := zero_lt_one.trans hα
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hα0, mul_comm, Real.rpow_def_of_pos hα0]; congr 1; ring

/-- Limit as `α → 1^+` of the `diffApprox` error cutoff `(c * ((1 - α ^ (-g)) / log α)) ^ (1 / g)`.
-/
theorem tendsto_dtCutoff_one {c g : ℝ} (hg : 0 < g) :
    Tendsto (fun α : ℝ ↦ (c * ((1 - α ^ (-g)) / Real.log α)) ^ (1 / g)) (𝓝[>] 1)
      (𝓝 ((c * g) ^ (1 / g))) := by
  have hlim : Tendsto (fun α : ℝ ↦ c * ((1 - α ^ (-g)) / Real.log α)) (𝓝[>] 1) (𝓝 (c * g)) := by
    have hbase : Tendsto (fun y : ℝ ↦ c * (g * ((1 - Real.exp (-y)) / y)))
        (𝓝[≠] 0) (𝓝 (c * (g * 1))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul tendsto_one_sub_exp_neg_div_nhdsNE_zero)
    have hcomp := hbase.comp (tendsto_mul_log_nhdsNE_zero hg)
    simp only [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
    have hlogα : Real.log α ≠ 0 := (Real.log_pos hα).ne'
    simp only [Function.comp_apply, rpow_neg_eq_exp_neg_mul_log (zero_lt_one.trans hα)]
    field_simp [hlogα]
  exact (continuousAt_id.rpow continuousAt_const (Or.inr (one_div_pos.mpr hg))).tendsto.comp hlim

end DtBounds

/-! ### Normalized p-norm bounds -/

section PnormBounds

/-- When `v : Fin n → ℝ` has `0 ≤ v i` for all `i` and `vecMax v = 0`, `v` vanishes identically
and `pNorm v u = 0` for every `u > 0`. -/
theorem pNorm_eq_zero_of_vecMax_eq_zero {n : ℕ} [NeZero n] (v : Fin n → ℝ)
    (hv : ∀ i : Fin n, 0 ≤ v i) (hM : vecMax v = 0) {u : ℝ} (hu : 0 < u) :
    pNorm v u = 0 := by
  have hv0 : ∀ i, v i = 0 := fun i ↦ le_antisymm ((le_vecMax v i).trans hM.le) (hv i)
  rw [pNorm_def]
  simp only [hv0, abs_zero, Real.zero_rpow hu.ne', Finset.sum_const_zero, one_div]
  exact Real.zero_rpow (inv_ne_zero hu.ne')

/-- Quantitative error bound for the normalized $p$-norm `pNorm v u` on `v ∈ [0, 1]^n` with
`vecMax v > 0`: for `δ > 0`, `u > 1`, and `Δ = log(1 + δ / M)`, if
`e^(u(Δ + g₂)) - e^(u g₂) μ_M - (n - μ_M) > 0`, then `0 ≤ ‖v‖_u - M < δ`. -/
theorem maxFromPnormBound {n : ℕ} [NeZero n] (v : Fin n → ℝ)
    (hv : ∀ i : Fin n, v i ∈ Set.Icc (0 : ℝ) 1) (hM : 0 < vecMax v)
    {δ u : ℝ} (hδ : 0 < δ) (hu : 1 < u)
    (hcond : Real.exp (u * (Real.log (1 + δ / vecMax v) + secondGap v)) -
      Real.exp (u * secondGap v) * (maxMult v : ℝ) - ((n : ℝ) - (maxMult v : ℝ)) > 0) :
    0 ≤ pNorm v u - vecMax v ∧ pNorm v u - vecMax v < δ := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  set M := vecMax v
  set Δ := Real.log (1 + δ / M)
  have hMle1 : M ≤ 1 := by
    obtain ⟨i₀, hi₀⟩ := exists_eq_vecMax v
    calc M = v i₀ := hi₀.symm
      _ ≤ 1 := (hv i₀).2
  have hlower : M ≤ pNorm v u := by
    obtain ⟨i₀, hi₀⟩ := exists_eq_vecMax v
    have hsingle : M ^ u ≤ ∑ i : Fin n, |v i| ^ u := by
      have hterm : |v i₀| ^ u = M ^ u := by rw [hi₀, abs_of_pos hM]
      rw [← hterm]
      exact Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) u) (Finset.mem_univ i₀)
    calc M = (M ^ u) ^ (1 / u) := by
          rw [← Real.rpow_mul hM.le, mul_one_div_cancel hu0.ne', Real.rpow_one]
      _ ≤ pNorm v u := by
          rw [pNorm_def]
          exact Real.rpow_le_rpow (Real.rpow_nonneg hM.le u) hsingle (one_div_pos.mpr hu0).le
  refine ⟨sub_nonneg.mpr hlower, ?_⟩
  have hterm_le : ∀ i : Fin n,
      |v i| ^ u ≤ M ^ u * (if v i = M then 1 else Real.exp (-u * secondGap v)) := by
    intro i
    have hvi0 : 0 ≤ v i := (hv i).1
    rw [abs_of_nonneg hvi0]
    by_cases heq : v i = M
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      have hlt : v i < M := lt_of_le_of_ne (le_vecMax v i) heq
      have hgap : secondGap v ≤ M - v i := secondGap_le_vecMax_sub v hlt
      have hratio : v i / M ≤ Real.exp (-secondGap v) := by
        calc v i / M = 1 - (M - v i) / M := by field_simp [hM.ne']; ring
          _ ≤ 1 - (M - v i) := by
              have : M - v i ≤ (M - v i) / M := le_div_self (sub_nonneg.mpr hlt.le) hM hMle1
              linarith
          _ ≤ 1 - secondGap v := by linarith
          _ ≤ Real.exp (-secondGap v) := by linarith [Real.add_one_le_exp (-secondGap v)]
      have hpow : (v i / M) ^ u ≤ Real.exp (-u * secondGap v) := by
        calc (v i / M) ^ u ≤ (Real.exp (-secondGap v)) ^ u :=
              Real.rpow_le_rpow (div_nonneg hvi0 hM.le) hratio hu0.le
          _ = Real.exp (-u * secondGap v) := by rw [← Real.exp_mul]; ring_nf
      calc (v i) ^ u = M ^ u * (v i / M) ^ u := by
            rw [← Real.mul_rpow hM.le (div_nonneg hvi0 hM.le), mul_div_cancel₀ _ hM.ne']
        _ ≤ M ^ u * Real.exp (-u * secondGap v) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hM.le u)
  have hsum_le : ∑ i : Fin n, |v i| ^ u ≤
      M ^ u * ((maxMult v : ℝ) + (n - maxMult v : ℝ) * Real.exp (-u * secondGap v)) := by
    calc ∑ i : Fin n, |v i| ^ u
        ≤ ∑ i : Fin n, M ^ u * (if v i = M then 1 else Real.exp (-u * secondGap v)) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = M ^ u * ∑ i : Fin n, (if v i = M then 1 else Real.exp (-u * secondGap v)) := by
          rw [← Finset.mul_sum]
      _ = M ^ u * ((maxMult v : ℝ) + (n - maxMult v : ℝ) * Real.exp (-u * secondGap v)) := by
          congr 1
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ v i = M)]
          have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ v i = M),
              (if v i = M then (1 : ℝ) else Real.exp (-u * secondGap v)) = (maxMult v : ℝ) := by
            have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ v i = M),
                (if v i = M then (1 : ℝ) else Real.exp (-u * secondGap v)) =
                ∑ _i ∈ Finset.univ.filter (fun i ↦ v i = M), (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun hne ↦
                absurd (Finset.mem_filter.mp hi).2 hne
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, maxMult_def, mult_def]
          have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ v i = M),
              (if v i = M then (1 : ℝ) else Real.exp (-u * secondGap v)) =
              (n - maxMult v : ℝ) * Real.exp (-u * secondGap v) := by
            have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ v i = M),
                (if v i = M then (1 : ℝ) else Real.exp (-u * secondGap v)) =
                ∑ _i ∈ Finset.univ.filter (fun i ↦ ¬ v i = M), Real.exp (-u * secondGap v) :=
              Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun heq ↦
                absurd heq (Finset.mem_filter.mp hi).2
            have hfilt : (Finset.univ.filter fun i ↦ ¬ v i = M) =
                Finset.univ.filter fun i ↦ v i < M := by
              ext i
              simp [lt_iff_le_and_ne, le_vecMax v i, M]
            rw [hcongr, hfilt, Finset.sum_const, nsmul_eq_mul, card_filter_lt_vecMax_real]
          rw [h1, h2]
  have hcond_lt : (maxMult v : ℝ) + (n - maxMult v : ℝ) * Real.exp (-u * secondGap v) <
      Real.exp (u * Δ) := by
    have hexp_pos : 0 < Real.exp (u * secondGap v) := Real.exp_pos _
    have hsplit : Real.exp (u * (Δ + secondGap v)) =
        Real.exp (u * Δ) * Real.exp (u * secondGap v) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hneg : Real.exp (-u * secondGap v) = (Real.exp (u * secondGap v))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hneg, ← div_eq_mul_inv]
    have hmul : ((maxMult v : ℝ) * Real.exp (u * secondGap v) + (n - maxMult v : ℝ)) <
        Real.exp (u * Δ) * Real.exp (u * secondGap v) := by
      linarith [hsplit]
    rw [← div_lt_iff₀ hexp_pos] at hmul
    rw [add_div, mul_div_cancel_right₀ _ hexp_pos.ne'] at hmul
    exact hmul
  have hstrict : pNorm v u < M + δ := by
    have hpow_lt : ∑ i : Fin n, |v i| ^ u < (M * Real.exp Δ) ^ u := by
      have heq : (M * Real.exp Δ) ^ u = M ^ u * Real.exp (u * Δ) := by
        rw [Real.mul_rpow hM.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm Δ u]
      rw [heq]
      exact hsum_le.trans_lt (mul_lt_mul_of_pos_left hcond_lt (Real.rpow_pos_of_pos hM u))
    have hrpow_lt := Real.rpow_lt_rpow
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) u) hpow_lt
      (one_div_pos.mpr hu0)
    rw [← pNorm_def, ← Real.rpow_mul (mul_nonneg hM.le (Real.exp_pos _).le),
      mul_one_div_cancel hu0.ne', Real.rpow_one,
      Real.exp_log (by positivity : 0 < 1 + δ / M)] at hrpow_lt
    have hMδ : M * (1 + δ / M) = M + δ := by field_simp [hM.ne']
    rwa [hMδ] at hrpow_lt
  linarith

end PnormBounds

/-! ### Multiplicity limit and recovery -/

section MultBounds

/-- Asymptotic multiplicity limit `lim_{t → ∞} t ^ (L_v(t) - M) = μ_M`. -/
theorem tendsto_rpow_logApprox_sub_vecMax_atTop {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    Tendsto (fun t : ℝ ↦ t ^ (logApprox v t - vecMax v)) atTop (𝓝 (maxMult v : ℝ)) := by
  set s := Finset.univ.filter fun i ↦ v i < vecMax v
  have hterm : ∀ i ∈ s, Tendsto (fun t : ℝ ↦ t ^ (v i - vecMax v)) atTop (𝓝 0) := fun i hi ↦ by
    have hpos : 0 < vecMax v - v i := sub_pos.mpr (Finset.mem_filter.mp hi).2
    simpa [neg_sub] using tendsto_rpow_neg_atTop hpos
  have hsum : Tendsto (fun t : ℝ ↦ ∑ i ∈ s, t ^ (v i - vecMax v)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum s fun i hi ↦ hterm i hi
    simpa using h
  have hlim : Tendsto (fun t : ℝ ↦ (maxMult v : ℝ) + ∑ i ∈ s, t ^ (v i - vecMax v)) atTop
      (𝓝 (maxMult v : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (maxMult v : ℝ))).add hsum
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlogt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hSpos := maxMult_add_filter_pos v ht0
  rw [logApprox_sub_vecMax_eq v ht0 ht1.ne', Real.rpow_def_of_pos ht0]
  have hexp_arg : Real.log t * (Real.log ((maxMult v : ℝ) + ∑ i ∈ s, t ^ (v i - vecMax v)) /
      Real.log t) = Real.log ((maxMult v : ℝ) + ∑ i ∈ s, t ^ (v i - vecMax v)) := by
    field_simp [hlogt]
  rw [hexp_arg, Real.exp_log hSpos]

/-- Quantitative multiplicity error bound: for `v : Fin n → ℤ` and
`t > max (n - μ_M) ((μ_M + √(μ_M^2 + 4(n - μ_M))) / 2)`,
`0 ≤ t ^ (L_v(t) - M) - μ_M < 1` and `⌊L_v(t)⌋ = M`. -/
theorem ltMultBounds {n : ℕ} [NeZero n] (v : Fin n → ℤ) {t : ℝ}
    (ht : max ((n : ℝ) - (maxMult (fun i ↦ (v i : ℝ)) : ℝ))
      (((maxMult (fun i ↦ (v i : ℝ)) : ℝ) +
        Real.sqrt ((maxMult (fun i ↦ (v i : ℝ)) : ℝ) ^ 2 +
          4 * ((n : ℝ) - (maxMult (fun i ↦ (v i : ℝ)) : ℝ)))) / 2) < t) :
    0 ≤ t ^ (logApprox (fun i ↦ (v i : ℝ)) t - vecMax (fun i ↦ (v i : ℝ))) -
        (maxMult (fun i ↦ (v i : ℝ)) : ℝ) ∧
      t ^ (logApprox (fun i ↦ (v i : ℝ)) t - vecMax (fun i ↦ (v i : ℝ))) -
        (maxMult (fun i ↦ (v i : ℝ)) : ℝ) < 1 ∧
      Int.floor (logApprox (fun i ↦ (v i : ℝ)) t) =
        Finset.univ.sup' Finset.univ_nonempty v := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have ht_root : ((maxMult vr : ℝ) + Real.sqrt ((maxMult vr : ℝ) ^ 2 +
      4 * ((n : ℝ) - (maxMult vr : ℝ)))) / 2 < t := (le_max_right _ _).trans_lt ht
  have ht_n : (n : ℝ) - (maxMult vr : ℝ) < t := (le_max_left _ _).trans_lt ht
  have ht1 : 1 < t := quadratic_root_gt_one_of_int v ht_root
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hSpos := maxMult_add_filter_pos vr ht0
  have hpow_eq : t ^ (logApprox vr t - vecMax vr) = (maxMult vr : ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ vr i < vecMax vr), t ^ (vr i - vecMax vr) := by
    rw [logApprox_sub_vecMax_eq vr ht0 ht1.ne', Real.rpow_def_of_pos ht0]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have harg : Real.log t * (Real.log ((maxMult vr : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ vr i < vecMax vr), t ^ (vr i - vecMax vr)) /
        Real.log t) = Real.log ((maxMult vr : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ vr i < vecMax vr), t ^ (vr i - vecMax vr)) := by
      field_simp [hlogt]
    rw [harg, Real.exp_log hSpos]
  rw [hpow_eq, add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos ht0 _).le, ?_,
    floor_logApprox_int_eq v ht_root⟩
  by_cases h2 : 2 ≤ numDistinct vr
  · have hg2_ge : (1 : ℝ) ≤ secondGap vr := one_le_secondGap_int v h2
    have hle1 : t ^ (-secondGap vr) ≤ t ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hsum_le := sum_filter_lt_rpow_le vr ht1
    have hnonneg_n : (0 : ℝ) ≤ (n - maxMult vr : ℝ) := by
      rw [← Nat.cast_sub (maxMult_le vr)]
      positivity
    calc ∑ i ∈ Finset.univ.filter (fun i ↦ vr i < vecMax vr), t ^ (vr i - vecMax vr)
        ≤ (n - maxMult vr : ℝ) * t ^ (-secondGap vr) := hsum_le
      _ ≤ (n - maxMult vr : ℝ) * t ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hle1 hnonneg_n
      _ = (n - maxMult vr : ℝ) / t := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ < 1 := (div_lt_one ht0).mpr ht_n
  · have h1 : numDistinct vr = 1 := by
      have hpos : 1 ≤ numDistinct vr :=
        Finset.card_pos.mpr ⟨vecMax vr, vecMax_mem_distinctVals vr⟩
      omega
    have hall := (numDistinct_eq_one_iff vr).mp h1
    have hfilt : (Finset.univ.filter fun i ↦ vr i < vecMax vr) = ∅ := by
      ext i
      simp [hall i]
    rw [hfilt, Finset.sum_empty]
    exact zero_lt_one

/-- Integer floor recovery of the maximum multiplicity: for `v : Fin n → ℤ` and
`t > max (n - μ_M) ((μ_M + √(μ_M^2 + 4(n - μ_M))) / 2)`,
`⌊t ^ (L_v(t) - ⌊L_v(t)⌋)⌋ = μ_M`. -/
theorem ltMultBounds_floor {n : ℕ} [NeZero n] (v : Fin n → ℤ) {t : ℝ}
    (ht : max ((n : ℝ) - (maxMult (fun i ↦ (v i : ℝ)) : ℝ))
      (((maxMult (fun i ↦ (v i : ℝ)) : ℝ) +
        Real.sqrt ((maxMult (fun i ↦ (v i : ℝ)) : ℝ) ^ 2 +
          4 * ((n : ℝ) - (maxMult (fun i ↦ (v i : ℝ)) : ℝ)))) / 2) < t) :
    Int.floor (t ^ (logApprox (fun i ↦ (v i : ℝ)) t -
        (Int.floor (logApprox (fun i ↦ (v i : ℝ)) t) : ℝ))) =
      (maxMult (fun i ↦ (v i : ℝ)) : ℤ) := by
  have h := ltMultBounds v ht
  rw [h.2.2, ← vecMax_intCast v, Int.floor_eq_iff]
  exact ⟨by exact_mod_cast (by linarith [h.1] : (maxMult (fun i ↦ (v i : ℝ)) : ℝ) ≤
      t ^ (logApprox (fun i ↦ (v i : ℝ)) t - vecMax (fun i ↦ (v i : ℝ)))),
    by exact_mod_cast (by linarith [h.2.1] :
      t ^ (logApprox (fun i ↦ (v i : ℝ)) t - vecMax (fun i ↦ (v i : ℝ))) <
        (maxMult (fun i ↦ (v i : ℝ)) : ℝ) + 1)⟩

/-- Multiplicity interval verification for `ex32Vec1` when `t > 6`:
`t ^ (L_{v_1}(t) - ⌊L_{v_1}(t)⌋) ∈ [1, 2)`. -/
theorem ex32Vec1_mult_mem {t : ℝ} (ht : 6 < t) :
    t ^ (logApprox (fun i ↦ (ex32Vec1 i : ℝ)) t -
      (Int.floor (logApprox (fun i ↦ (ex32Vec1 i : ℝ)) t) : ℝ)) ∈ Set.Ico (1 : ℝ) 2 := by
  have hmax : max ((7 : ℝ) - (maxMult (fun i ↦ (ex32Vec1 i : ℝ)) : ℝ)) _ < t :=
    max_lt (by rw [ex32Vec1_maxMult]; norm_num; linarith) (ex32Vec1_root_lt (by linarith))
  have h := ltMultBounds ex32Vec1 hmax
  have hfloor : (Int.floor (logApprox (fun i ↦ (ex32Vec1 i : ℝ)) t) : ℝ) =
      vecMax (fun i ↦ (ex32Vec1 i : ℝ)) := by rw [h.2.2, ← vecMax_intCast ex32Vec1]
  have h1 := h.1; have h2 := h.2.1
  rw [ex32Vec1_maxMult, Nat.cast_one] at h1 h2
  rw [hfloor]
  exact ⟨by linarith, by linarith⟩

/-- Multiplicity interval verification for `ex32Vec2` when `t > 6`:
`t ^ (L_{v_2}(t) - ⌊L_{v_2}(t)⌋) ∈ [5, 6)`. -/
theorem ex32Vec2_mult_mem {t : ℝ} (ht : 6 < t) :
    t ^ (logApprox (fun i ↦ (ex32Vec2 i : ℝ)) t -
      (Int.floor (logApprox (fun i ↦ (ex32Vec2 i : ℝ)) t) : ℝ)) ∈ Set.Ico (5 : ℝ) 6 := by
  have hmax : max ((11 : ℝ) - (maxMult (fun i ↦ (ex32Vec2 i : ℝ)) : ℝ)) _ < t :=
    max_lt (by rw [ex32Vec2_maxMult]; norm_num; linarith) (ex32Vec2_root_lt ht)
  have h := ltMultBounds ex32Vec2 hmax
  have hfloor : (Int.floor (logApprox (fun i ↦ (ex32Vec2 i : ℝ)) t) : ℝ) =
      vecMax (fun i ↦ (ex32Vec2 i : ℝ)) := by rw [h.2.2, ← vecMax_intCast ex32Vec2]
  have h1 := h.1; have h2 := h.2.1
  rw [ex32Vec2_maxMult, show ((5 : ℕ) : ℝ) = 5 by norm_num] at h1 h2
  rw [hfloor]
  exact ⟨by linarith, by linarith⟩

end MultBounds

end Papers.arxiv_2306_11506
