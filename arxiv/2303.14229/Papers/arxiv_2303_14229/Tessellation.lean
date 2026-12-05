module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Lyuben Lichev, Dieter
   Mitsche, Alexandra Wesolek, "Sharp threshold for embedding balanced spanning trees in random
   geometric graphs", arXiv:2303.14229, https://arxiv.org/abs/2303.14229, DOI:
   https://doi.org/10.1002/jgt.23106. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14229.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Find

/-!
# Tessellation Parameters, s-Adic Grid Cubes, and Enlarged Boxes

Formalizes the spatial tessellation infrastructure used in the proof of the upper threshold
theorem (`thm:deterministic` and `thm:tree` item (ii)) of *Sharp threshold for embedding balanced
spanning trees in random geometric graphs* (`arXiv:2303.14229`).

## Main declarations

- `kParamCond`, `kParam`, `mPrime`, `chosenBranch`: minimal tessellation depth parameter `k_s`,
  prefix length `m' = d k_2 M`, and pigeonhole branching factor `s(T)`.
- `GridCube`, `GridCube.box`, `GridCube.center`, `GridCube.toFinset`: closed axis-parallel
  `s`-adic grid cubes of side length `s^{-ℓ}` partitioning `[0, 1]^d`.
- `tessellationBoundary`, `gridBoundary`: union of cube frontiers and coordinate grid
  hyperplanes, with uniqueness and disjointness of `q.toFinset X` off `tessellationBoundary`.
- `sigmaCube`, `sigmaFinset`: central `s^d`-subcube family `σ_j(q)` at depth `j > i`.
- `enlargedBox`: enlarged cube `\hat{q}` of side length `3 s^{-k}` intersected with `[0, 1]^d`,
  diameter bound `3 √d s^{-k}`, and `ℓ₁` grid-expansion lemma (`|S| + 1` cubes).

## Source correspondence

- `main.tex`: lines 594–616 (`k_s`, `\mathcal{W}_s`, `m'`,
  `s(T)`), lines 635–656 (`\mathcal{S}_\ell`, `c(q)`, `\sigma_j(q)`), and lines 996–1021
  (`\hat{q}`, diameter bound, and grid-expansion property).

## Formalization Notes

None.
-/

public section

open Filter SimpleGraph
open scoped Topology

namespace Papers.arxiv_2303_14229

/-! ### 1. Tessellation Parameters `k_s`, `m'`, and Pigeonhole Branch `s(T)` -/

section Parameters

/-- Defining inequalities (603) and (607) for tessellation depth `k` at base `s` and height `h`,
in `√d`-free form (`s^{1-k} ≤ (1+ε)/(2h)` and `s^{-k} < ε/(16h)`). -/
def kParamCond (h s k : ℕ) (ε : ℝ) : Prop :=
  (s : ℝ) ^ (1 - (k : ℤ)) ≤ (1 + ε) / (2 * (h : ℝ)) ∧
    (s : ℝ) ^ (-(k : ℤ)) < ε / (16 * (h : ℝ))

/-- Definitional unfolding of `kParamCond`. -/
theorem kParamCond_def (h s k : ℕ) (ε : ℝ) :
    kParamCond h s k ε =
      ((s : ℝ) ^ (1 - (k : ℤ)) ≤ (1 + ε) / (2 * (h : ℝ)) ∧
        (s : ℝ) ^ (-(k : ℤ)) < ε / (16 * (h : ℝ))) := by rfl

/-- Characterization of `kParamCond`. -/
theorem kParamCond_iff (h s k : ℕ) (ε : ℝ) :
    kParamCond h s k ε ↔
      (s : ℝ) ^ (1 - (k : ℤ)) ≤ (1 + ε) / (2 * (h : ℝ)) ∧
        (s : ℝ) ^ (-(k : ℤ)) < ε / (16 * (h : ℝ)) := by rfl

/-- Existence of a depth `k` satisfying `kParamCond h s k ε` for `0 < h`, `2 ≤ s`, `0 < ε`. -/
theorem exists_kParam {h s : ℕ} (hh : 0 < h) (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, kParamCond h s k ε := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hs
  have hs0 : (0 : ℝ) < (s : ℝ) := by linarith
  have hh0 : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  let B : ℝ := max (2 * (s : ℝ) * (h : ℝ) / (1 + ε)) (16 * (h : ℝ) / ε)
  obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hs1).eventually_gt_atTop B |>.exists
  have hpow : (0 : ℝ) < (s : ℝ) ^ k := pow_pos hs0 k
  refine ⟨k, ?_, ?_⟩
  · have hk1 : 2 * (s : ℝ) * (h : ℝ) / (1 + ε) < (s : ℝ) ^ k :=
      lt_of_le_of_lt (le_max_left _ _) hk
    rw [sub_eq_add_neg, zpow_add₀ hs0.ne', zpow_one, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
      div_le_div_iff₀ hpow (by positivity)]
    have hmul : 2 * (s : ℝ) * (h : ℝ) < (s : ℝ) ^ k * (1 + ε) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + ε)).mp hk1
    nlinarith
  · have hk2 : 16 * (h : ℝ) / ε < (s : ℝ) ^ k := lt_of_le_of_lt (le_max_right _ _) hk
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_lt_div_iff₀ hpow (by positivity)]
    have hmul : 16 * (h : ℝ) < (s : ℝ) ^ k * ε := (div_lt_iff₀ hε).mp hk2
    linarith

/-- Minimal tessellation depth `k_s` satisfying `(603)` and `(607)` when `0 < h`, `2 ≤ s`, and
`0 < ε`, and `0` otherwise. -/
noncomputable def kParam (h s : ℕ) (ε : ℝ) : ℕ :=
  @dite ℕ (0 < h ∧ 2 ≤ s ∧ 0 < ε) (Classical.propDecidable _)
    (fun H ↦ @Nat.find _ (Classical.decPred _) (exists_kParam H.1 H.2.1 H.2.2))
    (fun _ ↦ 0)

/-- Definitional unfolding of `kParam`. -/
theorem kParam_def (h s : ℕ) (ε : ℝ) :
    kParam h s ε =
      @dite ℕ (0 < h ∧ 2 ≤ s ∧ 0 < ε) (Classical.propDecidable _)
        (fun H ↦ @Nat.find _ (Classical.decPred _) (exists_kParam H.1 H.2.1 H.2.2))
        (fun _ ↦ 0) := by rfl

/-- `kParam h s ε` satisfies `kParamCond` for `0 < h`, `2 ≤ s`, `0 < ε`. -/
theorem kParam_cond {h s : ℕ} {ε : ℝ} (hh : 0 < h) (hs : 2 ≤ s) (hε : 0 < ε) :
    kParamCond h s (kParam h s ε) ε := by
  classical
  rw [kParam_def]
  split_ifs with H
  · exact @Nat.find_spec _ (Classical.decPred _) (exists_kParam H.1 H.2.1 H.2.2)
  · exact absurd ⟨hh, hs, hε⟩ H

/-- Minimality of `kParam`: any `k` with `kParamCond h s k ε` satisfies `kParam h s ε ≤ k`. -/
theorem kParam_le_of_cond {h s k : ℕ} {ε : ℝ} (hh : 0 < h) (hs : 2 ≤ s) (hε : 0 < ε)
    (hk : kParamCond h s k ε) : kParam h s ε ≤ k := by
  classical
  rw [kParam_def]
  split_ifs with H
  · exact @Nat.find_min' _ (Classical.decPred _) (exists_kParam H.1 H.2.1 H.2.2) _ hk
  · exact absurd ⟨hh, hs, hε⟩ H

/-- Any `k < kParam h s ε` fails `kParamCond h s k ε`. -/
theorem not_kParamCond_of_lt {h s k : ℕ} {ε : ℝ}
    (hk : k < kParam h s ε) : ¬ kParamCond h s k ε := by
  classical
  rw [kParam_def] at hk
  split_ifs at hk with H
  · exact @Nat.find_min _ (Classical.decPred _) (exists_kParam H.1 H.2.1 H.2.2) _ hk
  · omega

/-- Bound `(603)` in `√d`-free form for `kParam h s ε`. -/
theorem pow_one_sub_kParam_le {h s : ℕ} {ε : ℝ} (hh : 0 < h) (hs : 2 ≤ s) (hε : 0 < ε) :
    (s : ℝ) ^ (1 - (kParam h s ε : ℤ)) ≤ (1 + ε) / (2 * (h : ℝ)) :=
  (kParam_cond hh hs hε).1

/-- Bound `(607)` in `√d`-free form for `kParam h s ε`. -/
theorem pow_neg_kParam_lt {h s : ℕ} {ε : ℝ} (hh : 0 < h) (hs : 2 ≤ s) (hε : 0 < ε) :
    (s : ℝ) ^ (-(kParam h s ε : ℤ)) < ε / (16 * (h : ℝ)) :=
  (kParam_cond hh hs hε).2

/-- Bound `(603)` in `rStar` form: `√d · s^{1 - k_s} ≤ (1 + ε) r*(h)`. -/
theorem sqrt_mul_pow_one_sub_kParam_le (d : ℕ) {h s : ℕ} {ε : ℝ} (hh : 0 < h) (hs : 2 ≤ s)
    (hε : 0 < ε) :
    Real.sqrt (d : ℝ) * (s : ℝ) ^ (1 - (kParam h s ε : ℤ)) ≤ (1 + ε) * rStar d h := by
  rw [rStar_def]
  have hmul := mul_le_mul_of_nonneg_left (pow_one_sub_kParam_le hh hs hε)
    (Real.sqrt_nonneg (d : ℝ))
  nlinarith [show Real.sqrt (d : ℝ) * ((1 + ε) / (2 * (h : ℝ))) =
    (1 + ε) * (Real.sqrt (d : ℝ) / (2 * (h : ℝ))) by ring]

/-- Bound `(607)` in `rStar` form: `√d · s^{-k_s} < ε r*(h) / 8` when `0 < d`. -/
theorem sqrt_mul_pow_neg_kParam_lt {d h s : ℕ} {ε : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hs : 2 ≤ s) (hε : 0 < ε) :
    Real.sqrt (d : ℝ) * (s : ℝ) ^ (-(kParam h s ε : ℤ)) < ε * rStar d h / 8 := by
  have hsq : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  rw [rStar_def]
  have hmul := mul_lt_mul_of_pos_left (pow_neg_kParam_lt hh hs hε) hsq
  nlinarith [show Real.sqrt (d : ℝ) * (ε / (16 * (h : ℝ))) =
    ε * (Real.sqrt (d : ℝ) / (2 * (h : ℝ))) / 8 by ring]

/-- Combined specification for `kParam h s ε` giving `√d`-free and `rStar` forms of `(603)`
and `(607)`. -/
theorem kParam_spec {d h s : ℕ} {ε : ℝ} (hd : 0 < d) (hh : 0 < h) (hs : 2 ≤ s)
    (hε : 0 < ε) :
    (s : ℝ) ^ (1 - (kParam h s ε : ℤ)) ≤ (1 + ε) / (2 * (h : ℝ)) ∧
      (s : ℝ) ^ (-(kParam h s ε : ℤ)) < ε / (16 * (h : ℝ)) ∧
      Real.sqrt (d : ℝ) * (s : ℝ) ^ (1 - (kParam h s ε : ℤ)) ≤ (1 + ε) * rStar d h ∧
      Real.sqrt (d : ℝ) * (s : ℝ) ^ (-(kParam h s ε : ℤ)) < ε * rStar d h / 8 :=
  ⟨pow_one_sub_kParam_le hh hs hε, pow_neg_kParam_lt hh hs hε,
    sqrt_mul_pow_one_sub_kParam_le d hh hs hε, sqrt_mul_pow_neg_kParam_lt hd hh hs hε⟩

/-- For `0 < h`, `2 ≤ s`, and `0 < ε < 1`, we always have `2 ≤ kParam h s ε`. -/
theorem two_le_kParam {h s : ℕ} {ε : ℝ} (hh : 0 < h) (hs : 2 ≤ s) (hε0 : 0 < ε)
    (hε1 : ε < 1) : 2 ≤ kParam h s ε := by
  have hcond := kParam_cond hh hs hε0
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  by_contra hlt
  have hcases : kParam h s ε = 0 ∨ kParam h s ε = 1 := by omega
  rcases hcases with hk0 | hk1
  · have h2 := hcond.2
    rw [hk0, Nat.cast_zero, neg_zero, zpow_zero] at h2
    have hrhs : ε / (16 * (h : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  · have h1 := hcond.1
    rw [hk1, Nat.cast_one, sub_self, zpow_zero] at h1
    have hrhs : (1 + ε) / (2 * (h : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith

/-- Monotonicity: `s ↦ kParam h s ε` is non-increasing for `2 ≤ s₁ ≤ s₂`. -/
theorem kParam_anti {h s₁ s₂ : ℕ} {ε : ℝ} (hh : 0 < h) (hs₁ : 2 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (hε0 : 0 < ε) (hε1 : ε < 1) : kParam h s₂ ε ≤ kParam h s₁ ε := by
  have hk2 : 2 ≤ kParam h s₁ ε := two_le_kParam hh hs₁ hε0 hε1
  have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hs₁
  have hs₁₂_real : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₁₂
  refine kParam_le_of_cond hh (hs₁.trans hs₁₂) hε0 ⟨?_, ?_⟩
  · have hexp : 1 - (kParam h s₁ ε : ℤ) = -((kParam h s₁ ε - 1 : ℕ) : ℤ) := by omega
    have hpow := pow_le_pow_left₀ hs₁_pos.le hs₁₂_real (kParam h s₁ ε - 1)
    rw [hexp, zpow_neg, zpow_natCast]
    exact (inv_anti₀ (by positivity) hpow).trans (by
      simpa [hexp, zpow_neg, zpow_natCast] using pow_one_sub_kParam_le hh hs₁ hε0)
  · have hpow := pow_le_pow_left₀ hs₁_pos.le hs₁₂_real (kParam h s₁ ε)
    rw [zpow_neg, zpow_natCast]
    exact (inv_anti₀ (by positivity) hpow).trans_lt (by
      simpa [zpow_neg, zpow_natCast] using pow_neg_kParam_lt hh hs₁ hε0)

/-- Upper bound on `s^{k_s - 1}` from minimality of `kParam h s ε`. -/
theorem pow_kParam_sub_one_le {h s : ℕ} {ε : ℝ} (hh : 0 < h) (hs : 2 ≤ s) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    (s : ℝ) ^ (kParam h s ε - 1) ≤
      max (2 * (s : ℝ) * (h : ℝ) / (1 + ε)) (16 * (h : ℝ) / ε) := by
  have hk2 : 2 ≤ kParam h s ε := two_le_kParam hh hs hε0 hε1
  have hnot := not_kParamCond_of_lt (by omega : kParam h s ε - 1 < kParam h s ε)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hs
  have hpow_pos : (0 : ℝ) < (s : ℝ) ^ (kParam h s ε - 1) := by positivity
  rw [kParamCond_iff, not_and_or, not_le, not_lt] at hnot
  rcases hnot with h1 | h2
  · refine le_trans ?_ (le_max_left _ _)
    have hexp : 1 - ((kParam h s ε - 1 : ℕ) : ℤ) = 1 + -((kParam h s ε - 1 : ℕ) : ℤ) := by
      omega
    rw [hexp, zpow_add₀ hs_pos.ne', zpow_one, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
      lt_div_iff₀ hpow_pos, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * h)]
      at h1
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ε)]
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, le_div_iff₀ hpow_pos, div_mul_eq_mul_div,
      div_le_one (by positivity)] at h2
    rw [le_div_iff₀ hε0]
    linarith

/-- Upper bound `s^{k_s} ≤ max (2 s^2 h / (1 + ε), 16 s h / ε)`. -/
theorem pow_kParam_le {h s : ℕ} {ε : ℝ} (hh : 0 < h) (hs : 2 ≤ s) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    (s : ℝ) ^ kParam h s ε ≤
      max (2 * (s : ℝ) ^ 2 * (h : ℝ) / (1 + ε)) (16 * (s : ℝ) * (h : ℝ) / ε) := by
  have hk2 : 2 ≤ kParam h s ε := two_le_kParam hh hs hε0 hε1
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
  have hsub := mul_le_mul_of_nonneg_left (pow_kParam_sub_one_le hh hs hε0 hε1) hs0
  have hpow : (s : ℝ) * (s : ℝ) ^ (kParam h s ε - 1) = (s : ℝ) ^ kParam h s ε := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hpow, mul_max_of_nonneg _ _ hs0] at hsub
  refine hsub.trans_eq ?_
  congr 1 <;> ring

/-- For `s = 2` and `0 < ε < 1`, we have `2^{k_2 - 1} ≤ 16 h / ε`. -/
theorem two_pow_kParam_sub_one_le {h : ℕ} {ε : ℝ} (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (2 : ℝ) ^ (kParam h 2 ε - 1) ≤ 16 * (h : ℝ) / ε := by
  refine (pow_kParam_sub_one_le (s := 2) hh le_rfl hε0 hε1).trans (max_le ?_ le_rfl)
  have h1 : 2 * ((2 : ℕ) : ℝ) * (h : ℝ) / (1 + ε) ≤ 4 * (h : ℝ) := by
    norm_num; rw [div_le_iff₀ (by linarith)]; nlinarith
  have h2 : 4 * (h : ℝ) ≤ 16 * (h : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
  exact h1.trans h2

/-- Explicit logarithmic upper bound `k_2 ≤ 1 + log(16 h / ε) / log 2`. -/
theorem kParam_two_le_log {h : ℕ} {ε : ℝ} (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (kParam h 2 ε : ℝ) ≤ 1 + Real.log (16 * (h : ℝ) / ε) / Real.log 2 := by
  have hk2 : 2 ≤ kParam h 2 ε := two_le_kParam hh le_rfl hε0 hε1
  have hlog : Real.log ((2 : ℝ) ^ (kParam h 2 ε - 1)) ≤ Real.log (16 * (h : ℝ) / ε) :=
    Real.log_le_log (by positivity) (two_pow_kParam_sub_one_le hh hε0 hε1)
  rw [Real.log_pow] at hlog
  have hdiv : ((kParam h 2 ε - 1 : ℕ) : ℝ) ≤ Real.log (16 * (h : ℝ) / ε) / Real.log 2 :=
    (le_div_iff₀ (Real.log_pos one_lt_two)).mpr hlog
  have hcast : ((kParam h 2 ε - 1 : ℕ) : ℝ) = (kParam h 2 ε : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  linarith

/-- When `M(h) = o(h / log h)`, we have `k_2(h) M(h) / h → 0` as `h → ∞`. -/
theorem tendsto_kParam_two_mul_div_atTop {M : ℕ → ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hM : IsLittleOHDivLog M) :
    Tendsto (fun h : ℕ ↦ (kParam h 2 ε : ℝ) * (M h : ℝ) / (h : ℝ)) atTop (nhds 0) := by
  have hdiv : Tendsto (fun h : ℕ ↦ (M h : ℝ) / (h : ℝ)) atTop (nhds 0) :=
    tendsto_div_of_isLittleOHDivLog hM
  have hM_lim : Tendsto (fun h : ℕ ↦ (M h : ℝ) * Real.log (h : ℝ) / (h : ℝ)) atTop (nhds 0) :=
    (isLittleOHDivLog_def M).mp hM
  let c₁ : ℝ := 1 + Real.log (16 / ε) / Real.log 2
  let c₂ : ℝ := 1 / Real.log 2
  have hupper : Tendsto (fun h : ℕ ↦
      c₁ * ((M h : ℝ) / (h : ℝ)) + c₂ * ((M h : ℝ) * Real.log (h : ℝ) / (h : ℝ)))
      atTop (nhds 0) := by
    simpa [mul_zero, add_zero] using
      (tendsto_const_nhds.mul hdiv).add (tendsto_const_nhds.mul hM_lim)
  have hbd : ∀ᶠ h : ℕ in atTop,
      0 ≤ (kParam h 2 ε : ℝ) * (M h : ℝ) / (h : ℝ) ∧
        (kParam h 2 ε : ℝ) * (M h : ℝ) / (h : ℝ) ≤
          c₁ * ((M h : ℝ) / (h : ℝ)) + c₂ * ((M h : ℝ) * Real.log (h : ℝ) / (h : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with h hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hlog := kParam_two_le_log hh hε0 hε1
    have hsplit : Real.log (16 * (h : ℝ) / ε) = Real.log (16 / ε) + Real.log (h : ℝ) := by
      rw [show 16 * (h : ℝ) / ε = (16 / ε) * (h : ℝ) by ring]
      exact Real.log_mul (by positivity) hh_pos.ne'
    rw [hsplit, add_div] at hlog
    refine ⟨by positivity, ?_⟩
    calc
      (kParam h 2 ε : ℝ) * (M h : ℝ) / (h : ℝ)
          = (kParam h 2 ε : ℝ) * ((M h : ℝ) / (h : ℝ)) := by ring
      _ ≤ (1 + (Real.log (16 / ε) / Real.log 2 + Real.log (h : ℝ) / Real.log 2)) *
            ((M h : ℝ) / (h : ℝ)) := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = c₁ * ((M h : ℝ) / (h : ℝ)) + c₂ * ((M h : ℝ) * Real.log (h : ℝ) / (h : ℝ)) := by
            simp only [c₁, c₂]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hbd.mono fun _ hx ↦ hx.1) (hbd.mono fun _ hx ↦ hx.2)

/-- In particular, `k_2(h) / h → 0` as `h → ∞`. -/
theorem tendsto_kParam_two_div_atTop {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun h : ℕ ↦ (kParam h 2 ε : ℝ) / (h : ℝ)) atTop (nhds 0) := by
  simpa using tendsto_kParam_two_mul_div_atTop hε0 hε1 (isLittleOHDivLog_const 1)

/-- Prefix length `m' = d · k_2 · M(h)` used to choose the pigeonhole branching factor `s(T)`. -/
noncomputable def mPrime (d h : ℕ) (M : ℕ → ℕ) (ε : ℝ) : ℕ :=
  d * kParam h 2 ε * M h

/-- Definitional unfolding of `mPrime`. -/
theorem mPrime_def (d h : ℕ) (M : ℕ → ℕ) (ε : ℝ) :
    mPrime d h M ε = d * kParam h 2 ε * M h := by rfl

/-- Pigeonhole lemma: among the first `m'` branching factors `s_1, ..., s_{m'}`, some integer
`s ∈ {2, ..., M(h)}` appears at least `d · k_2` times. -/
theorem exists_pigeonhole_branch {d h : ℕ} {M : ℕ → ℕ} {ε : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hM : 2 ≤ M h) (hm : mPrime d h M ε ≤ h)
    {c : Fin h → ℕ+} (hc : isBalancedMTreeVec (M h) c) :
    ∃ s : ℕ, 2 ≤ s ∧ s ≤ M h ∧
      d * kParam h 2 ε ≤
        (Finset.univ.filter fun i : Fin (mPrime d h M ε) ↦
          (c ⟨i.1, by omega⟩ : ℕ) = s).card := by
  let f : Fin (mPrime d h M ε) → ℕ := fun i ↦ (c ⟨i.1, by omega⟩ : ℕ)
  let T : Finset ℕ := Finset.Icc 2 (M h)
  have hmaps : Set.MapsTo f (↑(Finset.univ : Finset (Fin (mPrime d h M ε)))) ↑T := fun i _ ↦ by
    simpa [T, f] using (isBalancedMTreeVec_iff (M h) c).mp hc ⟨i.1, by omega⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_fin] at hsum
  by_contra hnone
  push Not at hnone
  have hle_sum : ∑ s ∈ T,
      (Finset.univ.filter fun i : Fin (mPrime d h M ε) ↦ f i = s).card ≤
        T.card * (d * kParam h 2 ε) := by
    calc
      ∑ s ∈ T, (Finset.univ.filter fun i : Fin (mPrime d h M ε) ↦ f i = s).card
          ≤ ∑ _s ∈ T, d * kParam h 2 ε := Finset.sum_le_sum fun s hs ↦ by
            rw [Finset.mem_Icc] at hs
            exact (hnone s hs.1 hs.2).le
      _ = T.card * (d * kParam h 2 ε) := by simp
  have hT_lt : T.card < M h := by simp only [T, Nat.card_Icc]; omega
  have hdk_pos : 0 < d * kParam h 2 ε :=
    Nat.mul_pos hd (by have := two_le_kParam hh le_rfl hε0 hε1; omega)
  have hmul_lt : T.card * (d * kParam h 2 ε) < M h * (d * kParam h 2 ε) :=
    Nat.mul_lt_mul_of_pos_right hT_lt hdk_pos
  have hm_eq : M h * (d * kParam h 2 ε) = mPrime d h M ε := by rw [mPrime_def]; ring
  omega

/-- Chosen pigeonhole branching factor `s(T) ∈ {2, ..., M(h)}` appearing at least `d · k_2` times
in the first `m'` layers of `c`. -/
noncomputable def chosenBranch (d h : ℕ) (M : ℕ → ℕ) (ε : ℝ) (c : Fin h → ℕ+) : ℕ :=
  @dite ℕ
    (0 < d ∧ 0 < h ∧ 0 < ε ∧ ε < 1 ∧ 2 ≤ M h ∧
      mPrime d h M ε ≤ h ∧ isBalancedMTreeVec (M h) c)
    (Classical.propDecidable _)
    (fun H ↦ Classical.choose (exists_pigeonhole_branch H.1 H.2.1 H.2.2.1 H.2.2.2.1
      H.2.2.2.2.1 H.2.2.2.2.2.1 H.2.2.2.2.2.2))
    (fun _ ↦ 2)

/-- Definitional unfolding of `chosenBranch`. -/
theorem chosenBranch_def (d h : ℕ) (M : ℕ → ℕ) (ε : ℝ) (c : Fin h → ℕ+) :
    chosenBranch d h M ε c =
      @dite ℕ
        (0 < d ∧ 0 < h ∧ 0 < ε ∧ ε < 1 ∧ 2 ≤ M h ∧
          mPrime d h M ε ≤ h ∧ isBalancedMTreeVec (M h) c)
        (Classical.propDecidable _)
        (fun H ↦ Classical.choose (exists_pigeonhole_branch H.1 H.2.1 H.2.2.1 H.2.2.2.1
          H.2.2.2.2.1 H.2.2.2.2.2.1 H.2.2.2.2.2.2))
        (fun _ ↦ 2) := by rfl

private theorem levelCard_eq_prod_fin {h : ℕ} (c : Fin h → ℕ+) {m : ℕ} (hm : m ≤ h) :
    levelCard h c m = ∏ i : Fin m, (c ⟨i.1, by omega⟩ : ℕ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : k < h := Nat.lt_of_succ_le hm
    rw [levelCard_succ_of_lt hk, ih hk.le, Fin.prod_univ_castSucc]
    rfl

/-- Full specification of `chosenBranch`: `2 ≤ s ≤ M(h)` and `s^{k_s d} ∣ |V_i|` for every
`m' ≤ i ≤ h`. -/
theorem chosenBranch_spec {d h : ℕ} {M : ℕ → ℕ} {ε : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hM : 2 ≤ M h) (hm : mPrime d h M ε ≤ h)
    {c : Fin h → ℕ+} (hc : isBalancedMTreeVec (M h) c) :
    2 ≤ chosenBranch d h M ε c ∧ chosenBranch d h M ε c ≤ M h ∧
      (∀ i : ℕ, mPrime d h M ε ≤ i → i ≤ h →
        chosenBranch d h M ε c ^ (kParam h (chosenBranch d h M ε c) ε * d) ∣
          levelCard h c i) := by
  classical
  have H : 0 < d ∧ 0 < h ∧ 0 < ε ∧ ε < 1 ∧ 2 ≤ M h ∧
      mPrime d h M ε ≤ h ∧ isBalancedMTreeVec (M h) c := ⟨hd, hh, hε0, hε1, hM, hm, hc⟩
  have hspec : ∃ s : ℕ, _ := exists_pigeonhole_branch H.1 H.2.1 H.2.2.1 H.2.2.2.1
    H.2.2.2.2.1 H.2.2.2.2.2.1 H.2.2.2.2.2.2
  have hcb : chosenBranch d h M ε c = Classical.choose hspec := by
    rw [chosenBranch_def, dite_eq_left_of_eq_true (eq_true H)]
  have hcs := Classical.choose_spec hspec
  rw [← hcb] at hcs
  rcases hcs with ⟨hs2, hsM, hcnt⟩
  refine ⟨hs2, hsM, fun i him hih ↦ ?_⟩
  let A : Finset (Fin (mPrime d h M ε)) :=
    Finset.univ.filter fun j : Fin (mPrime d h M ε) ↦
      (c ⟨j.1, by omega⟩ : ℕ) = chosenBranch d h M ε c
  have hpow_dvd_A : chosenBranch d h M ε c ^ (kParam h (chosenBranch d h M ε c) ε * d) ∣
      chosenBranch d h M ε c ^ A.card := by
    refine pow_dvd_pow _ ?_
    calc
      kParam h (chosenBranch d h M ε c) ε * d = d * kParam h (chosenBranch d h M ε c) ε :=
        mul_comm _ _
      _ ≤ d * kParam h 2 ε := Nat.mul_le_mul_left d (kParam_anti hh le_rfl hs2 hε0 hε1)
      _ ≤ A.card := hcnt
  have hA_eq : chosenBranch d h M ε c ^ A.card = ∏ j ∈ A, (c ⟨j.1, by omega⟩ : ℕ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj ↦ ((Finset.mem_filter.mp hj).2).symm
  have hA_dvd_m : (∏ j ∈ A, (c ⟨j.1, by omega⟩ : ℕ)) ∣ levelCard h c (mPrime d h M ε) := by
    rw [levelCard_eq_prod_fin c hm]
    exact Finset.prod_dvd_prod_of_subset A Finset.univ (fun j ↦ (c ⟨j.1, by omega⟩ : ℕ))
      (Finset.subset_univ A)
  exact (hpow_dvd_A.trans (hA_eq ▸ hA_dvd_m)).trans (levelCard_dvd_levelCard him hih)

end Parameters

/-! ### 2. s-Adic Grid Cubes and Tessellation Boundaries -/

section GridCubes

/-- An `s`-adic grid cube in `\mathcal{S}_ℓ` indexed by coordinates `Fin d → Fin (s ^ ℓ)`. -/
@[ext]
structure GridCube (d s ℓ : ℕ) where
  /-- Integer grid coordinate in `{0, ..., s^ℓ - 1}` for each axis `Fin d`. -/
  coord : Fin d → Fin (s ^ ℓ)
  deriving DecidableEq

/-- Canonical equivalence between `GridCube d s ℓ` and `Fin d → Fin (s ^ ℓ)`. -/
def GridCube.equivFun (d s ℓ : ℕ) : GridCube d s ℓ ≃ (Fin d → Fin (s ^ ℓ)) where
  toFun := GridCube.coord
  invFun := GridCube.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `GridCube.equivFun`. -/
theorem GridCube.equivFun_def (d s ℓ : ℕ) :
    GridCube.equivFun d s ℓ = ⟨GridCube.coord, GridCube.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by
  rfl

instance GridCube.instFintype (d s ℓ : ℕ) : Fintype (GridCube d s ℓ) :=
  Fintype.ofEquiv (Fin d → Fin (s ^ ℓ)) (GridCube.equivFun d s ℓ).symm

/-- Total number of cubes in `\mathcal{S}_ℓ`: `|GridCube d s ℓ| = s^{ℓ d}`. -/
@[simp]
theorem card_gridCube (d s ℓ : ℕ) : Fintype.card (GridCube d s ℓ) = s ^ (ℓ * d) := by
  rw [Fintype.card_congr (GridCube.equivFun d s ℓ), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul]

/-- Closed axis-parallel box in `EuclideanSpace ℝ (Fin d)` associated to
`q : GridCube d s ℓ`. -/
def GridCube.box {d s ℓ : ℕ} (q : GridCube d s ℓ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc ((q.coord i : ℝ) / (s : ℝ) ^ ℓ)
    (((q.coord i : ℝ) + 1) / (s : ℝ) ^ ℓ)}

/-- Definitional unfolding of `GridCube.box`. -/
theorem GridCube.box_def {d s ℓ : ℕ} (q : GridCube d s ℓ) :
    q.box = {x | ∀ i : Fin d, x i ∈ Set.Icc ((q.coord i : ℝ) / (s : ℝ) ^ ℓ)
      (((q.coord i : ℝ) + 1) / (s : ℝ) ^ ℓ)} := by rfl

/-- Membership characterization for `q.box`. -/
theorem GridCube.mem_box_iff {d s ℓ : ℕ} (q : GridCube d s ℓ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ q.box ↔ ∀ i : Fin d, (q.coord i : ℝ) / (s : ℝ) ^ ℓ ≤ x i ∧
      x i ≤ ((q.coord i : ℝ) + 1) / (s : ℝ) ^ ℓ := by
  rw [box_def]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]

/-- At level `0`, every cube in `GridCube d s 0` has `box` equal to `[0, 1]^d`. -/
theorem GridCube.box_zero_eq_unitCubeEucl {d s : ℕ} (q : GridCube d s 0) :
    q.box = unitCubeEucl d := by
  ext x
  rw [mem_box_iff, mem_unitCubeEucl_iff]
  refine forall_congr' fun i ↦ ?_
  have hlt : (q.coord i : ℕ) < s ^ 0 := (q.coord i).isLt
  have hpow : s ^ 0 = 1 := pow_zero s
  have h0 : (q.coord i : ℕ) = 0 := by omega
  simp [h0]

/-- Center `c(q)` of the grid cube `q : GridCube d s ℓ`. -/
noncomputable def GridCube.center {d s ℓ : ℕ} (q : GridCube d s ℓ) :
    EuclideanSpace ℝ (Fin d) :=
  toEucl fun i ↦ ((q.coord i : ℝ) + 1 / 2) / (s : ℝ) ^ ℓ

/-- Definitional unfolding of `GridCube.center`. -/
theorem GridCube.center_def {d s ℓ : ℕ} (q : GridCube d s ℓ) :
    q.center = toEucl fun i ↦ ((q.coord i : ℝ) + 1 / 2) / (s : ℝ) ^ ℓ := by rfl

/-- Coordinate evaluation of `q.center`. -/
@[simp]
theorem GridCube.center_apply {d s ℓ : ℕ} (q : GridCube d s ℓ) (i : Fin d) :
    q.center i = ((q.coord i : ℝ) + 1 / 2) / (s : ℝ) ^ ℓ := by
  rw [center_def, toEucl_apply]

/-- Finset of points of `X` lying in `q.box`. -/
noncomputable def GridCube.toFinset {d s ℓ : ℕ} (q : GridCube d s ℓ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) : Finset (EuclideanSpace ℝ (Fin d)) :=
  @Finset.filter _ (· ∈ q.box) (Classical.decPred _) X

/-- Definitional unfolding of `GridCube.toFinset`. -/
theorem GridCube.toFinset_def {d s ℓ : ℕ} (q : GridCube d s ℓ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    q.toFinset X = @Finset.filter _ (· ∈ q.box) (Classical.decPred _) X := by rfl

/-- Membership characterization for `q.toFinset X`. -/
@[simp]
theorem GridCube.mem_toFinset_iff {d s ℓ : ℕ} (q : GridCube d s ℓ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ q.toFinset X ↔ x ∈ X ∧ x ∈ q.box := by
  classical
  rw [toFinset_def, Finset.mem_filter]

/-- `q.toFinset X` is a subset of `X`. -/
theorem GridCube.toFinset_subset {d s ℓ : ℕ} (q : GridCube d s ℓ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) : q.toFinset X ⊆ X := by
  intro x hx
  exact (GridCube.mem_toFinset_iff q X x).mp hx |>.1

/-- Union of the topological frontiers of all cubes in `GridCube d s ℓ`. -/
def tessellationBoundary (d s ℓ : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ q : GridCube d s ℓ, frontier q.box

/-- Definitional unfolding of `tessellationBoundary`. -/
theorem tessellationBoundary_def (d s ℓ : ℕ) :
    tessellationBoundary d s ℓ = ⋃ q : GridCube d s ℓ, frontier q.box := by rfl

/-- Grid hyperplanes `{x | ∃ i m, x i = m / s^ℓ}` containing all cube frontiers. -/
def gridBoundary (d s ℓ : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ i : Fin d, ∃ m : ℕ, x i = (m : ℝ) / (s : ℝ) ^ ℓ}

/-- Definitional unfolding of `gridBoundary`. -/
theorem gridBoundary_def (d s ℓ : ℕ) :
    gridBoundary d s ℓ = {x | ∃ i : Fin d, ∃ m : ℕ, x i = (m : ℝ) / (s : ℝ) ^ ℓ} := by rfl

/-- Every cube `q.box` is contained in `[0, 1]^d`. -/
theorem GridCube.box_subset_unitCubeEucl {d s ℓ : ℕ} (hs : 0 < s) (q : GridCube d s ℓ) :
    q.box ⊆ unitCubeEucl d := by
  intro x hx
  rw [mem_box_iff] at hx
  rw [mem_unitCubeEucl_iff]
  intro i
  have hpow_pos : (0 : ℝ) < (s : ℝ) ^ ℓ := pow_pos (by exact_mod_cast hs) ℓ
  have hle_real : ((q.coord i : ℝ) + 1) ≤ (s : ℝ) ^ ℓ := by exact_mod_cast (q.coord i).isLt
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hpow_pos.le) (hx i).1,
    le_trans (hx i).2 ((div_le_one hpow_pos).mpr hle_real)⟩

/-- The center `q.center` lies in `q.box`. -/
theorem GridCube.box_center_mem {d s ℓ : ℕ} (q : GridCube d s ℓ) : q.center ∈ q.box := by
  rw [mem_box_iff]
  intro i
  rw [center_apply]
  exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),
    div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

/-- Every grid cube `q.box` is nonempty. -/
theorem GridCube.box_nonempty {d s ℓ : ℕ} (q : GridCube d s ℓ) : q.box.Nonempty :=
  ⟨q.center, q.box_center_mem⟩

/-- Every grid cube `q.box` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem GridCube.isClosed_box {d s ℓ : ℕ} (q : GridCube d s ℓ) : IsClosed q.box := by
  have heq : q.box = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      Set.Icc ((q.coord i : ℝ) / (s : ℝ) ^ ℓ) (((q.coord i : ℝ) + 1) / (s : ℝ) ^ ℓ) := by
    ext x; simp [box_def]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- Every grid cube `q.box` is Borel measurable. -/
theorem GridCube.measurableSet_box {d s ℓ : ℕ} (q : GridCube d s ℓ) : MeasurableSet q.box :=
  q.isClosed_box.measurableSet

/-- Every point of `[0, 1]^d` belongs to `q.box` for at least one `q : GridCube d s ℓ`. -/
theorem exists_mem_box_of_mem_unitCube {d s ℓ : ℕ} (hs : 0 < s)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCubeEucl d) :
    ∃ q : GridCube d s ℓ, x ∈ q.box := by
  rw [mem_unitCubeEucl_iff] at hx
  have hpow_pos : 0 < s ^ ℓ := pow_pos hs ℓ
  have hpow_real_pos : (0 : ℝ) < (s : ℝ) ^ ℓ := by exact_mod_cast hpow_pos
  let c : Fin d → Fin (s ^ ℓ) := fun i ↦ ⟨min ⌊x i * (s : ℝ) ^ ℓ⌋₊ (s ^ ℓ - 1), by omega⟩
  refine ⟨⟨c⟩, ?_⟩
  rw [GridCube.mem_box_iff]
  intro i
  have hxi := hx i
  have hprod_nonneg : 0 ≤ x i * (s : ℝ) ^ ℓ := mul_nonneg hxi.1 hpow_real_pos.le
  have hprod_le : x i * (s : ℝ) ^ ℓ ≤ (s : ℝ) ^ ℓ := mul_le_of_le_one_left hpow_real_pos.le hxi.2
  by_cases hlt : x i * (s : ℝ) ^ ℓ < (s : ℝ) ^ ℓ
  · have hfl_lt : ⌊x i * (s : ℝ) ^ ℓ⌋₊ < s ^ ℓ := by
      rw [Nat.floor_lt hprod_nonneg]; exact_mod_cast hlt
    have hmin : (c i : ℕ) = ⌊x i * (s : ℝ) ^ ℓ⌋₊ := Nat.min_eq_left (by omega)
    rw [hmin, div_le_iff₀ hpow_real_pos, le_div_iff₀ hpow_real_pos]
    exact ⟨Nat.floor_le hprod_nonneg, (Nat.lt_floor_add_one _).le⟩
  · have heq : x i * (s : ℝ) ^ ℓ = (s : ℝ) ^ ℓ := le_antisymm hprod_le (not_lt.mp hlt)
    have hfl_eq : ⌊x i * (s : ℝ) ^ ℓ⌋₊ = s ^ ℓ := by
      rw [heq]; exact_mod_cast Nat.floor_natCast (s ^ ℓ)
    have hmin : (c i : ℕ) = s ^ ℓ - 1 := by
      simp only [c, hfl_eq]; exact Nat.min_eq_right (by omega)
    rw [hmin, div_le_iff₀ hpow_real_pos, le_div_iff₀ hpow_real_pos, heq]
    have hcast1 : ((s ^ ℓ - 1 : ℕ) : ℝ) = (s : ℝ) ^ ℓ - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    rw [hcast1]
    constructor <;> linarith

private theorem dist_le_sqrt_mul_of_coord_abs_le {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    {c : ℝ} (hc : 0 ≤ c) (hxy : ∀ i : Fin d, |x i - y i| ≤ c) :
    dist x y ≤ Real.sqrt (d : ℝ) * c := by
  have hsq : dist x y ^ 2 ≤ (Real.sqrt (d : ℝ) * c) ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ∑ i : Fin d, dist (x.ofLp i) (y.ofLp i) ^ 2 ≤ ∑ _i : Fin d, c ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Real.dist_eq]
          exact sq_le_sq' (by linarith [abs_nonneg (x i - y i), hxy i]) (hxy i)
      _ = (d : ℝ) * c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Any two points of `q.box` are at distance at most `√d / s^ℓ`. -/
theorem GridCube.dist_le_of_mem_box {d s ℓ : ℕ} {q : GridCube d s ℓ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ q.box) (hy : y ∈ q.box) :
    dist x y ≤ Real.sqrt (d : ℝ) / (s : ℝ) ^ ℓ := by
  rw [mem_box_iff] at hx hy
  have hcoord : ∀ i : Fin d, |x i - y i| ≤ 1 / (s : ℝ) ^ ℓ := fun i ↦ by
    rw [abs_le]
    have hxi := hx i
    have hyi := hy i
    have hdiff : ((q.coord i : ℝ) + 1) / (s : ℝ) ^ ℓ - (q.coord i : ℝ) / (s : ℝ) ^ ℓ =
        1 / (s : ℝ) ^ ℓ := by ring
    constructor <;> linarith
  simpa [div_eq_mul_inv] using dist_le_sqrt_mul_of_coord_abs_le (by positivity) hcoord

/-- Every point of `q.box` is within distance `√d / (2 s^ℓ)` of `q.center`. -/
theorem GridCube.dist_center_le_of_mem_box {d s ℓ : ℕ} {q : GridCube d s ℓ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ q.box) :
    dist x q.center ≤ Real.sqrt (d : ℝ) / (2 * (s : ℝ) ^ ℓ) := by
  rw [mem_box_iff] at hx
  have hcoord : ∀ i : Fin d, |x i - q.center i| ≤ 1 / (2 * (s : ℝ) ^ ℓ) := fun i ↦ by
    rw [abs_le, center_apply]
    have hxi := hx i
    have hlo : (q.coord i : ℝ) / (s : ℝ) ^ ℓ - ((q.coord i : ℝ) + 1 / 2) / (s : ℝ) ^ ℓ =
        -(1 / (2 * (s : ℝ) ^ ℓ)) := by ring
    have hhi : ((q.coord i : ℝ) + 1) / (s : ℝ) ^ ℓ - ((q.coord i : ℝ) + 1 / 2) / (s : ℝ) ^ ℓ =
        1 / (2 * (s : ℝ) ^ ℓ) := by ring
    constructor <;> linarith
  simpa [div_eq_mul_inv] using dist_le_sqrt_mul_of_coord_abs_le (by positivity) hcoord

/-- The topological frontier of `q.box` lies inside `gridBoundary d s ℓ`. -/
theorem GridCube.frontier_box_subset_gridBoundary {d s ℓ : ℕ} (q : GridCube d s ℓ) :
    frontier q.box ⊆ gridBoundary d s ℓ := by
  intro x hx
  have hx_mem : x ∈ q.box := by have hcl := hx.1; rwa [q.isClosed_box.closure_eq] at hcl
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹'
      Set.Ioo ((q.coord i : ℝ) / (s : ℝ) ^ ℓ) (((q.coord i : ℝ) + 1) / (s : ℝ) ^ ℓ)
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
  have hU_sub : U ⊆ q.box := fun y hy ↦ (mem_box_iff q y).mpr fun i ↦
    let hyi := (Set.mem_iInter.mp hy i : y i ∈ Set.Ioo _ _)
    ⟨hyi.1.le, hyi.2.le⟩
  have hx_not_U : x ∉ U := fun hxU ↦ hx.2 (interior_maximal hU_sub hU_open hxU)
  simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo, not_forall, not_and_or,
    not_lt] at hx_not_U
  rcases hx_not_U with ⟨i, hle | hge⟩
  · exact ⟨i, (q.coord i : ℕ), le_antisymm hle ((mem_box_iff q x).mp hx_mem i).1⟩
  · refine ⟨i, (q.coord i : ℕ) + 1, ?_⟩
    push_cast
    exact le_antisymm ((mem_box_iff q x).mp hx_mem i).2 hge

/-- `tessellationBoundary d s ℓ` is contained in `gridBoundary d s ℓ`. -/
theorem tessellationBoundary_subset_gridBoundary (d s ℓ : ℕ) :
    tessellationBoundary d s ℓ ⊆ gridBoundary d s ℓ :=
  Set.iUnion_subset fun q ↦ q.frontier_box_subset_gridBoundary

private theorem dist_update_eucl {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) :
    dist (toEucl (Function.update (fun j ↦ x j) i (x i + t))) x = |t| := by
  let y := toEucl (Function.update (fun j ↦ x j) i (x i + t))
  have hsq : dist y x ^ 2 = |t| ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2]
    have hterm : ∀ j : Fin d, dist (y.ofLp j) (x.ofLp j) ^ 2 =
        if j = i then |t| ^ 2 else 0 := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [y]
      · simp [y, hj]
    simp [hterm]
  exact pow_left_inj₀ dist_nonneg (abs_nonneg t) two_ne_zero |>.mp hsq

private theorem notMem_interior_box_of_eq_face {d s ℓ : ℕ} (q : GridCube d s ℓ)
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hface : ((q.coord i : ℝ) + 1) / (s : ℝ) ^ ℓ ≤ x i ∨
      x i ≤ (q.coord i : ℝ) / (s : ℝ) ^ ℓ) :
    x ∉ interior q.box := by
  intro hx_int
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  rcases hface with hhi | hlo
  · let y := toEucl (Function.update (fun j ↦ x j) i (x i + δ / 2))
    have hdist : dist y x < δ := by
      rw [dist_update_eucl, abs_of_pos (by linarith : 0 < δ / 2)]; linarith
    have hyi := ((GridCube.mem_box_iff q y).mp (hball hdist) i).2
    have hy_val : y i = x i + δ / 2 := by simp [y]
    linarith
  · let y := toEucl (Function.update (fun j ↦ x j) i (x i + -(δ / 2)))
    have hdist : dist y x < δ := by
      rw [dist_update_eucl, abs_neg, abs_of_pos (by linarith : 0 < δ / 2)]; linarith
    have hyi := ((GridCube.mem_box_iff q y).mp (hball hdist) i).1
    have hy_val : y i = x i + -(δ / 2) := by simp [y]
    linarith

/-- If a point lies in `q₁.box` and `q₂.box` and is not on `frontier q₁.box`, then `q₁ = q₂`. -/
theorem GridCube.eq_of_mem_box_of_notMem_frontier {d s ℓ : ℕ} {q₁ q₂ : GridCube d s ℓ}
    {x : EuclideanSpace ℝ (Fin d)} (hx₁ : x ∈ q₁.box) (hx₂ : x ∈ q₂.box)
    (hxf : x ∉ frontier q₁.box) : q₁ = q₂ := by
  by_contra hne
  have hcoord_ne : ∃ i : Fin d, q₁.coord i ≠ q₂.coord i := by
    by_contra heq; push Not at heq; exact hne (GridCube.ext (funext heq))
  rcases hcoord_ne with ⟨i, hi⟩
  have hpow_nonneg : (0 : ℝ) ≤ (s : ℝ) ^ ℓ := by positivity
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
  · have hsucc_real : (q₁.coord i : ℝ) + 1 ≤ (q₂.coord i : ℝ) := by exact_mod_cast hlt
    have hx₂_lo := ((GridCube.mem_box_iff q₂ x).mp hx₂ i).1
    have hbound := le_trans (div_le_div_of_nonneg_right hsucc_real hpow_nonneg) hx₂_lo
    exact hxf ⟨subset_closure hx₁, notMem_interior_box_of_eq_face q₁ i (Or.inl hbound)⟩
  · have hsucc_real : (q₂.coord i : ℝ) + 1 ≤ (q₁.coord i : ℝ) := by exact_mod_cast hgt
    have hx₂_hi := ((GridCube.mem_box_iff q₂ x).mp hx₂ i).2
    have hbound := le_trans hx₂_hi (div_le_div_of_nonneg_right hsucc_real hpow_nonneg)
    exact hxf ⟨subset_closure hx₁, notMem_interior_box_of_eq_face q₁ i (Or.inr hbound)⟩

/-- Every point of `[0, 1]^d \ tessellationBoundary d s ℓ` lies in a unique `q.box`. -/
theorem existsUnique_box_of_notMem_tessellationBoundary {d s ℓ : ℕ} (hs : 0 < s)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCubeEucl d)
    (hxb : x ∉ tessellationBoundary d s ℓ) :
    ∃! q : GridCube d s ℓ, x ∈ q.box := by
  obtain ⟨q, hq⟩ := exists_mem_box_of_mem_unitCube hs hx
  exact ⟨q, hq, fun p hp ↦ GridCube.eq_of_mem_box_of_notMem_frontier hp hq
    fun hfp ↦ hxb (Set.mem_iUnion.mpr ⟨p, hfp⟩)⟩

/-- If `(X : Set _) ∩ tessellationBoundary d s ℓ = ∅`, then the finsets `q.toFinset X` over
`q : GridCube d s ℓ` are pairwise disjoint. -/
theorem pairwiseDisjoint_toFinset_of_notMem_tessellationBoundary {d s ℓ : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hXb : (X : Set (EuclideanSpace ℝ (Fin d))) ∩ tessellationBoundary d s ℓ = ∅) :
    (↑(Finset.univ : Finset (GridCube d s ℓ)) : Set (GridCube d s ℓ)).PairwiseDisjoint
      (fun q ↦ q.toFinset X) := by
  intro q₁ _ q₂ _ hne
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [GridCube.mem_toFinset_iff] at hx₁ hx₂
  have hxf : x ∉ frontier q₁.box := fun hfp ↦ by
    have h_empty : x ∈ (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [← hXb]; exact ⟨hx₁.1, Set.mem_iUnion.mpr ⟨q₁, hfp⟩⟩
    exact h_empty
  exact hne (GridCube.eq_of_mem_box_of_notMem_frontier hx₁.2 hx₂.2 hxf)

/-- If `0 < s` and `X ⊆ [0, 1]^d`, the `biUnion` of `q.toFinset X` over all `q : GridCube d s ℓ`
equals `X`. -/
theorem biUnion_toFinset_eq_of_subset {d s ℓ : ℕ} (hs : 0 < s)
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCubeEucl d) :
    Finset.univ.biUnion (fun q : GridCube d s ℓ ↦ q.toFinset X) = X := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, GridCube.mem_toFinset_iff, true_and]
  refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
  obtain ⟨q, hq⟩ := exists_mem_box_of_mem_unitCube hs (hX hx)
  exact ⟨q, hx, hq⟩

end GridCubes

/-! ### 3. Central Subcube Family `σ_j(q)` -/

section SigmaCubes

/-- Divisibility `2 ∣ s^k - s` for every `s` and `k ≥ 1`, regardless of the parity of `s`. -/
theorem two_dvd_pow_sub_self (s : ℕ) {k : ℕ} (hk : 1 ≤ k) : 2 ∣ s ^ k - s := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have hs_le : s ≤ s ^ k := by
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp [Nat.zero_pow (by omega : 0 < k)]
    · calc
        s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ k := Nat.pow_le_pow_right hs0 hk
  have hmod : s ^ k % 2 = s % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
    · rw [h0, zero_pow (by omega : k ≠ 0), Nat.zero_mod]
    · rw [h1, one_pow, Nat.one_mod]
  omega

/-- Coordinate bound justifying the `Fin (s ^ j)` index of `sigmaCube`. -/
theorem sigmaCube_coord_lt {d s i j : ℕ} (hij : i < j) (q : GridCube d s i)
    (u : Fin d → Fin s) (r : Fin d) :
    (q.coord r : ℕ) * s ^ (j - i) + (s ^ (j - i) - s) / 2 + (u r).1 < s ^ j := by
  have hu : (u r).1 < s := (u r).isLt
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hu
  have hpow_le : s ≤ s ^ (j - i) := by
    calc
      s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ (j - i) := Nat.pow_le_pow_right hs (by omega)
  have hdiv : (s ^ (j - i) - s) / 2 ≤ s ^ (j - i) - s := Nat.div_le_self _ 2
  have hrem : (s ^ (j - i) - s) / 2 + (u r).1 < s ^ (j - i) := by omega
  have hq : (q.coord r : ℕ) + 1 ≤ s ^ i := (q.coord r).isLt
  calc
    (q.coord r : ℕ) * s ^ (j - i) + (s ^ (j - i) - s) / 2 + (u r).1
        < (q.coord r : ℕ) * s ^ (j - i) + s ^ (j - i) := by omega
    _ = ((q.coord r : ℕ) + 1) * s ^ (j - i) := by ring
    _ ≤ s ^ i * s ^ (j - i) := Nat.mul_le_mul_right _ hq
    _ = s ^ j := by rw [← pow_add, Nat.add_sub_of_le hij.le]

/-- Central subcube map `σ_j(q)` indexing the `s^d` subcubes of `q ∈ \mathcal{S}_i` at finer
depth `j > i` forming the central cube of side length `s^{1-j}` and center `c(q)`. -/
def sigmaCube {d s i j : ℕ} (hij : i < j) (q : GridCube d s i) (u : Fin d → Fin s) :
    GridCube d s j where
  coord r :=
    ⟨(q.coord r : ℕ) * s ^ (j - i) + (s ^ (j - i) - s) / 2 + (u r).1,
      sigmaCube_coord_lt hij q u r⟩

/-- Definitional unfolding of `sigmaCube`. -/
theorem sigmaCube_def {d s i j : ℕ} (hij : i < j) (q : GridCube d s i)
    (u : Fin d → Fin s) :
    sigmaCube hij q u =
      ⟨fun r ↦ ⟨(q.coord r : ℕ) * s ^ (j - i) + (s ^ (j - i) - s) / 2 + (u r).1,
        sigmaCube_coord_lt hij q u r⟩⟩ := by rfl

/-- Coordinate value of `sigmaCube hij q u`. -/
@[simp]
theorem sigmaCube_coord {d s i j : ℕ} (hij : i < j) (q : GridCube d s i)
    (u : Fin d → Fin s) (r : Fin d) :
    ((sigmaCube hij q u).coord r : ℕ) =
      (q.coord r : ℕ) * s ^ (j - i) + (s ^ (j - i) - s) / 2 + (u r).1 := by rfl

/-- Finite set `σ_j(q) ⊆ \mathcal{S}_j` of the `s^d` central subcubes of `q`. -/
def sigmaFinset {d s i j : ℕ} (hij : i < j) (q : GridCube d s i) :
    Finset (GridCube d s j) :=
  Finset.univ.image (sigmaCube hij q)

/-- Definitional unfolding of `sigmaFinset`. -/
theorem sigmaFinset_def {d s i j : ℕ} (hij : i < j) (q : GridCube d s i) :
    sigmaFinset hij q = Finset.univ.image (sigmaCube hij q) := by rfl

/-- Membership characterization for `sigmaFinset hij q`. -/
@[simp]
theorem mem_sigmaFinset_iff {d s i j : ℕ} (hij : i < j) (q : GridCube d s i)
    (p : GridCube d s j) :
    p ∈ sigmaFinset hij q ↔ ∃ u : Fin d → Fin s, sigmaCube hij q u = p := by
  rw [sigmaFinset_def, Finset.mem_image]; simp

/-- Joint injectivity of `(q, u) ↦ sigmaCube hij q u`. -/
theorem sigmaCube_injective {d s i j : ℕ} (hij : i < j) :
    Function.Injective (fun p : GridCube d s i × (Fin d → Fin s) ↦
      sigmaCube hij p.1 p.2) := by
  rintro ⟨q₁, u₁⟩ ⟨q₂, u₂⟩ h
  have hcoord : ∀ r : Fin d, (q₁.coord r : ℕ) = (q₂.coord r : ℕ) ∧ (u₁ r : ℕ) = (u₂ r : ℕ) := by
    intro r
    have hval := congrArg (fun x : GridCube d s j ↦ (x.coord r : ℕ)) h
    simp only [sigmaCube_coord] at hval
    have hu₁ : (u₁ r).1 < s := (u₁ r).isLt
    have hu₂ : (u₂ r).1 < s := (u₂ r).isLt
    have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hu₁
    have hpow_le : s ≤ s ^ (j - i) := by
      calc
        s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ (j - i) := Nat.pow_le_pow_right hs (by omega)
    have hdiv : (s ^ (j - i) - s) / 2 ≤ s ^ (j - i) - s := Nat.div_le_self _ 2
    have hrem₁ : (s ^ (j - i) - s) / 2 + (u₁ r).1 < s ^ (j - i) := by omega
    have hrem₂ : (s ^ (j - i) - s) / 2 + (u₂ r).1 < s ^ (j - i) := by omega
    have hdiv_eq :
        (((s ^ (j - i) - s) / 2 + (u₁ r).1) + (q₁.coord r : ℕ) * s ^ (j - i)) /
          s ^ (j - i) =
        (((s ^ (j - i) - s) / 2 + (u₂ r).1) + (q₂.coord r : ℕ) * s ^ (j - i)) /
          s ^ (j - i) := by
      congr 1; omega
    have hpow_pos : 0 < s ^ (j - i) := pow_pos hs _
    rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.add_mul_div_right _ _ hpow_pos,
      Nat.div_eq_of_lt hrem₁, Nat.div_eq_of_lt hrem₂, zero_add, zero_add] at hdiv_eq
    exact ⟨hdiv_eq, by rw [hdiv_eq] at hval; omega⟩
  ext1
  · exact GridCube.ext (funext fun r ↦ Fin.ext (hcoord r).1)
  · exact funext fun r ↦ Fin.ext (hcoord r).2

/-- For fixed `q`, `u ↦ sigmaCube hij q u` is injective. -/
theorem sigmaCube_injective_right {d s i j : ℕ} (hij : i < j) (q : GridCube d s i) :
    Function.Injective (sigmaCube hij q) := fun _ _ h ↦
  congrArg Prod.snd (@sigmaCube_injective d s i j hij ⟨q, _⟩ ⟨q, _⟩ h)

/-- `sigmaFinset hij q` has cardinality `s^d`. -/
@[simp]
theorem sigmaFinset_card {d s i j : ℕ} (hij : i < j) (q : GridCube d s i) :
    (sigmaFinset hij q).card = s ^ d := by
  rw [sigmaFinset_def, Finset.card_image_of_injective _ (sigmaCube_injective_right hij q),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Distinct cubes `q₁ ≠ q₂` in `\mathcal{S}_i` have disjoint families `σ_j(q₁)` and `σ_j(q₂)`. -/
theorem disjoint_sigmaFinset {d s i j : ℕ} (hij : i < j) {q₁ q₂ : GridCube d s i}
    (hq : q₁ ≠ q₂) : Disjoint (sigmaFinset hij q₁) (sigmaFinset hij q₂) := by
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  rw [mem_sigmaFinset_iff] at hp₁ hp₂
  rcases hp₁ with ⟨u₁, rfl⟩
  rcases hp₂ with ⟨u₂, heq⟩
  exact hq (congrArg Prod.fst (@sigmaCube_injective d s i j hij ⟨q₂, u₂⟩ ⟨q₁, u₁⟩ heq)).symm

/-- Every subcube in `σ_j(q)` is geometrically contained in `q.box`. -/
theorem sigmaCube_box_subset {d s i j : ℕ} (hij : i < j) (q : GridCube d s i)
    (u : Fin d → Fin s) : (sigmaCube hij q u).box ⊆ q.box := by
  intro x hx
  rw [GridCube.mem_box_iff] at hx ⊢
  intro r
  have hu : (u r).1 < s := (u r).isLt
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hu
  have hpow_le : s ≤ s ^ (j - i) := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ (j - i) := Nat.pow_le_pow_right hs (by omega)
  have hdiv : (s ^ (j - i) - s) / 2 ≤ s ^ (j - i) - s := Nat.div_le_self _ 2
  have hrem_lt : (s ^ (j - i) - s) / 2 + (u r).1 < s ^ (j - i) := by omega
  have hlo_nat : (q.coord r : ℕ) * s ^ (j - i) ≤ ((sigmaCube hij q u).coord r : ℕ) := by
    rw [sigmaCube_coord]; omega
  have hhi_nat : ((sigmaCube hij q u).coord r : ℕ) + 1 ≤
      ((q.coord r : ℕ) + 1) * s ^ (j - i) := by rw [sigmaCube_coord]; nlinarith
  have hpow_ji_pos : (0 : ℝ) < (s : ℝ) ^ (j - i) := pow_pos (by exact_mod_cast hs) _
  have hpow_j_eq : (s : ℝ) ^ j = (s : ℝ) ^ i * (s : ℝ) ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_of_le hij.le]
  have hxr := hx r
  have hlo_div : (q.coord r : ℝ) / (s : ℝ) ^ i ≤
      ((sigmaCube hij q u).coord r : ℝ) / (s : ℝ) ^ j := by
    rw [hpow_j_eq, ← mul_div_mul_right (q.coord r : ℝ) ((s : ℝ) ^ i) hpow_ji_pos.ne']
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlo_nat) (by positivity)
  have hhi_div : (((sigmaCube hij q u).coord r : ℝ) + 1) / (s : ℝ) ^ j ≤
      ((q.coord r : ℝ) + 1) / (s : ℝ) ^ i := by
    rw [hpow_j_eq, ← mul_div_mul_right ((q.coord r : ℝ) + 1) ((s : ℝ) ^ i) hpow_ji_pos.ne']
    exact div_le_div_of_nonneg_right (by exact_mod_cast hhi_nat) (by positivity)
  exact ⟨hlo_div.trans hxr.1, hxr.2.trans hhi_div⟩

private theorem cast_sub_div_two {s k : ℕ} (hs : 0 < s) (hk : 1 ≤ k) :
    (((s ^ k - s) / 2 : ℕ) : ℝ) = ((s : ℝ) ^ k - (s : ℝ)) / 2 := by
  have hs_le : s ≤ s ^ k := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ k := Nat.pow_le_pow_right hs hk
  have hnat : 2 * ((s ^ k - s) / 2) = s ^ k - s :=
    Nat.mul_div_cancel' (two_dvd_pow_sub_self s hk)
  have hreal : 2 * (((s ^ k - s) / 2 : ℕ) : ℝ) = (s : ℝ) ^ k - (s : ℝ) := by
    have hcast : ((s ^ k - s : ℕ) : ℝ) = (s : ℝ) ^ k - (s : ℝ) := by
      rw [Nat.cast_sub hs_le, Nat.cast_pow]
    rw [← hcast]
    exact_mod_cast hnat
  linarith

/-- Every point `z` in `(sigmaCube hij q u).box` lies within coordinate distance `s^{1-j} / 2`
of `q.center`. -/
theorem abs_sub_center_le_of_mem_sigmaCube {d s i j : ℕ} (hij : i < j) (q : GridCube d s i)
    (u : Fin d → Fin s) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (sigmaCube hij q u).box)
    (r : Fin d) :
    |z r - q.center r| ≤ (s : ℝ) ^ (1 - (j : ℤ)) / 2 := by
  rw [GridCube.mem_box_iff] at hz
  have hu : (u r).1 < s := (u r).isLt
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hu
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hpow_ji_pos : (0 : ℝ) < (s : ℝ) ^ (j - i) := pow_pos hs_pos _
  have hpow_j_pos : (0 : ℝ) < (s : ℝ) ^ j := pow_pos hs_pos _
  have hpow_j_eq : (s : ℝ) ^ j = (s : ℝ) ^ i * (s : ℝ) ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_of_le hij.le]
  have hcast := cast_sub_div_two hs (by omega : 1 ≤ j - i)
  have hz_r := hz r
  have hc_r : q.center r =
      ((q.coord r : ℝ) * (s : ℝ) ^ (j - i) + (s : ℝ) ^ (j - i) / 2) / (s : ℝ) ^ j := by
    rw [GridCube.center_apply, hpow_j_eq,
      ← mul_div_mul_right ((q.coord r : ℝ) + 1 / 2) ((s : ℝ) ^ i) hpow_ji_pos.ne']
    ring_nf
  have hcoord_real : ((sigmaCube hij q u).coord r : ℝ) =
      (q.coord r : ℝ) * (s : ℝ) ^ (j - i) + ((s : ℝ) ^ (j - i) - (s : ℝ)) / 2 +
        (u r : ℝ) := by
    rw [sigmaCube_coord]; push_cast; rw [hcast]
  have hlo : q.center r - (s : ℝ) / (2 * (s : ℝ) ^ j) ≤ z r := by
    have hu0 : (0 : ℝ) ≤ (u r : ℝ) := Nat.cast_nonneg _
    have hdiv := div_le_div_of_nonneg_right (show (q.coord r : ℝ) * (s : ℝ) ^ (j - i) +
      (s : ℝ) ^ (j - i) / 2 - (s : ℝ) / 2 ≤ ((sigmaCube hij q u).coord r : ℝ) by
        rw [hcoord_real]; linarith) hpow_j_pos.le
    rw [hc_r]
    linarith [hz_r.1, show ((q.coord r : ℝ) * (s : ℝ) ^ (j - i) + (s : ℝ) ^ (j - i) / 2 -
      (s : ℝ) / 2) / (s : ℝ) ^ j =
      ((q.coord r : ℝ) * (s : ℝ) ^ (j - i) + (s : ℝ) ^ (j - i) / 2) / (s : ℝ) ^ j -
        (s : ℝ) / (2 * (s : ℝ) ^ j) by ring]
  have hhi : z r ≤ q.center r + (s : ℝ) / (2 * (s : ℝ) ^ j) := by
    have hus : (u r : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hu
    have hdiv := div_le_div_of_nonneg_right (show ((sigmaCube hij q u).coord r : ℝ) + 1 ≤
      (q.coord r : ℝ) * (s : ℝ) ^ (j - i) + (s : ℝ) ^ (j - i) / 2 + (s : ℝ) / 2 by
        rw [hcoord_real]; linarith) hpow_j_pos.le
    rw [hc_r]
    linarith [hz_r.2, show ((q.coord r : ℝ) * (s : ℝ) ^ (j - i) + (s : ℝ) ^ (j - i) / 2 +
      (s : ℝ) / 2) / (s : ℝ) ^ j =
      ((q.coord r : ℝ) * (s : ℝ) ^ (j - i) + (s : ℝ) ^ (j - i) / 2) / (s : ℝ) ^ j +
        (s : ℝ) / (2 * (s : ℝ) ^ j) by ring]
  have hpow_eq : (s : ℝ) / (2 * (s : ℝ) ^ j) = (s : ℝ) ^ (1 - (j : ℤ)) / 2 := by
    rw [sub_eq_add_neg, zpow_add₀ hs_pos.ne', zpow_one, zpow_neg, zpow_natCast]; ring
  rw [← hpow_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Diameter bound on `σ_j(q)`: any two points in subcubes of `σ_j(q)` are at distance at most
`√d · s^{1-j}`. -/
theorem sigmaCube_diameter_bound {d s i j : ℕ} (hij : i < j) (q : GridCube d s i)
    (u₁ u₂ : Fin d → Fin s) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (sigmaCube hij q u₁).box) (hy : y ∈ (sigmaCube hij q u₂).box) :
    dist x y ≤ Real.sqrt (d : ℝ) * (s : ℝ) ^ (1 - (j : ℤ)) := by
  refine dist_le_sqrt_mul_of_coord_abs_le (by positivity) fun r ↦ ?_
  have hx_abs := abs_sub_center_le_of_mem_sigmaCube hij q u₁ hx r
  have hy_abs := abs_sub_center_le_of_mem_sigmaCube hij q u₂ hy r
  calc |x r - y r| = |(x r - q.center r) - (y r - q.center r)| := by ring_nf
    _ ≤ |x r - q.center r| + |y r - q.center r| := abs_sub _ _
    _ ≤ (s : ℝ) ^ (1 - (j : ℤ)) / 2 + (s : ℝ) ^ (1 - (j : ℤ)) / 2 := add_le_add hx_abs hy_abs
    _ = (s : ℝ) ^ (1 - (j : ℤ)) := add_halves _

/-- Exact center displacement between `sigmaCube hij q u` and `q`. -/
theorem sigmaCube_center_sub {d s i j : ℕ} (hij : i < j) (q : GridCube d s i)
    (u : Fin d → Fin s) (r : Fin d) :
    (sigmaCube hij q u).center r - q.center r =
      ((u r : ℝ) + 1 / 2 - (s : ℝ) / 2) / (s : ℝ) ^ j := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) (u r).isLt
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hpow_ji_pos : (0 : ℝ) < (s : ℝ) ^ (j - i) := pow_pos hs_pos _
  have hpow_j_eq : (s : ℝ) ^ j = (s : ℝ) ^ i * (s : ℝ) ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_of_le hij.le]
  have hcast := cast_sub_div_two hs (by omega : 1 ≤ j - i)
  rw [GridCube.center_apply, GridCube.center_apply, sigmaCube_coord]
  push_cast
  rw [hcast, hpow_j_eq]
  field_simp [hpow_ji_pos.ne', (pow_pos hs_pos i).ne']
  ring

/-- Existence of a central subcube `u : Fin d → Fin s` whose center is within distance
`√d · s^{-j} / 2` of `q.center`. -/
theorem exists_sigmaCube_center_dist_le {d s i j : ℕ} (hs : 0 < s) (hij : i < j)
    (q : GridCube d s i) :
    ∃ u : Fin d → Fin s,
      dist (sigmaCube hij q u).center q.center ≤
        Real.sqrt (d : ℝ) * (s : ℝ) ^ (-(j : ℤ)) / 2 := by
  let u : Fin d → Fin s := fun _ ↦ ⟨s / 2, Nat.div_lt_self hs (by omega)⟩
  refine ⟨u, ?_⟩
  have hle := dist_le_sqrt_mul_of_coord_abs_le (by positivity : 0 ≤ (s : ℝ) ^ (-(j : ℤ)) / 2)
    (x := (sigmaCube hij q u).center) (y := q.center) fun r ↦ ?_
  · simpa [mul_div_assoc] using hle
  · rw [sigmaCube_center_sub hij q u r]
    have hnat1 : 2 * (s / 2) ≤ s := by omega
    have hnat2 : s ≤ 2 * (s / 2) + 1 := by omega
    have hr1 : 2 * ((s / 2 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hnat1
    have hr2 : (s : ℝ) ≤ 2 * ((s / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat2
    have hu_val : (u r : ℝ) = ((s / 2 : ℕ) : ℝ) := rfl
    rw [hu_val]
    have hnum_abs : |((s / 2 : ℕ) : ℝ) + 1 / 2 - (s : ℝ) / 2| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hpow_j_pos : (0 : ℝ) ≤ (s : ℝ) ^ j := by positivity
    rw [abs_div, abs_of_nonneg hpow_j_pos, zpow_neg, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv]
    nlinarith [inv_nonneg.mpr hpow_j_pos]

end SigmaCubes

/-! ### 4. Enlarged Cubes `qHat` and Grid Expansion -/

section EnlargedCubes

/-- Enlarged copy `\hat{q}` obtained by scaling `q` about `c(q)` by factor `3` and intersecting
with `[0, 1]^d`. -/
noncomputable def enlargedBox {d s k : ℕ} (q : GridCube d s k) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ unitCubeEucl d | ∀ i : Fin d, |x i - q.center i| ≤ (3 / 2 : ℝ) / (s : ℝ) ^ k}

/-- Definitional unfolding of `enlargedBox`. -/
theorem enlargedBox_def {d s k : ℕ} (q : GridCube d s k) :
    enlargedBox q =
      {x ∈ unitCubeEucl d | ∀ i : Fin d, |x i - q.center i| ≤ (3 / 2 : ℝ) / (s : ℝ) ^ k} := by
  rfl

/-- Membership characterization for `enlargedBox q`. -/
theorem mem_enlargedBox_iff {d s k : ℕ} (q : GridCube d s k)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ enlargedBox q ↔
      x ∈ unitCubeEucl d ∧ ∀ i : Fin d, |x i - q.center i| ≤ (3 / 2 : ℝ) / (s : ℝ) ^ k := by
  rw [enlargedBox_def]; rfl

/-- Every cube adjacent to `q` in `ℓ_∞` grid coordinates is contained in `enlargedBox q`. -/
theorem box_subset_enlargedBox_of_adj {d s k : ℕ} (hs : 0 < s) {p q : GridCube d s k}
    (hadj : ∀ i : Fin d, Int.natAbs ((p.coord i : ℤ) - (q.coord i : ℤ)) ≤ 1) :
    p.box ⊆ enlargedBox q := by
  intro x hx
  rw [mem_enlargedBox_iff]
  refine ⟨p.box_subset_unitCubeEucl hs hx, fun i ↦ ?_⟩
  rw [GridCube.mem_box_iff] at hx
  have hxi := hx i
  have hadj_i := hadj i
  have hlo_real : (q.coord i : ℝ) - 1 ≤ (p.coord i : ℝ) := by
    have : (q.coord i : ℤ) - 1 ≤ (p.coord i : ℤ) := by omega
    exact_mod_cast this
  have hhi_real : (p.coord i : ℝ) ≤ (q.coord i : ℝ) + 1 := by
    have : (p.coord i : ℤ) ≤ (q.coord i : ℤ) + 1 := by omega
    exact_mod_cast this
  have hpow_nonneg : (0 : ℝ) ≤ (s : ℝ) ^ k := by positivity
  have hx_lo : ((q.coord i : ℝ) - 1) / (s : ℝ) ^ k ≤ x i :=
    (div_le_div_of_nonneg_right hlo_real hpow_nonneg).trans hxi.1
  have hx_hi : x i ≤ ((q.coord i : ℝ) + 2) / (s : ℝ) ^ k :=
    hxi.2.trans (div_le_div_of_nonneg_right (by linarith) hpow_nonneg)
  rw [GridCube.center_apply, abs_le]
  have heq_lo : ((q.coord i : ℝ) - 1) / (s : ℝ) ^ k - ((q.coord i : ℝ) + 1 / 2) / (s : ℝ) ^ k =
      -((3 / 2 : ℝ) / (s : ℝ) ^ k) := by ring
  have heq_hi : ((q.coord i : ℝ) + 2) / (s : ℝ) ^ k - ((q.coord i : ℝ) + 1 / 2) / (s : ℝ) ^ k =
      (3 / 2 : ℝ) / (s : ℝ) ^ k := by ring
  exact ⟨by linarith, by linarith⟩

/-- In particular, `q.box ⊆ enlargedBox q`. -/
theorem box_subset_enlargedBox {d s k : ℕ} (hs : 0 < s) (q : GridCube d s k) :
    q.box ⊆ enlargedBox q :=
  box_subset_enlargedBox_of_adj hs (fun _ ↦ by simp)

/-- The center `q.center` lies in `enlargedBox q` when `0 < s`. -/
theorem enlargedBox_nonempty {d s k : ℕ} (hs : 0 < s) (q : GridCube d s k) :
    q.center ∈ enlargedBox q :=
  box_subset_enlargedBox hs q q.box_center_mem

/-- Diameter bound: any two points in `enlargedBox q` are at distance at most `3 √d / s^k`. -/
theorem dist_le_of_mem_enlargedBox {d s k : ℕ} {q : GridCube d s k}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ enlargedBox q) (hy : y ∈ enlargedBox q) :
    dist x y ≤ 3 * Real.sqrt (d : ℝ) / (s : ℝ) ^ k := by
  rw [mem_enlargedBox_iff] at hx hy
  have hle := dist_le_sqrt_mul_of_coord_abs_le (by positivity : 0 ≤ (3 : ℝ) / (s : ℝ) ^ k)
    (x := x) (y := y) fun i ↦ by
      calc |x i - y i| = |(x i - q.center i) - (y i - q.center i)| := by ring_nf
        _ ≤ |x i - q.center i| + |y i - q.center i| := abs_sub _ _
        _ ≤ (3 / 2 : ℝ) / (s : ℝ) ^ k + (3 / 2 : ℝ) / (s : ℝ) ^ k :=
          add_le_add (hx.2 i) (hy.2 i)
        _ = 3 / (s : ℝ) ^ k := by ring
  simpa [mul_div_assoc, mul_comm (3 : ℝ)] using hle

private noncomputable def gridL1Dist {d s k : ℕ} (p q : GridCube d s k) : ℕ :=
  ∑ i : Fin d, Int.natAbs ((p.coord i : ℤ) - (q.coord i : ℤ))

/-- Grid-expansion lemma: for any nonempty proper subset `S` of `GridCube d s k`, there exist
`q ∈ S` and `p ∉ S` differing by at most `1` in every coordinate. -/
theorem exists_adj_cube_not_mem {d s k : ℕ} {S : Finset (GridCube d s k)}
    (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ) :
    ∃ q ∈ S, ∃ p ∉ S, ∀ i : Fin d, Int.natAbs ((p.coord i : ℤ) - (q.coord i : ℤ)) ≤ 1 := by
  have hSne_compl : (Finset.univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h; apply hSnu; rw [Finset.sdiff_eq_empty_iff_subset] at h
    exact Finset.Subset.antisymm (Finset.subset_univ S) h
  let P : Finset (GridCube d s k × GridCube d s k) := S ×ˢ (Finset.univ \ S)
  obtain ⟨⟨q, r⟩, hqr_mem, hqr_min⟩ :=
    Finset.exists_min_image P (fun x ↦ gridL1Dist x.1 x.2) (hSne.product hSne_compl)
  have hqS : q ∈ S := (Finset.mem_product.mp hqr_mem).1
  have hrS : r ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hqr_mem).2).2
  have hne : q ≠ r := fun heq ↦ hrS (heq ▸ hqS)
  have hcoord_ne : ∃ i₀ : Fin d, q.coord i₀ ≠ r.coord i₀ := by
    by_contra heq; push Not at heq; exact hne (GridCube.ext (funext heq))
  rcases hcoord_ne with ⟨i₀, hi₀⟩
  let newCoord : Fin (s ^ k) :=
    if hlt : (q.coord i₀ : ℕ) < (r.coord i₀ : ℕ) then
      ⟨(q.coord i₀ : ℕ) + 1, by have := (r.coord i₀).isLt; omega⟩
    else
      ⟨(q.coord i₀ : ℕ) - 1, by have := (q.coord i₀).isLt; omega⟩
  let p : GridCube d s k := ⟨Function.update q.coord i₀ newCoord⟩
  have hp_val : (p.coord i₀ : ℕ) = if (q.coord i₀ : ℕ) < (r.coord i₀ : ℕ) then
      (q.coord i₀ : ℕ) + 1 else (q.coord i₀ : ℕ) - 1 := by
    simp only [p, Function.update_self, newCoord]; split_ifs <;> rfl
  have hadj : ∀ i : Fin d, Int.natAbs ((p.coord i : ℤ) - (q.coord i : ℤ)) ≤ 1 := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; rw [hp_val]; split_ifs <;> omega
    · simp [p, hi]
  have hdist_lt : gridL1Dist p r < gridL1Dist q r := by
    have hsplit_p := (Finset.add_sum_erase Finset.univ
      (fun i ↦ Int.natAbs ((p.coord i : ℤ) - (r.coord i : ℤ))) (Finset.mem_univ i₀)).symm
    have hsplit_q := (Finset.add_sum_erase Finset.univ
      (fun i ↦ Int.natAbs ((q.coord i : ℤ) - (r.coord i : ℤ))) (Finset.mem_univ i₀)).symm
    have hsum_eq :
        ∑ i ∈ Finset.univ.erase i₀, Int.natAbs ((p.coord i : ℤ) - (r.coord i : ℤ)) =
          ∑ i ∈ Finset.univ.erase i₀, Int.natAbs ((q.coord i : ℤ) - (r.coord i : ℤ)) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [p, Finset.ne_of_mem_erase hi]
    have hi₀_lt : Int.natAbs ((p.coord i₀ : ℤ) - (r.coord i₀ : ℤ)) <
        Int.natAbs ((q.coord i₀ : ℤ) - (r.coord i₀ : ℤ)) := by
      have hval_ne : (q.coord i₀ : ℕ) ≠ (r.coord i₀ : ℕ) := Fin.val_ne_of_ne hi₀
      rw [hp_val]; split_ifs <;> omega
    change gridL1Dist p r < gridL1Dist q r
    dsimp only [gridL1Dist]
    rw [hsplit_p, hsplit_q, hsum_eq]
    omega
  have hp_not_S : p ∉ S := fun hpS ↦ by
    have hle := hqr_min (p, r)
      (Finset.mem_product.mpr ⟨hpS, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrS⟩⟩)
    dsimp only at hle
    omega
  exact ⟨q, hqS, p, hp_not_S, hadj⟩

end EnlargedCubes

end Papers.arxiv_2303_14229
