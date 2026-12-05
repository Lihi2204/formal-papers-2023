module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Hyder, Quôc Anh Ngô, "On the Hang–Yang
   conjecture for GJMS equations on $${\mathbb {S}}^n$$", arXiv:2307.05401,
   https://arxiv.org/abs/2307.05401, DOI: https://doi.org/10.1007/s00208-023-02678-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05401.CompactnessLower
public import Papers.arxiv_2307_05401.MovingPlanesSetup

import PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrderRegularity

/-!
# Uniform Two-Sided A Priori Estimates for Perturbed GJMS Equations on `Sⁿ`

This module combines the uniform positive lower bound (`CompactnessLower`) with the shifted GJMS
spectral a priori estimate (`HigherOrderRegularity`) to prove Theorem 3.1 of
Hyder–Ngô: any sequence (and, uniformly, the entire family) of positive smooth solutions to
`P_n^{2m}(v) = ((n - 2m) / 2) Q_n^{2m} (ε v + v^{-α})` on `Sⁿ` admits uniform positive lower and
upper bounds `C⁻¹ ≤ v ≤ C`, and hence conformal bounds `IsConformalBounded m n C (uNorth m n v)`
for the stereographic pullback, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_05401.integral_le_of_gjmsEq`: integrated `L¹(Sⁿ)` estimate
  `∫ v ≤ (1 - εStar)⁻¹ ∫ v^{-α}`.
* `Papers.arxiv_2307_05401.exists_upper_bound_of_gjmsEq_of_lower_bound`: uniform `C⁰(Sⁿ)` upper
  bound from a positive lower bound `c ≤ v` via `exists_abs_le_of_gjms_shifted_eq_of_abs_le`.
* `Papers.arxiv_2307_05401.uniform_bounds_of_gjmsEq_seq`: Theorem 3.1 for
  sequences of positive smooth solutions `v_k` at fixed `α`.
* `Papers.arxiv_2307_05401.exists_uniform_bounds_all_gjmsEq_pos`,
  `Papers.arxiv_2307_05401.exists_uniform_bounds_all_gjmsEq_nonneg`: uniform two-sided bounds
  over all positive smooth solutions across `ε` and `α`.
* `Papers.arxiv_2307_05401.isConformalBounded_uNorth_of_bounds`: bridge from two-sided bounds
  on `v : Sⁿ → ℝ` to `IsConformalBounded m n C (uNorth m n v)`.

## Source correspondence

`main.tex` (`arXiv:2307.05401`):
* Theorem 3.1 (lines 642–648, proof lines 882–892):
  `Papers.arxiv_2307_05401.integral_le_of_gjmsEq`,
  `Papers.arxiv_2307_05401.uniform_bounds_of_gjmsEq_seq`,
  `Papers.arxiv_2307_05401.exists_uniform_bounds_all_gjmsEq_pos`,
  `Papers.arxiv_2307_05401.exists_uniform_bounds_all_gjmsEq_nonneg`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05401

open ConformalGeometry MeasureTheory Metric PaperLib Set TauCeti
open scoped ContDiff Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Integrated `L¹(Sⁿ)` estimate for positive smooth solutions to `GjmsEq m n ε α v` with
`0 ≤ ε ≤ εStar < 1`: `0 ≤ ∫ v ≤ (1 - εStar)⁻¹ ∫ v^{-α}`. -/
theorem integral_le_of_gjmsEq {m n : ℕ} (hodd : Odd n) (hnm : n < 2 * m)
    {εStar ε α : ℝ} (hεStar : εStar < 1) (hε : ε ≤ εStar)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ p, 0 < v p) (hsol : GjmsEq m n ε α v) :
    0 ≤ ∫ p, v p ∂riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      ∫ p, v p ∂riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≤
        (1 - εStar)⁻¹ *
          ∫ p, (v p) ^ (-α)
            ∂riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have heq := integral_eq_of_gjmsEq hodd hnm hv hv_pos hsol
  have h0 : 0 ≤ ∫ p, v p
      ∂riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    integral_nonneg fun p ↦ (hv_pos p).le
  refine ⟨h0, ?_⟩
  have h1s : 0 < 1 - εStar := by linarith
  have h1e : 1 - εStar ≤ 1 - ε := by linarith
  have hle : (1 - εStar) * ∫ p, v p
      ∂riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≤
      ∫ p, (v p) ^ (-α)
        ∂riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    rw [← heq]
    exact mul_le_mul_of_nonneg_right h1e h0
  calc ∫ p, v p ∂riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      = (1 - εStar)⁻¹ * ((1 - εStar) * ∫ p, v p
          ∂riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
        field_simp [h1s.ne']
    _ ≤ (1 - εStar)⁻¹ * ∫ p, (v p) ^ (-α)
          ∂riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1s.le)

/-- Uniform `C⁰(Sⁿ)` upper bound from a uniform lower bound `c ≤ v` for positive smooth solutions
to `GjmsEq m n ε α v` with `0 ≤ ε ≤ εStar < 1` and `0 < α ≤ αMax`. -/
theorem exists_upper_bound_of_gjmsEq_of_lower_bound {m n : ℕ} (hodd : Odd n) (hn : 2 ≤ n)
    (hnm : n < 2 * m) {εStar αMax c : ℝ} (hεStar : εStar < 1) (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {ε α : ℝ}, 0 ≤ ε → ε ≤ εStar → 0 < α → α ≤ αMax →
        ∀ {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ},
          ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v → (∀ p, c ≤ v p) → GjmsEq m n ε α v →
          ∀ p, v p ≤ M := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    exists_abs_le_of_gjms_shifted_eq_of_abs_le (m := m) hodd hn hnm hεStar
  set qConst : ℝ := |(((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n|
  set B : ℝ := max 1 c⁻¹ ^ max 0 αMax
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  refine ⟨C₀ * (qConst * B) + 1, by positivity,
    fun {ε α} hε0 hεS hα0 hαM {v} hv hv_lb hsol p ↦ ?_⟩
  have hv_pos : ∀ q, 0 < v q := fun q ↦ lt_of_lt_of_le hc (hv_lb q)
  let f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ :=
    fun q ↦ (((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n * (v q) ^ (-α)
  have hf_cont : Continuous f :=
    continuous_const.mul (hv.continuous.rpow_const fun q ↦ Or.inl (hv_pos q).ne')
  have heq : ∀ q, gjmsOperator m n v q -
      ε * ((((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n) * v q = f q := fun q ↦ by
    have hq := (gjmsEq_iff.mp hsol) q
    dsimp only [f]
    linarith
  have hf_le : ∀ q, |f q| ≤ qConst * B := fun q ↦ by
    dsimp only [f]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hv_pos q) (-α))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hinv_le : (v q)⁻¹ ≤ max 1 c⁻¹ :=
      (inv_anti₀ hc (hv_lb q)).trans (le_max_right _ _)
    have h1_le : (1 : ℝ) ≤ max 1 c⁻¹ := le_max_left _ _
    calc (v q) ^ (-α) = ((v q)⁻¹) ^ α := by
          rw [Real.inv_rpow (hv_pos q).le, Real.rpow_neg (hv_pos q).le]
      _ ≤ (max 1 c⁻¹) ^ α := Real.rpow_le_rpow (inv_nonneg.mpr (hv_pos q).le) hinv_le hα0.le
      _ ≤ (max 1 c⁻¹) ^ max 0 αMax :=
          Real.rpow_le_rpow_of_exponent_le h1_le (hαM.trans (le_max_right _ _))
  have hvp := hbound ε hε0 hεS v f hv hf_cont heq (qConst * B) hf_le p
  linarith [(abs_le.mp hvp).2]

/-- Theorem 3.1 of Hyder–Ngô: for odd `3 ≤ n < 2m`, fixed `εStar ∈ (0, 1)`,
fixed `α ∈ (0, (2m + n) / (2m - n)]`, and any sequence of positive smooth solutions `v_k` to
`GjmsEq m n (ε k) α` with either `ε k ∈ (0, εStar)` or (`α < (2m + n) / (2m - n)` and
`ε k ∈ [0, εStar)`), there exists `C > 0` such that `C⁻¹ ≤ v_k ≤ C` on `Sⁿ` for all `k`. -/
theorem uniform_bounds_of_gjmsEq_seq {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m)
    {εStar α : ℝ} (hεStar : εStar ∈ Set.Ioo (0 : ℝ) 1)
    (hα0 : 0 < α) (hα_le : α ≤ ((2 * (m : ℝ) + n) / ((2 * (m : ℝ)) - n)))
    {ε : ℕ → ℝ} {v : ℕ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hε : (∀ k, ε k ∈ Set.Ioo 0 εStar) ∨
      (α < ((2 * (m : ℝ) + n) / ((2 * (m : ℝ)) - n)) ∧ ∀ k, ε k ∈ Set.Ico 0 εStar))
    (hv : ∀ k, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (v k)) (hv_pos : ∀ k p, 0 < v k p)
    (hsol : ∀ k, GjmsEq m n (ε k) α (v k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k p, C⁻¹ ≤ v k p ∧ v k p ≤ C := by
  have hα_comm : ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n) =
      (2 * (m : ℝ) + n) / (2 * (m : ℝ) - n) := by ring
  obtain ⟨-, c, hc, hcle⟩ := inf_min_pos_of_gjmsEq_seq hodd hn hnm hεStar hα0
    (by rwa [hα_comm]) (by rwa [hα_comm]) hv hv_pos hsol
  obtain ⟨M, hM, hMle⟩ := exists_upper_bound_of_gjmsEq_of_lower_bound (m := m) (αMax := α)
    hodd (by omega) hnm hεStar.2 hc
  set C : ℝ := max c⁻¹ M
  have hC_pos : 0 < C := lt_of_lt_of_le (inv_pos.mpr hc) (le_max_left _ _)
  refine ⟨C, hC_pos, fun k p ↦ ⟨?_, ?_⟩⟩
  · calc C⁻¹ ≤ (c⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hc) (le_max_left _ _)
      _ = c := inv_inv c
      _ ≤ v k p := hcle k p
  · have hε_mem : 0 ≤ ε k ∧ ε k ≤ εStar := by
      rcases hε with hpos | ⟨-, hnonneg⟩
      · exact ⟨(hpos k).1.le, (hpos k).2.le⟩
      · exact ⟨(hnonneg k).1, (hnonneg k).2.le⟩
    exact (hMle hε_mem.1 hε_mem.2 hα0 le_rfl (hv k) (hcle k) (hsol k) p).trans (le_max_right _ _)

/-- Uniform two-sided bounds `1 ≤ C` and `C⁻¹ ≤ v ≤ C` over ALL positive smooth solutions `v` of
`GjmsEq m n ε α` with `ε ∈ (0, εStar]` (`εStar < 1`) and `α ∈ (0, (n + 2m) / (2m - n)]`. -/
theorem exists_uniform_bounds_all_gjmsEq_pos {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {εStar : ℝ} (hεStar : εStar < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε ∈ Set.Ioc 0 εStar,
      ∀ α ∈ Set.Ioc 0 (((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)),
        ∀ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ,
          ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v → (∀ p, 0 < v p) → GjmsEq m n ε α v →
          ∀ p, C⁻¹ ≤ v p ∧ v p ≤ C := by
  obtain ⟨c, hc, hcle⟩ := exists_uniform_lower_bound_all_gjmsEq_pos (m := m) hodd hn hnm hεStar
  obtain ⟨M, hM, hMle⟩ := exists_upper_bound_of_gjmsEq_of_lower_bound (m := m)
    (αMax := ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)) hodd (by omega) hnm hεStar hc
  set C : ℝ := max 1 (max c⁻¹ M)
  refine ⟨C, le_max_left _ _, fun ε hε α hα v hv hv_pos hsol p ↦ ⟨?_, ?_⟩⟩
  · calc C⁻¹ ≤ (c⁻¹)⁻¹ :=
        inv_anti₀ (inv_pos.mpr hc) ((le_max_left _ _).trans (le_max_right _ _))
      _ = c := inv_inv c
      _ ≤ v p := hcle ε hε α hα v hv hv_pos hsol p
  · exact (hMle hε.1.le hε.2 hα.1 hα.2 hv (hcle ε hε α hα v hv hv_pos hsol) hsol p).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- Uniform two-sided bounds `1 ≤ C` and `C⁻¹ ≤ v ≤ C` over ALL positive smooth solutions `v` of
`GjmsEq m n ε α` with `ε ∈ [0, εStar]` (`εStar < 1`) and subcritical `α ∈ (0, αMax]`
(`αMax < (n + 2m) / (2m - n)`). -/
theorem exists_uniform_bounds_all_gjmsEq_nonneg {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {εStar αMax : ℝ} (hεStar : εStar < 1)
    (hαMax : αMax < ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε ∈ Set.Icc 0 εStar, ∀ α ∈ Set.Ioc 0 αMax,
      ∀ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ,
        ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v → (∀ p, 0 < v p) → GjmsEq m n ε α v →
        ∀ p, C⁻¹ ≤ v p ∧ v p ≤ C := by
  obtain ⟨c, hc, hcle⟩ :=
    exists_uniform_lower_bound_all_gjmsEq_nonneg (m := m) hodd hn hnm hεStar hαMax
  obtain ⟨M, hM, hMle⟩ := exists_upper_bound_of_gjmsEq_of_lower_bound (m := m)
    (αMax := αMax) hodd (by omega) hnm hεStar hc
  set C : ℝ := max 1 (max c⁻¹ M)
  refine ⟨C, le_max_left _ _, fun ε hε α hα v hv hv_pos hsol p ↦ ⟨?_, ?_⟩⟩
  · calc C⁻¹ ≤ (c⁻¹)⁻¹ :=
        inv_anti₀ (inv_pos.mpr hc) ((le_max_left _ _).trans (le_max_right _ _))
      _ = c := inv_inv c
      _ ≤ v p := hcle ε hε α hα v hv hv_pos hsol p
  · exact (hMle hε.1 hε.2 hα.1 hα.2 hv (hcle ε hε α hα v hv hv_pos hsol) hsol p).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- Two-sided uniform bounds `C⁻¹ ≤ v ≤ C` on `Sⁿ` immediately yield `IsConformalBounded m n C`
for the north-pole stereographic pullback `uNorth m n v`. -/
theorem isConformalBounded_uNorth_of_bounds {m n : ℕ} {C : ℝ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hb : ∀ p, C⁻¹ ≤ v p ∧ v p ≤ C) :
    IsConformalBounded m n C (uNorth m n v) := by
  rw [isConformalBounded_iff]
  intro x
  have hcf_pos : 0 < stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) :=
    Real.rpow_pos_of_pos (stereoConformalFactor_pos x) _
  rw [uNorth_apply]
  have h1 := (hb (stereoNorthInv n x)).1
  have h2 := (hb (stereoNorthInv n x)).2
  constructor
  · rw [mul_comm C⁻¹]
    exact mul_le_mul_of_nonneg_left h1 hcf_pos.le
  · rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left h2 hcf_pos.le

end Papers.arxiv_2307_05401

end
