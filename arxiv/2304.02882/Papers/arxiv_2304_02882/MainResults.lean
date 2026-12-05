module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin B. Bruce, Malabika Pramanik,
   "Two-point patterns determined by curves", arXiv:2304.02882 (2025-08-20),
   https://arxiv.org/abs/2304.02882, DOI: https://doi.org/10.1007/s00208-025-03254-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Papers.arxiv_2304_02882.AnisotropicBoxes
public import Papers.arxiv_2304_02882.Defs
public import Papers.arxiv_2304_02882.GraphAvoidance
public import Papers.arxiv_2304_02882.PolynomialAvoidance
public import Papers.arxiv_2304_02882.Standardization

import Papers.arxiv_2304_02882.ConfigurationIntegral
import Papers.arxiv_2304_02882.MeasureConstruction
import Papers.arxiv_2304_02882.SpectralGap

/-!
# Main Unavoidability, Characterization, and Counterexample Results

This module concatenates the configuration-integral, spectral-gap, and anisotropic blow-up measure
propositions (Section 2.3) and establishes all headline theorems of Bruce–Pramanik:

- Uniform dimensional threshold for curves of finite type (Theorem 1.5)
- Unavoidability of every smooth curve of finite type at the origin (Theorem 1.1)
- Full-dimensional Borel set corollary (Corollary 1.2)
- Necessary and sufficient characterization for smooth graph-like curves and smooth graphs
  (Proposition 4.1, Theorem 1.3)
- Five-way equivalence for polynomial curves (Theorem 1.4) and the linear
  independence / shared-zero criterion (Section 5.2)
- Concrete positive witnesses (moment curve, standard parabola, first `d = 3` polynomial example)
  and `d = 2` counterexamples illustrating the Section 8.2.3 preimage level hypothesis and the
  Appendix 10.3.3 half-open box weak-* Portmanteau step.

## Main declarations

- **Standardized and uniform unavoidability**:
  - `exists_hasUnavoidabilityThreshold_standardized`,
    `exists_hasUnavoidabilityThreshold_of_hasSetCurveTypeAtOrigin`,
    `exists_hasUnavoidabilityThreshold_of_exactSetCurveTypeAtOrigin`,
    `exists_hasUnavoidabilityThreshold_bounds_of_exactSetCurveTypeAtOrigin`
- **Qualitative finite-type unavoidability and full-dimension corollary**:
  - `Papers.arxiv_2304_02882.isUnavoidableSet_of_isFiniteTypeSetAtOrigin`
  - `Papers.arxiv_2304_02882.nonempty_inter_sub_of_dimH_eq_dim`
- **Full characterizations for graph-like, graph, and polynomial curves**:
  - `Papers.arxiv_2304_02882.isUnavoidableSet_iff_isFiniteTypeSetAtOrigin_of_isGraphLikeCurve`
  - `Papers.arxiv_2304_02882.isUnavoidableSet_iff_isFiniteTypeSetAtOrigin_of_isSmoothGraphCurve`
  - `Papers.arxiv_2304_02882.polynomialCurve_five_tfae`
  - `Papers.arxiv_2304_02882.isUnavoidableSet_polyCurveEval_iff`
- **Concrete witnesses and Section 8.2.3 / Appendix 10.3.3 `d = 2` counterexamples**:
  - `Papers.arxiv_2304_02882.isUnavoidableSet_momentCurve`
  - `Papers.arxiv_2304_02882.isUnavoidableSet_parabola`
  - `Papers.arxiv_2304_02882.isUnavoidableSet_polyExample1`
  - `Papers.arxiv_2304_02882.exists_anisoBox_rescale_preimage_not_anisoBox_dim2`
  - `Papers.arxiv_2304_02882.exists_tendsto_measure_halfOpen_anisoBox_portmanteau_fails`

## Source correspondence

All anchors refer to `main.tex` (`2025-08-20`):

- Theorem 1.5 (Section 1.2, lines 301–303; Section 2.3, lines 519–528):
  `exists_hasUnavoidabilityThreshold_standardized`,
  `exists_hasUnavoidabilityThreshold_of_hasSetCurveTypeAtOrigin`,
  `exists_hasUnavoidabilityThreshold_of_exactSetCurveTypeAtOrigin`,
  `exists_hasUnavoidabilityThreshold_bounds_of_exactSetCurveTypeAtOrigin`.
- Theorem 1.1 (Section 1.2, lines 265–267):
  `isUnavoidableSet_of_isFiniteTypeSetAtOrigin`.
- Corollary 1.2 (Section 1.2, lines 271–273): `nonempty_inter_sub_of_dimH_eq_dim`.
- Proposition 4.1 (Section 4, lines 612–614):
  `isUnavoidableSet_iff_isFiniteTypeSetAtOrigin_of_isGraphLikeCurve`.
- Theorem 1.3 (Section 1.2, lines 276–282):
  `isUnavoidableSet_iff_isFiniteTypeSetAtOrigin_of_isSmoothGraphCurve`.
- Theorem 1.4 (Section 1.2, lines 285–294; Section 5.1, lines 694–707):
  `polynomialCurve_five_tfae`.
- Section 5.2 (lines 709–716):
  `isUnavoidableSet_polyCurveEval_iff`, `isUnavoidableSet_polyExample1`.
- Section 8.2.3 preimage observation (lines 1231–1236):
  `exists_anisoBox_rescale_preimage_not_anisoBox_dim2`.
- Appendix 10.3.3 half-open box weak-* Portmanteau step (line 1481):
  `exists_tendsto_measure_halfOpen_anisoBox_portmanteau_fails`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2304_02882

/-! ### 1. Standardized Curve Unavoidability (Section 2.3) -/

section StandardizedUnavoidability

private lemma isCompact_closedUnitCube (d : ℕ) : IsCompact (closedUnitCube d) := by
  have heq : closedUnitCube d =
      (WithLp.toLp 2) '' Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, fun i _ ↦ hx i, rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (Set.mem_univ i)
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- Uniform unavoidability threshold for standardized curves on `[0, 1]`: for `1 ≤ d ≤ N`, there
exists `ε > 0` depending only on `d` and `N` such that every standardized curve `Φ` of exact type
`N` in `EuclideanSpace ℝ (Fin d)` has unavoidability threshold `ε`. -/
theorem exists_hasUnavoidabilityThreshold_standardized {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ},
        IsStandardizedCurve Φ N n φ → HasUnavoidabilityThreshold (Φ '' Set.Icc 0 1) ε := by
  obtain ⟨L_N, hL_ge1, hspec⟩ := spectral_gap_configIntegral_lower_bound hd hdN
  obtain ⟨A, B, C, ε, hA_cond, hB_cond, hC_ge1, hA_pos, hε_pos, hmeas⟩ :=
    exists_measure_spectral_gap_and_energy hd hdN hL_ge1
  let ε' : ℝ := min ε (1 / 2 : ℝ)
  have hε'_pos : 0 < ε' := lt_min hε_pos (by norm_num)
  have hε'_le_d : ε' ≤ (d : ℝ) := by
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith [min_le_right ε (1 / 2 : ℝ)]
  refine ⟨ε', hε'_pos, fun {Φ n φ} hΦ ↦ ⟨hε'_pos, fun K hK_meas hK_dim ↦ ?_⟩⟩
  obtain ⟨J_Φ, hJ_ne, hJ_spec⟩ := hspec hΦ
  have hK_dim_enn : ENNReal.ofReal ((d : ℝ) - ε) < dimH K := by
    have hlt' : ENNReal.ofReal ((d : ℝ) - ε') < dimH K :=
      (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hε'_le_d) (Real.dimH_ne_top K)).mpr hK_dim
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith [min_le_left ε (1 / 2 : ℝ)])) hlt'
  obtain ⟨Q, ν, hJQ, _, _, _, hμ_prob, hμ_cube, hμ_img, hμ_energy, hμ_gap⟩ :=
    hmeas hΦ.one_le_exp hΦ.exp_le (J_Φ : ℤ) hK_meas hK_dim_enn
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := anisoBlowUp n Q ν
  have hQ_nn : 0 ≤ Q.level := le_trans (Int.natCast_nonneg J_Φ) hJQ
  let j : ℕ := Q.level.toNat
  have hj_cast : (j : ℤ) = Q.level := Int.toNat_of_nonneg hQ_nn
  have hJ_le_j : J_Φ ≤ j := by omega
  have hci_ge := hJ_spec hA_cond hB_cond hC_ge1 μ hμ_cube hμ_energy hμ_gap hJ_le_j
  have hci_pos : 0 < configIntegral (gaussianSchwartz d) μ
      (piMeasure Φ n j ((A ^ (6 * d))⁻¹)) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hA_pos (4 * d)))) hci_ge
  have hμ_cpt : IsCompact μ.support :=
    (isCompact_closedUnitCube d).of_isClosed_subset Measure.isClosed_support hμ_cube
  obtain ⟨x, hx_π, hx_sub⟩ := exists_mem_support_inter_sub_of_configIntegral_pos hμ_cpt hci_pos
  have hc_pos : 0 < (A ^ (6 * d))⁻¹ := inv_pos.mpr (pow_pos hA_pos (6 * d))
  obtain ⟨s, hs_Icc, hs_eq⟩ := exists_mem_Icc_rescaleStandardCurve_eq_of_mem_support_piMeasure
    hΦ.isSmoothCurveOn.continuousOn n j hc_pos.le hx_π
  rcases Set.mem_sub.mp hx_sub with ⟨u, hu, v, hv, rfl⟩
  obtain ⟨a, ha_mem, rfl⟩ := hμ_img hu
  obtain ⟨b, hb_mem, rfl⟩ := hμ_img hv
  let t : ℝ := (2 : ℝ)⁻¹ ^ j * s
  have hs_Ioc : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hc_pos hs_Icc.1, hs_Icc.2⟩
  have hpow_pos : 0 < (2 : ℝ)⁻¹ ^ j := pow_pos (by norm_num) j
  have hpow_le1 : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hpow_pos.le hs_Ioc.1.le, by dsimp only [t]; nlinarith [hs_Ioc.1, hs_Ioc.2]⟩
  have hΦt_ne : Φ t ≠ 0 := by
    intro h0
    apply hJ_ne j hJ_le_j s hs_Ioc
    ext i
    rw [rescaleStandardCurve_apply]
    change (((2 : ℝ)⁻¹ ^ j) ^ n i)⁻¹ * Φ t i = 0
    rw [h0]
    simp
  have hΦt_eq : Φ t = a - b := by
    ext i
    have hi := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) hs_eq
    rw [rescaleStandardCurve_apply, PiLp.sub_apply, AnisoBox.rescale_apply,
      AnisoBox.rescale_apply] at hi
    have hpow_lhs : (((2 : ℝ)⁻¹ ^ j) ^ n i)⁻¹ = (2 : ℝ) ^ (n i * j) := by
      rw [← pow_mul, inv_pow, inv_inv, mul_comm]
    have hpow_rhs : (2 : ℝ) ^ ((n i : ℤ) * Q.level) = (2 : ℝ) ^ (n i * j) := by
      rw [← hj_cast, ← Nat.cast_mul, zpow_natCast]
    have hmul_eq : (2 : ℝ) ^ (n i * j) * Φ t i = (2 : ℝ) ^ (n i * j) * (a i - b i) := by
      calc (2 : ℝ) ^ (n i * j) * Φ t i
          = (((2 : ℝ)⁻¹ ^ j) ^ n i)⁻¹ * Φ ((2 : ℝ)⁻¹ ^ j * s) i := by rw [hpow_lhs]
        _ = (2 : ℝ) ^ ((n i : ℤ) * Q.level) * (a i - Q.origin n i) -
              (2 : ℝ) ^ ((n i : ℤ) * Q.level) * (b i - Q.origin n i) := hi
        _ = (2 : ℝ) ^ (n i * j) * (a i - b i) := by rw [hpow_rhs]; ring
    exact mul_left_cancel₀ (pow_ne_zero (n i * j) two_ne_zero) hmul_eq
  exact ⟨Φ t, ⟨⟨t, ht_Icc, rfl⟩, Set.mem_singleton_iff.not.mpr hΦt_ne⟩,
    hΦt_eq ▸ Set.sub_mem_sub ha_mem.1 hb_mem.1⟩

end StandardizedUnavoidability

/-! ### 2. Uniform and Qualitative Finite-Type Unavoidability -/

section UniformAndFiniteType

/-- Uniform dimensional threshold for curves of curve type at most `N` at the origin: for `1 ≤ d`
and `d ≤ N`, there exists `ε > 0` depending only on `d` and `N` such that every subset
`Γ ⊆ EuclideanSpace ℝ (Fin d)` satisfying `HasSetCurveTypeAtOrigin Γ N` has unavoidability
threshold `ε`. -/
theorem exists_hasUnavoidabilityThreshold_of_hasSetCurveTypeAtOrigin {d N : ℕ}
    (hd : 1 ≤ d) (hdN : d ≤ N) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ Γ : Set (EuclideanSpace ℝ (Fin d)),
        HasSetCurveTypeAtOrigin Γ N → HasUnavoidabilityThreshold Γ ε := by
  have hex : ∀ M : ℕ, ∃ ε : ℝ, 0 < ε ∧
      (d ≤ M → ∀ {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ},
        IsStandardizedCurve Φ M n φ → HasUnavoidabilityThreshold (Φ '' Set.Icc 0 1) ε) := by
    intro M
    by_cases hM : d ≤ M
    · obtain ⟨ε, hε_pos, hε⟩ := exists_hasUnavoidabilityThreshold_standardized hd hM
      exact ⟨ε, hε_pos, fun _ ↦ hε⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hM⟩
  choose εM hεM_pos hεM_std using hex
  have hIcc_ne : (Finset.Icc d N).Nonempty := Finset.nonempty_Icc.mpr hdN
  let ε : ℝ := (Finset.Icc d N).inf' hIcc_ne εM
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hIcc_ne).mpr fun M _ ↦ hεM_pos M
  refine ⟨ε, hε_pos, fun Γ hΓ ↦ ?_⟩
  rcases hΓ with ⟨Φ, a, b, t₀, hΦ, ht₀, hΦ0, htype, hsub⟩
  obtain ⟨M, hMN, hMex⟩ := htype.exists_hasExactCurveTypeAt
  have hdM : d ≤ M := hMex.1.dim_le hΦ ht₀
  have hM_mem : M ∈ Finset.Icc d N := Finset.mem_Icc.mpr ⟨hdM, hMN⟩
  have hε_le : ε ≤ εM M := Finset.inf'_le εM hM_mem
  have hthreshM : HasUnavoidabilityThreshold Γ (εM M) :=
    hasUnavoidabilityThreshold_of_standardized hd
      (fun Ψ n φ hΨ ↦ hεM_std M hdM hΨ) hΦ ht₀ hΦ0 hMex hsub
  exact hthreshM.mono_eps hε_pos hε_le

/-- Uniform dimensional threshold for curves of exact type `N` at the origin: for `1 ≤ d ≤ N`,
there exists `ε > 0` depending only on `d` and `N` such that every smooth curve
`Γ ⊆ EuclideanSpace ℝ (Fin d)` of exact type `N` at the origin has unavoidability threshold `ε`. -/
theorem exists_hasUnavoidabilityThreshold_of_exactSetCurveTypeAtOrigin {d N : ℕ}
    (hd : 1 ≤ d) (hdN : d ≤ N) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ Γ : Set (EuclideanSpace ℝ (Fin d)),
        HasExactSetCurveTypeAtOrigin Γ N → HasUnavoidabilityThreshold Γ ε := by
  obtain ⟨ε, hε_pos, hε⟩ := exists_hasUnavoidabilityThreshold_of_hasSetCurveTypeAtOrigin hd hdN
  exact ⟨ε, hε_pos, fun Γ hΓ ↦ hε Γ hΓ.1⟩

/-- Combined lower and upper bounds on the uniform unavoidability threshold: for `2 ≤ d ≤ N`, there
exists `ε` with `0 < ε ≤ (d - 1) / N` such that every subset `Γ ⊆ EuclideanSpace ℝ (Fin d)` of
exact type `N` at the origin has unavoidability threshold `ε`. -/
theorem exists_hasUnavoidabilityThreshold_bounds_of_exactSetCurveTypeAtOrigin {d N : ℕ}
    (hd : 2 ≤ d) (hdN : d ≤ N) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ((d - 1 : ℕ) : ℝ) / (N : ℝ) ∧
      ∀ Γ : Set (EuclideanSpace ℝ (Fin d)),
        HasExactSetCurveTypeAtOrigin Γ N → HasUnavoidabilityThreshold Γ ε := by
  obtain ⟨ε, hε_pos, hε⟩ :=
    exists_hasUnavoidabilityThreshold_of_exactSetCurveTypeAtOrigin (by omega) hdN
  exact ⟨ε, hε_pos, unavoidabilityThreshold_le_of_exactType hd hdN fun Γ _ hΓ ↦ hε Γ hΓ, hε⟩

/-- Every subset `Γ ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) of finite type at the origin is
unavoidable. In particular, every smooth curve of finite type at the origin is unavoidable. -/
theorem isUnavoidableSet_of_isFiniteTypeSetAtOrigin {d : ℕ} (hd : 1 ≤ d)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFiniteTypeSetAtOrigin Γ) :
    IsUnavoidableSet Γ := by
  rcases hΓ with ⟨N, hN⟩
  rcases hN with ⟨Φ, a, b, t₀, hΦ, ht₀, hΦ0, htype, hsub⟩
  have hdN : d ≤ N := htype.dim_le hΦ ht₀
  obtain ⟨ε, _, hε⟩ := exists_hasUnavoidabilityThreshold_of_hasSetCurveTypeAtOrigin hd hdN
  exact ⟨ε, hε Γ ⟨Φ, a, b, t₀, hΦ, ht₀, hΦ0, htype, hsub⟩⟩

/-- Full-dimensional Borel set corollary: in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), every measurable
set `K` with `dimH K = d` satisfies `((Γ \ {0}) ∩ (K - K)).Nonempty` for every curve (or set) `Γ`
of finite type at the origin. -/
theorem nonempty_inter_sub_of_dimH_eq_dim {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_meas : MeasurableSet K) (hK_dim : dimH K = d)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFiniteTypeSetAtOrigin Γ) :
    ((Γ \ {0}) ∩ (K - K)).Nonempty := by
  obtain ⟨ε, hε_pos, hε⟩ := isUnavoidableSet_of_isFiniteTypeSetAtOrigin hd hΓ
  refine hε K hK_meas ?_
  rw [hK_dim, ENNReal.toReal_natCast]
  linarith

end UniformAndFiniteType

/-! ### 3. Full Characterizations for Graph-Like, Graph, and Polynomial Curves -/

section Characterizations

/-- Full characterization for smooth graph-like curves: in `EuclideanSpace ℝ (Fin d)` (`2 ≤ d`), a
graph-like curve `Γ` containing the origin is unavoidable iff `Γ` is of finite type at the
origin. -/
theorem isUnavoidableSet_iff_isFiniteTypeSetAtOrigin_of_isGraphLikeCurve {d : ℕ} (hd : 2 ≤ d)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsGraphLikeCurve (by omega) Γ)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ) :
    IsUnavoidableSet Γ ↔ IsFiniteTypeSetAtOrigin Γ := by
  refine ⟨fun hunav ↦ ?_, isUnavoidableSet_of_isFiniteTypeSetAtOrigin (by omega)⟩
  by_contra hnot
  exact isAvoidableSet_of_isGraphLikeCurve_not_isFiniteType hd hΓ h0 hnot hunav

/-- Full characterization for smooth graphs: in `EuclideanSpace ℝ (Fin d)` (`2 ≤ d`), a smooth
graph curve `Γ = {(t, Ψ(t)) : t ∈ I}` with `0 ∈ I` and `Ψ(0) = 0` is unavoidable iff `Γ` is of
finite type at the origin. -/
theorem isUnavoidableSet_iff_isFiniteTypeSetAtOrigin_of_isSmoothGraphCurve {d : ℕ} (hd : 2 ≤ d)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsSmoothGraphCurve (by omega) Γ) :
    IsUnavoidableSet Γ ↔ IsFiniteTypeSetAtOrigin Γ :=
  isUnavoidableSet_iff_isFiniteTypeSetAtOrigin_of_isGraphLikeCurve hd hΓ.isGraphLikeCurve
    hΓ.zero_mem

/-- Five-way equivalence for polynomial curves containing the origin in `EuclideanSpace ℝ (Fin d)`
(`2 ≤ d`):
1. `IsUnavoidableSet Γ`
2. `IsFiniteTypeSetAtOrigin Γ`
3. `¬ InHyperplane Γ`
4. There exist linearly independent polynomials `P` and `a < b` with `Γ = polyCurveEval P '' [a, b]`
5. Every polynomial parametrization `P` of `Γ` on a nondegenerate compact interval `[a, b]` is
   linearly independent. -/
theorem polynomialCurve_five_tfae {d : ℕ} (hd : 2 ≤ d)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsPolynomialCurve Γ)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ) :
    List.TFAE
      [ IsUnavoidableSet Γ,
        IsFiniteTypeSetAtOrigin Γ,
        ¬ InHyperplane Γ,
        ∃ (P : Fin d → Polynomial ℝ) (a b : ℝ),
          a < b ∧ LinearIndependent ℝ P ∧ Γ = polyCurveEval P '' Set.Icc a b,
        ∀ (P : Fin d → Polynomial ℝ) (a b : ℝ),
          a < b → Γ = polyCurveEval P '' Set.Icc a b → LinearIndependent ℝ P ] := by
  have h12 : IsUnavoidableSet Γ ↔ IsFiniteTypeSetAtOrigin Γ :=
    ⟨isFiniteTypeSetAtOrigin_of_isPolynomialCurve_isUnavoidableSet hd hΓ,
      isUnavoidableSet_of_isFiniteTypeSetAtOrigin (by omega)⟩
  have h25 := polynomialCurve_tfae_two_to_five hΓ h0
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h25.out 1 2
  tfae_have 3 ↔ 4 := h25.out 2 3
  tfae_have 4 ↔ 5 := h25.out 3 4
  tfae_finish

/-- Explicit unavoidability criterion for polynomial curves in `EuclideanSpace ℝ (Fin d)`
(`2 ≤ d`): for `a < b`, the image `polyCurveEval P '' Set.Icc a b` is unavoidable iff the
coordinate polynomials `P` are linearly independent over `ℝ` and share a common zero in `[a, b]`. -/
theorem isUnavoidableSet_polyCurveEval_iff {d : ℕ} (hd : 2 ≤ d)
    (P : Fin d → Polynomial ℝ) {a b : ℝ} (hab : a < b) :
    IsUnavoidableSet (polyCurveEval P '' Set.Icc a b) ↔
      LinearIndependent ℝ P ∧ ∃ t ∈ Set.Icc a b, ∀ i : Fin d, (P i).eval t = 0 := by
  rw [← isFiniteTypeSetAtOrigin_polyCurveEval_iff P hab]
  exact ⟨isFiniteTypeSetAtOrigin_of_isPolynomialCurve_isUnavoidableSet hd ⟨P, a, b, hab, rfl⟩,
    isUnavoidableSet_of_isFiniteTypeSetAtOrigin (by omega)⟩

end Characterizations

/-! ### 4. Concrete Positive Witnesses and Section 8.2.3 `d = 2` Counterexample -/

section Witnesses

/-- Positive witness: for every `1 ≤ d`, the `d`-dimensional moment curve
`{(t, t^2, ..., t^d) : t ∈ [0, 1]}` is unavoidable in `EuclideanSpace ℝ (Fin d)`. -/
theorem isUnavoidableSet_momentCurve {d : ℕ} (hd : 1 ≤ d) :
    IsUnavoidableSet (momentCurve d '' Set.Icc 0 1) :=
  isUnavoidableSet_of_isFiniteTypeSetAtOrigin hd
    ⟨d, momentCurve d, 0, 1, 0, isSmoothCurveOn_momentCurve d, ⟨le_rfl, zero_le_one⟩,
      momentCurve_zero d, (hasExactCurveTypeAt_momentCurve_zero hd).1, subset_rfl⟩

/-- Positive witness: the standard parabola `{(t, t^2) : t ∈ [0, 1]}` in
`EuclideanSpace ℝ (Fin 2)` is unavoidable. -/
theorem isUnavoidableSet_parabola :
    IsUnavoidableSet
      ((fun t : ℝ ↦ (WithLp.toLp 2 ![t, t ^ 2] : EuclideanSpace ℝ (Fin 2))) '' Set.Icc 0 1) := by
  have heq : (fun t : ℝ ↦ (WithLp.toLp 2 ![t, t ^ 2] : EuclideanSpace ℝ (Fin 2))) =
      momentCurve 2 := by
    funext t
    ext i
    fin_cases i <;> simp
  rw [heq]
  exact isUnavoidableSet_momentCurve (by omega)

/-- Positive witness (first `d = 3` polynomial example):
`{(t^2 - 1, t^3 + 5t - 6, 2t^3 - t^2 - 1) : t ∈ [0, 1]}` is unavoidable in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isUnavoidableSet_polyExample1 :
    IsUnavoidableSet (polyCurveEval polyExample1 '' Set.Icc 0 1) :=
  isUnavoidableSet_of_isFiniteTypeSetAtOrigin (by omega) isFiniteTypeSetAtOrigin_polyExample1

/-- Counterexample in ambient dimension `d = 2` with strictly increasing positive exponents
`n = ![1, 2]` showing that `T_Q⁻¹(Q')` need not belong to `𝒟*[n]` when `Q'.level < 0`: for
`Q = [1/2, 1) × [0, 1/4)` (level `1`) and `Q' = [0, 2) × [0, 4)` (level `-1`), the preimage
`T_Q⁻¹(Q') = [1/2, 3/2) × [0, 1)` does not equal `R.toSet ![1, 2]` for any `R : AnisoBox 2`. -/
theorem exists_anisoBox_rescale_preimage_not_anisoBox_dim2 :
    ∃ (Q Q' : AnisoBox 2),
      ∀ R : AnisoBox 2, Q.rescale ![1, 2] ⁻¹' Q'.toSet ![1, 2] ≠ R.toSet ![1, 2] := by
  let n : Fin 2 → ℕ := ![1, 2]
  let Q : AnisoBox 2 := ⟨1, ![1, 0]⟩
  let Q' : AnisoBox 2 := ⟨-1, ![0, 0]⟩
  refine ⟨Q, Q', fun R hEq ↦ ?_⟩
  have hmem : ∀ t : ℝ, (WithLp.toLp 2 ![t, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
      Q.rescale n ⁻¹' Q'.toSet n ↔ t ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) := fun t ↦ by
    simp only [Set.mem_preimage, AnisoBox.mem_toSet_iff, AnisoBox.rescale_apply,
      AnisoBox.origin_apply, AnisoBox.sideLen_def, Q, Q', n, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_ofNat,
      Int.cast_one, Int.cast_zero, one_mul, neg_mul, zpow_one, zpow_neg, zero_mul, zero_add,
      Set.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
  have hR_zero : ∀ t : ℝ, (WithLp.toLp 2 ![t, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
      R.toSet n ↔
      t ∈ Set.Ico ((R.coord 0 : ℝ) * (2 : ℝ) ^ (-R.level))
        ((R.coord 0 : ℝ) * (2 : ℝ) ^ (-R.level) + (2 : ℝ) ^ (-R.level)) ∧
      (0 : ℝ) ∈ Set.Ico ((R.coord 1 : ℝ) * (2 : ℝ) ^ (-(2 : ℤ) * R.level))
        ((R.coord 1 : ℝ) * (2 : ℝ) ^ (-(2 : ℤ) * R.level) + (2 : ℝ) ^ (-(2 : ℤ) * R.level)) := by
    intro t
    simp only [AnisoBox.mem_toSet_iff, AnisoBox.origin_apply, AnisoBox.sideLen_def, n,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.cast_one, Nat.cast_ofNat, neg_mul, one_mul]
  have h0_mem : (0 : ℝ) ∈ Set.Ico ((R.coord 1 : ℝ) * (2 : ℝ) ^ (-(2 : ℤ) * R.level))
      ((R.coord 1 : ℝ) * (2 : ℝ) ^ (-(2 : ℤ) * R.level) + (2 : ℝ) ^ (-(2 : ℤ) * R.level)) := by
    have ht := Set.ext_iff.mp hEq (WithLp.toLp 2 ![(1 : ℝ), 0])
    exact ((hR_zero 1).mp (ht.mp ((hmem 1).mpr ⟨by norm_num, by norm_num⟩))).2
  let a : ℝ := (R.coord 0 : ℝ) * (2 : ℝ) ^ (-R.level)
  let b : ℝ := (2 : ℝ) ^ (-R.level)
  have hIco : Set.Ico (1 / 2 : ℝ) (3 / 2) = Set.Ico a (a + b) := by
    ext t
    have ht := Set.ext_iff.mp hEq (WithLp.toLp 2 ![t, (0 : ℝ)])
    rw [hmem, hR_zero] at ht
    exact ht.trans (and_iff_left h0_mem)
  obtain ⟨ha, hab'⟩ :=
    (Set.Ico_eq_Ico_iff (Or.inl (by norm_num : (1 / 2 : ℝ) < 3 / 2))).mp hIco
  have hb1 : b = 1 := by linarith
  have hl0 : -R.level = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (2 : ℝ) ^ (-R.level) < (2 : ℝ) ^ (0 : ℤ) :=
        zpow_lt_zpow_right₀ (by norm_num) hlt
      simp only [zpow_zero] at this
      linarith [show b = (2 : ℝ) ^ (-R.level) from rfl]
    · have : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ (-R.level) :=
        zpow_lt_zpow_right₀ (by norm_num) hgt
      simp only [zpow_zero] at this
      linarith [show b = (2 : ℝ) ^ (-R.level) from rfl]
  have ha_eq : a = (R.coord 0 : ℝ) := by simp [a, hl0]
  have h2eq : (2 * R.coord 0 : ℤ) = 1 := by
    exact_mod_cast (by push_cast; linarith : ((2 * R.coord 0 : ℤ) : ℝ) = (1 : ℝ))
  omega

/-- Counterexample in ambient dimension `d = 2` with strictly increasing positive exponents
`n = ![1, 2]` showing that weak-* convergence of probability measures `ϑ_k ⇀ ϑ_lim` does not
preserve upper bounds on half-open anisotropic dyadic boxes `Q ∈ 𝒟*[n]` (`main.tex`, line 1481):
for `Q = [1/2, 1) × [0, 1/4)` (level `1`), the point masses `ϑ_k = δ_{(1/2 - 2^{-(k+2)}, 0)}`
converge weakly to `ϑ_lim = δ_{(1/2, 0)}` with `(ϑ_k : Measure _) (Q.toSet ![1, 2]) = 0` for all
`k`, whereas `(ϑ_lim : Measure _) (Q.toSet ![1, 2]) = 1`. -/
theorem exists_tendsto_measure_halfOpen_anisoBox_portmanteau_fails :
    ∃ (ϑ : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin 2)))
      (ϑ_lim : FiniteMeasure (EuclideanSpace ℝ (Fin 2)))
      (Q : AnisoBox 2),
      Tendsto ϑ atTop (𝓝 ϑ_lim) ∧
      (∀ k : ℕ, (ϑ k : Measure _) (Q.toSet ![1, 2]) = 0) ∧
      (ϑ_lim : Measure _) (Q.toSet ![1, 2]) = 1 := by
  let n : Fin 2 → ℕ := ![1, 2]
  let Q : AnisoBox 2 := ⟨1, ![1, 0]⟩
  let p : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ WithLp.toLp 2 ![1 / 2 - (2 : ℝ)⁻¹ ^ (k + 2), 0]
  let p_lim : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let ϑ : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ ⟨Measure.dirac (p k), inferInstance⟩
  let ϑ_lim : FiniteMeasure (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Measure.dirac p_lim, inferInstance⟩
  have hp_tendsto : Tendsto p atTop (𝓝 p_lim) := by
    have h0 : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    have hcoord : Tendsto (fun k : ℕ ↦ (![1 / 2 - (2 : ℝ)⁻¹ ^ (k + 2), (0 : ℝ)] : Fin 2 → ℝ))
        atTop (𝓝 (![1 / 2, (0 : ℝ)] : Fin 2 → ℝ)) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · have hsub : Tendsto (fun k : ℕ ↦ 1 / 2 - (2 : ℝ)⁻¹ ^ (k + 2)) atTop (𝓝 (1 / 2)) := by
          simpa using tendsto_const_nhds.sub h0
        exact hsub
      · simp
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.tendsto _).comp
      hcoord
  refine ⟨ϑ, ϑ_lim, Q, ?_, fun k ↦ ?_, ?_⟩
  · rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    simpa [ϑ, ϑ_lim, integral_dirac, Function.comp_def] using
      (f.continuous.tendsto p_lim).comp hp_tendsto
  · have hnot : p k ∉ Q.toSet n := by
      intro hmem
      have h0 := (hmem 0).1
      simp only [p, Q, n, AnisoBox.origin_apply, AnisoBox.sideLen_def, Matrix.cons_val_zero,
        Nat.cast_one, Int.cast_one, neg_mul, one_mul, zpow_neg, zpow_one] at h0
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
      linarith
    rw [show (ϑ k : Measure _) = Measure.dirac (p k) from rfl,
      Measure.dirac_apply' _ (Q.measurableSet_toSet n), Set.indicator_of_notMem hnot]
  · have hmem : p_lim ∈ Q.toSet n := by
      intro i
      fin_cases i
      · simp [p_lim, Q, n, AnisoBox.origin_apply, AnisoBox.sideLen_def]
      · simp [p_lim, Q, n, AnisoBox.origin_apply, AnisoBox.sideLen_def]
    rw [show (ϑ_lim : Measure _) = Measure.dirac p_lim from rfl,
      Measure.dirac_apply' _ (Q.measurableSet_toSet n), Set.indicator_of_mem hmem, Pi.one_apply]

end Witnesses

end Papers.arxiv_2304_02882
