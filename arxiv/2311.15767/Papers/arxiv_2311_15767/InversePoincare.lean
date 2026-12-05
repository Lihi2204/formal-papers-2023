module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15767.ConeSolvability
public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import Mathlib.Basic.Real.ENatENNReal

import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Section 4.2: Inverse Poincaré (`W_2^1([0, 1]) → L_2([0, 1])` and Integration)

Formalization of the Inverse Poincaré example from David Krieg and Peter Kritzer, *Homogeneous
algorithms and solvable problems on cones* (`arXiv:2311.15767`, Section 1.3 `L400-407` and
Section 4.2 `L1198-1235`):

1. **Sobolev domain and operators**: `W12Unit` (`W_2^1([0, 1])`), `L2Unit` (`L_2((0, 1))`),
   `sobolevEmbedL2`, `sobolevDerivL2`, `l2Integral`, `sobolevIntegral`, standard information
   `standardInfoW12`, and the inverse Poincaré cone
   `invPoincareCone t = { f | ‖f'‖₂ ≤ t ‖f‖₂ } ⊆ inflationCone sobolevEmbedL2 (√(1 + t²))`.
2. **Uniform solvability on the `W_2^1` unit ball & non-uniform solvability on `𝒞_t`**:
   midpoint piecewise-constant interpolation `midpointApproxW12 n hn` achieves worst-case error at
   most `1 / (2n)` on the `W_2^1` unit ball, yielding `infoComp ε ≤ ⌈1 / (2ε)⌉` and
   `infoComp ε ≤ ε⁻¹` for all `ε > 0`, whereas every fixed-cardinality algorithm has infinite
   worst-case error on `invPoincareCone t` (`worstCaseErr_invPoincareCone_eq_top`).
3. **Weak solvability & small-`t` bound refinement**: `invPoincare_weaklySolvable_L2` and
   `invPoincare_weaklySolvable_integral` establish weak solvability on `invPoincareCone t` for all
   `t > 0` with universal cost bound `12 c √(1 + t²) ε⁻¹ ‖f‖₂` (yielding `14 c t ε⁻¹ ‖f‖₂` for
   `t ≥ 2`), while `invPoincare_14ct_small_t_counterexample` shows that `14 c t ε⁻¹ ‖f‖₂` does
   not hold for small `t` (`c = 1, t = 1/100, ε = 1/10`).

## Main declarations

* `Papers.arxiv_2311_15767.W12Unit`, `Papers.arxiv_2311_15767.L2Unit`,
  `Papers.arxiv_2311_15767.sobolevEmbedL2`, `Papers.arxiv_2311_15767.sobolevDerivL2`,
  `Papers.arxiv_2311_15767.l2Integral`, `Papers.arxiv_2311_15767.sobolevIntegral`,
  `Papers.arxiv_2311_15767.standardInfoW12`, `Papers.arxiv_2311_15767.invPoincareCone`,
  `Papers.arxiv_2311_15767.invPoincareCone_subset_inflationCone`.
* `Papers.arxiv_2311_15767.midpointApproxW12`,
  `Papers.arxiv_2311_15767.midpointApproxW12_err`,
  `Papers.arxiv_2311_15767.isUniformlySolvable_sobolevEmbedL2`,
  `Papers.arxiv_2311_15767.infoComp_sobolevEmbedL2_le`,
  `Papers.arxiv_2311_15767.infoComp_sobolevEmbedL2_le_inv`,
  `Papers.arxiv_2311_15767.worstCaseErr_invPoincareCone_eq_top`.
* `Papers.arxiv_2311_15767.invPoincare_weaklySolvable_L2`,
  `Papers.arxiv_2311_15767.invPoincare_14ct_small_t_counterexample`,
  `Papers.arxiv_2311_15767.invPoincare_weaklySolvable_integral`.

## Source correspondence

* `Krieg_Kritzer_Accepted_Manuscript_2024.tex` (`arXiv:2311.15767`):
  - Section 1.3 (`L400-407`): `sobolevEmbedL2`, `invPoincareCone`,
    `worstCaseErr_invPoincareCone_eq_top`.
  - Section 4.2 (`L1198-1235`): `W12Unit`, `standardInfoW12`,
    `invPoincareCone_subset_inflationCone`, `midpointApproxW12_err`,
    `infoComp_sobolevEmbedL2_le_inv`, `invPoincare_weaklySolvable_L2`,
    `invPoincare_weaklySolvable_integral`.

## Formalization notes

* Section 4.2 (`Krieg_Kritzer_Accepted_Manuscript_2024.tex:1220-1227`, `arXiv:2311.15767`):
  Applying Theorem 2 (`thm_solvable_full`) with inflation factor `√(1 + t²)` yields the universal
  cost bound `12 c √(1 + t²) ε⁻¹ ‖f‖₂` for all `t > 0`, which gives `14 c t ε⁻¹ ‖f‖₂` when
  `t ≥ 2` (since `12 √(1 + t²) ≤ 14 t` for `t ≥ 6 / √13`), whereas the unguarded `14 c t`
  bound fails for small `t` (`invPoincare_14ct_small_t_counterexample` at
  `c = 1, t = 1/100, ε = 1/10, f ≡ 1/5`).
-/

public section

namespace Papers.arxiv_2311_15767

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

/-! ### 1. Sobolev Domain, Embeddings, Standard Information, and Inverse Poincaré Cone -/

section SobolevDomain

local instance instIsFiniteMeasureIooUnit :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩

local instance instIsFiniteMeasureOpensIooUnit :
    IsFiniteMeasure (volume.restrict
      ((⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- Univariate Sobolev space `W_2^1([0, 1])` modeled on `(0, 1)` with Hilbert norm
`‖f‖² = ‖f‖₂² + ‖f'‖₂²`. -/
abbrev W12Unit := TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2

/-- Ambient Hilbert space `L_2((0, 1))`. -/
abbrev L2Unit := Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Embedding `S : W_2^1([0, 1]) →L[ℝ] L_2((0, 1))` mapping a Sobolev function to its `L_2` value
component. -/
def sobolevEmbedL2 : W12Unit →L[ℝ] L2Unit := TauCeti.W1p.valueL

theorem sobolevEmbedL2_def :
    sobolevEmbedL2 = (TauCeti.W1p.valueL : W12Unit →L[ℝ] L2Unit) := by
  rw [sobolevEmbedL2]

theorem sobolevEmbedL2_apply (u : W12Unit) :
    sobolevEmbedL2 u = TauCeti.W1p.value u := by
  rw [sobolevEmbedL2_def]
  exact TauCeti.W1p.valueL_apply u

theorem norm_sobolevEmbedL2_le (u : W12Unit) : ‖sobolevEmbedL2 u‖ ≤ ‖u‖ := by
  rw [sobolevEmbedL2_apply]
  exact TauCeti.W1p.norm_value_le u

theorem isLinearMap_sobolevEmbedL2 : IsLinearMap ℝ (sobolevEmbedL2 : W12Unit → L2Unit) :=
  ⟨fun u v ↦ sobolevEmbedL2.map_add u v, fun c u ↦ sobolevEmbedL2.map_smul c u⟩

/-- Weak derivative operator `W_2^1([0, 1]) →L[ℝ] L_2((0, 1))`, `u ↦ u'`. -/
def sobolevDerivL2 : W12Unit →L[ℝ] L2Unit := TauCeti.W1p.gradientL

theorem sobolevDerivL2_def :
    sobolevDerivL2 = (TauCeti.W1p.gradientL : W12Unit →L[ℝ] L2Unit) := by
  rw [sobolevDerivL2]

theorem sobolevDerivL2_apply (u : W12Unit) :
    sobolevDerivL2 u = TauCeti.W1p.gradient u := by
  rw [sobolevDerivL2_def]
  exact TauCeti.W1p.gradientL_apply u

theorem norm_sobolevDerivL2_le (u : W12Unit) : ‖sobolevDerivL2 u‖ ≤ ‖u‖ := by
  rw [sobolevDerivL2_apply]
  exact TauCeti.W1p.norm_gradient_le u

theorem norm_sq_eq_sobolevEmbedL2_sq_add_sobolevDerivL2_sq (u : W12Unit) :
    ‖u‖ ^ 2 = ‖sobolevEmbedL2 u‖ ^ 2 + ‖sobolevDerivL2 u‖ ^ 2 := by
  rw [sobolevEmbedL2_apply, sobolevDerivL2_apply]
  exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u

/-- Constant function `c` embedded in `W12Unit`. -/
def constW12 (c : ℝ) : W12Unit :=
  TauCeti.W1p.const c

theorem constW12_def (c : ℝ) :
    constW12 c = (TauCeti.W1p.const c : W12Unit) := by
  rw [constW12]

theorem sobolevEmbedL2_constW12 (c : ℝ) :
    sobolevEmbedL2 (constW12 c) = Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) c := by
  rw [sobolevEmbedL2_apply, constW12_def, TauCeti.W1p.value_const]
  rfl

theorem sobolevDerivL2_constW12 (c : ℝ) :
    sobolevDerivL2 (constW12 c) = 0 := by
  rw [sobolevDerivL2_apply, constW12_def, TauCeti.W1p.gradient_const]

theorem norm_constW12 (c : ℝ) : ‖constW12 c‖ = |c| := by
  rw [constW12_def]
  simpa using TauCeti.W1p.norm_const_Ioo (a := (0 : ℝ)) (b := (1 : ℝ)) zero_le_one c

theorem norm_sobolevEmbedL2_constW12 (c : ℝ) : ‖sobolevEmbedL2 (constW12 c)‖ = |c| := by
  have hsq : ‖sobolevEmbedL2 (constW12 c)‖ ^ 2 = |c| ^ 2 := by
    have hnorm := norm_sq_eq_sobolevEmbedL2_sq_add_sobolevDerivL2_sq (constW12 c)
    rw [sobolevDerivL2_constW12, norm_zero, zero_pow two_ne_zero, add_zero,
      norm_constW12 c, sq_abs] at hnorm
    exact hnorm.symm.trans (sq_abs c).symm
  exact le_antisymm
    (le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg c) hsq.le)
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.ge)

theorem intervalRepresentativeL_constW12 (c : ℝ) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (constW12 c) = ContinuousMap.const _ c := by
  refine (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ _).mpr ?_
  rw [← sobolevEmbedL2_apply, sobolevEmbedL2_constW12]
  exact (Lp.coeFn_const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) c).mono fun _ hx ↦ hx

private lemma norm_setIntegral_Ioo_le_norm (g : L2Unit) :
    ‖∫ x in Set.Ioo (0 : ℝ) 1, g x‖ ≤ ‖g‖ := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (memLp_const (1 : ℝ)) (Lp.memLp g).norm
  have h1 : ∫ _x in Set.Ioo (0 : ℝ) 1, (1 : ℝ) ^ 2 = 1 := by
    simp [measureReal_def, Real.volume_Ioo]
  have hg2 : ∫ x in Set.Ioo (0 : ℝ) 1, ‖g x‖ ^ 2 = ‖g‖ ^ 2 :=
    Lp.integral_norm_sq_eq_norm_sq g
  have hsq : (∫ x in Set.Ioo (0 : ℝ) 1, ‖g x‖) ^ 2 ≤ ‖g‖ ^ 2 := by
    simpa only [one_mul, h1, hg2] using hcs
  have hint_le : ∫ x in Set.Ioo (0 : ℝ) 1, ‖g x‖ ≤ ‖g‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg g) hsq
  exact (norm_integral_le_integral_norm _).trans hint_le

/-- Integration functional `g ↦ ∫_0^1 g(x) dx` on `L_2((0, 1))`. -/
def l2Integral : L2Unit →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x in Set.Ioo (0 : ℝ) 1, g x
      map_add' := fun g₁ g₂ ↦ by
        rw [integral_congr_ae (Lp.coeFn_add g₁ g₂)]
        exact integral_add ((Lp.memLp g₁).integrable one_le_two)
          ((Lp.memLp g₂).integrable one_le_two)
      map_smul' := fun c g ↦ by
        rw [integral_congr_ae (Lp.coeFn_smul c g), RingHom.id_apply]
        exact integral_smul c (g : ℝ → ℝ) }
    1 fun g ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_setIntegral_Ioo_le_norm g

theorem l2Integral_def (g : L2Unit) :
    l2Integral g = ∫ x in Set.Ioo (0 : ℝ) 1, g x := by
  rw [l2Integral]; rfl

@[simp] theorem l2Integral_apply (g : L2Unit) :
    l2Integral g = ∫ x in Set.Ioo (0 : ℝ) 1, g x :=
  l2Integral_def g

theorem l2Integral_eq_intervalIntegral (g : L2Unit) :
    l2Integral g = ∫ x in (0 : ℝ)..1, g x := by
  rw [l2Integral_apply, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem norm_l2Integral_le (g : L2Unit) : ‖l2Integral g‖ ≤ ‖g‖ := by
  rw [l2Integral_apply]
  exact norm_setIntegral_Ioo_le_norm g

/-- Integration solution operator `u ↦ ∫_0^1 u(x) dx` on `W_2^1([0, 1])`. -/
def sobolevIntegral : W12Unit →L[ℝ] ℝ := l2Integral.comp sobolevEmbedL2

theorem sobolevIntegral_def :
    sobolevIntegral = l2Integral.comp sobolevEmbedL2 := by
  rw [sobolevIntegral]

theorem sobolevIntegral_apply (u : W12Unit) :
    sobolevIntegral u = ∫ x in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.value u x := by
  rw [sobolevIntegral_def, ContinuousLinearMap.comp_apply, sobolevEmbedL2_apply, l2Integral_apply]

theorem sobolevIntegral_eq_l2Integral (u : W12Unit) :
    sobolevIntegral u = l2Integral (sobolevEmbedL2 u) := by
  rw [sobolevIntegral_def, ContinuousLinearMap.comp_apply]

theorem sobolevIntegral_eq_intervalIntegral (u : W12Unit) :
    sobolevIntegral u = ∫ x in (0 : ℝ)..1, TauCeti.W1p.value u x := by
  rw [sobolevIntegral_apply, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

theorem norm_sobolevIntegral_le (u : W12Unit) : ‖sobolevIntegral u‖ ≤ ‖u‖ :=
  (norm_l2Integral_le (sobolevEmbedL2 u)).trans (norm_sobolevEmbedL2_le u)

theorem isLinearMap_sobolevIntegral : IsLinearMap ℝ (sobolevIntegral : W12Unit → ℝ) :=
  ⟨fun u v ↦ sobolevIntegral.map_add u v, fun c u ↦ sobolevIntegral.map_smul c u⟩

/-- Standard information `Λ^std` on `W_2^1([0, 1])`: point evaluations of the continuous
representative on `[0, 1]`. -/
def standardInfoW12 : Set (W12Unit → ℝ) :=
  { L | ∃ x : Set.Icc (0 : ℝ) 1, L = fun u ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u x }

theorem standardInfoW12_def :
    standardInfoW12 =
      { L | ∃ x : Set.Icc (0 : ℝ) 1,
        L = fun u ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u x } := by
  rw [standardInfoW12]

@[simp] theorem mem_standardInfoW12_iff (L : W12Unit → ℝ) :
    L ∈ standardInfoW12 ↔
      ∃ x : Set.Icc (0 : ℝ) 1,
        L = fun u ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u x := by
  rw [standardInfoW12_def]; rfl

theorem isLinearMap_of_mem_standardInfoW12 {L : W12Unit → ℝ} (hL : L ∈ standardInfoW12) :
    IsLinearMap ℝ L := by
  rcases hL with ⟨x, rfl⟩
  exact ⟨fun u v ↦ by simp, fun c u ↦ by simp⟩

theorem standardInfoW12_nonempty : standardInfoW12.Nonempty :=
  ⟨fun u ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u ⟨0, left_mem_Icc.mpr zero_le_one⟩,
    ⟨0, left_mem_Icc.mpr zero_le_one⟩, rfl⟩

/-- The inverse Poincaré cone `𝒞_t = { f ∈ W_2^1([0, 1]) | ‖f'‖₂ ≤ t * ‖f‖₂ }`. -/
def invPoincareCone (t : ℝ) : Set W12Unit :=
  { u | ‖TauCeti.W1p.gradient u‖ ≤ t * ‖TauCeti.W1p.value u‖ }

theorem invPoincareCone_def (t : ℝ) :
    invPoincareCone t = { u | ‖TauCeti.W1p.gradient u‖ ≤ t * ‖TauCeti.W1p.value u‖ } := by
  rw [invPoincareCone]

@[simp] theorem mem_invPoincareCone_iff (t : ℝ) (u : W12Unit) :
    u ∈ invPoincareCone t ↔ ‖TauCeti.W1p.gradient u‖ ≤ t * ‖TauCeti.W1p.value u‖ := by
  rw [invPoincareCone_def]; rfl

@[simp] theorem zero_mem_invPoincareCone (t : ℝ) : (0 : W12Unit) ∈ invPoincareCone t := by
  rw [mem_invPoincareCone_iff, ← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.valueL_apply]
  simp

theorem neg_mem_invPoincareCone {t : ℝ} {u : W12Unit} (hu : u ∈ invPoincareCone t) :
    -u ∈ invPoincareCone t := by
  rw [mem_invPoincareCone_iff] at hu ⊢
  rwa [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.valueL_apply, map_neg, map_neg, norm_neg,
    norm_neg, TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]

theorem constW12_mem_invPoincareCone {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    constW12 c ∈ invPoincareCone t := by
  rw [mem_invPoincareCone_iff, ← sobolevDerivL2_apply, sobolevDerivL2_constW12, norm_zero,
    ← sobolevEmbedL2_apply, norm_sobolevEmbedL2_constW12]
  exact mul_nonneg ht (abs_nonneg c)

theorem isCone_invPoincareCone (t : ℝ) : IsCone ℝ (invPoincareCone t) := by
  intro u hu r hr
  rw [mem_invPoincareCone_iff] at hu ⊢
  rw [RCLike.ofReal_real_eq_id, id, ← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.valueL_apply,
    map_smul, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
    TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]
  calc r * ‖TauCeti.W1p.gradient u‖
      ≤ r * (t * ‖TauCeti.W1p.value u‖) := mul_le_mul_of_nonneg_left hu hr.le
    _ = t * (r * ‖TauCeti.W1p.value u‖) := by ring

/-- Every element of `invPoincareCone t` satisfies `‖u‖ ≤ √(1 + t²) * ‖sobolevEmbedL2 u‖`
(`L1212-1213`). -/
theorem invPoincareCone_subset_inflationCone (t : ℝ) :
    invPoincareCone t ⊆ inflationCone sobolevEmbedL2 (Real.sqrt (1 + t ^ 2)) := by
  intro u hu
  rw [mem_invPoincareCone_iff] at hu
  rw [mem_inflationCone_iff, sobolevEmbedL2_apply]
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt (1 + t ^ 2) * ‖TauCeti.W1p.value u‖) ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u, mul_pow,
      Real.sq_sqrt (by positivity)]
    rcases le_or_gt 0 t with ht | ht
    · have hg : ‖TauCeti.W1p.gradient u‖ ^ 2 ≤ (t * ‖TauCeti.W1p.value u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu 2
      nlinarith
    · have hval0 : ‖TauCeti.W1p.value u‖ = 0 := by
        nlinarith [norm_nonneg (TauCeti.W1p.gradient u), norm_nonneg (TauCeti.W1p.value u)]
      have hgrad0 : ‖TauCeti.W1p.gradient u‖ = 0 := by
        nlinarith [norm_nonneg (TauCeti.W1p.gradient u), norm_nonneg (TauCeti.W1p.value u)]
      rw [hval0, hgrad0]; ring_nf; rfl
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

theorem generalConeAss_sobolevEmbedL2 {t : ℝ} (ht : 0 < t) :
    GeneralConeAss ℝ sobolevEmbedL2 sobolevEmbedL2 standardInfoW12 t :=
  ⟨ht, isLinearMap_sobolevEmbedL2, isLinearMap_sobolevEmbedL2,
    fun _ hL ↦ isLinearMap_of_mem_standardInfoW12 hL⟩

theorem generalConeAss_sobolevIntegral {t : ℝ} (ht : 0 < t) :
    GeneralConeAss ℝ sobolevIntegral sobolevEmbedL2 standardInfoW12 t :=
  ⟨ht, isLinearMap_sobolevIntegral, isLinearMap_sobolevEmbedL2,
    fun _ hL ↦ isLinearMap_of_mem_standardInfoW12 hL⟩

end SobolevDomain

/-! ### 2. Midpoint Piecewise-Constant Interpolation, `comp(ε)`, and Non-Uniformity -/

section MidpointAndComplexity

local instance instIsFiniteMeasureIooUnitMid :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩

private def midpointNode (n : ℕ) (hn : 0 < n) (j : Fin n) : Set.Icc (0 : ℝ) 1 :=
  ⟨((j : ℝ) + 1 / 2) / n, by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hj_le : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    exact ⟨div_nonneg (by positivity) hn_pos.le,
      (div_le_one hn_pos).mpr (by linarith)⟩⟩

private def piecewiseMidpointFun (n : ℕ) (y : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin n, (Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n)).indicator (fun _ ↦ y j) x

private lemma memLp_piecewiseMidpointFun (n : ℕ) (y : Fin n → ℝ) :
    MemLp (piecewiseMidpointFun n y) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hm : Measurable (piecewiseMidpointFun n y) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.indicator measurableSet_Ioc
  refine MemLp.of_bound hm.aestronglyMeasurable (∑ j : Fin n, |y j|)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact (norm_indicator_le_norm_self _ _).trans (by simp [Real.norm_eq_abs])

private lemma piecewiseMidpointFun_eq_of_mem_Ioc (n : ℕ) (hn : 0 < n) (j : Fin n) {x : ℝ}
    (hx : x ∈ Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n)) (y : Fin n → ℝ) :
    piecewiseMidpointFun n y x = y j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [piecewiseMidpointFun, Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hx _
  · intro k _ hkj
    refine Set.indicator_of_notMem ?_ _
    intro hxk
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt
    · have hk1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      have hle : ((k : ℝ) + 1) / n ≤ (j : ℝ) / n := div_le_div_of_nonneg_right hk1 hn_pos.le
      linarith [hx.1, hxk.2]
    · have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
      have hle : ((j : ℝ) + 1) / n ≤ (k : ℝ) / n := div_le_div_of_nonneg_right hj1 hn_pos.le
      linarith [hx.2, hxk.1]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The `n`-point midpoint piecewise-constant interpolation algorithm
`midpointApproxW12 n hn : Alg n ℝ W12Unit L2Unit standardInfoW12`. -/
def midpointApproxW12 (n : ℕ) (hn : 0 < n) : Alg n ℝ W12Unit L2Unit standardInfoW12 where
  info := InfoMapping.nonAdaptive
    (fun j u ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u (midpointNode n hn j))
    (fun j ↦ (mem_standardInfoW12_iff _).mpr ⟨midpointNode n hn j, rfl⟩)
  recovery y := (memLp_piecewiseMidpointFun n y).toLp (piecewiseMidpointFun n y)

theorem midpointApproxW12_info_eval (n : ℕ) (hn : 0 < n) (u : W12Unit) (j : Fin n) :
    (midpointApproxW12 n hn).info.eval u j =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one u
        ⟨((j : ℝ) + 1 / 2) / n, by
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hj_le : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
          exact ⟨div_nonneg (by positivity) hn_pos.le,
            (div_le_one hn_pos).mpr (by linarith)⟩⟩ := by
  simp only [midpointApproxW12, InfoMapping.nonAdaptive_eval]
  rfl

theorem midpointApproxW12_isNonAdaptive (n : ℕ) (hn : 0 < n) :
    (midpointApproxW12 n hn).info.IsNonAdaptive :=
  InfoMapping.isNonAdaptive_nonAdaptive _ _

private lemma midpointApproxW12_eval_ae (n : ℕ) (hn : 0 < n) (u : W12Unit) :
    ((midpointApproxW12 n hn).eval u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      piecewiseMidpointFun n
        (fun j ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u (midpointNode n hn j)) := by
  let y : Fin n → ℝ :=
    fun j ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u (midpointNode n hn j)
  have hev : (midpointApproxW12 n hn).info.eval u = y := by
    ext j
    simp [midpointApproxW12, InfoMapping.nonAdaptive_eval, y]
  change ((memLp_piecewiseMidpointFun n ((midpointApproxW12 n hn).info.eval u)).toLp _ :
      ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] _
  rw [hev]
  exact (memLp_piecewiseMidpointFun n y).coeFn_toLp

private lemma intervalIntegral_sub_sq_le_sq_mul_integral_grad_sq (u : W12Unit) {p q c : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) (hc : c ∈ Set.Icc p q) :
    ∫ x in p..q,
        (TauCeti.W1p.intervalRepresentativeL zero_lt_one u (Set.projIcc 0 1 zero_le_one x) -
          TauCeti.W1p.intervalRepresentativeL zero_lt_one u
            ⟨c, ⟨hp0.trans hc.1, hc.2.trans hq1⟩⟩) ^ 2 ≤
      (q - p) ^ 2 * ∫ τ in p..q, TauCeti.W1p.gradient u τ ^ 2 := by
  let w := TauCeti.W1p.intervalRepresentativeL zero_lt_one u
  let wExt : ℝ → ℝ := fun x ↦ w (Set.projIcc 0 1 zero_le_one x)
  let g : ℝ → ℝ := fun τ ↦ TauCeti.W1p.gradient u τ
  have hc01 : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.trans hc.1, hc.2.trans hq1⟩
  have hg_mem_Ioc01 : MemLp g 2 (volume.restrict (Set.Ioc 0 1)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact Lp.memLp (TauCeti.W1p.gradient u)
  have hg_mem_Ioc : MemLp g 2 (volume.restrict (Set.Ioc p q)) :=
    hg_mem_Ioc01.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc hp0 hq1) le_rfl)
  have hfin_Ioc : IsFiniteMeasure (volume.restrict (Set.Ioc p q)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (μ := volume.restrict (Set.Ioc p q)) (memLp_const (1 : ℝ)) hg_mem_Ioc.norm
  have h1 : ∫ _τ in Set.Ioc p q, (1 : ℝ) ^ 2 = q - p := by
    simp [measureReal_def, Real.volume_Ioc, sub_nonneg.mpr hpq]
  simp only [one_mul, h1, Real.norm_eq_abs, sq_abs] at hcs
  have hpt : ∀ x ∈ Set.Icc p q,
      (wExt x - w ⟨c, hc01⟩) ^ 2 ≤ (q - p) * ∫ τ in Set.Ioc p q, g τ ^ 2 := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.trans hx.1, hx.2.trans hq1⟩
    have hftc : w ⟨x, hx01⟩ - w ⟨c, hc01⟩ = ∫ τ in c..x, g τ :=
      (TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one u
        ⟨c, hc01⟩ ⟨x, hx01⟩).symm
    have hwExt : wExt x = w ⟨x, hx01⟩ := by
      simp [wExt, Set.projIcc_of_mem zero_le_one hx01]
    have hsub_uIoc : Set.uIoc c x ⊆ Set.Ioc p q := fun τ hτ ↦
      ⟨lt_of_le_of_lt (le_min hc.1 hx.1) hτ.1, le_trans hτ.2 (max_le hc.2 hx.2)⟩
    have hg_abs_int : IntegrableOn (fun τ ↦ |g τ|) (Set.Ioc p q) volume :=
      (hg_mem_Ioc.integrable one_le_two).norm
    have hle_int : |wExt x - w ⟨c, hc01⟩| ≤ ∫ τ in Set.Ioc p q, |g τ| := by
      rw [hwExt, hftc]
      calc |∫ τ in c..x, g τ|
          = ‖∫ τ in c..x, g τ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ τ in Set.uIoc c x, ‖g τ‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ = ∫ τ in Set.uIoc c x, |g τ| := by simp_rw [Real.norm_eq_abs]
        _ ≤ ∫ τ in Set.Ioc p q, |g τ| :=
            setIntegral_mono_set hg_abs_int (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Filter.Eventually.of_forall fun _ hτ ↦ hsub_uIoc hτ)
    have hsq1 : (wExt x - w ⟨c, hc01⟩) ^ 2 ≤ (∫ τ in Set.Ioc p q, |g τ|) ^ 2 := by
      rw [← sq_abs (wExt x - w ⟨c, hc01⟩)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle_int 2
    exact hsq1.trans hcs
  have hw_cont : ContinuousOn (fun x ↦ (wExt x - w ⟨c, hc01⟩) ^ 2) (Set.Icc p q) := by
    have h1c : Continuous wExt := w.continuous.comp continuous_projIcc
    exact ((h1c.sub continuous_const).pow 2).continuousOn
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hpq
    (hw_cont.intervalIntegrable_of_Icc hpq) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    ← intervalIntegral.integral_of_le hpq] at hmono
  exact hmono.trans_eq (by ring)

private lemma intervalIntegral_sub_midpoint_sq_le (n : ℕ) (hn : 0 < n) (j : Fin n) (u : W12Unit) :
    ∫ x in ((j : ℝ) / n)..(((j : ℝ) + 1) / n),
        (TauCeti.W1p.intervalRepresentativeL zero_lt_one u (Set.projIcc 0 1 zero_le_one x) -
          TauCeti.W1p.intervalRepresentativeL zero_lt_one u (midpointNode n hn j)) ^ 2 ≤
      (1 / (2 * (n : ℝ))) ^ 2 *
        ∫ τ in ((j : ℝ) / n)..(((j : ℝ) + 1) / n), TauCeti.W1p.gradient u τ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hj_le : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
  set a : ℝ := (j : ℝ) / n
  set b : ℝ := ((j : ℝ) + 1) / n
  set m : ℝ := ((j : ℝ) + 1 / 2) / n
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hb1 : b ≤ 1 := (div_le_one hn_pos).mpr hj_le
  have ham : a ≤ m := div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hmb : m ≤ b := div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hma_eq : m - a = 1 / (2 * (n : ℝ)) := by dsimp [a, m]; field_simp; ring
  have hbm_eq : b - m = 1 / (2 * (n : ℝ)) := by dsimp [m, b]; field_simp; ring
  have hm_node : (⟨m, ⟨ha0.trans ham, hmb.trans hb1⟩⟩ : Set.Icc (0 : ℝ) 1) =
      midpointNode n hn j := rfl
  let w := TauCeti.W1p.intervalRepresentativeL zero_lt_one u
  let f : ℝ → ℝ := fun x ↦
    (w (Set.projIcc 0 1 zero_le_one x) - w (midpointNode n hn j)) ^ 2
  have hf_int : ∀ {p q : ℝ}, p ≤ q → IntervalIntegrable f volume p q := fun _ ↦
    ((w.continuous.comp continuous_projIcc |>.sub continuous_const).pow 2).intervalIntegrable _ _
  have hg_mem_Ioc01 :
      MemLp (fun τ ↦ TauCeti.W1p.gradient u τ) 2 (volume.restrict (Set.Ioc 0 1)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact Lp.memLp (TauCeti.W1p.gradient u)
  have hg_sq_int : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 →
      IntervalIntegrable (fun τ ↦ TauCeti.W1p.gradient u τ ^ 2) volume p q :=
    fun {p q} hp0 hpq hq1 ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
      have hmem := hg_mem_Ioc01.mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc hp0 hq1) le_rfl)
      change Integrable (fun τ ↦ TauCeti.W1p.gradient u τ ^ 2) (volume.restrict (Set.Ioc p q))
      simpa only [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow two_ne_zero
  have h1 := intervalIntegral_sub_sq_le_sq_mul_integral_grad_sq u ha0 ham (hmb.trans hb1)
    ⟨ham, le_rfl⟩
  have h2 := intervalIntegral_sub_sq_le_sq_mul_integral_grad_sq u (ha0.trans ham) hmb hb1
    ⟨le_rfl, hmb⟩
  rw [hm_node] at h1 h2
  rw [hma_eq] at h1
  rw [hbm_eq] at h2
  have hf_add := (intervalIntegral.integral_add_adjacent_intervals
    (hf_int ham) (hf_int hmb)).symm
  have hg_add := (intervalIntegral.integral_add_adjacent_intervals
    (hg_sq_int ha0 ham (hmb.trans hb1)) (hg_sq_int (ha0.trans ham) hmb hb1)).symm
  change ∫ x in a..b, f x ≤ (1 / (2 * (n : ℝ))) ^ 2 * ∫ τ in a..b, TauCeti.W1p.gradient u τ ^ 2
  rw [hf_add, hg_add, mul_add]
  exact add_le_add h1 h2

/-- Full-space error bound for midpoint piecewise-constant interpolation (`L1215-1219`):
`‖sobolevEmbedL2 u - (midpointApproxW12 n hn).eval u‖ ≤ (1 / (2n)) * ‖sobolevDerivL2 u‖`
and hence `≤ (1 / (2n)) * ‖u‖`. -/
theorem midpointApproxW12_norm_sub_le_deriv (n : ℕ) (hn : 0 < n) (u : W12Unit) :
    ‖sobolevEmbedL2 u - (midpointApproxW12 n hn).eval u‖ ≤
      (1 / (2 * (n : ℝ))) * ‖sobolevDerivL2 u‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let w := TauCeti.W1p.intervalRepresentativeL zero_lt_one u
  let wExt : ℝ → ℝ := fun x ↦ w (Set.projIcc 0 1 zero_le_one x)
  let y : Fin n → ℝ := fun j ↦ w (midpointNode n hn j)
  let pFun : ℝ → ℝ := piecewiseMidpointFun n y
  have hsub_ae : ((sobolevEmbedL2 u - (midpointApproxW12 n hn).eval u : L2Unit) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] fun x ↦ wExt x - pFun x := by
    have hv := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u
    have ha := midpointApproxW12_eval_ae n hn u
    filter_upwards [Lp.coeFn_sub (sobolevEmbedL2 u) ((midpointApproxW12 n hn).eval u), hv, ha]
      with x hsub hvx hax
    rw [hsub, Pi.sub_apply, sobolevEmbedL2_apply, hvx, hax]
  have hnorm_sq : ‖sobolevEmbedL2 u - (midpointApproxW12 n hn).eval u‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, (wExt x - pFun x) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hsub_ae] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hsub_int : ∀ k < n, IntervalIntegrable (fun x ↦ (wExt x - pFun x) ^ 2) volume
      ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) := fun k hk ↦ by
    have hle : ((k : ℝ) / n) ≤ (((k + 1 : ℕ) : ℝ) / n) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn_pos.le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle, Nat.cast_add, Nat.cast_one]
    have hcont : IntegrableOn (fun x ↦ (wExt x - y ⟨k, hk⟩) ^ 2)
        (Set.Ioc ((k : ℝ) / n) (((k : ℝ) + 1) / n)) volume := by
      have hc : ContinuousOn (fun x ↦ (wExt x - y ⟨k, hk⟩) ^ 2)
          (Set.Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n)) :=
        ((w.continuous.comp continuous_projIcc |>.sub continuous_const).pow 2).continuousOn
      exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine hcont.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
    have hp : pFun x = y ⟨k, hk⟩ := piecewiseMidpointFun_eq_of_mem_Ioc n hn ⟨k, hk⟩ hx y
    rw [hp]
  have hsum_err : ∫ x in (0 : ℝ)..1, (wExt x - pFun x) ^ 2 =
      ∑ j : Fin n, ∫ x in ((j : ℝ) / n)..(((j : ℝ) + 1) / n), (wExt x - y j) ^ 2 := by
    have hsum := (intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ) / n) (n := n)
      (f := fun x ↦ (wExt x - pFun x) ^ 2) hsub_int).symm
    have hn1 : (n : ℝ) / n = 1 := div_self hn_pos.ne'
    simp only [Nat.cast_zero, zero_div, hn1, Nat.cast_add, Nat.cast_one] at hsum
    rw [hsum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hle : ((j : ℝ) / n) ≤ (((j : ℝ) + 1) / n) :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    change (wExt x - piecewiseMidpointFun n y x) ^ 2 = _
    rw [piecewiseMidpointFun_eq_of_mem_Ioc n hn j hx y]
  have hg_mem_Ioc01 :
      MemLp (fun τ ↦ TauCeti.W1p.gradient u τ) 2 (volume.restrict (Set.Ioc 0 1)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact Lp.memLp (TauCeti.W1p.gradient u)
  have hsum_grad : ∑ j : Fin n,
      ∫ τ in ((j : ℝ) / n)..(((j : ℝ) + 1) / n), TauCeti.W1p.gradient u τ ^ 2 =
      ‖sobolevDerivL2 u‖ ^ 2 := by
    have hg_int : ∀ k < n, IntervalIntegrable (fun τ ↦ TauCeti.W1p.gradient u τ ^ 2) volume
        ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) := fun k hk ↦ by
      have hk0 : 0 ≤ (k : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have hk1 : (((k + 1 : ℕ) : ℝ)) / n ≤ 1 :=
        (div_le_one hn_pos).mpr (by exact_mod_cast hk)
      have hle : (k : ℝ) / n ≤ (((k + 1 : ℕ) : ℝ)) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn_pos.le
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      have hmem := hg_mem_Ioc01.mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc hk0 hk1) le_rfl)
      change Integrable (fun τ ↦ TauCeti.W1p.gradient u τ ^ 2)
        (volume.restrict (Set.Ioc ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)))
      simpa only [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow two_ne_zero
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ) / n) (n := n)
      (f := fun τ ↦ TauCeti.W1p.gradient u τ ^ 2) hg_int
    have hn1 : (n : ℝ) / n = 1 := div_self hn_pos.ne'
    simp only [Nat.cast_zero, zero_div, hn1, Nat.cast_add, Nat.cast_one] at hsum
    have hfin := Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦
        ∫ τ in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), TauCeti.W1p.gradient u τ ^ 2) n
    rw [hfin, hsum, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, sobolevDerivL2_apply]
    simpa [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient u)
  have hsq_le : ‖sobolevEmbedL2 u - (midpointApproxW12 n hn).eval u‖ ^ 2 ≤
      ((1 / (2 * (n : ℝ))) * ‖sobolevDerivL2 u‖) ^ 2 := by
    rw [hnorm_sq, hsum_err, mul_pow, ← hsum_grad, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ intervalIntegral_sub_midpoint_sq_le n hn j u
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le

theorem midpointApproxW12_norm_sub_le (n : ℕ) (hn : 0 < n) (u : W12Unit) :
    ‖sobolevEmbedL2 u - (midpointApproxW12 n hn).eval u‖ ≤ (1 / (2 * (n : ℝ))) * ‖u‖ :=
  (midpointApproxW12_norm_sub_le_deriv n hn u).trans
    (mul_le_mul_of_nonneg_left (norm_sobolevDerivL2_le u) (by positivity))

/-- Worst-case error of `n`-point midpoint piecewise-constant interpolation on the `W_2^1([0, 1])`
unit ball is at most `1 / (2n)`. -/
theorem midpointApproxW12_err (n : ℕ) (hn : 0 < n) :
    worstCaseErr (midpointApproxW12 n hn).eval sobolevEmbedL2 (Metric.closedBall (0 : W12Unit) 1) ≤
      ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
  rw [worstCaseErr_def]
  refine iSup₂_le fun u hu ↦ ?_
  have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  have hle : ‖sobolevEmbedL2 u - (midpointApproxW12 n hn).eval u‖ ≤ 1 / (2 * (n : ℝ)) :=
    (midpointApproxW12_norm_sub_le n hn u).trans
      (mul_le_of_le_one_right (by positivity) hu1)
  simpa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] using ENNReal.ofReal_le_ofReal hle

/-- The embedding `S : W_2^1([0, 1]) → L_2((0, 1))` is uniformly solvable on the `W_2^1` unit
ball with standard information `Λ^std`. -/
theorem isUniformlySolvable_sobolevEmbedL2 :
    IsUniformlySolvable (𝕂 := ℝ) sobolevEmbedL2 (Metric.closedBall (0 : W12Unit) 1)
      standardInfoW12 := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mul_pos two_pos hε)
  refine ⟨n + 1, midpointApproxW12 (n + 1) (Nat.succ_pos n), ?_⟩
  refine (midpointApproxW12_err (n + 1) (Nat.succ_pos n)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Nat.cast_add, Nat.cast_one]
  calc 1 / (2 * ((n : ℝ) + 1)) = (1 / ((n : ℝ) + 1)) / 2 := by field_simp
    _ ≤ (2 * ε) / 2 := by gcongr
    _ = ε := by ring

/-- Explicit complexity bound `comp(ε, S, B_{W_2^1}, Λ^std) ≤ ⌈1 / (2ε)⌉` for all `ε > 0`. -/
theorem infoComp_sobolevEmbedL2_le {ε : ℝ} (hε : 0 < ε) :
    infoComp ε sobolevEmbedL2 (Metric.closedBall (0 : W12Unit) 1) standardInfoW12 ≤
      (Nat.ceil (1 / (2 * ε)) : ℕ∞) := by
  set n : ℕ := Nat.ceil (1 / (2 * ε))
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (by positivity)
  refine infoComp_le_coe_of_exists ⟨midpointApproxW12 n hn_pos, ?_⟩
  refine (midpointApproxW12_err n hn_pos).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn_ge : 1 / (2 * ε) ≤ (n : ℝ) := Nat.le_ceil _
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  rw [div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ (n : ℝ) * (2 * ε) := (div_le_iff₀ (by positivity)).mp hn_ge
  linarith

/-- Complexity bound `comp(ε, S, B_{W_2^1}, Λ^std) ≤ 1 * ε⁻¹` (`c = 1`) for all `ε > 0`
(`L1215-1219`). -/
theorem infoComp_sobolevEmbedL2_le_inv {ε : ℝ} (hε : 0 < ε) :
    (infoComp ε sobolevEmbedL2 (Metric.closedBall (0 : W12Unit) 1) standardInfoW12 : ℝ≥0∞) ≤
      ENNReal.ofReal (1 * ε⁻¹) := by
  rw [one_mul]
  rcases le_or_gt 1 ε with h1 | hlt1
  · let A0 : Alg 0 ℝ W12Unit L2Unit standardInfoW12 :=
      ⟨nonempty_infoMapping_zero.some, fun _ ↦ 0⟩
    have hA0 : worstCaseErr A0.eval sobolevEmbedL2 (Metric.closedBall (0 : W12Unit) 1) ≤
        ENNReal.ofReal ε := by
      rw [worstCaseErr_def]
      refine iSup₂_le fun u hu ↦ ?_
      have hle : ‖sobolevEmbedL2 u - A0.eval u‖ ≤ ε := by
        change ‖sobolevEmbedL2 u - 0‖ ≤ ε
        rw [sub_zero]
        exact (norm_sobolevEmbedL2_le u).trans ((mem_closedBall_zero_iff.mp hu).trans h1)
      simpa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] using ENNReal.ofReal_le_ofReal hle
    have h0 : infoComp ε sobolevEmbedL2 (Metric.closedBall (0 : W12Unit) 1) standardInfoW12 = 0 :=
      le_antisymm (infoComp_le_coe_of_exists ⟨A0, hA0⟩) zero_le
    rw [h0, ENat.toENNReal_zero]
    exact zero_le
  · refine (ENat.toENNReal_mono (infoComp_sobolevEmbedL2_le hε)).trans ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt (1 / 2) ε with hhalf | hlthalf
    · have hle1 : 1 / (2 * ε) ≤ ((1 : ℕ) : ℝ) := by
        rw [Nat.cast_one]
        exact (div_le_one (by positivity)).mpr (by linarith)
      have hceil1 : (Nat.ceil (1 / (2 * ε)) : ℝ) ≤ 1 := by
        exact_mod_cast (Nat.ceil_le.mpr hle1)
      exact hceil1.trans ((one_le_inv₀ hε).mpr hlt1.le)
    · have hceil_lt : (Nat.ceil (1 / (2 * ε)) : ℝ) < 1 / (2 * ε) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1lt : (1 : ℝ) < 1 / (2 * ε) := (one_lt_div (by positivity)).mpr (by linarith)
      calc (Nat.ceil (1 / (2 * ε)) : ℝ)
          ≤ 1 / (2 * ε) + 1 := hceil_lt.le
        _ ≤ 1 / (2 * ε) + 1 / (2 * ε) := by linarith
        _ = ε⁻¹ := by field_simp; ring

/-! #### Non-uniform solvability on `invPoincareCone t` (`L405`) -/

private lemma exists_gap_interval (X : Finset ℝ) (n : ℕ) (hX : X.card ≤ n) :
    ∃ k : Fin (n + 1),
      ∀ x ∈ X, x ∉ Set.Ioo ((k : ℝ) / (n + 1)) (((k : ℝ) + 1) / (n + 1)) := by
  by_contra h
  push Not at h
  choose f hfX hfI using h
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    by_contra hne
    have h1 := hfI k₁
    have h2 := heq ▸ hfI k₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      have hle : ((k₁ : ℝ) + 1) / (n + 1) ≤ (k₂ : ℝ) / (n + 1) :=
        div_le_div_of_nonneg_right hk (by positivity)
      linarith [h1.2, h2.1]
    · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      have hle : ((k₂ : ℝ) + 1) / (n + 1) ≤ (k₁ : ℝ) / (n + 1) :=
        div_le_div_of_nonneg_right hk (by positivity)
      linarith [h1.1, h2.2]
  have hcard : (Finset.univ : Finset (Fin (n + 1))).card ≤ X.card :=
    Finset.card_le_card_of_injOn f (fun k _ ↦ hfX k) (fun k₁ _ k₂ _ heq ↦ hinj heq)
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

private lemma hasDerivAt_tent_off_three {a b : ℝ} (hab : a < b) :
    let m : ℝ := (a + b) / 2
    let h : ℝ := (b - a) / 2
    let tent : ℝ → ℝ := fun x ↦ max 0 (1 - |x - m| / h)
    let tent' : ℝ → ℝ := fun x ↦
      if x ∈ Set.Ioo a m then 1 / h else if x ∈ Set.Ioo m b then -(1 / h) else 0
    ∀ x ∉ ({a, m, b} : Set ℝ), HasDerivAt tent (tent' x) x := by
  intro m h tent tent' x hx
  have hh : 0 < h := by dsimp [h]; linarith
  have hx_ne : x ≠ a ∧ x ≠ m ∧ x ≠ b := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2⟩
  rcases lt_or_gt_of_ne hx_ne.1 with hxa | hax
  · have hlt : 1 - |x - m| / h < 0 := by
      have hxlt : m - x > h := by dsimp [m, h]; linarith
      have : |x - m| > h := by rw [abs_of_neg (by dsimp [m] at *; linarith)]; linarith
      linarith [(one_lt_div hh).mpr this]
    have hnot1 : x ∉ Set.Ioo a m := fun hmem ↦ by linarith [hmem.1]
    have hnot2 : x ∉ Set.Ioo m b := fun hmem ↦ by dsimp [m] at hmem; linarith [hmem.1, hab]
    simp only [tent', hnot1, ↓reduceIte, hnot2]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ y in nhds x, 1 - |y - m| / h < 0 :=
      (by fun_prop : Continuous fun y : ℝ ↦ 1 - |y - m| / h).continuousAt.eventually
        (Iio_mem_nhds hlt)
    exact hev.mono fun y hy ↦ max_eq_left hy.le
  · rcases lt_or_gt_of_ne hx_ne.2.1 with hxm | hmx
    · have hmem : x ∈ Set.Ioo a m := ⟨hax, hxm⟩
      have hnot2 : x ∉ Set.Ioo m b := fun hm2 ↦ by linarith [hm2.1]
      simp only [tent', hmem, ↓reduceIte]
      have hd : HasDerivAt (fun y : ℝ ↦ 1 + (y - m) / h) (1 / h) x := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_id x).sub_const m).mul_const h⁻¹ |>.const_add 1
      refine hd.congr_of_eventuallyEq ?_
      have hev : ∀ᶠ y in nhds x, y ∈ Set.Ioo a m :=
        isOpen_Ioo.mem_nhds hmem
      refine hev.mono fun y hy ↦ ?_
      have hpos : 0 ≤ 1 - |y - m| / h := by
        have hlt_h : |y - m| ≤ h := by
          rw [abs_of_neg (by linarith [hy.2])]; dsimp [m, h] at *; linarith [hy.1]
        linarith [(div_le_one hh).mpr hlt_h]
      dsimp only [tent]
      rw [max_eq_right hpos, abs_of_neg (by linarith [hy.2])]
      ring
    · rcases lt_or_gt_of_ne hx_ne.2.2 with hxb | hbx
      · have hnot1 : x ∉ Set.Ioo a m := fun hm1 ↦ by linarith [hm1.2]
        have hmem : x ∈ Set.Ioo m b := ⟨hmx, hxb⟩
        simp only [tent', hnot1, ↓reduceIte, hmem]
        have hd : HasDerivAt (fun y : ℝ ↦ 1 - (y - m) / h) (-(1 / h)) x := by
          simpa [div_eq_mul_inv] using
            (((hasDerivAt_id x).sub_const m).mul_const h⁻¹).const_sub 1
        refine hd.congr_of_eventuallyEq ?_
        have hev : ∀ᶠ y in nhds x, y ∈ Set.Ioo m b :=
          isOpen_Ioo.mem_nhds hmem
        refine hev.mono fun y hy ↦ ?_
        have hpos : 0 ≤ 1 - |y - m| / h := by
          have hlt_h : |y - m| ≤ h := by
            rw [abs_of_pos (by linarith [hy.1])]; dsimp [m, h] at *; linarith [hy.2]
          linarith [(div_le_one hh).mpr hlt_h]
        dsimp only [tent]
        rw [max_eq_right hpos, abs_of_pos (by linarith [hy.1])]
      · have hlt : 1 - |x - m| / h < 0 := by
          have hxgt : x - m > h := by dsimp [m, h]; linarith
          have : |x - m| > h := by rw [abs_of_pos (by dsimp [m] at *; linarith)]; linarith
          linarith [(one_lt_div hh).mpr this]
        have hnot1 : x ∉ Set.Ioo a m := fun hm1 ↦ by linarith [hm1.2]
        have hnot2 : x ∉ Set.Ioo m b := fun hm2 ↦ by linarith [hm2.2]
        simp only [tent', hnot1, ↓reduceIte, hnot2]
        refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
        have hev : ∀ᶠ y in nhds x, 1 - |y - m| / h < 0 :=
          (by fun_prop : Continuous fun y : ℝ ↦ 1 - |y - m| / h).continuousAt.eventually
            (Iio_mem_nhds hlt)
        exact hev.mono fun y hy ↦ max_eq_left hy.le

private lemma exists_w12_tent_on_subinterval {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    ∃ v : W12Unit,
      (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ TauCeti.W1p.intervalRepresentativeL zero_lt_one v t) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, t.1 ∉ Set.Ioo a b →
        TauCeti.W1p.intervalRepresentativeL zero_lt_one v t = 0) ∧
      Real.sqrt ((b - a) / 8) ≤ ‖sobolevEmbedL2 v‖ ∧
      ‖sobolevDerivL2 v‖ ≤ Real.sqrt (4 / (b - a)) := by
  let m : ℝ := (a + b) / 2
  let h : ℝ := (b - a) / 2
  have hh : 0 < h := by dsimp [h]; linarith
  let tent : ℝ → ℝ := fun x ↦ max 0 (1 - |x - m| / h)
  let tent' : ℝ → ℝ := fun x ↦
    if x ∈ Set.Ioo a m then 1 / h else if x ∈ Set.Ioo m b then -(1 / h) else 0
  have hcont : Continuous tent := continuous_const.max
    (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const h))
  have hder := hasDerivAt_tent_off_three hab
  have htent'_meas : Measurable tent' :=
    measurable_const.ite measurableSet_Ioo
      (measurable_const.ite measurableSet_Ioo measurable_const)
  have htent'_bd : ∀ x : ℝ, |tent' x| ≤ 1 / h := fun x ↦ by
    dsimp [tent']; split_ifs <;> simp [abs_of_pos hh, hh.le]
  have htent'_mem : MemLp tent' 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound htent'_meas.aestronglyMeasurable (1 / h)
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using htent'_bd x)
  have htent'_int : IntervalIntegrable tent' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact htent'_mem.integrable one_le_two
  have hs_count : ({a, m, b} : Set ℝ).Countable := (Set.toFinite ({a, m, b} : Set ℝ)).countable
  have hac : AbsolutelyContinuousOnInterval tent 0 1 :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      hcont.continuousOn hs_count (fun x hx ↦ hder x hx.2) htent'_int
  have hderiv_ae : deriv tent =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] tent' := by
    have hnull : volume ({a, m, b} : Set ℝ) = 0 := Set.Countable.measure_zero hs_count volume
    have hcompl : ∀ᵐ x ∂volume, x ∉ ({a, m, b} : Set ℝ) := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hnull
    filter_upwards [ae_restrict_of_ae hcompl] with x hx
    exact (hder x hx).deriv
  have hderiv_mem : MemLp (deriv tent) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    htent'_mem.ae_eq hderiv_ae.symm
  obtain ⟨v, hv_val, hv_grad⟩ := hac.exists_w1p_value_gradient_ae_eq hderiv_mem
  let w : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ tent t.1, hcont.comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one v = w := by
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one v w).mpr ?_
    filter_upwards [hv_val, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    simpa [w, Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmem)] using hx
  refine ⟨v, fun t ↦ ?_, fun t ht ↦ ?_, ?_, ?_⟩
  · rw [hrep]; exact le_max_left _ _
  · rw [hrep]; dsimp [w, tent]
    have hge : h ≤ |t.1 - m| := by
      rcases le_or_gt t.1 a with hta | hat
      · rw [abs_of_neg (by dsimp [m] at *; linarith)]; dsimp [m, h]; linarith
      · have hbt : b ≤ t.1 := by
          by_contra hlt
          exact ht ⟨hat, not_le.mp hlt⟩
        rw [abs_of_pos (by dsimp [m]; linarith)]; dsimp [m, h]; linarith
    exact max_eq_left (by linarith [(one_le_div hh).mpr hge])
  · have hsub : Set.Ioo (m - h / 2) (m + h / 2) ⊆ Set.Ioo (0 : ℝ) 1 := by
      intro x hx
      refine ⟨by dsimp [m, h] at *; linarith [hx.1], by dsimp [m, h] at *; linarith [hx.2]⟩
    have htent_ge : ∀ x ∈ Set.Ioo (m - h / 2) (m + h / 2), (1 / 4 : ℝ) ≤ tent x ^ 2 := by
      intro x hx
      have h12 : 1 / 2 ≤ tent x := by
        have habs : |x - m| ≤ h / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hdiv : |x - m| / h ≤ 1 / 2 := (div_le_iff₀ hh).mpr (by linarith)
        exact le_max_of_le_right (by linarith)
      nlinarith
    have hint_ge : (b - a) / 8 ≤ ‖sobolevEmbedL2 v‖ ^ 2 := by
      rw [sobolevEmbedL2_apply, ← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value v)]
      simp only [TopologicalSpace.Opens.coe_mk]
      have heq : ∫ x in Set.Ioo (0 : ℝ) 1, ‖TauCeti.W1p.value v x‖ ^ 2 =
          ∫ x in Set.Ioo (0 : ℝ) 1, tent x ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hv_val] with x hx
        rw [hx, Real.norm_eq_abs, sq_abs]
      rw [heq]
      have hlow : ∫ _x in Set.Ioo (m - h / 2) (m + h / 2), (1 / 4 : ℝ) ≤
          ∫ x in Set.Ioo (m - h / 2) (m + h / 2), tent x ^ 2 :=
        setIntegral_mono_on
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          ((hcont.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          measurableSet_Ioo htent_ge
      have hmono : ∫ x in Set.Ioo (m - h / 2) (m + h / 2), tent x ^ 2 ≤
          ∫ x in Set.Ioo (0 : ℝ) 1, tent x ^ 2 :=
        setIntegral_mono_set
          ((hcont.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall fun _ hx ↦ hsub hx)
      have hconst : ∫ _x in Set.Ioo (m - h / 2) (m + h / 2), (1 / 4 : ℝ) = (b - a) / 8 := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith)]
        dsimp [h]; ring
      linarith
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hint_ge⟩
  · have htent'_sq_le : ∀ x : ℝ,
        tent' x ^ 2 ≤ (Set.Ioo a b).indicator (fun _ ↦ (1 / h) ^ 2) x := by
      intro x
      by_cases hx : x ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem hx, ← sq_abs (tent' x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (htent'_bd x) 2
      · rw [Set.indicator_of_notMem hx]
        have hnot1 : x ∉ Set.Ioo a m := fun h1 ↦ hx ⟨h1.1, by dsimp [m] at *; linarith [h1.2]⟩
        have hnot2 : x ∉ Set.Ioo m b := fun h2 ↦ hx ⟨by dsimp [m] at *; linarith [h2.1], h2.2⟩
        have htent0 : tent' x = 0 := by
          dsimp [tent']
          rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hnot1,
            ite_eq_right_iff.mpr fun h2 ↦ absurd h2 hnot2]
        rw [htent0, zero_pow two_ne_zero]
    have hint_le : ‖sobolevDerivL2 v‖ ^ 2 ≤ 4 / (b - a) := by
      rw [sobolevDerivL2_apply, ← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient v)]
      simp only [TopologicalSpace.Opens.coe_mk]
      have heq : ∫ x in Set.Ioo (0 : ℝ) 1, ‖TauCeti.W1p.gradient v x‖ ^ 2 =
          ∫ x in Set.Ioo (0 : ℝ) 1, tent' x ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hv_grad, hderiv_ae] with x hxg hxd
        rw [hxg, hxd, Real.norm_eq_abs, sq_abs]
      rw [heq]
      have hint_ind : IntegrableOn (fun x ↦ (Set.Ioo a b).indicator (fun _ ↦ (1 / h) ^ 2) x)
          (Set.Ioo (0 : ℝ) 1) volume :=
        (integrableOn_const
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
          measurableSet_Ioo |>.integrableOn
      have htent'_sq_int : IntegrableOn (fun x ↦ tent' x ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
        change Integrable _ _
        simpa [Real.norm_eq_abs, sq_abs] using htent'_mem.integrable_norm_pow two_ne_zero
      have h1 : ∫ x in Set.Ioo (0 : ℝ) 1, tent' x ^ 2 ≤
          ∫ x in Set.Ioo (0 : ℝ) 1, (Set.Ioo a b).indicator (fun _ ↦ (1 / h) ^ 2) x :=
        setIntegral_mono_on htent'_sq_int hint_ind measurableSet_Ioo fun x _ ↦ htent'_sq_le x
      have h2 : ∫ x in Set.Ioo (0 : ℝ) 1, (Set.Ioo a b).indicator (fun _ ↦ (1 / h) ^ 2) x ≤
          ∫ _x in Set.Ioo a b, (1 / h) ^ 2 := by
        rw [setIntegral_indicator measurableSet_Ioo]
        exact setIntegral_mono_set
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall fun _ hx ↦ hx.2)
      have h3 : ∫ _x in Set.Ioo a b, (1 / h) ^ 2 = 4 / (b - a) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
        dsimp [h]; field_simp; ring
      linarith
    exact Real.le_sqrt_of_sq_le hint_le

/-- No fixed-cardinality algorithm using `n` function evaluations has finite worst-case error on
`invPoincareCone t` (`L405`). -/
theorem worstCaseErr_invPoincareCone_eq_top (n : ℕ) {t : ℝ} (ht : 0 < t)
    (A : Alg n ℝ W12Unit L2Unit standardInfoW12) :
    worstCaseErr A.eval sobolevEmbedL2 (invPoincareCone t) = ⊤ := by
  classical
  by_contra hne
  have hlt : worstCaseErr A.eval sobolevEmbedL2 (invPoincareCone t) < ⊤ := lt_top_iff_ne_top.mpr hne
  let E : ℝ := (worstCaseErr A.eval sobolevEmbedL2 (invPoincareCone t)).toReal
  have hE_nn : 0 ≤ E := ENNReal.toReal_nonneg
  let L : ℝ := 1 / ((n : ℝ) + 1)
  have hL : 0 < L := by positivity
  let α : ℝ := (2 * E + 1) / Real.sqrt (L / 8)
  have hα : 0 < α := div_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))
  let M : ℝ := α * Real.sqrt (4 / L) / t
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hα.le (Real.sqrt_nonneg _)) ht.le
  let u₀ : W12Unit := constW12 M
  have hu₀_cone : u₀ ∈ invPoincareCone t := by
    rw [mem_invPoincareCone_iff, ← sobolevDerivL2_apply, sobolevDerivL2_constW12, norm_zero,
      ← sobolevEmbedL2_apply]
    exact mul_nonneg ht.le (norm_nonneg _)
  have hx : ∀ j : Fin n, ∃ x : Set.Icc (0 : ℝ) 1,
      A.info.selector j (fun i : Fin j.1 ↦ A.info.eval u₀ ⟨i.1, i.2.trans j.2⟩) =
        fun u ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u x := fun j ↦
    (mem_standardInfoW12_iff _).mp (A.info.mem_pool j _)
  choose nodes hnodes using hx
  let X : Finset ℝ := Finset.univ.image fun j : Fin n ↦ (nodes j).1
  have hX_card : X.card ≤ n := (Finset.card_image_le).trans (by simp)
  obtain ⟨k, hk⟩ := exists_gap_interval X n hX_card
  let a : ℝ := (k : ℝ) / ((n : ℝ) + 1)
  let b : ℝ := ((k : ℝ) + 1) / ((n : ℝ) + 1)
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hab : a < b := div_lt_div_of_pos_right (by linarith) (by positivity)
  have hb1 : b ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast k.isLt)
  have hba_eq : b - a = L := by dsimp [a, b, L]; ring
  obtain ⟨v, hv_nn, hv_zero, hv_L2, hv_grad⟩ := exists_w12_tent_on_subinterval ha0 hab hb1
  rw [hba_eq] at hv_L2 hv_grad
  let u₁ : W12Unit := u₀ + α • v
  have hinfo_val : ∀ m (hm : m < n), A.info.eval u₁ ⟨m, hm⟩ = A.info.eval u₀ ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm
        rw [A.info.eval_apply u₁ ⟨m, hm⟩, A.info.eval_apply u₀ ⟨m, hm⟩]
        rw [show (fun i : Fin m ↦ A.info.eval u₁ ⟨i.1, i.2.trans hm⟩) =
            fun i : Fin m ↦ A.info.eval u₀ ⟨i.1, i.2.trans hm⟩ from
          funext fun i ↦ ih i.1 i.2 (i.2.trans hm), hnodes ⟨m, hm⟩]
        have hv_node : TauCeti.W1p.intervalRepresentativeL zero_lt_one v (nodes ⟨m, hm⟩) = 0 :=
          hv_zero (nodes ⟨m, hm⟩) (hk (nodes ⟨m, hm⟩).1
            (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨m, hm⟩ : Fin n))))
        simp [u₁, hv_node]
  have hA_eq : A.eval u₁ = A.eval u₀ := by
    simp only [Alg.eval_apply]
    exact congrArg A.recovery (funext fun j ↦ hinfo_val j.1 j.2)
  have hu₁_ge_M : M ≤ ‖sobolevEmbedL2 u₁‖ := by
    have hae_le : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        ‖sobolevEmbedL2 u₀ x‖ ≤ ‖sobolevEmbedL2 u₁ x‖ := by
      have hu₀_ae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u₀
      have hv_ae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v
      have hu₁_ae : (sobolevEmbedL2 u₁ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
          fun x ↦ (sobolevEmbedL2 u₀ : ℝ → ℝ) x + α * (sobolevEmbedL2 v : ℝ → ℝ) x := by
        filter_upwards [Lp.coeFn_add (sobolevEmbedL2 u₀) (α • sobolevEmbedL2 v),
          Lp.coeFn_smul α (sobolevEmbedL2 v)] with x hadd hsmul
        change (sobolevEmbedL2 (u₀ + α • v) : ℝ → ℝ) x = _
        rw [map_add, map_smul, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
      filter_upwards [hu₁_ae, hu₀_ae, hv_ae] with x hx hu₀x hvx
      have hu₀_val : TauCeti.W1p.intervalRepresentativeL zero_lt_one u₀
          (Set.projIcc 0 1 zero_le_one x) = M := by
        rw [show u₀ = constW12 M from rfl, intervalRepresentativeL_constW12]; rfl
      simp only [sobolevEmbedL2_apply] at hx ⊢
      have hu₀_pt : TauCeti.W1p.value u₀ x = M := hu₀x.trans hu₀_val
      have hv_nn_x : 0 ≤ TauCeti.W1p.value v x := by
        rw [hvx]; exact hv_nn (Set.projIcc 0 1 zero_le_one x)
      rw [hx, hu₀_pt, Real.norm_of_nonneg hM,
        Real.norm_of_nonneg (add_nonneg hM (mul_nonneg hα.le hv_nn_x))]
      linarith [mul_nonneg hα.le hv_nn_x]
    have hnorm := Lp.norm_le_norm_of_ae_le hae_le
    rw [← abs_of_nonneg hM, ← norm_sobolevEmbedL2_constW12 M]
    exact hnorm
  have hu₁_cone : u₁ ∈ invPoincareCone t := by
    rw [mem_invPoincareCone_iff, ← sobolevDerivL2_apply, ← sobolevEmbedL2_apply]
    have hgrad_eq : sobolevDerivL2 u₁ = α • sobolevDerivL2 v := by
      rw [show u₁ = constW12 M + α • v from rfl, map_add, map_smul, sobolevDerivL2_constW12,
        zero_add]
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg hα.le]
    calc α * ‖sobolevDerivL2 v‖
        ≤ α * Real.sqrt (4 / L) := mul_le_mul_of_nonneg_left hv_grad hα.le
      _ = t * M := by dsimp [M]; field_simp [ht.ne']
      _ ≤ t * ‖sobolevEmbedL2 u₁‖ := mul_le_mul_of_nonneg_left hu₁_ge_M ht.le
  have herr_le : ∀ {u : W12Unit}, u ∈ invPoincareCone t → ‖sobolevEmbedL2 u - A.eval u‖ ≤ E :=
    fun {u} hu ↦ by
      have henn : (‖sobolevEmbedL2 u - A.eval u‖₊ : ℝ≥0∞) ≤
          worstCaseErr A.eval sobolevEmbedL2 (invPoincareCone t) := by
        rw [worstCaseErr_def]
        exact le_iSup₂_of_le u hu le_rfl
      rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at henn
      exact (ENNReal.ofReal_le_ofReal_iff hE_nn).mp henn
  have hdiff_ge : 2 * E + 1 ≤ ‖sobolevEmbedL2 u₁ - sobolevEmbedL2 u₀‖ := by
    have hsub : sobolevEmbedL2 u₁ - sobolevEmbedL2 u₀ = α • sobolevEmbedL2 v := by
      simp [u₁]
    rw [hsub, norm_smul, Real.norm_of_nonneg hα.le]
    calc 2 * E + 1 = α * Real.sqrt (L / 8) := by
          dsimp [α]; field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']
      _ ≤ α * ‖sobolevEmbedL2 v‖ := mul_le_mul_of_nonneg_left hv_L2 hα.le
  have htri : ‖sobolevEmbedL2 u₁ - sobolevEmbedL2 u₀‖ ≤
      ‖sobolevEmbedL2 u₁ - A.eval u₁‖ + ‖sobolevEmbedL2 u₀ - A.eval u₀‖ := by
    have hrewrite : sobolevEmbedL2 u₁ - sobolevEmbedL2 u₀ =
        (sobolevEmbedL2 u₁ - A.eval u₁) - (sobolevEmbedL2 u₀ - A.eval u₀) := by
      rw [hA_eq]; abel
    rw [hrewrite]
    exact norm_sub_le _ _
  linarith [herr_le hu₁_cone, herr_le hu₀_cone]

/-- Consequently, `(sobolevEmbedL2, invPoincareCone t, standardInfoW12)` is not uniformly
solvable for any `t > 0` (`L405`). -/
theorem not_isUniformlySolvable_invPoincareCone {t : ℝ} (ht : 0 < t) :
    ¬ IsUniformlySolvable (𝕂 := ℝ) sobolevEmbedL2 (invPoincareCone t) standardInfoW12 := by
  intro h
  obtain ⟨n, A, hA⟩ := h 1 zero_lt_one
  rw [worstCaseErr_invPoincareCone_eq_top n ht A] at hA
  exact not_le_of_gt ENNReal.ofReal_lt_top hA

end MidpointAndComplexity

/-! ### 3. Weak Solvability, Tight Cost Bounds, and Integration (`L1220-1234`) -/

section WeakSolvability

private def restrictVarAlg {𝕂 ℱ 𝒢 : Type*} {Λ : Set (ℱ → 𝕂)} {F₁ F₂ : Set ℱ}
    (hsub : F₁ ⊆ F₂) (A : VarAlg 𝕂 ℱ 𝒢 Λ F₂) : VarAlg 𝕂 ℱ 𝒢 Λ F₁ where
  info :=
    { nextMeas := A.info.nextMeas
      mem_pool := A.info.mem_pool
      stop := A.info.stop
      terminates := fun f hf ↦ A.info.terminates f (hsub hf) }
  recovery := A.recovery

private lemma restrictVarAlg_cost {𝕂 ℱ 𝒢 : Type*} {Λ : Set (ℱ → 𝕂)} {F₁ F₂ : Set ℱ}
    (hsub : F₁ ⊆ F₂) (A : VarAlg 𝕂 ℱ 𝒢 Λ F₂) (f : ℱ) :
    (restrictVarAlg hsub A).cost f = A.cost f := rfl

private lemma restrictVarAlg_eval {𝕂 ℱ 𝒢 : Type*} {Λ : Set (ℱ → 𝕂)} {F₁ F₂ : Set ℱ}
    (hsub : F₁ ⊆ F₂) (A : VarAlg 𝕂 ℱ 𝒢 Λ F₂) (f : ℱ) :
    (restrictVarAlg hsub A).eval f = A.eval f := rfl

private lemma exists_varAlg_invPoincare_L2 {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : VarAlg ℝ W12Unit L2Unit standardInfoW12 (invPoincareCone t),
      IsEpsApprox A sobolevEmbedL2 ε ∧
      ∀ f ∈ invPoincareCone t, f ≠ 0 →
        (A.cost f : ℕ∞) ≤
          infoComp (1 / (5 * Real.sqrt (1 + t ^ 2))) sobolevEmbedL2
              (Metric.closedBall (0 : W12Unit) 1) standardInfoW12 +
            infoComp (ε / (7 * Real.sqrt (1 + t ^ 2) * ‖sobolevEmbedL2 f‖)) sobolevEmbedL2
              (Metric.closedBall (0 : W12Unit) 1) standardInfoW12 := by
  let t' : ℝ := Real.sqrt (1 + t ^ 2)
  have ht' : 0 < t' := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨_, hsol⟩ := thm_solvable_full (generalConeAss_sobolevEmbedL2 ht')
    standardInfoW12_nonempty isUniformlySolvable_sobolevEmbedL2 isUniformlySolvable_sobolevEmbedL2
  obtain ⟨A', hA'_eps, hA'_cost⟩ := hsol ε hε
  let hsub := invPoincareCone_subset_inflationCone t
  refine ⟨restrictVarAlg hsub A', fun f hf ↦ ?_, fun f hf hf0 ↦ ?_⟩
  · rw [restrictVarAlg_eval]
    exact hA'_eps f (hsub hf)
  · rw [restrictVarAlg_cost]
    exact hA'_cost f (hsub hf) hf0

private lemma cost_bound_of_infoComp_inv {t c ε : ℝ} (ht : 0 < t) (hc : 0 < c) (hε : 0 < ε)
    (hcomp : ∀ δ : ℝ, 0 < δ →
      (infoComp δ sobolevEmbedL2 (Metric.closedBall (0 : W12Unit) 1) standardInfoW12 : ℝ≥0∞) ≤
        ENNReal.ofReal (c * δ⁻¹))
    {f : W12Unit} (hfε : ε ≤ ‖sobolevEmbedL2 f‖) {k : ℕ}
    (hk : (k : ℕ∞) ≤
      infoComp (1 / (5 * Real.sqrt (1 + t ^ 2))) sobolevEmbedL2
          (Metric.closedBall (0 : W12Unit) 1) standardInfoW12 +
        infoComp (ε / (7 * Real.sqrt (1 + t ^ 2) * ‖sobolevEmbedL2 f‖)) sobolevEmbedL2
          (Metric.closedBall (0 : W12Unit) 1) standardInfoW12) :
    (k : ℝ) ≤ 12 * c * Real.sqrt (1 + t ^ 2) * ε⁻¹ * ‖sobolevEmbedL2 f‖ ∧
      (2 ≤ t → (k : ℝ) ≤ 14 * c * t * ε⁻¹ * ‖sobolevEmbedL2 f‖) := by
  let t' : ℝ := Real.sqrt (1 + t ^ 2)
  have ht' : 0 < t' := Real.sqrt_pos.mpr (by positivity)
  have hnorm_pos : 0 < ‖sobolevEmbedL2 f‖ := lt_of_lt_of_le hε hfε
  have hδ₁ : 0 < 1 / (5 * t') := by positivity
  have hδ₂ : 0 < ε / (7 * t' * ‖sobolevEmbedL2 f‖) := by positivity
  have henn : ENNReal.ofReal (k : ℝ) ≤
      ENNReal.ofReal (c * (1 / (5 * t'))⁻¹ + c * (ε / (7 * t' * ‖sobolevEmbedL2 f‖))⁻¹) := by
    calc ENNReal.ofReal (k : ℝ)
        = ((k : ℕ∞) : ℝ≥0∞) := by rw [ENNReal.ofReal_natCast, ENat.toENNReal_coe]
      _ ≤ (infoComp (1 / (5 * t')) sobolevEmbedL2
              (Metric.closedBall (0 : W12Unit) 1) standardInfoW12 : ℝ≥0∞) +
            (infoComp (ε / (7 * t' * ‖sobolevEmbedL2 f‖)) sobolevEmbedL2
              (Metric.closedBall (0 : W12Unit) 1) standardInfoW12 : ℝ≥0∞) := by
          rw [← ENat.toENNReal_add]
          exact ENat.toENNReal_mono hk
      _ ≤ ENNReal.ofReal (c * (1 / (5 * t'))⁻¹) +
            ENNReal.ofReal (c * (ε / (7 * t' * ‖sobolevEmbedL2 f‖))⁻¹) :=
          add_le_add (hcomp _ hδ₁) (hcomp _ hδ₂)
      _ = ENNReal.ofReal (c * (1 / (5 * t'))⁻¹ + c * (ε / (7 * t' * ‖sobolevEmbedL2 f‖))⁻¹) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  have hreal : (k : ℝ) ≤ c * (1 / (5 * t'))⁻¹ + c * (ε / (7 * t' * ‖sobolevEmbedL2 f‖))⁻¹ :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn
  have h1_le : 1 ≤ ε⁻¹ * ‖sobolevEmbedL2 f‖ := by
    rw [inv_mul_eq_div]
    exact (one_le_div hε).mpr hfε
  have h5 : 5 * c * t' ≤ 5 * c * t' * (ε⁻¹ * ‖sobolevEmbedL2 f‖) :=
    le_mul_of_one_le_right (by positivity) h1_le
  have hmain : (k : ℝ) ≤ 12 * c * t' * ε⁻¹ * ‖sobolevEmbedL2 f‖ := by
    calc (k : ℝ)
        ≤ c * (1 / (5 * t'))⁻¹ + c * (ε / (7 * t' * ‖sobolevEmbedL2 f‖))⁻¹ := hreal
      _ = 5 * c * t' + 7 * c * t' * ε⁻¹ * ‖sobolevEmbedL2 f‖ := by
          field_simp [ht'.ne', hε.ne', hnorm_pos.ne']
      _ ≤ 5 * c * t' * (ε⁻¹ * ‖sobolevEmbedL2 f‖) +
            7 * c * t' * ε⁻¹ * ‖sobolevEmbedL2 f‖ := add_le_add h5 le_rfl
      _ = 12 * c * t' * ε⁻¹ * ‖sobolevEmbedL2 f‖ := by ring
  refine ⟨hmain, fun ht2 ↦ ?_⟩
  have hsqrt_le : 12 * t' ≤ 14 * t := by
    have hsq : (12 * t') ^ 2 ≤ (14 * t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  calc (k : ℝ)
      ≤ 12 * c * t' * ε⁻¹ * ‖sobolevEmbedL2 f‖ := hmain
    _ = (12 * t') * (c * ε⁻¹ * ‖sobolevEmbedL2 f‖) := by ring
    _ ≤ (14 * t) * (c * ε⁻¹ * ‖sobolevEmbedL2 f‖) :=
        mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
    _ = 14 * c * t * ε⁻¹ * ‖sobolevEmbedL2 f‖ := by ring

/-- **Section 4.2 main theorem (`L1220-1227`)**: for every `t > 0`, the `L_2`-approximation
problem `(sobolevEmbedL2, invPoincareCone t, standardInfoW12)` is weakly solvable, and for any
`c > 0` satisfying `comp(δ, S, B_{W_2^1}, Λ^std) ≤ c δ⁻¹`, there exist `ε`-approximating
algorithms `A_ε` satisfying the universal bound `cost(A_ε, f) ≤ 12 c √(1 + t²) ε⁻¹ ‖f‖₂` for
all `f ∈ invPoincareCone t` with `‖f‖₂ ≥ ε` (and hence `14 c t ε⁻¹ ‖f‖₂` when `2 ≤ t`). -/
theorem invPoincare_weaklySolvable_L2 {t : ℝ} (ht : 0 < t) :
    IsWeaklySolvable (𝕂 := ℝ) sobolevEmbedL2 (invPoincareCone t) standardInfoW12 ∧
      ∀ {c : ℝ}, 0 < c →
        (∀ δ : ℝ, 0 < δ →
          (infoComp δ sobolevEmbedL2 (Metric.closedBall (0 : W12Unit) 1) standardInfoW12 :
            ℝ≥0∞) ≤ ENNReal.ofReal (c * δ⁻¹)) →
        ∀ ε : ℝ, 0 < ε →
          ∃ A : VarAlg ℝ W12Unit L2Unit standardInfoW12 (invPoincareCone t),
            IsEpsApprox A sobolevEmbedL2 ε ∧
            ∀ f ∈ invPoincareCone t, ε ≤ ‖sobolevEmbedL2 f‖ →
              (A.cost f : ℝ) ≤ 12 * c * Real.sqrt (1 + t ^ 2) * ε⁻¹ * ‖sobolevEmbedL2 f‖ ∧
              (2 ≤ t → (A.cost f : ℝ) ≤ 14 * c * t * ε⁻¹ * ‖sobolevEmbedL2 f‖) := by
  refine ⟨fun ε hε ↦ ?_, fun hc hcomp ε hε ↦ ?_⟩
  · obtain ⟨A, hA_eps, _⟩ := exists_varAlg_invPoincare_L2 ht hε
    exact ⟨A, hA_eps⟩
  · obtain ⟨A, hA_eps, hA_cost⟩ := exists_varAlg_invPoincare_L2 ht hε
    refine ⟨A, hA_eps, fun f hf hfε ↦ ?_⟩
    have hf0 : f ≠ 0 := by
      intro h0; subst h0; simp only [map_zero, norm_zero] at hfε; linarith
    exact cost_bound_of_infoComp_inv ht hc hε hcomp hfε (hA_cost f hf hf0)

/-- Explicit specialization of `invPoincare_weaklySolvable_L2` using the midpoint complexity
constant `c = 1` (`infoComp_sobolevEmbedL2_le_inv`). -/
theorem invPoincare_weaklySolvable_L2_c_one {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : VarAlg ℝ W12Unit L2Unit standardInfoW12 (invPoincareCone t),
      IsEpsApprox A sobolevEmbedL2 ε ∧
      ∀ f ∈ invPoincareCone t, ε ≤ ‖sobolevEmbedL2 f‖ →
        (A.cost f : ℝ) ≤ 12 * Real.sqrt (1 + t ^ 2) * ε⁻¹ * ‖sobolevEmbedL2 f‖ ∧
        (2 ≤ t → (A.cost f : ℝ) ≤ 14 * t * ε⁻¹ * ‖sobolevEmbedL2 f‖) := by
  obtain ⟨A, hA_eps, hA_bd⟩ := (invPoincare_weaklySolvable_L2 ht).2 zero_lt_one
    (fun _ hδ ↦ infoComp_sobolevEmbedL2_le_inv hδ) ε hε
  refine ⟨A, hA_eps, fun f hf hfε ↦ ?_⟩
  simpa only [mul_one] using hA_bd f hf hfε

/-- **Counterexample for small `t` (`L1223`)**: taking `c = 1`, `t = 1/100`, `ε = 1/10`, and the
constant function `f ≡ 1/5 ∈ invPoincareCone (1/100)`, we have
`comp(δ) ≤ c δ⁻¹` for all `δ > 0` and `‖f‖₂ = 1/5 ≥ ε`, yet `14 c t ε⁻¹ ‖f‖₂ = 7/25 < 1`,
whereas any `ε`-approximating algorithm on `invPoincareCone (1/100)` must distinguish `f` from
`-f` (`‖f - (-f)‖₂ = 2/5 > 2ε`) and therefore cannot have cost `0` at `f`. -/
theorem invPoincare_14ct_small_t_counterexample :
    let c : ℝ := 1
    let t : ℝ := 1 / 100
    let ε : ℝ := 1 / 10
    let f : W12Unit := constW12 (1 / 5)
    (∀ δ : ℝ, 0 < δ →
      (infoComp δ sobolevEmbedL2 (Metric.closedBall (0 : W12Unit) 1) standardInfoW12 : ℝ≥0∞) ≤
        ENNReal.ofReal (c * δ⁻¹)) ∧
      f ∈ invPoincareCone t ∧
      ε ≤ ‖sobolevEmbedL2 f‖ ∧
      ¬ ∃ A : VarAlg ℝ W12Unit L2Unit standardInfoW12 (invPoincareCone t),
        IsEpsApprox A sobolevEmbedL2 ε ∧
        (A.cost f : ℝ) ≤ 14 * c * t * ε⁻¹ * ‖sobolevEmbedL2 f‖ := by
  dsimp only
  set c : ℝ := 1
  set t : ℝ := 1 / 100
  set ε : ℝ := 1 / 10
  set f : W12Unit := constW12 (1 / 5)
  have hf_norm : ‖sobolevEmbedL2 f‖ = 1 / 5 := by
    rw [norm_sobolevEmbedL2_constW12]; norm_num
  have hf_cone : f ∈ invPoincareCone t := by
    rw [mem_invPoincareCone_iff, ← sobolevDerivL2_apply, sobolevDerivL2_constW12, norm_zero,
      ← sobolevEmbedL2_apply, hf_norm]
    norm_num [t]
  refine ⟨fun _ hδ ↦ infoComp_sobolevEmbedL2_le_inv hδ, hf_cone,
    by rw [hf_norm]; norm_num [ε], ?_⟩
  rintro ⟨A, hA_eps, hA_cost⟩
  rw [hf_norm] at hA_cost
  have hcost_lt1 : (A.cost f : ℝ) < 1 := by linarith
  have hcost0 : A.cost f = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (A.cost f : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    linarith
  have hstop0 : A.info.stop [] = false := by
    have hs := A.info.stop_evalStream_cost hf_cone
    rw [VarAlg.cost_def] at hcost0
    simpa [hcost0, evalStream_zero] using hs
  have hneg_cone : -f ∈ invPoincareCone t := neg_mem_invPoincareCone hf_cone
  have hcost_neg0 : A.info.cost (-f) = 0 :=
    (A.info.cost_eq_iff hneg_cone).mpr ⟨by simpa [evalStream_zero] using hstop0,
      fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  have hA_eq : A.eval (-f) = A.eval f := by
    have hcost_f0 : A.info.cost f = 0 := hcost0
    simp only [VarAlg.eval_def, VarInfoMapping.eval_def, hcost_f0, hcost_neg0, evalStream_zero]
  have herr_f : ‖sobolevEmbedL2 f - A.eval f‖ ≤ 1 / 10 := hA_eps f hf_cone
  have herr_neg : ‖sobolevEmbedL2 (-f) - A.eval (-f)‖ ≤ 1 / 10 := hA_eps (-f) hneg_cone
  have htri : ‖sobolevEmbedL2 f - sobolevEmbedL2 (-f)‖ ≤
      ‖sobolevEmbedL2 f - A.eval f‖ + ‖sobolevEmbedL2 (-f) - A.eval (-f)‖ := by
    have hrew : sobolevEmbedL2 f - sobolevEmbedL2 (-f) =
        (sobolevEmbedL2 f - A.eval f) - (sobolevEmbedL2 (-f) - A.eval (-f)) := by
      rw [hA_eq]; abel
    rw [hrew]; exact norm_sub_le _ _
  have h25 : ‖sobolevEmbedL2 f - sobolevEmbedL2 (-f)‖ = 2 / 5 := by
    rw [map_neg, sub_neg_eq_add, ← two_smul ℝ (sobolevEmbedL2 f), norm_smul, Real.norm_of_nonneg
      zero_le_two, hf_norm]
    norm_num
  linarith

/-- **Section 4.2 integration theorem (`L1229-1234`)**: for every `t > 0`, the integration
problem `(sobolevIntegral, invPoincareCone t, standardInfoW12)` is weakly solvable, and
post-composing `A_ε` from `invPoincare_weaklySolvable_L2` with `l2Integral` yields an
`ε`-approximating integration algorithm `A_ε^*(f) = ∫₀¹ A_ε(f)(x) dx` satisfying the same
complexity cost bounds. -/
theorem invPoincare_weaklySolvable_integral {t : ℝ} (ht : 0 < t) :
    IsWeaklySolvable (𝕂 := ℝ) sobolevIntegral (invPoincareCone t) standardInfoW12 ∧
      ∀ {c : ℝ}, 0 < c →
        (∀ δ : ℝ, 0 < δ →
          (infoComp δ sobolevEmbedL2 (Metric.closedBall (0 : W12Unit) 1) standardInfoW12 :
            ℝ≥0∞) ≤ ENNReal.ofReal (c * δ⁻¹)) →
        ∀ ε : ℝ, 0 < ε →
          ∃ A : VarAlg ℝ W12Unit ℝ standardInfoW12 (invPoincareCone t),
            IsEpsApprox A sobolevIntegral ε ∧
            ∀ f ∈ invPoincareCone t, ε ≤ ‖sobolevEmbedL2 f‖ →
              (A.cost f : ℝ) ≤ 12 * c * Real.sqrt (1 + t ^ 2) * ε⁻¹ * ‖sobolevEmbedL2 f‖ ∧
              (2 ≤ t → (A.cost f : ℝ) ≤ 14 * c * t * ε⁻¹ * ‖sobolevEmbedL2 f‖) := by
  have hl2_approx : ∀ {ε : ℝ} (A : VarAlg ℝ W12Unit L2Unit standardInfoW12 (invPoincareCone t)),
      IsEpsApprox A sobolevEmbedL2 ε →
      let Astar : VarAlg ℝ W12Unit ℝ standardInfoW12 (invPoincareCone t) :=
        ⟨A.info, fun y ↦ l2Integral (A.recovery y)⟩
      IsEpsApprox Astar sobolevIntegral ε ∧ ∀ f, Astar.cost f = A.cost f := by
    intro ε A hA Astar
    refine ⟨fun f hf ↦ ?_, fun _ ↦ rfl⟩
    have heval : Astar.eval f = l2Integral (A.eval f) := rfl
    rw [sobolevIntegral_eq_l2Integral, heval, ← l2Integral.map_sub]
    exact (norm_l2Integral_le (sobolevEmbedL2 f - A.eval f)).trans (hA f hf)
  obtain ⟨hws_L2, hbd_L2⟩ := invPoincare_weaklySolvable_L2 ht
  refine ⟨fun ε hε ↦ ?_, fun hc hcomp ε hε ↦ ?_⟩
  · obtain ⟨A, hA_eps⟩ := hws_L2 ε hε
    exact ⟨⟨A.info, fun y ↦ l2Integral (A.recovery y)⟩, (hl2_approx A hA_eps).1⟩
  · obtain ⟨A, hA_eps, hA_bd⟩ := hbd_L2 hc hcomp ε hε
    obtain ⟨hstar_eps, hstar_cost⟩ := hl2_approx A hA_eps
    refine ⟨⟨A.info, fun y ↦ l2Integral (A.recovery y)⟩, hstar_eps, fun f hf hfε ↦ ?_⟩
    simpa only [hstar_cost f] using hA_bd f hf hfε

end WeakSolvability

end

end Papers.arxiv_2311_15767
