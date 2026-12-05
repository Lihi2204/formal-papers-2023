module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Borisov, Andrey Piatnitski, Elena
   Zhizhina, "Non-local convolution type operators with potential: essential and infinite
   discrete spectrum", arXiv:2311.08906v1, https://arxiv.org/abs/2311.08906v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08906.Defs
public import Papers.arxiv_2311_08906.EssentialSpectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2311_08906.DiscreteSpectrum
import Papers.arxiv_2311_08906.HeavyTail
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.DiagonalMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Discrete Spectrum in Spectral Gaps of Non-Local Convolution Operators

Formalization of Section 5 (`\label{ss_gap}`, Theorem `\label{T4}`, and the finite-collection
Remark) of `arXiv:2311.08906`, together with the Vishik--Lusternik spectral perturbation lemma
(`Lemma 12` of Vishik--Lusternik 1962) via the Borel functional calculus for bounded self-adjoint
operators.

## Main declarations

* `Papers.«arxiv-2311.08906».exists_mem_realSpectrum_dist_lt_of_norm_sub_smul_lt`:
  Vishik--Lusternik spectral localization lemma.
* `Papers.«arxiv-2311.08906».exists_mem_realDiscreteSpectrum_of_norm_sub_smul_lt`:
  discrete-spectrum corollary inside an essential-spectrum gap.
* `Papers.«arxiv-2311.08906».Ioo_aMax_disjoint_realEssentialSpectrum_of_add_compactSupport`:
  spectral gap `(a_max, θ)` under compactly supported perturbation `V₁`.
* `Papers.«arxiv-2311.08906».exists_largest_eigenvalue_gt_aMax`:
  existence of the largest eigenvalue of `nonlocalOp a V₀` above `a_max`.
* `Papers.«arxiv-2311.08906».theorem_T4_of_infinite`, `Papers.«arxiv-2311.08906».theorem_T4`:
  persistence of a discrete eigenvalue in the spectral gap `(a_max, θ)` for small `|supp V₁|`
  under the hypotheses of `Theorem \ref{th_enforces}` or `Theorem \ref{thm_heavy_tail}`.
* `Papers.«arxiv-2311.08906».remark_finite_eigenvalues_persist`:
  simultaneous persistence of any finite collection of discrete eigenvalues.
* `Papers.«arxiv-2311.08906».joint_nonvacuity_witness`:
  concrete `d = 1` non-vacuity witness simultaneously inhabiting the main spectral theorems.

## Source correspondence

* `main.tex` (`arXiv:2311.08906`):
  Section 5 (`\label{ss_gap}`, `\label{T4}`, `\eqref{vish_integr}`, `main.tex:869-915`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2311_08906

section VishikLusternik

/-- **Vishik--Lusternik perturbation lemma**: if `T` is a bounded self-adjoint operator on a
complex Hilbert space `H` and `u₀ : H` is a unit vector with `‖T u₀ - (lam₀ : ℂ) • u₀‖ < r`, then
`T` has a real spectral value `μ ∈ realSpectrum T` satisfying `|μ - lam₀| < r`. -/
theorem exists_mem_realSpectrum_dist_lt_of_norm_sub_smul_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (lam₀ : ℝ) {u₀ : H} (hu₀ : ‖u₀‖ = 1)
    {r : ℝ} (hr : 0 < r) (hnorm : ‖T u₀ - (lam₀ : ℂ) • u₀‖ < r) :
    ∃ μ ∈ realSpectrum T, |μ - lam₀| < r := by
  have : IsStarNormal T := hT.isStarNormal
  by_contra hnone
  push Not at hnone
  let f : C(spectrum ℂ T, ℂ) :=
    ((ContinuousMap.id ℂ).restrict (spectrum ℂ T)) - ContinuousMap.const (spectrum ℂ T) (lam₀ : ℂ)
  have hf_apply (x : spectrum ℂ T) : f x = (x : ℂ) - (lam₀ : ℂ) := rfl
  have hcalc : cfcHom (a := T) ‹IsStarNormal T› f = T - (lam₀ : ℂ) • (1 : H →L[ℂ] H) := by
    have hf_eq : f = ((ContinuousMap.id ℂ).restrict (spectrum ℂ T)) -
        algebraMap ℂ C(spectrum ℂ T, ℂ) (lam₀ : ℂ) := rfl
    rw [hf_eq, map_sub, cfcHom_id, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
  have hnorm_sq : ‖T u₀ - (lam₀ : ℂ) • u₀‖ ^ 2 =
      ∫ x : spectrum ℂ T, ‖f x‖ ^ 2 ∂(T.diagMeasure u₀) := by
    rw [T.integral_norm_sq_diagMeasure u₀ f, hcalc]
    rfl
  have hpt : ∀ x : spectrum ℂ T, r ^ 2 ≤ ‖f x‖ ^ 2 := by
    intro x
    obtain ⟨μ, hμ_eq⟩ : (x : ℂ) ∈ Set.range ((↑) : ℝ → ℂ) := spectrum_subset_ofReal hT x.2
    have hμ_spec : μ ∈ realSpectrum T := by
      rw [mem_realSpectrum_iff, hμ_eq]
      exact x.2
    have hdist : r ≤ |μ - lam₀| := hnone μ hμ_spec
    have hfx : ‖f x‖ = |μ - lam₀| := by
      rw [hf_apply, ← hμ_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hfx]
    exact pow_le_pow_left₀ hr.le hdist 2
  have hf_int : Integrable (fun x : spectrum ℂ T ↦ ‖f x‖ ^ 2) (T.diagMeasure u₀) := by
    have hcont : Continuous (fun x : spectrum ℂ T ↦ ‖f x‖ ^ 2) := by
      have h1 : Continuous (fun x : spectrum ℂ T ↦ (x : ℂ) - (lam₀ : ℂ)) :=
        continuous_subtype_val.sub continuous_const
      have heq : (fun x : spectrum ℂ T ↦ ‖f x‖ ^ 2) =
          fun x : spectrum ℂ T ↦ ‖(x : ℂ) - (lam₀ : ℂ)‖ ^ 2 := by
        funext x; rw [hf_apply]
      rw [heq]
      exact h1.norm.pow 2
    have hcs : HasCompactSupport (fun x : spectrum ℂ T ↦ ‖f x‖ ^ 2) :=
      HasCompactSupport.of_compactSpace _
    exact hcont.integrable_of_hasCompactSupport hcs
  have hc_int : Integrable (fun _ : spectrum ℂ T ↦ r ^ 2) (T.diagMeasure u₀) :=
    integrable_const (r ^ 2)
  have hmono : ∫ _ : spectrum ℂ T, r ^ 2 ∂(T.diagMeasure u₀) ≤
      ∫ x : spectrum ℂ T, ‖f x‖ ^ 2 ∂(T.diagMeasure u₀) :=
    integral_mono hc_int hf_int hpt
  have hconst : ∫ _ : spectrum ℂ T, r ^ 2 ∂(T.diagMeasure u₀) = r ^ 2 := by
    rw [integral_const, smul_eq_mul, T.diagMeasure_real_univ u₀, hu₀, one_pow, one_mul]
  rw [hconst, ← hnorm_sq] at hmono
  have hlt : ‖T u₀ - (lam₀ : ℂ) • u₀‖ ^ 2 < r ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (T u₀ - (lam₀ : ℂ) • u₀)]) hnorm
  linarith

/-- **Vishik--Lusternik discrete-spectrum corollary**: if `‖T u₀ - (lam₀ : ℂ) • u₀‖ < r` for a unit
vector `u₀` and the interval `(lam₀ - r, lam₀ + r)` is disjoint from `realEssentialSpectrum T`, then
`T` has a discrete eigenvalue `μ ∈ Set.Ioo (lam₀ - r) (lam₀ + r) ∩ realDiscreteSpectrum T`. -/
theorem exists_mem_realDiscreteSpectrum_of_norm_sub_smul_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (lam₀ : ℝ) {u₀ : H} (hu₀ : ‖u₀‖ = 1)
    {r : ℝ} (hr : 0 < r) (hnorm : ‖T u₀ - (lam₀ : ℂ) • u₀‖ < r)
    (hdisj : Disjoint (Set.Ioo (lam₀ - r) (lam₀ + r)) (realEssentialSpectrum T)) :
    ∃ μ ∈ Set.Ioo (lam₀ - r) (lam₀ + r), μ ∈ realDiscreteSpectrum T := by
  obtain ⟨μ, hμ_spec, hμ_dist⟩ :=
    exists_mem_realSpectrum_dist_lt_of_norm_sub_smul_lt hT lam₀ hu₀ hr hnorm
  have hμ_Ioo : μ ∈ Set.Ioo (lam₀ - r) (lam₀ + r) := by
    rw [abs_sub_lt_iff] at hμ_dist
    exact ⟨by linarith, by linarith⟩
  refine ⟨μ, hμ_Ioo, ?_⟩
  rw [realDiscreteSpectrum_eq_sdiff]
  exact ⟨hμ_spec, hdisj.notMem_of_mem_left hμ_Ioo⟩

end VishikLusternik

section SpectralGap

variable {d : ℕ}

/-- A compactly supported potential `V : ℝᵈ → ℝ` vanishes at infinity in the `VanishesAtInfty`
sense. -/
theorem vanishesAtInfty_of_hasCompactSupport {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : HasCompactSupport V) : VanishesAtInfty V := by
  rw [vanishesAtInfty_def]
  intro δ hδ
  obtain ⟨R, hR⟩ := hV.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0 + 1, ae_of_all _ fun x hx ↦ ?_⟩
  have hx_not : x ∉ tsupport V := by
    intro hmem
    have hball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    linarith [le_max_left R 0]
  have hx_supp : x ∉ Function.support V := fun h ↦ hx_not (subset_tsupport V h)
  rw [Function.notMem_support.mp hx_supp, abs_zero]
  exact hδ.le

/-- `VanishesAtInfty` is closed under addition of potentials. -/
theorem vanishesAtInfty_add {V₀ V₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV0 : VanishesAtInfty V₀) (hV1 : VanishesAtInfty V₁) :
    VanishesAtInfty (V₀ + V₁) := by
  rw [vanishesAtInfty_def]
  intro δ hδ
  obtain ⟨N₀, hN₀⟩ := (vanishesAtInfty_def V₀).mp hV0 (δ / 2) (half_pos hδ)
  obtain ⟨N₁, hN₁⟩ := (vanishesAtInfty_def V₁).mp hV1 (δ / 2) (half_pos hδ)
  refine ⟨max N₀ N₁, ?_⟩
  filter_upwards [hN₀, hN₁] with x h0 h1 hx
  have hx0 : |V₀ x| ≤ δ / 2 := h0 ((le_max_left N₀ N₁).trans hx)
  have hx1 : |V₁ x| ≤ δ / 2 := h1 ((le_max_right N₀ N₁).trans hx)
  calc |(V₀ + V₁) x| = |V₀ x + V₁ x| := rfl
    _ ≤ |V₀ x| + |V₁ x| := abs_add_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hx0 hx1
    _ = δ := add_halves δ

private theorem potentialSymbol_ae_abs_le {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), |V x| ≤ ‖potentialSymbol V‖ := by
  filter_upwards [potentialSymbol_ae hV, Lp.ae_norm_le_norm_top (potentialSymbol V)] with x hx hnx
  have hx' : (potentialSymbol V : EuclideanSpace ℝ (Fin d) → ℂ) x = (V x : ℂ) := hx
  have hnx' : ‖(potentialSymbol V : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ≤ ‖potentialSymbol V‖ := hnx
  rwa [hx', Complex.norm_real, Real.norm_eq_abs] at hnx'

/-- Under the spectral-gap hypothesis `0 < θ ≤ y` for all nonzero
`y ∈ essRange (V₁ + (tsupport V₁).indicator V₀)` and `vMax V₁ ≤ M₁`, the `L^∞` norm of
`potentialSymbol V₁` is bounded uniformly by `max |M₁| ‖potentialSymbol V₀‖`. -/
theorem norm_potentialSymbol_le_of_vMax_le
    {V₀ V₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV0 : MemLp V₀ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV1 : MemLp V₁ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {M₁ θ : ℝ} (hV1_le : vMax V₁ ≤ M₁) (hθ_pos : 0 < θ)
    (hS1 : ∀ y ∈ essRange (V₁ + (tsupport V₁).indicator V₀)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) \ {0}, θ ≤ y) :
    ‖potentialSymbol V₁‖ ≤ max |M₁| ‖potentialSymbol V₀‖ := by
  let M : ℝ := max |M₁| ‖potentialSymbol V₀‖
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (le_max_right _ _)
  refine Lp.norm_top_le_of_ae_bound hM_nonneg ?_
  let W : EuclideanSpace ℝ (Fin d) → ℝ := V₁ + (tsupport V₁).indicator V₀
  filter_upwards [potentialSymbol_ae hV1, (ae_vMin_le_and_le_vMax hV1).2,
    potentialSymbol_ae_abs_le hV0, ae_mem_essRange W volume] with x hx1 hle1 hx0 hWx
  rw [hx1, Complex.norm_real, Real.norm_eq_abs]
  by_cases hxt : x ∈ tsupport V₁
  · have hW_eq : W x = V₁ x + V₀ x := by
      simp [W, Set.indicator_of_mem hxt]
    have hW_nonneg : 0 ≤ W x := by
      by_cases hW0 : W x = 0
      · exact hW0.ge
      · exact hθ_pos.le.trans (hS1 (W x) ⟨hWx, hW0⟩)
    have hV1_lo : -M ≤ V₁ x := by
      have hx0_hi : V₀ x ≤ ‖potentialSymbol V₀‖ := (abs_le.mp hx0).2
      have hM_right : ‖potentialSymbol V₀‖ ≤ M := le_max_right |M₁| ‖potentialSymbol V₀‖
      linarith
    have hV1_hi : V₁ x ≤ M := by
      have h1 : V₁ x ≤ |M₁| := (hle1.trans hV1_le).trans (le_abs_self M₁)
      exact h1.trans (le_max_left |M₁| ‖potentialSymbol V₀‖)
    exact abs_le.mpr ⟨hV1_lo, hV1_hi⟩
  · have hV1_zero : V₁ x = 0 := Function.notMem_support.mp fun h ↦ hxt (subset_tsupport V₁ h)
    simp [hV1_zero]

/-- **Spectral gap under compactly supported perturbation** (`main.tex:872-879`):
when `vMax V₀ ≤ aMax a` (`0 < aMax a`), `V₁ ∈ L^∞(ℝᵈ)` has compact support, and every nonzero
element of `essRange (V₁ + (tsupport V₁).indicator V₀)` is at least `θ`, the open
interval `(aMax a, θ)` is disjoint from `realEssentialSpectrum (nonlocalOp a (V₀ + V₁))`. -/
theorem Ioo_aMax_disjoint_realEssentialSpectrum_of_add_compactSupport (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V₀ V₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV0 : MemLp V₀ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0_inf : VanishesAtInfty V₀) (hV0_le : vMax V₀ ≤ aMax a) (ha_pos : 0 < aMax a)
    (hV1 : MemLp V₁ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV1_cs : HasCompactSupport V₁) (θ : ℝ)
    (hS1 : ∀ y ∈ essRange (V₁ + (tsupport V₁).indicator V₀)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) \ {0}, θ ≤ y) :
    Disjoint (Set.Ioo (aMax a) θ) (realEssentialSpectrum (nonlocalOp a (V₀ + V₁))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hV01_mem : MemLp (V₀ + V₁) ∞ (volume : Measure E) := hV0.add hV1
  have hV01_inf : VanishesAtInfty (V₀ + V₁) :=
    vanishesAtInfty_add hV0_inf (vanishesAtInfty_of_hasCompactSupport hV1_cs)
  rw [realEssentialSpectrum_nonlocalOp hd ha hsym hV01_mem hV01_inf]
  rw [Set.disjoint_left]
  intro μ hμ_Ioo hμ_ess
  rcases hμ_ess with hμ_a | hμ_V
  · linarith [hμ_Ioo.1, hμ_a.2]
  · have hμ_pos : 0 < μ := ha_pos.trans hμ_Ioo.1
    let K : Set E := tsupport V₁
    let W : E → ℝ := V₁ + K.indicator V₀
    by_cases hK : ∀ ε > 0, (volume : Measure E) (((V₀ + V₁) ⁻¹' Metric.ball μ ε) ∩ K) ≠ 0
    · have hμ_W : μ ∈ essRange W (volume : Measure E) := by
        rw [mem_essRange_iff_ball]
        intro ε hε hzero
        apply hK ε hε
        refine measure_mono_null (fun x ⟨hx_pre, hx_K⟩ ↦ ?_) hzero
        have hW_eq : W x = (V₀ + V₁) x := by
          simp only [W, Pi.add_apply, Set.indicator_of_mem hx_K]
          ring
        rwa [Set.mem_preimage, hW_eq]
      have hle : θ ≤ μ := hS1 μ ⟨hμ_W, hμ_pos.ne'⟩
      linarith [hμ_Ioo.2]
    · push Not at hK
      obtain ⟨ε₀, hε₀, hzero⟩ := hK
      have hμ_V0 : μ ∈ essRange V₀ (volume : Measure E) := by
        rw [mem_essRange_iff_ball]
        intro ε hε hV0_zero
        let δ := min ε ε₀
        have hδ : 0 < δ := lt_min hε hε₀
        have hS_ne : (volume : Measure E) ((V₀ + V₁) ⁻¹' Metric.ball μ δ) ≠ 0 :=
          mem_essRange_iff_ball.mp hμ_V δ hδ
        have hSK_zero : (volume : Measure E) (((V₀ + V₁) ⁻¹' Metric.ball μ δ) ∩ K) = 0 :=
          measure_mono_null
            (Set.inter_subset_inter_left K
              (Set.preimage_mono (Metric.ball_subset_ball (min_le_right _ _))))
            hzero
        have hSKc_zero : (volume : Measure E) (((V₀ + V₁) ⁻¹' Metric.ball μ δ) ∩ Kᶜ) = 0 := by
          refine measure_mono_null (fun x ⟨hx_pre, hx_notK⟩ ↦ ?_) hV0_zero
          have hV1_zero : V₁ x = 0 :=
            Function.notMem_support.mp fun h ↦ hx_notK (subset_tsupport V₁ h)
          have hadd_eq : (V₀ + V₁) x = V₀ x := by simp [hV1_zero]
          rw [Set.mem_preimage]
          rw [Set.mem_preimage, hadd_eq] at hx_pre
          exact Metric.ball_subset_ball (min_le_left _ _) hx_pre
        apply hS_ne
        have hunion : ((V₀ + V₁) ⁻¹' Metric.ball μ δ) =
            (((V₀ + V₁) ⁻¹' Metric.ball μ δ) ∩ K) ∪
              (((V₀ + V₁) ⁻¹' Metric.ball μ δ) ∩ Kᶜ) := by
          ext x; simp
        rw [hunion]
        exact measure_union_null hSK_zero hSKc_zero
      have hsub_V0 : essRange V₀ (volume : Measure E) ⊆ Set.Iic (vMax V₀) :=
        essRange_subset_of_ae isClosed_Iic (ae_vMin_le_and_le_vMax hV0).2
      have hle : μ ≤ vMax V₀ := hsub_V0 hμ_V0
      linarith [hμ_Ioo.1, hV0_le]

end SpectralGap

section LargestEigenvalue

variable {d : ℕ}

private theorem realSpectrum_neg_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    realSpectrum (-T) = Neg.neg '' realSpectrum T := by
  have hneg_unit (A : H →L[ℂ] H) : IsUnit (-A) ↔ IsUnit A :=
    ⟨fun h ↦ neg_neg A ▸ h.neg, fun h ↦ h.neg⟩
  ext x
  simp only [mem_realSpectrum_iff, Set.mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  constructor
  · intro hx
    refine ⟨-x, fun hu ↦ hx ?_, neg_neg x⟩
    have heq : (x : ℂ) • (1 : H →L[ℂ] H) - (-T) = -(((-x : ℝ) : ℂ) • (1 : H →L[ℂ] H) - T) := by
      push_cast; rw [neg_smul]; abel
    rw [heq, hneg_unit]
    exact hu
  · rintro ⟨y, hy, rfl⟩ hu
    apply hy
    have heq : ((-y : ℝ) : ℂ) • (1 : H →L[ℂ] H) - (-T) = -((y : ℂ) • (1 : H →L[ℂ] H) - T) := by
      push_cast; rw [neg_smul]; abel
    rw [heq, hneg_unit] at hu
    exact hu

/-- If `T` is a bounded self-adjoint operator on a complex Hilbert space `H` and
`realDiscreteSpectrum T ∩ Set.Ioi (essentialSup T)` is nonempty, then it attains a maximum
eigenvalue `lam₀` with an associated unit eigenvector `u₀`. -/
theorem exists_greatest_realDiscreteSpectrum_gt_essentialSup
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hne : (realDiscreteSpectrum T ∩ Set.Ioi (essentialSup T)).Nonempty) :
    ∃ lam₀ ∈ realDiscreteSpectrum T ∩ Set.Ioi (essentialSup T),
      (∀ lam ∈ realDiscreteSpectrum T ∩ Set.Ioi (essentialSup T), lam ≤ lam₀) ∧
      ∃ u₀ : H, ‖u₀‖ = 1 ∧ T u₀ = (lam₀ : ℂ) • u₀ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_gt : essentialSup T < x₀ := hx₀.2
  have hgap : ∀ μ ∈ realEssentialSpectrum (-T), -x₀ < μ := by
    intro μ hμ
    rw [realEssentialSpectrum_neg] at hμ
    obtain ⟨ν, hν, rfl⟩ := hμ
    rw [essentialSup_def] at hx₀_gt
    have hν_le : ν ≤ sSup (realEssentialSpectrum T) :=
      le_csSup (bddAbove_realEssentialSpectrum T) hν
    linarith
  have hfin_neg : (realSpectrum (-T) ∩ Set.Iic (-x₀)).Finite :=
    finite_realSpectrum_inter_Iic_of_forall_lt hT.neg hgap
  have hfin_spec : (realSpectrum T ∩ Set.Ici x₀).Finite := by
    have himg : realSpectrum T ∩ Set.Ici x₀ =
        Neg.neg '' (realSpectrum (-T) ∩ Set.Iic (-x₀)) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_image, Set.mem_Iic,
        realSpectrum_neg_eq]
      constructor
      · intro ⟨hz, hxz⟩
        exact ⟨-z, ⟨⟨z, hz, rfl⟩, by linarith⟩, neg_neg z⟩
      · rintro ⟨w, ⟨⟨t, ht, hwt⟩, hwx⟩, rfl⟩
        rw [← hwt, neg_neg]
        exact ⟨ht, by linarith⟩
    rw [himg]
    exact hfin_neg.image Neg.neg
  let S := realDiscreteSpectrum T ∩ Set.Ioi (essentialSup T)
  have hfin_S : (S ∩ Set.Ici x₀).Finite :=
    hfin_spec.subset fun z ⟨hz_S, hz_ge⟩ ↦
      ⟨realDiscreteSpectrum_subset_realSpectrum T hz_S.1, hz_ge⟩
  have hne_S : (hfin_S.toFinset).Nonempty := ⟨x₀, hfin_S.mem_toFinset.mpr ⟨hx₀, le_rfl⟩⟩
  let lam₀ := hfin_S.toFinset.max' hne_S
  have hlam₀_mem : lam₀ ∈ S ∩ Set.Ici x₀ := hfin_S.mem_toFinset.mp (Finset.max'_mem _ hne_S)
  have hx₀_le_lam₀ : x₀ ≤ lam₀ := Finset.le_max' _ _ (hfin_S.mem_toFinset.mpr ⟨hx₀, le_rfl⟩)
  have hlam₀_max : ∀ lam ∈ S, lam ≤ lam₀ := by
    intro lam hlam
    by_cases hx : x₀ ≤ lam
    · exact Finset.le_max' _ _ (hfin_S.mem_toFinset.mpr ⟨hlam, hx⟩)
    · exact (le_of_not_ge hx).trans hx₀_le_lam₀
  have hker : Nontrivial (T - (lam₀ : ℂ) • (1 : H →L[ℂ] H)).ker :=
    nontrivial_ker_of_mem_realDiscreteSpectrum hT hlam₀_mem.1.1
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.nontrivial_iff_ne_bot.mp hker)
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u₀ : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le),
      inv_mul_cancel₀ hv_norm_pos.ne']
  have hu₀_eig : T u₀ = (lam₀ : ℂ) • u₀ := by
    have hv_eig : T v = (lam₀ : ℂ) • v := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
        one_apply_eq_self] at hv_ker
      exact sub_eq_zero.mp hv_ker
    change T (((‖v‖⁻¹ : ℝ) : ℂ) • v) = (lam₀ : ℂ) • (((‖v‖⁻¹ : ℝ) : ℂ) • v)
    rw [T.map_smul, hv_eig, smul_comm]
  exact ⟨lam₀, hlam₀_mem.1, hlam₀_max, u₀, hu₀_norm, hu₀_eig⟩

/-- Existence of the largest discrete eigenvalue `lam₀ > aMax a` and an associated unit
eigenfunction `u₀` of `L₀ = nonlocalOp a V₀` when `essentialSup (nonlocalOp a V₀) = aMax a` and
`realDiscreteSpectrum (nonlocalOp a V₀) ∩ Set.Ioi (aMax a)` is infinite (`main.tex:880-882`). -/
theorem exists_largest_eigenvalue_gt_aMax
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hess : essentialSup (nonlocalOp a V₀) = aMax a)
    (hinf : (realDiscreteSpectrum (nonlocalOp a V₀) ∩ Set.Ioi (aMax a)).Infinite) :
    ∃ lam₀ ∈ realDiscreteSpectrum (nonlocalOp a V₀) ∩ Set.Ioi (aMax a),
      (∀ lam ∈ realDiscreteSpectrum (nonlocalOp a V₀) ∩ Set.Ioi (aMax a), lam ≤ lam₀) ∧
      ∃ u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ‖u₀‖ = 1 ∧ nonlocalOp a V₀ u₀ = (lam₀ : ℂ) • u₀ := by
  have hne : (realDiscreteSpectrum (nonlocalOp a V₀) ∩
      Set.Ioi (essentialSup (nonlocalOp a V₀))).Nonempty := by
    rw [hess]
    exact hinf.nonempty
  simpa only [hess] using exists_greatest_realDiscreteSpectrum_gt_essentialSup
    (isSelfAdjoint_nonlocalOp hsym V₀) hne

end LargestEigenvalue

section MainSpectralGapTheorems

variable {d : ℕ}

private theorem potentialOp_add {V₀ V₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV0 : MemLp V₀ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV1 : MemLp V₁ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    potentialOp (V₀ + V₁) u = potentialOp V₀ u + potentialOp V₁ u := by
  apply Lp.ext
  filter_upwards [potentialOp_ae (hV0.add hV1) u,
    Lp.coeFn_add (potentialOp V₀ u) (potentialOp V₁ u),
    potentialOp_ae hV0 u, potentialOp_ae hV1 u] with x h01 hadd h0 h1
  simp only [h01, hadd, Pi.add_apply, h0, h1, Complex.ofReal_add]
  ring

private theorem exists_pos_setIntegral_lt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ S : Set (EuclideanSpace ℝ (Fin d)),
        (volume : Measure (EuclideanSpace ℝ (Fin d))) S < ENNReal.ofReal κ₀ →
        ∫ x in S, f x < ε := by
  by_contra hnone
  push Not at hnone
  have hex (n : ℕ) : ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      (volume : Measure (EuclideanSpace ℝ (Fin d))) S <
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧ ε ≤ ∫ x in S, f x :=
    hnone (1 / ((n : ℝ) + 1)) (by positivity)
  choose S hS_vol hS_int using hex
  have hvol_tend : Tendsto
      (fun n : ℕ ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))) (S n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
      (fun n ↦ (hS_vol n).le)
    simpa [Function.comp_def, one_div, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hint_tend : Tendsto (fun n : ℕ ↦ ∫ x in S n, f x) atTop (𝓝 0) :=
    hf.hasFiniteIntegral.tendsto_setIntegral_nhds_zero hvol_tend
  obtain ⟨n, hn⟩ := (hint_tend.eventually (Iio_mem_nhds hε)).exists
  exact (not_le_of_gt hn) (hS_int n)

private theorem norm_nonlocalOp_add_sub_lt_of_setIntegral_lt
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    {V₀ V₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV0 : MemLp V₀ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV1 : MemLp V₁ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {lam : ℝ} {u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu₀_eig : nonlocalOp a V₀ u₀ = (lam : ℂ) • u₀)
    {M r : ℝ} (hM_pos : 0 < M) (hr : 0 < r)
    (hV1_bd : ‖potentialSymbol V₁‖ ≤ M)
    (hint_lt : ∫ x in tsupport V₁, ‖(u₀ : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 < (r / M) ^ 2) :
    ‖nonlocalOp a (V₀ + V₁) u₀ - (lam : ℂ) • u₀‖ < r := by
  let E := EuclideanSpace ℝ (Fin d)
  have heq : nonlocalOp a (V₀ + V₁) u₀ - (lam : ℂ) • u₀ = potentialOp V₁ u₀ := by
    rw [nonlocalOp_apply, potentialOp_add hV0 hV1 u₀, ← add_assoc, ← nonlocalOp_apply, hu₀_eig]
    abel
  rw [heq]
  have hf_int : Integrable (fun x : E ↦ ‖(u₀ : E → ℂ) x‖ ^ 2) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp u₀).integrable_norm_rpow (by norm_num) (by norm_num)
  have hpot_int : Integrable (fun x : E ↦ ‖(potentialOp V₁ u₀ : E → ℂ) x‖ ^ 2) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp (potentialOp V₁ u₀)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hK_meas : MeasurableSet (tsupport V₁) := (isClosed_tsupport V₁).measurableSet
  have hrhs_int : Integrable (fun x : E ↦
      M ^ 2 * (tsupport V₁).indicator (fun y : E ↦ ‖(u₀ : E → ℂ) y‖ ^ 2) x) volume :=
    (hf_int.indicator hK_meas).const_mul (M ^ 2)
  have hae_le : ∀ᵐ x ∂(volume : Measure E),
      ‖(potentialOp V₁ u₀ : E → ℂ) x‖ ^ 2 ≤
        M ^ 2 * (tsupport V₁).indicator (fun y : E ↦ ‖(u₀ : E → ℂ) y‖ ^ 2) x := by
    filter_upwards [potentialOp_ae hV1 u₀, potentialSymbol_ae_abs_le hV1] with x hx hxbd
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    by_cases hxt : x ∈ tsupport V₁
    · rw [Set.indicator_of_mem hxt]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hxbd.trans hV1_bd) 2) (sq_nonneg _)
    · have hV1_zero : V₁ x = 0 := Function.notMem_support.mp fun h ↦ hxt (subset_tsupport V₁ h)
      simp [hV1_zero, Set.indicator_of_notMem hxt]
  have hnorm_sq : ‖potentialOp V₁ u₀‖ ^ 2 ≤
      M ^ 2 * ∫ x in tsupport V₁, ‖(u₀ : E → ℂ) x‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (potentialOp V₁ u₀)]
    refine (integral_mono_ae hpot_int hrhs_int hae_le).trans_eq ?_
    rw [integral_const_mul, integral_indicator hK_meas]
  have hsq_lt : ‖potentialOp V₁ u₀‖ ^ 2 < r ^ 2 := by
    calc ‖potentialOp V₁ u₀‖ ^ 2
        ≤ M ^ 2 * ∫ x in tsupport V₁, ‖(u₀ : E → ℂ) x‖ ^ 2 := hnorm_sq
      _ < M ^ 2 * (r / M) ^ 2 := mul_lt_mul_of_pos_left hint_lt (sq_pos_of_pos hM_pos)
      _ = r ^ 2 := by field_simp
  exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp hsq_lt

/-- **Theorem 4 (`\label{T4}`, `main.tex:884-889`)**:
given a discrete eigenvalue `lam₀ > aMax a` of `nonlocalOp a V₀` (such as the largest eigenvalue
furnished by `exists_largest_eigenvalue_gt_aMax` when the discrete spectrum above `aMax a` is
infinite), `M₁ : ℝ`, and `θ > lam₀`, there exists a uniform threshold `κ₀ > 0` (independent of
`V₁`) such that every compactly supported `V₁ ∈ L^∞(ℝᵈ)` with `vMax V₁ ≤ M₁`,
`essRange (V₁ + (tsupport V₁).indicator V₀) \ {0} ⊆ [θ, ∞)`, and `volume (tsupport V₁) < κ₀`
produces a discrete eigenvalue of `nonlocalOp a (V₀ + V₁)` in `(aMax a, θ)`. -/
theorem theorem_T4_of_infinite (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV0 : MemLp V₀ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0_inf : VanishesAtInfty V₀) (hmu1 : muOne a V₀ = aMax a) (ha_pos : 0 < aMax a)
    {lam₀ : ℝ}
    (hlam₀_mem : lam₀ ∈ realDiscreteSpectrum (nonlocalOp a V₀) ∩ Set.Ioi (aMax a))
    (M₁ : ℝ) {θ : ℝ} (hθ : lam₀ < θ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ V₁ : EuclideanSpace ℝ (Fin d) → ℝ,
        MemLp V₁ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) →
        HasCompactSupport V₁ →
        vMax V₁ ≤ M₁ →
        (∀ y ∈ essRange (V₁ + (tsupport V₁).indicator V₀)
          (volume : Measure (EuclideanSpace ℝ (Fin d))) \ {0}, θ ≤ y) →
        (volume : Measure (EuclideanSpace ℝ (Fin d))) (tsupport V₁) < ENNReal.ofReal κ₀ →
        ∃ μ ∈ Set.Ioo (aMax a) θ, μ ∈ realDiscreteSpectrum (nonlocalOp a (V₀ + V₁)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let L₀ := nonlocalOp a V₀
  have hL₀_sa : IsSelfAdjoint L₀ := isSelfAdjoint_nonlocalOp hsym V₀
  have hker : Nontrivial (L₀ - (lam₀ : ℂ) • (1 : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume)).ker :=
    nontrivial_ker_of_mem_realDiscreteSpectrum hL₀_sa hlam₀_mem.1
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.nontrivial_iff_ne_bot.mp hker)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u₀ : Lp ℂ 2 (volume : Measure E) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  have hu₀_eig : L₀ u₀ = (lam₀ : ℂ) • u₀ := by
    have hv_eig : L₀ v = (lam₀ : ℂ) • v := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
        one_apply_eq_self] at hv_ker
      exact sub_eq_zero.mp hv_ker
    change L₀ (((‖v‖⁻¹ : ℝ) : ℂ) • v) = (lam₀ : ℂ) • (((‖v‖⁻¹ : ℝ) : ℂ) • v)
    rw [L₀.map_smul, hv_eig, smul_comm]
  let r : ℝ := min (lam₀ - aMax a) (θ - lam₀)
  have hr : 0 < r := lt_min (sub_pos.mpr hlam₀_mem.2) (sub_pos.mpr hθ)
  let M : ℝ := max |M₁| ‖potentialSymbol V₀‖ + 1
  have hM_pos : 0 < M := by
    have h0 : 0 ≤ max |M₁| ‖potentialSymbol V₀‖ := le_trans (norm_nonneg _) (le_max_right _ _)
    linarith
  have hf_int : Integrable (fun x : E ↦ ‖(u₀ : E → ℂ) x‖ ^ 2) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp u₀).integrable_norm_rpow (by norm_num) (by norm_num)
  obtain ⟨κ₀, hκ₀, hκ₀_int⟩ := exists_pos_setIntegral_lt hf_int (pow_pos (div_pos hr hM_pos) 2)
  refine ⟨κ₀, hκ₀, fun V₁ hV1 hV1_cs hV1_le hS1 hvol ↦ ?_⟩
  have hθ_pos : 0 < θ := ha_pos.trans (hlam₀_mem.2.trans hθ)
  have hV0_le : vMax V₀ ≤ aMax a := by
    rw [← hmu1, muOne_def]
    exact le_max_right _ _
  have hV1_bd : ‖potentialSymbol V₁‖ ≤ M := by
    have hbd := norm_potentialSymbol_le_of_vMax_le hV0 hV1 hV1_le hθ_pos hS1
    dsimp [M]
    linarith
  have hnorm_lt : ‖nonlocalOp a (V₀ + V₁) u₀ - (lam₀ : ℂ) • u₀‖ < r :=
    norm_nonlocalOp_add_sub_lt_of_setIntegral_lt hV0 hV1 hu₀_eig hM_pos hr hV1_bd
      (hκ₀_int (tsupport V₁) hvol)
  have hgap_all : Disjoint (Set.Ioo (aMax a) θ) (realEssentialSpectrum (nonlocalOp a (V₀ + V₁))) :=
    Ioo_aMax_disjoint_realEssentialSpectrum_of_add_compactSupport hd ha hsym hV0 hV0_inf hV0_le
      ha_pos hV1 hV1_cs θ hS1
  have hIoo_sub : Set.Ioo (lam₀ - r) (lam₀ + r) ⊆ Set.Ioo (aMax a) θ := by
    intro x hx
    exact ⟨by linarith [hx.1, min_le_left (lam₀ - aMax a) (θ - lam₀)],
      by linarith [hx.2, min_le_right (lam₀ - aMax a) (θ - lam₀)]⟩
  obtain ⟨μ, hμ_Ioo, hμ_disc⟩ := exists_mem_realDiscreteSpectrum_of_norm_sub_smul_lt
    (isSelfAdjoint_nonlocalOp hsym (V₀ + V₁)) lam₀ hu₀_norm hr hnorm_lt
    (hgap_all.mono_left hIoo_sub)
  exact ⟨μ, hIoo_sub hμ_Ioo, hμ_disc⟩

/-- **Theorem 4 (`\label{T4}`, `main.tex:884-889`)**:
If `a` and `V₀` satisfy the annular-decay or heavy-tail discrete-spectrum hypotheses
(`\label{th_enforces}` or `\label{thm_heavy_tail}`) with `μ₁ = a_max > 0`, and `θ` strictly exceeds
every discrete eigenvalue of `nonlocalOp a V₀` above `a_max` (equivalently `lam₀ < θ` for the
largest eigenvalue `lam₀` furnished by `exists_largest_eigenvalue_gt_aMax`), then there exists a
uniform threshold `κ₀ > 0` such that every compactly supported `V₁ ∈ L^∞(ℝᵈ)` with `vMax V₁ ≤ M₁`,
`essRange (V₁ + (tsupport V₁).indicator V₀) \ {0} ⊆ [θ, ∞)`, and `volume (tsupport V₁) < κ₀`
yields a discrete eigenvalue of `nonlocalOp a (V₀ + V₁)` in `(a_max, θ)`. -/
theorem theorem_T4 (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV0 : MemLp V₀ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0_inf : VanishesAtInfty V₀) (hmu1 : muOne a V₀ = aMax a) (ha_pos : 0 < aMax a)
    (hcond :
      (∃ α ϑ c γ q C : ℝ, 0 < α ∧ 0 < ϑ ∧ 0 < c ∧ 0 < γ ∧ 0 < q ∧ 0 < C ∧ γ < α ∧
        (∀ r : ℝ, 0 < r → r ≤ ϑ →
          aMax a - c * r ^ α ≤ annulusAvg (kernelFourierRe a) r) ∧
        (∀ R : ℝ, q ≤ R → C * R ^ (-γ) ≤ annulusAvg V₀ R)) ∨
      ((∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → R ^ (-(d : ℝ) / 4) ≤ annulusAvg V₀ R) ∧
        Tendsto (fun R : ℝ ↦ heavyTailChar a R⁻¹ / annulusAvg V₀ R) atTop (𝓝 0)))
    (M₁ θ : ℝ)
    (hθ : ∀ lam ∈ realDiscreteSpectrum (nonlocalOp a V₀) ∩ Set.Ioi (aMax a), lam < θ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ V₁ : EuclideanSpace ℝ (Fin d) → ℝ,
        MemLp V₁ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) →
        HasCompactSupport V₁ →
        vMax V₁ ≤ M₁ →
        (∀ y ∈ essRange (V₁ + (tsupport V₁).indicator V₀)
          (volume : Measure (EuclideanSpace ℝ (Fin d))) \ {0}, θ ≤ y) →
        (volume : Measure (EuclideanSpace ℝ (Fin d))) (tsupport V₁) < ENNReal.ofReal κ₀ →
        ∃ μ ∈ Set.Ioo (aMax a) θ, μ ∈ realDiscreteSpectrum (nonlocalOp a (V₀ + V₁)) := by
  have hinf_Ioc : (realDiscreteSpectrum (nonlocalOp a V₀) ∩
      Set.Ioc (muOne a V₀) (aMax a + vMax V₀)).Infinite := by
    rcases hcond with ⟨α, ϑ, c, γ, q, C, hα, hϑ, hc, hγ, hq, hC, hγα, h1, h2⟩ | ⟨hV_lb, hRatio⟩
    · exact (theorem_th_enforces hd ha hsym hV0 hV0_inf hmu1
        hα hϑ hc hγ hq hC hγα h1 h2).1
    · exact (theorem_thm_heavy_tail hd ha hsym hV0 hV0_inf hmu1 hV_lb hRatio).1
  have hinf : (realDiscreteSpectrum (nonlocalOp a V₀) ∩ Set.Ioi (aMax a)).Infinite := by
    refine hinf_Ioc.mono ?_
    intro μ hμ
    refine ⟨hμ.1, ?_⟩
    rw [← hmu1]
    exact hμ.2.1
  have hess : essentialSup (nonlocalOp a V₀) = aMax a := by
    rw [essentialSup_nonlocalOp hd ha hsym hV0 hV0_inf, hmu1]
  obtain ⟨lam₀, hlam₀_mem, _, _⟩ := exists_largest_eigenvalue_gt_aMax hsym hess hinf
  exact theorem_T4_of_infinite hd ha hsym hV0 hV0_inf hmu1 ha_pos hlam₀_mem M₁
    (hθ lam₀ hlam₀_mem)

/-- **Finite-collection persistence remark** (`main.tex:912-914`):
for any finite set `Λ` of discrete eigenvalues of `nonlocalOp a V₀` whose `ε`-neighborhoods
`(lam - ε, lam + ε)` lie inside `(aMax a, θ)`, a single threshold `κ₀ > 0` ensures that whenever
`volume (tsupport V₁) < ENNReal.ofReal κ₀`, `nonlocalOp a (V₀ + V₁)` has a discrete eigenvalue
in `(lam - ε, lam + ε)` for every `lam ∈ Λ`. -/
theorem remark_finite_eigenvalues_persist (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV0 : MemLp V₀ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0_inf : VanishesAtInfty V₀) (hmu1 : muOne a V₀ = aMax a) (ha_pos : 0 < aMax a)
    (Λ : Finset ℝ) (hΛ : ∀ lam ∈ Λ, lam ∈ realDiscreteSpectrum (nonlocalOp a V₀))
    {ε : ℝ} (hε : 0 < ε) (M₁ : ℝ) {θ : ℝ} (hθ : aMax a < θ)
    (hgap : ∀ lam ∈ Λ, aMax a < lam - ε ∧ lam + ε < θ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ V₁ : EuclideanSpace ℝ (Fin d) → ℝ,
        MemLp V₁ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) →
        HasCompactSupport V₁ →
        vMax V₁ ≤ M₁ →
        (∀ y ∈ essRange (V₁ + (tsupport V₁).indicator V₀)
          (volume : Measure (EuclideanSpace ℝ (Fin d))) \ {0}, θ ≤ y) →
        (volume : Measure (EuclideanSpace ℝ (Fin d))) (tsupport V₁) < ENNReal.ofReal κ₀ →
        ∀ lam ∈ Λ, ∃ μ ∈ Set.Ioo (lam - ε) (lam + ε),
          μ ∈ realDiscreteSpectrum (nonlocalOp a (V₀ + V₁)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let L₀ := nonlocalOp a V₀
  have hL₀_sa : IsSelfAdjoint L₀ := isSelfAdjoint_nonlocalOp hsym V₀
  have hex_eig : ∀ lam : ℝ, ∃ u : Lp ℂ 2 (volume : Measure E),
      lam ∈ realDiscreteSpectrum L₀ → ‖u‖ = 1 ∧ L₀ u = (lam : ℂ) • u := by
    intro lam
    by_cases hlam : lam ∈ realDiscreteSpectrum L₀
    · have hker : Nontrivial (L₀ - (lam : ℂ) • (1 : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume)).ker :=
        nontrivial_ker_of_mem_realDiscreteSpectrum hL₀_sa hlam
      obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (Submodule.nontrivial_iff_ne_bot.mp hker)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      · have hv_eig : L₀ v = (lam : ℂ) • v := by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
            one_apply_eq_self] at hv_ker
          exact sub_eq_zero.mp hv_ker
        change L₀ (((‖v‖⁻¹ : ℝ) : ℂ) • v) = (lam : ℂ) • (((‖v‖⁻¹ : ℝ) : ℂ) • v)
        rw [L₀.map_smul, hv_eig, smul_comm]
    · exact ⟨0, fun h ↦ absurd h hlam⟩
  choose u hu using hex_eig
  let g : E → ℝ := fun x ↦ ∑ lam ∈ Λ, ‖(u lam : E → ℂ) x‖ ^ 2
  have hg_int : Integrable g (volume : Measure E) := by
    refine integrable_finsetSum Λ fun lam _ ↦ ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp (u lam)).integrable_norm_rpow (by norm_num) (by norm_num)
  let M : ℝ := max |M₁| ‖potentialSymbol V₀‖ + 1
  have hM_pos : 0 < M := by
    have h0 : 0 ≤ max |M₁| ‖potentialSymbol V₀‖ := le_trans (norm_nonneg _) (le_max_right _ _)
    linarith
  obtain ⟨κ₀, hκ₀, hκ₀_int⟩ := exists_pos_setIntegral_lt hg_int (pow_pos (div_pos hε hM_pos) 2)
  refine ⟨κ₀, hκ₀, fun V₁ hV1 hV1_cs hV1_le hS1 hvol lam hlam ↦ ?_⟩
  have hθ_pos : 0 < θ := ha_pos.trans hθ
  have hV0_le : vMax V₀ ≤ aMax a := by
    rw [← hmu1, muOne_def]
    exact le_max_right _ _
  have hV1_bd : ‖potentialSymbol V₁‖ ≤ M := by
    have hbd := norm_potentialSymbol_le_of_vMax_le hV0 hV1 hV1_le hθ_pos hS1
    dsimp [M]
    linarith
  obtain ⟨hu_norm, hu_eig⟩ := hu lam (hΛ lam hlam)
  have hlam_int : ∫ x in tsupport V₁, ‖(u lam : E → ℂ) x‖ ^ 2 < (ε / M) ^ 2 := by
    have hu_int_lam : Integrable (fun x : E ↦ ‖(u lam : E → ℂ) x‖ ^ 2) volume := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (Lp.memLp (u lam)).integrable_norm_rpow (by norm_num) (by norm_num)
    have hle_sum : ∫ x in tsupport V₁, ‖(u lam : E → ℂ) x‖ ^ 2 ≤ ∫ x in tsupport V₁, g x := by
      refine setIntegral_mono_on hu_int_lam.integrableOn hg_int.integrableOn
        (isClosed_tsupport V₁).measurableSet fun x _ ↦ ?_
      exact Finset.single_le_sum (f := fun ν ↦ ‖(u ν : E → ℂ) x‖ ^ 2)
        (fun ν _ ↦ sq_nonneg _) hlam
    exact hle_sum.trans_lt (hκ₀_int (tsupport V₁) hvol)
  have hnorm_lt : ‖nonlocalOp a (V₀ + V₁) (u lam) - (lam : ℂ) • u lam‖ < ε :=
    norm_nonlocalOp_add_sub_lt_of_setIntegral_lt hV0 hV1 hu_eig hM_pos hε hV1_bd hlam_int
  have hgap_all : Disjoint (Set.Ioo (aMax a) θ) (realEssentialSpectrum (nonlocalOp a (V₀ + V₁))) :=
    Ioo_aMax_disjoint_realEssentialSpectrum_of_add_compactSupport hd ha hsym hV0 hV0_inf hV0_le
      ha_pos hV1 hV1_cs θ hS1
  have hIoo_sub : Set.Ioo (lam - ε) (lam + ε) ⊆ Set.Ioo (aMax a) θ := by
    intro x hx
    exact ⟨(hgap lam hlam).1.trans hx.1, hx.2.trans (hgap lam hlam).2⟩
  exact exists_mem_realDiscreteSpectrum_of_norm_sub_smul_lt
    (isSelfAdjoint_nonlocalOp hsym (V₀ + V₁)) lam hu_norm hε hnorm_lt
    (hgap_all.mono_left hIoo_sub)

end MainSpectralGapTheorems

section JointNonVacuity

private abbrev E1SG : Type := EuclideanSpace ℝ (Fin 1)

private def e1SG : E1SG ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem e1SG_mp : MeasurePreserving e1SG (volume : Measure E1SG) (volume : Measure ℝ) :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1))

private theorem volume_closedBall_E1SG (r : ℝ) :
    (volume : Measure E1SG) (Metric.closedBall (0 : E1SG) r) = ENNReal.ofReal (2 * r) := by
  have hpre : Metric.closedBall (0 : E1SG) r = e1SG ⁻¹' Set.Icc (-r) r := by
    ext x
    have hnorm : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
    have he1 : e1SG x = x 0 := rfl
    simp only [Metric.mem_closedBall, dist_zero_right, hnorm, Set.mem_preimage, Set.mem_Icc, he1]
    exact abs_le
  rw [hpre, e1SG_mp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
  congr 1; ring

private def nvKernelReal (x : E1SG) : ℝ :=
  (Metric.closedBall (0 : E1SG) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) x

private def nvKernel (x : E1SG) : ℂ :=
  (nvKernelReal x : ℂ)

private def nvPot (x : E1SG) : ℝ :=
  (1 / 2 : ℝ) * (1 + ‖x‖)⁻¹

/-- **Joint non-vacuity witness (`d = 1`)**: exhibits an explicit even integrable probability
kernel `a(x) = (1/2) 1_{[-1,1]}(x)` and bounded vanishing potential `V₀(x) = (1/2) (1 + ‖x‖)⁻¹` on
`EuclideanSpace ℝ (Fin 1)` simultaneously satisfying all hypotheses of `theorem_T1`, `theorem_T2`,
`theorem_th_enforces`, `theorem_th_enforces_limsup`, and `theorem_T4`, together with an explicit
compactly supported perturbation `V₁` realizing a discrete eigenvalue in the spectral gap `(1, 2)`.
-/
theorem joint_nonvacuity_witness :
    ∃ (a : EuclideanSpace ℝ (Fin 1) → ℂ) (V₀ : EuclideanSpace ℝ (Fin 1) → ℝ),
      Integrable a (volume : Measure (EuclideanSpace ℝ (Fin 1))) ∧
      (∀ x, a (-x) = starRingEnd ℂ (a x)) ∧
      MemLp V₀ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1))) ∧
      VanishesAtInfty V₀ ∧
      muOne a V₀ = aMax a ∧
      0 < aMax a ∧
      0 < vMax V₀ ∧
      vMax V₀ ≤ aMax a ∧
      aMax a = kernelFourierRe a 0 ∧
      (∃ α ϑ c γ q C : ℝ, 0 < α ∧ 0 < ϑ ∧ 0 < c ∧ 0 < γ ∧ 0 < q ∧ 0 < C ∧ γ < α ∧
        (∀ ξ : EuclideanSpace ℝ (Fin 1), ‖ξ‖ ≤ ϑ →
          aMax a - c * ‖ξ‖ ^ α ≤ kernelFourierRe a ξ) ∧
        (∀ r : ℝ, 0 < r → r ≤ ϑ →
          aMax a - c * r ^ α ≤ annulusAvg (kernelFourierRe a) r) ∧
        (∀ x : EuclideanSpace ℝ (Fin 1), q ≤ ‖x‖ → C * ‖x‖ ^ (-γ) ≤ V₀ x) ∧
        (∀ R : ℝ, q ≤ R → C * R ^ (-γ) ≤ annulusAvg V₀ R) ∧
        (0 : EReal) < Filter.limsup
          (fun R : ℝ ↦ ((annulusAvg V₀ R / R ^ (-γ) : ℝ) : EReal)) atTop ∧
        (∃ R₀ : ℝ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
          R₀ ≤ ‖x‖ → 0 ≤ V₀ x)) ∧
      (∀ lam ∈ realDiscreteSpectrum (nonlocalOp a V₀) ∩ Set.Ioi (aMax a), lam < 2) ∧
      ∃ V₁ : EuclideanSpace ℝ (Fin 1) → ℝ,
        MemLp V₁ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1))) ∧
        HasCompactSupport V₁ ∧
        (∀ y ∈ essRange (V₁ + (tsupport V₁).indicator V₀)
          (volume : Measure (EuclideanSpace ℝ (Fin 1))) \ {0}, 2 ≤ y) ∧
        ∃ μ ∈ Set.Ioo (aMax a) 2, μ ∈ realDiscreteSpectrum (nonlocalOp a (V₀ + V₁)) := by
  have hk_nonneg (x : E1SG) : 0 ≤ nvKernelReal x :=
    Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
  have hk_int_r : Integrable nvKernelReal (volume : Measure E1SG) :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hk_int : Integrable nvKernel (volume : Measure E1SG) := hk_int_r.ofReal
  have hk_prob : ∫ x : E1SG, nvKernelReal x = 1 := by
    change ∫ x : E1SG,
        (Metric.closedBall (0 : E1SG) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) x = 1
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real,
      volume_closedBall_E1SG 1, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have hk_even (x : E1SG) : nvKernelReal (-x) = nvKernelReal x := by
    have hmem : (-x ∈ Metric.closedBall (0 : E1SG) 1) ↔ (x ∈ Metric.closedBall (0 : E1SG) 1) := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_neg]
    by_cases hx : x ∈ Metric.closedBall (0 : E1SG) 1
    · rw [nvKernelReal, nvKernelReal, Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
    · rw [nvKernelReal, nvKernelReal, Set.indicator_of_notMem (mt hmem.mp hx),
        Set.indicator_of_notMem hx]
  have hk_sym (x : E1SG) : nvKernel (-x) = starRingEnd ℂ (nvKernel x) := by
    dsimp only [nvKernel]
    rw [hk_even x, Complex.conj_ofReal]
  have hk_zero : kernelFourierRe nvKernel 0 = 1 := by
    rw [kernelFourierRe_def, kernelFourier_def]
    have hint_c : Integrable (fun z : E1SG ↦
        Complex.exp (-(⟪z, (0 : E1SG)⟫_ℝ : ℂ) * Complex.I) * nvKernel z) volume := by
      simpa using hk_int
    change Complex.reCLM (∫ z : E1SG, _) = 1
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    simpa [nvKernel] using hk_prob
  have hk_amax : aMax nvKernel = 1 := by
    refine le_antisymm ?_ (hk_zero ▸ kernelFourierRe_le_aMax nvKernel 0)
    rw [aMax_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ξ, rfl⟩
    rw [kernelFourierRe_def]
    have hbd := (Complex.abs_re_le_norm (kernelFourier nvKernel ξ)).trans
      (norm_kernelFourier_le nvKernel ξ)
    have hint1 : ∫ z : E1SG, ‖nvKernel z‖ = 1 := by
      calc ∫ z : E1SG, ‖nvKernel z‖ = ∫ z : E1SG, nvKernelReal z := by
            refine integral_congr_ae (.of_forall fun z ↦ ?_)
            dsimp only [nvKernel]
            rw [Complex.norm_real, Real.norm_of_nonneg (hk_nonneg z)]
        _ = 1 := hk_prob
    linarith [(abs_le.mp hbd).2]
  have hv_nn (x : E1SG) : 0 ≤ nvPot x := by dsimp [nvPot]; positivity
  have hv_le (x : E1SG) : nvPot x ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hinv : (1 + ‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    dsimp [nvPot]; linarith
  have hv_cont : Continuous nvPot :=
    continuous_const.mul ((continuous_const.add continuous_norm).inv₀ fun x ↦
      ne_of_gt (by dsimp; linarith [norm_nonneg x]))
  have hv_mem : MemLp nvPot ∞ (volume : Measure E1SG) :=
    memLp_top_of_bound hv_cont.aestronglyMeasurable (1 / 2)
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hv_nn x)]; exact hv_le x)
  have hv_van : VanishesAtInfty nvPot := by
    rw [vanishesAtInfty_def]
    intro δ hδ
    refine ⟨δ⁻¹, ae_of_all _ fun x hx ↦ ?_⟩
    rw [abs_of_nonneg (hv_nn x)]
    have h1 : δ⁻¹ < 1 + ‖x‖ := by linarith
    have hinv : (1 + ‖x‖)⁻¹ < δ := (inv_lt_comm₀ hδ (by linarith [norm_nonneg x])).mp h1
    dsimp [nvPot]; linarith
  have hv_max : vMax nvPot = 1 / 2 := by
    have hle : vMax nvPot ≤ 1 / 2 := by
      rw [vMax_def]
      exact essSup_le_of_ae_le _ (.of_forall hv_le)
        (Filter.isCoboundedUnder_le_of_le _ hv_nn)
    have hmem : (1 / 2 : ℝ) ∈ essRange nvPot (volume : Measure E1SG) := by
      rw [mem_essRange_iff_ball]
      intro ε hε
      have hopen : IsOpen (nvPot ⁻¹' Metric.ball (1 / 2 : ℝ) ε) :=
        Metric.isOpen_ball.preimage hv_cont
      have hne : (nvPot ⁻¹' Metric.ball (1 / 2 : ℝ) ε).Nonempty :=
        ⟨0, by simp [nvPot, hε]⟩
      exact hopen.measure_ne_zero volume hne
    have hge : 1 / 2 ≤ vMax nvPot :=
      essRange_subset_of_ae isClosed_Iic (ae_vMin_le_and_le_vMax hv_mem).2 hmem
    exact le_antisymm hle hge
  have hmu1 : muOne nvKernel nvPot = aMax nvKernel := by
    rw [muOne_def, hk_amax, hv_max, max_eq_left (by norm_num)]
  have h1_half (ξ : E1SG) :
      aMax nvKernel - (1 / 2 : ℝ) * ‖ξ‖ ^ (2 : ℝ) ≤ kernelFourierRe nvKernel ξ := by
    have hint_c : Integrable (fun z : E1SG ↦
        Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I) * nvKernel z) volume := by
      refine hk_int.norm.mono' ?_ (ae_of_all _ fun z ↦ ?_)
      · have hc : Continuous (fun z : E1SG ↦ Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).neg).mul
              continuous_const)
        exact hc.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hk_int_r.aestronglyMeasurable)
      · rw [norm_mul, Complex.norm_exp, mul_comm (-(⟪z, ξ⟫_ℝ : ℂ)) Complex.I,
          show (Complex.I * (-(⟪z, ξ⟫_ℝ : ℂ))).re = 0 by simp, Real.exp_zero, one_mul]
    have hre : kernelFourierRe nvKernel ξ = ∫ z : E1SG, nvKernelReal z * Real.cos ⟪z, ξ⟫_ℝ := by
      rw [kernelFourierRe_def, kernelFourier_def]
      change Complex.reCLM (∫ z : E1SG, _) = _
      rw [← Complex.reCLM.integral_comp_comm hint_c]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [Complex.reCLM_apply, nvKernel,
        show -(⟪z, ξ⟫_ℝ : ℂ) * Complex.I = ((-⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Real.cos_neg, mul_comm]
    have hint_cos : Integrable (fun z : E1SG ↦ nvKernelReal z * Real.cos ⟪z, ξ⟫_ℝ) volume :=
      hk_int_r.norm.mono'
        (hk_int_r.aestronglyMeasurable.mul
          (Real.continuous_cos.comp (continuous_id.inner continuous_const)).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
          exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))
    have hdiff : 1 - kernelFourierRe nvKernel ξ =
        ∫ z : E1SG, nvKernelReal z * (1 - Real.cos ⟪z, ξ⟫_ℝ) := by
      rw [hre]; conv_lhs => rw [← hk_prob, ← integral_sub hk_int_r hint_cos]
      refine integral_congr_ae (.of_forall fun z ↦ ?_); ring
    have hpt (z : E1SG) :
        nvKernelReal z * (1 - Real.cos ⟪z, ξ⟫_ℝ) ≤ ((1 / 2 : ℝ) * ‖ξ‖ ^ 2) * nvKernelReal z := by
      by_cases hz : z ∈ Metric.closedBall (0 : E1SG) 1
      · have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        have hcos : 1 - Real.cos ⟪z, ξ⟫_ℝ = 2 * Real.sin (⟪z, ξ⟫_ℝ / 2) ^ 2 := by
          have h2 : ⟪z, ξ⟫_ℝ = 2 * (⟪z, ξ⟫_ℝ / 2) := by ring
          conv_lhs => rw [h2, Real.cos_two_mul]
          linarith [Real.sin_sq_add_cos_sq (⟪z, ξ⟫_ℝ / 2)]
        have hcs : ⟪z, ξ⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 * ‖ξ‖ ^ 2 := by
          rw [← sq_abs ⟪z, ξ⟫_ℝ, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z ξ) 2
        have hle : 1 - Real.cos ⟪z, ξ⟫_ℝ ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
          rw [hcos]
          have hsin := Real.sin_sq_le_sq (x := ⟪z, ξ⟫_ℝ / 2)
          have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
          nlinarith [sq_nonneg ‖ξ‖]
        exact (mul_le_mul_of_nonneg_left hle (hk_nonneg z)).trans_eq (mul_comm _ _)
      · have h0 : nvKernelReal z = 0 := Set.indicator_of_notMem hz _
        simp [h0]
    have hint_diff :
        Integrable (fun z : E1SG ↦ nvKernelReal z * (1 - Real.cos ⟪z, ξ⟫_ℝ)) volume :=
      (hk_int_r.sub hint_cos).congr (.of_forall fun z ↦ by rw [Pi.sub_apply]; ring)
    have hmono : 1 - kernelFourierRe nvKernel ξ ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
      calc 1 - kernelFourierRe nvKernel ξ
          = ∫ z : E1SG, nvKernelReal z * (1 - Real.cos ⟪z, ξ⟫_ℝ) := hdiff
        _ ≤ ∫ z : E1SG, ((1 / 2 : ℝ) * ‖ξ‖ ^ 2) * nvKernelReal z :=
            integral_mono hint_diff (hk_int_r.const_mul _) hpt
        _ = (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by rw [integral_const_mul, hk_prob, mul_one]
    rw [hk_amax, Real.rpow_two]
    linarith
  have h1_pt (ξ : E1SG) : aMax nvKernel - 2 * ‖ξ‖ ^ (2 : ℝ) ≤ kernelFourierRe nvKernel ξ := by
    have hle : aMax nvKernel - 2 * ‖ξ‖ ^ (2 : ℝ) ≤ aMax nvKernel - (1 / 2 : ℝ) * ‖ξ‖ ^ (2 : ℝ) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right (by norm_num)
        (Real.rpow_nonneg (norm_nonneg _) _)) _
    exact hle.trans (h1_half ξ)
  have h1_avg (r : ℝ) (hr : 0 < r) (_hr1 : r ≤ 1) :
      aMax nvKernel - 2 * r ^ (2 : ℝ) ≤ annulusAvg (kernelFourierRe nvKernel) r := by
    have hvpos : 0 < volume.real (annulus 1 r) := volume_real_annulus_pos one_pos hr
    rw [annulusAvg_def, ← div_eq_inv_mul, le_div_iff₀ hvpos, mul_comm]
    calc volume.real (annulus 1 r) * (aMax nvKernel - 2 * r ^ (2 : ℝ))
        = ∫ _ in annulus 1 r, (aMax nvKernel - 2 * r ^ (2 : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ξ in annulus 1 r, kernelFourierRe nvKernel ξ := by
          refine setIntegral_mono_on (integrableOn_const (volume_annulus_lt_top 1 r).ne)
            ((continuous_kernelFourierRe hk_int).continuousOn.integrableOn_compact
              (isCompact_annulus 1 r)) (measurableSet_annulus 1 r) fun ξ hξ ↦ ?_
          rw [mem_annulus_iff] at hξ
          have hξ2 : ‖ξ‖ ^ (2 : ℝ) ≤ 4 * r ^ (2 : ℝ) := by
            rw [Real.rpow_two, Real.rpow_two]
            nlinarith [norm_nonneg ξ, hξ.1, hξ.2]
          have hpt := h1_half ξ
          linarith
  have h2_pt (x : E1SG) (hx : 1 ≤ ‖x‖) : (1 / 8 : ℝ) * ‖x‖ ^ (-1 : ℝ) ≤ nvPot x := by
    have h1x : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
    have hx_pos : 0 < ‖x‖ := by linarith
    have hinv : (2 * ‖x‖)⁻¹ ≤ (1 + ‖x‖)⁻¹ := inv_anti₀ (by linarith) h1x
    calc (1 / 8 : ℝ) * ‖x‖ ^ (-1 : ℝ) = (1 / 4 : ℝ) * (2 * ‖x‖)⁻¹ := by
          rw [Real.rpow_neg hx_pos.le, Real.rpow_one, mul_inv]; ring
      _ ≤ (1 / 2 : ℝ) * (1 + ‖x‖)⁻¹ := by
          have hnn : 0 ≤ (2 * ‖x‖)⁻¹ := by positivity
          nlinarith
  have h2_avg (R : ℝ) (hR : 1 ≤ R) : (1 / 8 : ℝ) * R ^ (-1 : ℝ) ≤ annulusAvg nvPot R := by
    have hR_pos : 0 < R := by linarith
    have hvpos : 0 < volume.real (annulus 1 R) := volume_real_annulus_pos one_pos hR_pos
    rw [annulusAvg_def, ← div_eq_inv_mul, le_div_iff₀ hvpos, mul_comm]
    have hv_int : IntegrableOn nvPot (annulus 1 R) volume :=
      hv_cont.continuousOn.integrableOn_compact (isCompact_annulus 1 R)
    calc volume.real (annulus 1 R) * ((1 / 8 : ℝ) * R ^ (-1 : ℝ))
        = ∫ _ in annulus 1 R, ((1 / 8 : ℝ) * R ^ (-1 : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in annulus 1 R, nvPot x := by
          refine setIntegral_mono_on (integrableOn_const (volume_annulus_lt_top 1 R).ne) hv_int
            (measurableSet_annulus 1 R) fun x hx ↦ ?_
          rw [mem_annulus_iff] at hx
          have h1x : 1 ≤ ‖x‖ := hR.trans hx.1
          have h12 : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
          have h2r : 2 * ‖x‖ ≤ 4 * R := by linarith [hx.2]
          have hinv : (4 * R)⁻¹ ≤ (1 + ‖x‖)⁻¹ := inv_anti₀ (by linarith) (h12.trans h2r)
          calc (1 / 8 : ℝ) * R ^ (-1 : ℝ) = (1 / 2 : ℝ) * (4 * R)⁻¹ := by
                rw [Real.rpow_neg hR_pos.le, Real.rpow_one, mul_inv]; ring
            _ ≤ nvPot x := by dsimp [nvPot]; exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  have hlim_pos : (0 : EReal) < Filter.limsup
      (fun R : ℝ ↦ ((annulusAvg nvPot R / R ^ (-1 : ℝ) : ℝ) : EReal)) atTop := by
    have hge : ((1 / 8 : ℝ) : EReal) ≤ Filter.limsup
        (fun R : ℝ ↦ ((annulusAvg nvPot R / R ^ (-1 : ℝ) : ℝ) : EReal)) atTop := by
      refine Filter.le_limsup_of_frequently_le ?_ ?_
      · exact (eventually_ge_atTop (1 : ℝ)).frequently.mono fun R hR ↦ by
          have hR_pos : 0 < R := by linarith
          have hrp : 0 < R ^ (-1 : ℝ) := Real.rpow_pos_of_pos hR_pos _
          exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hrp).mpr (h2_avg R hR))
      · exact Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num : (0 : ℝ) < 1 / 8)) hge
  have hT1 := (theorem_T1 one_pos hk_int hk_sym hv_mem hv_van).2.2.2.1
  have hlam_lt : ∀ lam ∈ realDiscreteSpectrum (nonlocalOp nvKernel nvPot) ∩ Set.Ioi (aMax nvKernel),
      lam < 2 := by
    intro lam ⟨hdisc, _⟩
    have hle := (hT1 hdisc).1.2
    rw [hk_amax, hv_max] at hle
    linarith
  have hcond : (∃ α ϑ c γ q C : ℝ, 0 < α ∧ 0 < ϑ ∧ 0 < c ∧ 0 < γ ∧ 0 < q ∧ 0 < C ∧ γ < α ∧
      (∀ r : ℝ, 0 < r → r ≤ ϑ →
        aMax nvKernel - c * r ^ α ≤ annulusAvg (kernelFourierRe nvKernel) r) ∧
      (∀ R : ℝ, q ≤ R → C * R ^ (-γ) ≤ annulusAvg nvPot R)) ∨
      ((∃ R₀ : ℝ, 0 < R₀ ∧
          ∀ R : ℝ, R₀ ≤ R → R ^ (-((1 : ℕ) : ℝ) / 4) ≤ annulusAvg nvPot R) ∧
        Tendsto (fun R : ℝ ↦ heavyTailChar nvKernel R⁻¹ / annulusAvg nvPot R) atTop (𝓝 0)) :=
    Or.inl ⟨2, 1, 2, 1, 1, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, h1_avg, h2_avg⟩
  obtain ⟨κ₀, hκ₀, hT4⟩ := theorem_T4 one_pos hk_int hk_sym hv_mem hv_van hmu1
    (by rw [hk_amax]; norm_num) hcond 3 2 hlam_lt
  let δ : ℝ := min (κ₀ / 4) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) one_pos
  let V₁ : E1SG → ℝ := (Metric.closedBall (0 : E1SG) δ).indicator (fun _ ↦ (2 : ℝ))
  have hV1_cs : HasCompactSupport V₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ) fun x hx ↦
      by_contra fun hnot ↦ hx (Set.indicator_of_notMem hnot _)
  have hV1_mem : MemLp V₁ ∞ (volume : Measure E1SG) :=
    memLp_top_of_bound
      ((measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable) 2
      (.of_forall fun x ↦ by
        by_cases hx : x ∈ Metric.closedBall (0 : E1SG) δ <;> simp [V₁, hx])
  have hV1_le : vMax V₁ ≤ 3 := by
    rw [vMax_def]
    refine essSup_le_of_ae_le _ (.of_forall fun x ↦ ?_)
      (Filter.isCoboundedUnder_le_of_le _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x)
    by_cases hx : x ∈ Metric.closedBall (0 : E1SG) δ <;> simp [V₁, hx]; norm_num
  have hV1_tsupp : tsupport V₁ ⊆ Metric.closedBall (0 : E1SG) δ :=
    IsClosed.closure_subset_iff Metric.isClosed_closedBall |>.mpr
      fun x hx ↦ by_contra fun hnot ↦ hx (Set.indicator_of_notMem hnot _)
  have hV1_vol : (volume : Measure E1SG) (tsupport V₁) < ENNReal.ofReal κ₀ := by
    calc (volume : Measure E1SG) (tsupport V₁)
        ≤ (volume : Measure E1SG) (Metric.closedBall (0 : E1SG) δ) := measure_mono hV1_tsupp
      _ = ENNReal.ofReal (2 * δ) := volume_closedBall_E1SG δ
      _ < ENNReal.ofReal κ₀ :=
          (ENNReal.ofReal_lt_ofReal_iff hκ₀).mpr (by linarith [min_le_left (κ₀ / 4) 1])
  have hS1 : ∀ y ∈ essRange (V₁ + (tsupport V₁).indicator nvPot) (volume : Measure E1SG) \ {0},
      (2 : ℝ) ≤ y := by
    have hclosed : IsClosed ({(0 : ℝ)} ∪ Set.Ici (2 : ℝ)) :=
      isClosed_singleton.union isClosed_Ici
    have hsub : essRange (V₁ + (tsupport V₁).indicator nvPot) (volume : Measure E1SG) ⊆
        {(0 : ℝ)} ∪ Set.Ici (2 : ℝ) := by
      refine essRange_subset_of_ae hclosed (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Metric.closedBall (0 : E1SG) δ
      · right
        have hV1_eq : V₁ x = 2 := Set.indicator_of_mem hx _
        have hind : 0 ≤ (tsupport V₁).indicator nvPot x :=
          Set.indicator_nonneg (fun y _ ↦ hv_nn y) x
        simp only [Pi.add_apply, Set.mem_Ici]
        linarith
      · left
        have hx_t : x ∉ tsupport V₁ := fun ht ↦ hx (hV1_tsupp ht)
        have hx_s : x ∉ Function.support V₁ := fun hs ↦ hx_t (subset_tsupport V₁ hs)
        simp [Function.notMem_support.mp hx_s, Set.indicator_of_notMem hx_t]
    intro y ⟨hy_ess, hy_ne⟩
    rcases hsub hy_ess with hy0 | hy2
    · exact absurd hy0 hy_ne
    · exact hy2
  refine ⟨nvKernel, nvPot, hk_int, hk_sym, hv_mem, hv_van, hmu1, by rw [hk_amax]; norm_num,
    by rw [hv_max]; norm_num, by rw [hk_amax, hv_max]; norm_num, by rw [hk_amax, hk_zero],
    ⟨2, 1, 2, 1, 1, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, (fun ξ _ ↦ h1_pt ξ), h1_avg, h2_pt, h2_avg, hlim_pos,
      ⟨0, ae_of_all _ fun x _ ↦ hv_nn x⟩⟩, hlam_lt,
    V₁, hV1_mem, hV1_cs, hS1, hT4 V₁ hV1_mem hV1_cs hV1_le hS1 hV1_vol⟩

end JointNonVacuity

end Papers.arxiv_2311_08906
