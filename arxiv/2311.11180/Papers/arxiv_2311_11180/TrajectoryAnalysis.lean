module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kamiar Asgari, Michael J. Neely,
"Nonsmooth Projection-Free Optimization with Functional Constraints", arXiv:2311.11180,
https://arxiv.org/abs/2311.11180. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/


public import Papers.arxiv_2311_11180.Separation

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Nonsmooth PF-FC: Adaptedness, `L²` Propagation, and Primal-Dual Telescoping

This module establishes the shared stochastic-analysis infrastructure for the convergence proofs of
Algorithm 1 (Nonsmooth PF-FC) from Kamiar Asgari and Michael J. Neely, *Nonsmooth Projection-Free
Optimization with Functional Constraints* (`arXiv:2311.11180`):

1. **Prefix restriction and adaptedness / `L²` propagation**: under natural filtration adaptedness
   of the oracle outputs (`IsAdaptedOracle`), the iterates `y t`, `Q t`, and `W t i` are
   automatically `ℱ t`-adapted and in `L²(P)` for all `t < T`, without requiring `Y` to be bounded.
2. **Core primal-dual telescoping inequality**: combines the quadratic pushback inequality,
   consensus-queue telescoping, dual virtual-queue drift, inexact LMO expectation bound, and
   conditional-expectation bilinear pull-out for bounded constraint subgradients into the shared
   finite-horizon energy bound used in Theorems 1, 2, and 3.

## Main declarations

- **Shared `L²` and measurability helpers**: `finset_sum_integral`, `finset_sum_memLp_two`,
  `finset_sum_aestronglyMeasurable`, `aestronglyMeasurable_and_memLp_mcShane`,
  `sq_integral_le_integral_sq`, `sqrt_add_le`, `memLp_toLp_two_of_coord`, `lipschitz_of_sq_sum_le`.
- **Adaptedness & `L²` propagation**: `PFFCTrajectory.take`, `PFFCTrajectory.IsAdaptedOracle`,
  `PFFCTrajectory.IsAdaptedOracle.take`, `PFFCTrajectory.adapted_and_memLp`.
- **Core telescoping engine**: `PFFCTrajectory.core_telescoping_ineq`.

## Source correspondence

Anchored to `sn-article.tex`:
- `\label{eq:saved1}`,
  `\label{eq:LHS1_sec}` (lines 1058–1210, 1952–2022): `PFFCTrajectory.core_telescoping_ineq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_11180

open MeasureTheory Optimization
open scoped InnerProductSpace

/-! ### Algebraic and integral helper lemmas -/

section Helpers

/-- Finite sums of integrable real-valued functions are integrable and commute with the
Bochner integral. -/
theorem finset_sum_integral {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    have ht := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert hat]
    exact ⟨ha.add ht.1, by rw [integral_add ha ht.1, ht.2]⟩

/-- Finite sums of `L²` functions lie in `L²`. -/
theorem finset_sum_memLp_two {Ω V ι : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [NormedAddCommGroup V]
    (s : Finset ι) {f : ι → Ω → V} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ t, f i ω := funext fun ω ↦ Finset.sum_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite sums of `m`-a.e.-strongly measurable functions are `m`-a.e.-strongly measurable. -/
theorem finset_sum_aestronglyMeasurable {Ω V ι : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [NormedAddCommGroup V]
    (s : Finset ι) {f : ι → Ω → V} (hf : ∀ i ∈ s, AEStronglyMeasurable[m] (f i) P) :
    AEStronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aestronglyMeasurable_const (b := (0 : V)))
  | insert a t hat ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ t, f i ω := funext fun ω ↦ Finset.sum_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_max_zero_neg {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) {φ : Ω → ℝ}
    (hφm : AEStronglyMeasurable[m] φ P) (hφlp : MemLp φ 2 P) :
    AEStronglyMeasurable[m] (fun ω ↦ max 0 (-φ ω)) P ∧
      MemLp (fun ω ↦ max 0 (-φ ω)) 2 P := by
  have hm' : AEStronglyMeasurable[m] (fun ω ↦ max 0 (-φ ω)) P :=
    (continuous_const.max continuous_neg).comp_aestronglyMeasurable hφm
  refine ⟨hm', MemLp.mono' hφlp.norm (hm'.mono hm) (Filter.Eventually.of_forall fun ω ↦ ?_)⟩
  rw [Real.norm_eq_abs]
  rcases le_total 0 (-φ ω) with h | h
  · rw [max_eq_right h, abs_of_nonneg h, Real.norm_eq_abs, ← abs_neg]; exact le_abs_self _
  · rw [max_eq_left h, abs_zero]; exact norm_nonneg _

private lemma mcShane_sub_mul_le {V : Type*} [NormedAddCommGroup V] {Y : Set V} {L : ℝ}
    {φ : V → ℝ} (hL : 0 ≤ L) (hφ_lip : ∀ u ∈ Y, ∀ v ∈ Y, |φ u - φ v| ≤ L * ‖u - v‖)
    {w u : V} (hw : w ∈ Y) (hu : u ∈ Y) (x : V) :
    φ w - L * ‖x - w‖ ≤ φ u + L * ‖x - u‖ := by
  have h1 : φ w - φ u ≤ L * ‖w - u‖ := (le_abs_self _).trans (hφ_lip w hw u hu)
  have h2 : ‖w - u‖ ≤ ‖x - w‖ + ‖x - u‖ := by
    calc ‖w - u‖ = ‖(x - u) - (x - w)‖ := by congr 1; abel
      _ ≤ ‖x - u‖ + ‖x - w‖ := norm_sub_le _ _
      _ = ‖x - w‖ + ‖x - u‖ := add_comm _ _
  nlinarith

private lemma mcShane_le {V : Type*} [NormedAddCommGroup V] {Y : Set V} {L : ℝ}
    {φ : V → ℝ} (hL : 0 ≤ L) (hφ_lip : ∀ u ∈ Y, ∀ v ∈ Y, |φ u - φ v| ≤ L * ‖u - v‖)
    {w : V} (hw : w ∈ Y) (x : V) :
    NonsmoothOptimization.convexMcShaneExtension Y L φ x ≤ φ w + L * ‖x - w‖ := by
  rw [NonsmoothOptimization.convexMcShaneExtension_def]
  refine csInf_le ⟨φ w - L * ‖x - w‖, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact mcShane_sub_mul_le hL hφ_lip hw hu x

private lemma mcShane_eq_of_mem {V : Type*} [NormedAddCommGroup V] {Y : Set V} {L : ℝ}
    {φ : V → ℝ} (hL : 0 ≤ L) (hφ_lip : ∀ u ∈ Y, ∀ v ∈ Y, |φ u - φ v| ≤ L * ‖u - v‖)
    {x : V} (hx : x ∈ Y) :
    NonsmoothOptimization.convexMcShaneExtension Y L φ x = φ x := by
  refine le_antisymm (by simpa using mcShane_le hL hφ_lip hx x) ?_
  rw [NonsmoothOptimization.convexMcShaneExtension_def]
  refine le_csInf (Set.Nonempty.image _ ⟨x, hx⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  simpa using mcShane_sub_mul_le hL hφ_lip hx hu x

private lemma mcShane_lipschitzWith {V : Type*} [NormedAddCommGroup V] {Y : Set V} {L : ℝ}
    {φ : V → ℝ} (hYne : Y.Nonempty) (hL : 0 ≤ L)
    (hφ_lip : ∀ u ∈ Y, ∀ v ∈ Y, |φ u - φ v| ≤ L * ‖u - v‖) :
    LipschitzWith ⟨L, hL⟩ (NonsmoothOptimization.convexMcShaneExtension Y L φ) := by
  have hsub : ∀ x y : V,
      NonsmoothOptimization.convexMcShaneExtension Y L φ x -
        NonsmoothOptimization.convexMcShaneExtension Y L φ y ≤ L * ‖x - y‖ := fun x y ↦ by
    have hle : NonsmoothOptimization.convexMcShaneExtension Y L φ x - L * ‖x - y‖ ≤
        NonsmoothOptimization.convexMcShaneExtension Y L φ y := by
      rw [NonsmoothOptimization.convexMcShaneExtension_def Y L φ y]
      refine le_csInf (hYne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      have h1 := mcShane_le hL hφ_lip hw x
      have h2 : ‖x - w‖ ≤ ‖x - y‖ + ‖y - w‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - w)
      nlinarith
    linarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  change |NonsmoothOptimization.convexMcShaneExtension Y L φ x -
    NonsmoothOptimization.convexMcShaneExtension Y L φ y| ≤ L * ‖x - y‖
  refine abs_le.mpr ⟨?_, hsub x y⟩
  have hsym := hsub y x
  rw [norm_sub_rev] at hsym; linarith

/-- Composition of an `m`-measurable `L²` iterate taking values in `Y` with an `L`-Lipschitz
function on `Y` is `m`-measurable and `L²` via the McShane–Whitney extension. -/
theorem aestronglyMeasurable_and_memLp_mcShane {Ω V : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] [NormedAddCommGroup V] (hm : m ≤ m₀)
    {Y : Set V} (hYne : Y.Nonempty) {L : ℝ} (hL : 0 ≤ L) {φ : V → ℝ}
    (hφ_lip : ∀ u ∈ Y, ∀ v ∈ Y, |φ u - φ v| ≤ L * ‖u - v‖)
    {xStar : V} (hxY : xStar ∈ Y) {u : Ω → V} (huY : ∀ ω, u ω ∈ Y)
    (hum : AEStronglyMeasurable[m] u P) (hulp : MemLp u 2 P) :
    AEStronglyMeasurable[m] (fun ω ↦ φ (u ω)) P ∧ MemLp (fun ω ↦ φ (u ω)) 2 P := by
  let extφ := NonsmoothOptimization.convexMcShaneExtension Y L φ
  have hext_cont : Continuous extφ := (mcShane_lipschitzWith hYne hL hφ_lip).continuous
  have heq : (fun ω ↦ φ (u ω)) = fun ω ↦ extφ (u ω) := funext fun ω ↦
    (mcShane_eq_of_mem hL hφ_lip (huY ω)).symm
  have hm' : AEStronglyMeasurable[m] (fun ω ↦ φ (u ω)) P := by
    rw [heq]; exact hext_cont.comp_aestronglyMeasurable hum
  have hdom : MemLp (fun ω ↦ |φ xStar| + L * ‖u ω - xStar‖) 2 P :=
    (memLp_const _).add ((hulp.sub (memLp_const xStar)).norm.const_mul L)
  refine ⟨hm', MemLp.mono' hdom (hm'.mono hm) (Filter.Eventually.of_forall fun ω ↦ ?_)⟩
  rw [Real.norm_eq_abs]
  have h1 := abs_sub_abs_le_abs_sub (φ (u ω)) (φ xStar)
  have h2 := hφ_lip (u ω) (huY ω) xStar hxY
  linarith [abs_abs (φ (u ω))]

/-- Jensen's inequality `(∫ φ ∂P)^2 ≤ ∫ φ^2 ∂P` for `φ ∈ L²(P)` on a probability space. -/
theorem sq_integral_le_integral_sq {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsProbabilityMeasure P] {φ : Ω → ℝ} (hφ : MemLp φ 2 P) :
    (∫ ω, φ ω ∂P) ^ 2 ≤ ∫ ω, (φ ω) ^ 2 ∂P := by
  set c : ℝ := ∫ ω, φ ω ∂P
  have h1 : Integrable φ P := hφ.integrable one_le_two
  have h2 : Integrable (fun ω ↦ (φ ω) ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using hφ.integrable_norm_pow two_ne_zero
  have hvar : 0 ≤ ∫ ω, (φ ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun ω ↦ (φ ω) ^ 2 - (2 * c) * φ ω) P := h2.sub (h1.const_mul (2 * c))
  have hexp : (fun ω ↦ (φ ω - c) ^ 2) = fun ω ↦ ((φ ω) ^ 2 - (2 * c) * φ ω) + c ^ 2 := by
    ext ω; ring
  rw [hexp, integral_add hsub (integrable_const (c ^ 2)),
    integral_sub h2 (h1.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hvar
  linarith

private lemma integrable_inner_of_memLp_two {Ω V : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X Z : Ω → V}
    (hX : MemLp X 2 P) (hZ : MemLp Z 2 P) :
    Integrable (fun ω ↦ ⟪X ω, Z ω⟫_ℝ) P := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hX.toLp X) (hZ.toLp Z)).congr ?_
  filter_upwards [hX.coeFn_toLp, hZ.coeFn_toLp] with ω hXω hZω
  rw [hXω, hZω]

/-- Subadditivity of `Real.sqrt` on nonnegative reals. -/
theorem sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Conditional-expectation linearized constraint bound using `L^∞ × L¹` bilinear pull-out. -/
private lemma integral_sum_W_add_h_mul_linearization_le_zero_of_bdd
    {Ω V : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [IsProbabilityMeasure P]
    (hm : m ≤ m₀) {k : ℕ} {h : Fin k → V → ℝ} {y : Ω → V} {W : Ω → Fin k → ℝ}
    {g : Ω → Fin k → V} {G : ℝ} {xStar : V}
    (hxStar : ∀ i, h i xStar ≤ 0)
    (hy_meas : AEStronglyMeasurable[m] y P) (hy_lp : MemLp y 2 P)
    (hW_meas : ∀ i, AEStronglyMeasurable[m] (fun ω ↦ W ω i) P)
    (hW_lp : ∀ i, MemLp (fun ω ↦ W ω i) 2 P)
    (hhy_meas : ∀ i, AEStronglyMeasurable[m] (fun ω ↦ h i (y ω)) P)
    (hhy_lp : ∀ i, MemLp (fun ω ↦ h i (y ω)) 2 P)
    (hW_nonneg : ∀ i ω, 0 ≤ W ω i + h i (y ω))
    (hg_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ g ω i) P)
    (hg_bdd : ∀ i ω, ‖g ω i‖ ≤ G)
    (hg_sub : ∀ i, ∀ᵐ ω ∂P, P[fun ω ↦ g ω i | m] ω ∈ hilbertSubdiff (h i) (y ω)) :
    Integrable (fun ω ↦ ∑ i : Fin k, (W ω i + h i (y ω)) *
        constraintLinearization h (y ω) (g ω) i xStar) P ∧
      ∫ ω, ∑ i : Fin k, (W ω i + h i (y ω)) *
        constraintLinearization h (y ω) (g ω) i xStar ∂P ≤ 0 := by
  have hcoord : ∀ i : Fin k,
      Integrable (fun ω ↦ (W ω i + h i (y ω)) *
        constraintLinearization h (y ω) (g ω) i xStar) P ∧
      ∫ ω, (W ω i + h i (y ω)) *
        constraintLinearization h (y ω) (g ω) i xStar ∂P ≤ 0 := by
    intro i
    set a : Ω → ℝ := fun ω ↦ W ω i + h i (y ω)
    set Z : Ω → V := fun ω ↦ a ω • (xStar - y ω)
    have ha_meas : AEStronglyMeasurable[m] a P := (hW_meas i).add (hhy_meas i)
    have ha_lp : MemLp a 2 P := (hW_lp i).add (hhy_lp i)
    have hxy_meas : AEStronglyMeasurable[m] (fun ω ↦ xStar - y ω) P :=
      aestronglyMeasurable_const.sub hy_meas
    have hxy_lp : MemLp (fun ω ↦ xStar - y ω) 2 P := (memLp_const xStar).sub hy_lp
    have hZ_meas_m : AEStronglyMeasurable[m] Z P := ha_meas.smul hxy_meas
    have hZ_int : Integrable Z P := by
      refine Integrable.mono' (ha_lp.norm.integrable_mul hxy_lp.norm) (hZ_meas_m.mono hm)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [Z, norm_smul, Real.norm_eq_abs, Pi.mul_apply, le_refl]
    have hg_int : Integrable (fun ω ↦ g ω i) P :=
      (memLp_top_of_bound (hg_meas i) G (Filter.Eventually.of_forall (hg_bdd i))).integrable le_top
    let B : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ (E := V)
    have hinner_int : Integrable (fun ω ↦ ⟪Z ω, g ω i⟫_ℝ) P := by
      refine Integrable.mono' (hZ_int.norm.const_mul G)
        (Continuous.comp_aestronglyMeasurable₂ continuous_inner (hZ_meas_m.mono hm) (hg_meas i))
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 := abs_real_inner_le_norm (Z ω) (g ω i)
      have h2 := mul_le_mul_of_nonneg_left (hg_bdd i ω) (norm_nonneg (Z ω))
      linarith
    have hWh_int : Integrable (fun ω ↦ a ω * h i (y ω)) P := ha_lp.integrable_mul (hhy_lp i)
    have hlin_eq : (fun ω ↦ a ω * constraintLinearization h (y ω) (g ω) i xStar) =
        fun ω ↦ a ω * h i (y ω) + ⟪Z ω, g ω i⟫_ℝ := by
      ext ω
      simp only [a, Z, constraintLinearization_def, mul_add, real_inner_smul_left,
        real_inner_comm (xStar - y ω) (g ω i)]
    refine ⟨hlin_eq ▸ hWh_int.add hinner_int, ?_⟩
    have hpull : P[fun ω ↦ B (Z ω) (g ω i) | m] =ᵐ[P]
        fun ω ↦ B (Z ω) (P[fun ω ↦ g ω i | m] ω) :=
      condExp_bilin_of_aestronglyMeasurable_left B hZ_meas_m hinner_int hg_int
    have hint_pull : ∫ ω, ⟪Z ω, g ω i⟫_ℝ ∂P = ∫ ω, ⟪Z ω, P[fun ω ↦ g ω i | m] ω⟫_ℝ ∂P := by
      change ∫ ω, B (Z ω) (g ω i) ∂P = ∫ ω, B (Z ω) (P[fun ω ↦ g ω i | m] ω) ∂P
      rw [← integral_condExp hm (f := fun ω ↦ B (Z ω) (g ω i))]
      exact integral_congr_ae hpull
    rw [hlin_eq, integral_add hWh_int hinner_int, hint_pull]
    change (∫ ω, a ω * h i (y ω) ∂P) + ∫ ω, B (Z ω) (P[fun ω ↦ g ω i | m] ω) ∂P ≤ 0
    rw [← integral_add hWh_int (integrable_condExp.congr hpull)]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hg_sub i] with ω hsubω
    have hsub_x : h i (y ω) + ⟪P[fun ω ↦ g ω i | m] ω, xStar - y ω⟫_ℝ ≤ 0 :=
      le_trans ((mem_hilbertSubdiff_iff.mp hsubω) xStar) (hxStar i)
    have hrew : a ω * h i (y ω) + B (Z ω) (P[fun ω ↦ g ω i | m] ω) =
        a ω * (h i (y ω) + ⟪P[fun ω ↦ g ω i | m] ω, xStar - y ω⟫_ℝ) := by
      change a ω * h i (y ω) + ⟪a ω • (xStar - y ω), P[fun ω ↦ g ω i | m] ω⟫_ℝ = _
      rw [real_inner_smul_left, real_inner_comm (xStar - y ω)]
      ring
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos (hW_nonneg i ω) hsub_x
  have hsum := finset_sum_integral Finset.univ (fun i _ ↦ (hcoord i).1)
  exact ⟨hsum.1, hsum.2 ▸ Finset.sum_nonpos fun i _ ↦ (hcoord i).2⟩

/-- Coordinatewise `L²` and a.e.-strongly measurable functions into `Fin k → ℝ` assemble into an
`L²` function into `EuclideanSpace ℝ (Fin k)`. -/
theorem memLp_toLp_two_of_coord {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} {k : ℕ}
    {f : Ω → Fin k → ℝ} (hmeas : ∀ i : Fin k, AEStronglyMeasurable (fun ω ↦ f ω i) P)
    (hlp : ∀ i : Fin k, MemLp (fun ω ↦ f ω i) 2 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (f ω)) 2 P := by
  have heq : (fun ω ↦ WithLp.toLp 2 (f ω)) =
      fun ω ↦ ∑ i : Fin k, f ω i • EuclideanSpace.single i (1 : ℝ) := by
    ext ω j
    simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  have hm : AEStronglyMeasurable (fun ω ↦ WithLp.toLp 2 (f ω)) P := by
    rw [heq]
    exact finset_sum_aestronglyMeasurable Finset.univ fun i _ ↦
      (hmeas i).smul aestronglyMeasurable_const
  have hsum_lp : MemLp (fun ω ↦ ∑ i : Fin k, ‖f ω i‖) 2 P :=
    finset_sum_memLp_two Finset.univ fun i _ ↦ (hlp i).norm
  refine MemLp.mono' hsum_lp hm (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hsq : ‖WithLp.toLp 2 (f ω)‖ ^ 2 ≤ (∑ i : Fin k, ‖f ω i‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)), (0 : ℝ) ≤ ‖f ω i‖ :=
      fun i _ ↦ norm_nonneg _
    exact Finset.sum_sq_le_sq_sum_of_nonneg hnonneg
  nlinarith [norm_nonneg (WithLp.toLp 2 (f ω)),
    Finset.sum_nonneg (s := (Finset.univ : Finset (Fin k))) fun i _ ↦ norm_nonneg (f ω i)]

/-- Componentwise Lipschitz bounds `Gi` with `∑ i, Gi i ^ 2 ≤ G ^ 2` imply a uniform Lipschitz
constant `G` for each coordinate constraint `h i`. -/
theorem lipschitz_of_sq_sum_le {V : Type*} [NormedAddCommGroup V] {k : ℕ} {Y : Set V}
    {h : Fin k → V → ℝ} {Gi : Fin k → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ Y, ∀ v ∈ Y, |h i u - h i v| ≤ Gi i * ‖u - v‖)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2) :
    ∀ i : Fin k, ∀ u ∈ Y, ∀ v ∈ Y, |h i u - h i v| ≤ G * ‖u - v‖ := fun i u hu v hv ↦ by
  have hgi_sq : (Gi i) ^ 2 ≤ G ^ 2 :=
    le_trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (Gi j)) (Finset.mem_univ i)) hG_sum
  have hgi_le : Gi i ≤ G := by nlinarith [sq_nonneg (G - Gi i)]
  exact le_trans (hh_lip i u hu v hv) (mul_le_mul_of_nonneg_right hgi_le (norm_nonneg _))

end Helpers


namespace PFFCTrajectory

section AdaptedPropagation

variable {V : Type*} {k : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- Prefix restriction of a `PFFCTrajectory` from horizon `T` to any sub-horizon `N ≤ T`. -/
def take {prob : ConstrainedConvexProblem V k} {P : Measure[m₀] Ω}
    {ℱ : MeasureTheory.Filtration ℕ m₀} {params : PFFCParams} {G δ : ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ params G δ T) (N : ℕ) (hN : N ≤ T) :
    PFFCTrajectory prob P ℱ params G δ N where
  x := traj.x
  y := traj.y
  Q := traj.Q
  W := traj.W
  s := traj.s
  g := traj.g
  Y_nonempty := traj.Y_nonempty
  Y_complete := traj.Y_complete
  Y_convex := traj.Y_convex
  x_mem := fun t ht ↦ traj.x_mem t (by omega)
  y_zero := traj.y_zero
  Q_zero := traj.Q_zero
  W_zero := traj.W_zero
  y_succ := fun t ht ↦ traj.y_succ t (by omega)
  Q_succ := fun t ht ↦ traj.Q_succ t (by omega)
  W_succ := fun t ht ↦ traj.W_succ t (by omega)
  x_lmo := fun t ht ↦ traj.x_lmo t (by omega)
  s_subgrad := fun t ht ↦ traj.s_subgrad t (by omega)
  g_subgrad := fun t ht ↦ traj.g_subgrad t (by omega)
  g_norm_sq_le := fun t ht ↦ traj.g_norm_sq_le t (by omega)

/-- Natural filtration adaptedness and second-moment bounds on the oracle outputs `(x, s, g)`
along a `PFFCTrajectory` with objective subgradient second-moment constant `L`. -/
structure IsAdaptedOracle {prob : ConstrainedConvexProblem V k} {P : Measure[m₀] Ω}
    {ℱ : MeasureTheory.Filtration ℕ m₀} {params : PFFCParams} {G δ : ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ params G δ T) (L : ℝ) : Prop where
  /-- Initial point `x_0` is `ℱ_0`-a.e. strongly measurable. -/
  x_zero_meas : AEStronglyMeasurable[ℱ 0] (traj.x 0) P
  /-- Each In-LMO output `x_{t+1}` (`t < T - 1`) is `ℱ_{t+1}`-a.e. strongly measurable. -/
  x_succ_meas : ∀ t < T - 1, AEStronglyMeasurable[ℱ (t + 1)] (traj.x (t + 1)) P
  /-- Each objective stochastic subgradient `s_t` (`t < T - 1`) is `ℱ_{t+1}`-a.e. strongly
  measurable (revealed before step `t + 1`). -/
  s_meas : ∀ t < T - 1, AEStronglyMeasurable[ℱ (t + 1)] (traj.s t) P
  /-- Each objective stochastic subgradient `s_t` (`t < T`) belongs to `L²(P)`. -/
  s_memLp : ∀ t < T, MemLp (traj.s t) 2 P
  /-- Conditional second-moment bound `P[‖s_t‖ ^ 2 | ℱ_t] ≤ᵐ[P] L ^ 2`. -/
  s_cond_norm_sq : ∀ t < T, P[fun ω ↦ ‖traj.s t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ L ^ 2
  /-- Each constraint stochastic subgradient `g_{i,t}` (`t < T - 1`) is `ℱ_{t+1}`-a.e. strongly
  measurable. -/
  g_meas_step : ∀ t < T - 1, ∀ i, AEStronglyMeasurable[ℱ (t + 1)] (fun ω ↦ traj.g t ω i) P
  /-- Each constraint stochastic subgradient `g_{i,t}` (`t < T`) is `m₀`-a.e. strongly measurable.
  -/
  g_meas : ∀ t < T, ∀ i, AEStronglyMeasurable (fun ω ↦ traj.g t ω i) P

/-- Prefix preservation of `IsAdaptedOracle` under `PFFCTrajectory.take`. -/
theorem IsAdaptedOracle.take {prob : ConstrainedConvexProblem V k} {P : Measure[m₀] Ω}
    {ℱ : MeasureTheory.Filtration ℕ m₀} {params : PFFCParams} {G δ L : ℝ} {T : ℕ}
    {traj : PFFCTrajectory prob P ℱ params G δ T} (hadapt : traj.IsAdaptedOracle L)
    {N : ℕ} (hN : N ≤ T) : (traj.take N hN).IsAdaptedOracle L where
  x_zero_meas := hadapt.x_zero_meas
  x_succ_meas := fun t ht ↦ hadapt.x_succ_meas t (by omega)
  s_meas := fun t ht ↦ hadapt.s_meas t (by omega)
  s_memLp := fun t ht ↦ hadapt.s_memLp t (by omega)
  s_cond_norm_sq := fun t ht ↦ hadapt.s_cond_norm_sq t (by omega)
  g_meas_step := fun t ht ↦ hadapt.g_meas_step t (by omega)
  g_meas := fun t ht ↦ hadapt.g_meas t (by omega)

/-- Automatic inductive propagation of `ℱ_t`-adaptedness and `L²(P)`-membership to `x_t`, `y_t`,
`Q_t`, `W_{i,t}`, `f(y_t)`, and `h_i(y_t)` for all `t < T`. -/
theorem adapted_and_memLp {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {prob : ConstrainedConvexProblem V k}
    {ℱ : MeasureTheory.Filtration ℕ m₀} {params : PFFCParams} {G δ L D : ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ params G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (hXY : prob.X ⊆ prob.Y) (hG : 0 ≤ G) (hL : 0 ≤ L)
    {xStar : V} (hxStar : xStar ∈ prob.X)
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ G * ‖u - v‖) :
    (∀ t < T, AEStronglyMeasurable[ℱ t] (traj.x t) P ∧ MemLp (traj.x t) 2 P) ∧
    (∀ t < T, AEStronglyMeasurable[ℱ t] (traj.y t) P ∧ MemLp (traj.y t) 2 P ∧
      (∀ i : Fin k, AEStronglyMeasurable[ℱ t] (fun ω ↦ prob.h i (traj.y t ω)) P ∧
        MemLp (fun ω ↦ prob.h i (traj.y t ω)) 2 P) ∧
      Integrable (fun ω ↦ prob.f (traj.y t ω)) P ∧
      AEStronglyMeasurable[ℱ t] (traj.Q t) P ∧ MemLp (traj.Q t) 2 P ∧
      (∀ i : Fin k, AEStronglyMeasurable[ℱ t] (fun ω ↦ traj.W t ω i) P ∧
        MemLp (fun ω ↦ traj.W t ω i) 2 P)) := by
  have hx_all : ∀ t < T, AEStronglyMeasurable[ℱ t] (traj.x t) P ∧ MemLp (traj.x t) 2 P := by
    intro t ht
    have hxm : AEStronglyMeasurable[ℱ t] (traj.x t) P := by
      cases t with
      | zero => exact hadapt.x_zero_meas
      | succ r => exact hadapt.x_succ_meas r (by omega)
    have hsub : MemLp (fun ω ↦ traj.x t ω - xStar) 2 P :=
      (memLp_top_of_bound ((hxm.mono (ℱ.le t)).sub aestronglyMeasurable_const) D
        (Filter.Eventually.of_forall fun ω ↦
          hdiam (traj.x t ω) (traj.x_mem t ht ω) xStar hxStar)).mono_exponent le_top
    have hadd := hsub.add (memLp_const xStar)
    have heq : (fun ω ↦ traj.x t ω - xStar) + (fun _ ↦ xStar) = traj.x t := by ext ω; simp
    exact ⟨hxm, by rwa [heq] at hadd⟩
  have hfg_on_Y : ∀ {u : Ω → V} {t : ℕ},
      (∀ ω, u ω ∈ prob.Y) → AEStronglyMeasurable[ℱ t] u P → MemLp u 2 P →
      (∀ i : Fin k, AEStronglyMeasurable[ℱ t] (fun ω ↦ prob.h i (u ω)) P ∧
        MemLp (fun ω ↦ prob.h i (u ω)) 2 P) ∧
      Integrable (fun ω ↦ prob.f (u ω)) P := by
    intro u t huY hum hulp
    refine ⟨fun i ↦ aestronglyMeasurable_and_memLp_mcShane (ℱ.le t) traj.Y_nonempty hG
        (hh_lip i) (hXY hxStar) huY hum hulp,
      (aestronglyMeasurable_and_memLp_mcShane (ℱ.le t) traj.Y_nonempty hL
        hf_lip (hXY hxStar) huY hum hulp).2.integrable one_le_two⟩
  have hg_bdd : ∀ t < T, ∀ i ω, ‖traj.g t ω i‖ ≤ G := by
    intro t ht i ω
    have h1 : ‖traj.g t ω i‖ ^ 2 ≤ ∑ j : Fin k, ‖traj.g t ω j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖traj.g t ω j‖) (Finset.mem_univ i)
    nlinarith [le_trans h1 (traj.g_norm_sq_le t ht ω), norm_nonneg (traj.g t ω i)]
  refine ⟨hx_all, fun t ↦ ?_⟩
  induction t with
  | zero =>
    intro ht0
    obtain ⟨hx0m, hx0lp⟩ := hx_all 0 ht0
    have hy0_eq : traj.y 0 = traj.x 0 := funext traj.y_zero
    have hy0m : AEStronglyMeasurable[ℱ 0] (traj.y 0) P := hy0_eq ▸ hx0m
    have hy0lp : MemLp (traj.y 0) 2 P := hy0_eq ▸ hx0lp
    obtain ⟨hh0, hf0⟩ := hfg_on_Y (fun ω ↦ traj.y_mem hXY ht0 ω) hy0m hy0lp
    have hQ0_eq : traj.Q 0 = fun _ ↦ 0 := funext traj.Q_zero
    have hW0 : ∀ i : Fin k, AEStronglyMeasurable[ℱ 0] (fun ω ↦ traj.W 0 ω i) P ∧
        MemLp (fun ω ↦ traj.W 0 ω i) 2 P := by
      intro i
      have hW0_eq : (fun ω ↦ traj.W 0 ω i) = fun ω ↦ max 0 (-prob.h i (traj.y 0 ω)) :=
        funext fun ω ↦ traj.W_zero ω i
      rw [hW0_eq]
      exact memLp_max_zero_neg (ℱ.le 0) (hh0 i).1 (hh0 i).2
    exact ⟨hy0m, hy0lp, hh0, hf0, hQ0_eq ▸ aestronglyMeasurable_const,
      hQ0_eq ▸ MemLp.zero (p := 2), hW0⟩
  | succ r ih =>
    intro hrt
    have hr_lt : r < T - 1 := by omega
    obtain ⟨hyrm, hyrlp, hhr, _, hQrm, hQrlp, hWr⟩ := ih (by omega)
    obtain ⟨hx1m, hx1lp⟩ := hx_all (r + 1) hrt
    have hmono : ℱ r ≤ ℱ (r + 1) := ℱ.mono (Nat.le_succ r)
    have hsum_m : AEStronglyMeasurable[ℱ (r + 1)]
        (fun ω ↦ ∑ i : Fin k, (traj.W r ω i + prob.h i (traj.y r ω)) • traj.g r ω i) P :=
      finset_sum_aestronglyMeasurable Finset.univ fun i _ ↦
        (((hWr i).1.add (hhr i).1).mono hmono).smul (hadapt.g_meas_step r hr_lt i)
    have hsum_lp : MemLp
        (fun ω ↦ ∑ i : Fin k, (traj.W r ω i + prob.h i (traj.y r ω)) • traj.g r ω i) 2 P := by
      refine finset_sum_memLp_two Finset.univ fun i _ ↦ MemLp.mono'
        (((hWr i).2.add (hhr i).2).norm.const_mul G)
        ((((hWr i).1.add (hhr i).1).mono (ℱ.le r)).smul
          ((hadapt.g_meas_step r hr_lt i).mono (ℱ.le (r + 1))))
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [norm_smul, mul_comm G]
          exact mul_le_mul_of_nonneg_left (hg_bdd r (by omega) i ω) (norm_nonneg _))
    have hp_m : AEStronglyMeasurable[ℱ (r + 1)]
        (fun ω ↦ pffcStepDir prob.h params.η params.β (traj.Q r ω) (traj.y r ω)
          (traj.s r ω) (traj.W r ω) (traj.g r ω)) P :=
      (((hQrm.mono hmono).const_smul params.η).add (hadapt.s_meas r hr_lt)).add
        (hsum_m.const_smul params.β)
    have hp_lp : MemLp
        (fun ω ↦ pffcStepDir prob.h params.η params.β (traj.Q r ω) (traj.y r ω)
          (traj.s r ω) (traj.W r ω) (traj.g r ω)) 2 P :=
      ((hQrlp.const_smul params.η).add (hadapt.s_memLp r (by omega))).add
        (hsum_lp.const_smul params.β)
    set yTilde : Ω → V := fun ω ↦
      pffcPreProj prob.h params.η params.α params.β G (traj.Q r ω) (traj.x (r + 1) ω)
        (traj.y r ω) (traj.s r ω) (traj.W r ω) (traj.g r ω)
    have hyTm : AEStronglyMeasurable[ℱ (r + 1)] yTilde P :=
      ((((hyrm.mono hmono).const_smul (params.α + 2 * G ^ 2 * params.β)).add
        (hx1m.const_smul params.η)).sub hp_m).const_smul
        (params.α + 2 * G ^ 2 * params.β + params.η)⁻¹
    have hyTlp : MemLp yTilde 2 P :=
      (((hyrlp.const_smul (params.α + 2 * G ^ 2 * params.β)).add
        (hx1lp.const_smul params.η)).sub hp_lp).const_smul
        (params.α + 2 * G ^ 2 * params.β + params.η)⁻¹
    have hy1_eq : traj.y (r + 1) = fun ω ↦
        GameTheory.hilbertProjection prob.Y traj.Y_nonempty traj.Y_complete traj.Y_convex
          (yTilde ω) := funext fun ω ↦ traj.y_succ r hr_lt ω
    have hy1m : AEStronglyMeasurable[ℱ (r + 1)] (traj.y (r + 1)) P := by
      rw [hy1_eq]
      exact (GameTheory.continuous_hilbertProjection prob.Y traj.Y_nonempty traj.Y_complete
        traj.Y_convex).comp_aestronglyMeasurable hyTm
    have hy1lp : MemLp (traj.y (r + 1)) 2 P := by
      have hdiff_lp : MemLp (fun ω ↦ traj.y (r + 1) ω - xStar) 2 P := by
        refine MemLp.mono' (hyTlp.sub (memLp_const xStar)).norm
          ((hy1m.mono (ℱ.le (r + 1))).sub aestronglyMeasurable_const)
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        have hlip1 := (GameTheory.lipschitzWith_one_hilbertProjection
          prob.Y traj.Y_nonempty traj.Y_complete traj.Y_convex).dist_le_mul (yTilde ω) xStar
        rw [GameTheory.hilbertProjection_eq_self traj.Y_nonempty traj.Y_complete
          traj.Y_convex (hXY hxStar), NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
          ← traj.y_succ r hr_lt ω] at hlip1
        exact hlip1.trans_eq rfl
      have hadd := hdiff_lp.add (memLp_const xStar)
      have heq : (fun ω ↦ traj.y (r + 1) ω - xStar) + (fun _ ↦ xStar) = traj.y (r + 1) := by
        ext ω; simp
      rwa [heq] at hadd
    obtain ⟨hh1, hf1⟩ := hfg_on_Y (fun ω ↦ traj.y_mem hXY hrt ω) hy1m hy1lp
    have hQ1_eq : traj.Q (r + 1) = fun ω ↦ traj.Q r ω + traj.y (r + 1) ω - traj.x (r + 1) ω :=
      funext fun ω ↦ traj.Q_succ r hr_lt ω
    have hW1 : ∀ i : Fin k, AEStronglyMeasurable[ℱ (r + 1)] (fun ω ↦ traj.W (r + 1) ω i) P ∧
        MemLp (fun ω ↦ traj.W (r + 1) ω i) 2 P := by
      intro i
      have hW1_eq : (fun ω ↦ traj.W (r + 1) ω i) = fun ω ↦
          max (traj.W r ω i + prob.h i (traj.y r ω) +
            ⟪traj.g r ω i, traj.y (r + 1) ω - traj.y r ω⟫_ℝ)
            (max 0 (-prob.h i (traj.y (r + 1) ω))) := by
        ext ω
        rw [traj.W_succ r hr_lt ω i, pffcDualUpdate_def, constraintLinearization_def, add_assoc]
      have hm_i : AEStronglyMeasurable[ℱ (r + 1)] (fun ω ↦ traj.W (r + 1) ω i) P := by
        rw [hW1_eq]
        exact Continuous.comp_aestronglyMeasurable₂ continuous_max
          ((((hWr i).1.add (hhr i).1).mono hmono).add
            (Continuous.comp_aestronglyMeasurable₂ continuous_inner
              (hadapt.g_meas_step r hr_lt i) (hy1m.sub (hyrm.mono hmono))))
          ((continuous_const.max continuous_neg).comp_aestronglyMeasurable (hh1 i).1)
      have hdom : MemLp (fun ω ↦ |traj.W r ω i| + |prob.h i (traj.y r ω)| +
          G * ‖traj.y (r + 1) ω - traj.y r ω‖ + |prob.h i (traj.y (r + 1) ω)|) 2 P :=
        (((hWr i).2.norm.add (hhr i).2.norm).add
          ((hy1lp.sub hyrlp).norm.const_mul G)).add (hh1 i).2.norm
      refine ⟨hm_i, MemLp.mono' hdom (hm_i.mono (ℱ.le (r + 1))) (Filter.Eventually.of_forall
        fun ω ↦ ?_)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (traj.W_nonneg hrt ω i), traj.W_succ r hr_lt ω i,
        pffcDualUpdate_def, constraintLinearization_def, add_assoc]
      have h1 : traj.W r ω i + prob.h i (traj.y r ω) +
          ⟪traj.g r ω i, traj.y (r + 1) ω - traj.y r ω⟫_ℝ ≤
          |traj.W r ω i| + |prob.h i (traj.y r ω)| +
            G * ‖traj.y (r + 1) ω - traj.y r ω‖ := by
        have hcs := real_inner_le_norm (traj.g r ω i) (traj.y (r + 1) ω - traj.y r ω)
        have hgb := mul_le_mul_of_nonneg_right (hg_bdd r (by omega) i ω)
          (norm_nonneg (traj.y (r + 1) ω - traj.y r ω))
        linarith [le_abs_self (traj.W r ω i), le_abs_self (prob.h i (traj.y r ω))]
      have h2 : max 0 (-prob.h i (traj.y (r + 1) ω)) ≤ |prob.h i (traj.y (r + 1) ω)| :=
        max_le (abs_nonneg _) (by rw [← abs_neg]; exact le_abs_self _)
      exact max_le (by linarith [abs_nonneg (prob.h i (traj.y (r + 1) ω))])
        (by linarith [abs_nonneg (traj.W r ω i), abs_nonneg (prob.h i (traj.y r ω)),
          mul_nonneg hG (norm_nonneg (traj.y (r + 1) ω - traj.y r ω))])
    exact ⟨hy1m, hy1lp, hh1, hf1, hQ1_eq ▸ ((hQrm.mono hmono).add hy1m).sub hx1m,
      hQ1_eq ▸ (hQrlp.add hy1lp).sub hx1lp, hW1⟩

end AdaptedPropagation

/-! ### Core primal-dual telescoping inequality (shared engine for Theorems 1, 2, and 3) -/

section CoreTelescoping

variable {V : Type*} {k : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- **Core primal-dual telescoping inequality**: shared finite-horizon energy estimate
combining the pushback inequality, queue telescoping, dual drift, and inexact LMO and stochastic
subgradient bounds along `traj` (basis for Theorems 1, 2, and 3). -/
theorem core_telescoping_ineq {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {params : PFFCParams} {G δ L D : ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ params G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (hT : 1 ≤ T) (hXY : prob.X ⊆ prob.Y)
    (hη : 0 < params.η) (hα : 0 < params.α) (hβ : 0 < params.β)
    (hL : 0 ≤ L) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ G * ‖u - v‖)
    {xStar : V} (hxFeas : IsFeasible prob.X prob.h xStar) :
    (params.η / 2) * ∫ ω, ‖traj.Q (T - 1) ω‖ ^ 2 ∂P +
        (G ^ 2 * params.β / 2) *
          ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2 ∂P +
        (params.β / 2) * ∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ ^ 2 -
          ‖vecPosPart (fun i ↦ -prob.h i (traj.y (T - 1) ω))‖ ^ 2) ∂P +
        G ^ 2 * params.β * ∫ ω, ‖xStar - traj.y (T - 1) ω‖ ^ 2 ∂P ≤
      (∑ t ∈ Finset.range T, ∫ ω, ⟪traj.s t ω, xStar - traj.y t ω⟫_ℝ ∂P) +
        (T : ℝ) * L ^ 2 / (2 * params.α) +
        ((params.α + 2 * G ^ 2 * params.β) / 2) * D ^ 2 +
        (T : ℝ) * params.η * ((D ^ 2 + 2 * δ) / 2) := by
  have hωpos : 0 < params.α + 2 * G ^ 2 * params.β + params.η := by positivity
  obtain ⟨hx_prop, hy_prop⟩ := traj.adapted_and_memLp hadapt hXY hG hL
    hxFeas.1 hdiam hf_lip hh_lip
  have hg_bdd : ∀ t < T, ∀ i ω, ‖traj.g t ω i‖ ≤ G := fun t ht i ω ↦ by
    have h1 : ‖traj.g t ω i‖ ^ 2 ≤ ∑ j : Fin k, ‖traj.g t ω j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖traj.g t ω j‖) (Finset.mem_univ i)
    nlinarith [le_trans h1 (traj.g_norm_sq_le t ht ω), norm_nonneg (traj.g t ω i)]
  have hs_mom : ∀ t < T, ∫ ω, ‖traj.s t ω‖ ^ 2 ∂P ≤ L ^ 2 := fun t ht ↦
    integral_norm_sq_le_of_condExp_le (ℱ.le t) (hadapt.s_cond_norm_sq t ht)
  have hint_W_of : ∀ (u : Ω → Fin k → ℝ), (∀ i, MemLp (fun ω ↦ u ω i) 2 P) →
      Integrable (fun ω ↦ ‖WithLp.toLp 2 (u ω)‖ ^ 2) P := fun u hu ↦ by
    have heq : (fun ω ↦ ‖WithLp.toLp 2 (u ω)‖ ^ 2) = fun ω ↦ ∑ i : Fin k, (u ω i) ^ 2 := by
      ext ω; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact (finset_sum_integral Finset.univ fun i _ ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using (hu i).integrable_norm_pow two_ne_zero).1
  have hint_pos_of : ∀ r < T,
      Integrable (fun ω ↦ ‖vecPosPart (fun i ↦ -prob.h i (traj.y r ω))‖ ^ 2) P := fun r hr ↦ by
    have heq : (fun ω ↦ ‖vecPosPart (fun i ↦ -prob.h i (traj.y r ω))‖ ^ 2) =
        fun ω ↦ ∑ i : Fin k, (max 0 (-prob.h i (traj.y r ω))) ^ 2 :=
      funext fun ω ↦ norm_sq_vecPosPart _
    rw [heq]
    refine (finset_sum_integral Finset.univ fun i _ ↦ ?_).1
    have hhi := (hy_prop r hr).2.2.1 i
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_max_zero_neg (ℱ.le r) hhi.1 hhi.2).2.integrable_norm_pow two_ne_zero
  have hint_eval_of : ∀ r < T,
      Integrable (fun ω ↦ ‖vecEval prob.h (traj.y r ω)‖ ^ 2) P := fun r hr ↦ by
    have heq : (fun ω ↦ ‖vecEval prob.h (traj.y r ω)‖ ^ 2) =
        fun ω ↦ ∑ i : Fin k, (prob.h i (traj.y r ω)) ^ 2 :=
      funext fun ω ↦ norm_sq_vecEval prob.h (traj.y r ω)
    rw [heq]
    exact (finset_sum_integral Finset.univ fun i _ ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using
        ((hy_prop r hr).2.2.1 i).2.integrable_norm_pow two_ne_zero).1
  have hstep : ∀ t ∈ Finset.range (T - 1),
      (params.η / 2) * (∫ ω, ‖traj.Q (t + 1) ω‖ ^ 2 ∂P - ∫ ω, ‖traj.Q t ω‖ ^ 2 ∂P) +
          (G ^ 2 * params.β / 2) * ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2 ∂P -
          (∫ ω, ‖traj.s t ω‖ ^ 2 ∂P) / (2 * params.α) +
          (params.β / 2) * (∫ ω, ‖WithLp.toLp 2 (traj.W (t + 1) ω)‖ ^ 2 ∂P -
            ∫ ω, ‖WithLp.toLp 2 (traj.W t ω)‖ ^ 2 ∂P -
            ∫ ω, ‖vecPosPart (fun i ↦ -prob.h i (traj.y (t + 1) ω))‖ ^ 2 ∂P +
            ∫ ω, ‖vecEval prob.h (traj.y t ω)‖ ^ 2 ∂P) ≤
        params.η * δ + ∫ ω, ⟪traj.s t ω, xStar - traj.y t ω⟫_ℝ ∂P +
          params.η * D ^ 2 / 2 +
          ((params.α + 2 * G ^ 2 * params.β) / 2) *
            (∫ ω, ‖xStar - traj.y t ω‖ ^ 2 ∂P - ∫ ω, ‖xStar - traj.y (t + 1) ω‖ ^ 2 ∂P) := by
    intro t ht_mem
    have ht : t < T - 1 := Finset.mem_range.mp ht_mem
    have htT : t < T := by omega
    have ht1T : t + 1 < T := by omega
    obtain ⟨_, hx1_lp⟩ := hx_prop (t + 1) ht1T
    obtain ⟨hyt_m, hyt_lp, hht, _, _, hQt_lp, hWt⟩ := hy_prop t htT
    obtain ⟨_, hy1_lp, _, _, _, hQ1_lp, hW1⟩ := hy_prop (t + 1) ht1T
    have hst_lp : MemLp (traj.s t) 2 P := hadapt.s_memLp t htT
    have hpt : ∀ ω : Ω,
        (params.η / 2) * (‖traj.Q (t + 1) ω‖ ^ 2 - ‖traj.Q t ω‖ ^ 2) +
            (G ^ 2 * params.β / 2) * ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2 -
            ‖traj.s t ω‖ ^ 2 / (2 * params.α) +
            (params.β / 2) * (‖WithLp.toLp 2 (traj.W (t + 1) ω)‖ ^ 2 -
              ‖WithLp.toLp 2 (traj.W t ω)‖ ^ 2 -
              ‖vecPosPart (fun i ↦ -prob.h i (traj.y (t + 1) ω))‖ ^ 2 +
              ‖vecEval prob.h (traj.y t ω)‖ ^ 2) ≤
          params.η * ⟪traj.Q t ω, xStar - traj.x (t + 1) ω⟫_ℝ +
            ⟪traj.s t ω, xStar - traj.y t ω⟫_ℝ +
            params.β * ∑ i : Fin k, (traj.W t ω i + prob.h i (traj.y t ω)) *
              constraintLinearization prob.h (traj.y t ω) (traj.g t ω) i xStar +
            params.η * D ^ 2 / 2 +
            ((params.α + 2 * G ^ 2 * params.β) / 2) *
              (‖xStar - traj.y t ω‖ ^ 2 - ‖xStar - traj.y (t + 1) ω‖ ^ 2) := by
      intro ω
      have hpush := pffcSubproblemObj_hilbertProjection_le (h := prob.h) traj.Y_nonempty
        traj.Y_complete traj.Y_convex hη.le hωpos (traj.Q t ω) (traj.x (t + 1) ω) (traj.y t ω)
        (traj.s t ω) (traj.W t ω) (traj.g t ω) (hXY hxFeas.1)
      rw [← traj.y_succ t ht ω, pffcSubproblemObj_def, pffcSubproblemObj_def] at hpush
      have hQsq := inner_Q_add_half_norm_sq (traj.Q_succ t ht ω)
      have hdr := traj.dual_drift ht ω
      have hcs_s : -(‖traj.s t ω‖ ^ 2 / (2 * params.α)) ≤
          ⟪traj.s t ω, traj.y (t + 1) ω - traj.y t ω⟫_ℝ +
            (params.α / 2) * ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2 := by
        have hnn : 0 ≤ ‖params.α⁻¹ • traj.s t ω + (traj.y (t + 1) ω - traj.y t ω)‖ ^ 2 :=
          sq_nonneg _
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le),
          real_inner_smul_left, mul_pow] at hnn
        have hmul := mul_le_mul_of_nonneg_left hnn (half_pos hα).le
        have hsimp : (params.α / 2) * (params.α⁻¹ ^ 2 * ‖traj.s t ω‖ ^ 2 +
            2 * (params.α⁻¹ * ⟪traj.s t ω, traj.y (t + 1) ω - traj.y t ω⟫_ℝ) +
            ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2) =
            ‖traj.s t ω‖ ^ 2 / (2 * params.α) +
              ⟪traj.s t ω, traj.y (t + 1) ω - traj.y t ω⟫_ℝ +
              (params.α / 2) * ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2 := by field_simp
        linarith
      have hdiam_x : ‖xStar - traj.x (t + 1) ω‖ ^ 2 ≤ D ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (hdiam xStar hxFeas.1 (traj.x (t + 1) ω) (traj.x_mem (t + 1) ht1T ω)) 2
      have hQmul : params.η * (1 / 2 * ‖traj.Q (t + 1) ω‖ ^ 2 - 1 / 2 * ‖traj.Q t ω‖ ^ 2) =
          params.η * (⟪traj.Q t ω, traj.y (t + 1) ω - traj.x (t + 1) ω⟫_ℝ +
            1 / 2 * ‖traj.y (t + 1) ω - traj.x (t + 1) ω‖ ^ 2) := by rw [hQsq]
      have hdrmul := mul_le_mul_of_nonneg_left hdr hβ.le
      have hη_diam := mul_le_mul_of_nonneg_left hdiam_x (half_pos hη).le
      have hneg_div :
          -(‖traj.s t ω‖ ^ 2 / (2 * params.α)) = -‖traj.s t ω‖ ^ 2 / (2 * params.α) := by ring
      linarith
    have hint_Q1 := hQ1_lp.integrable_norm_pow two_ne_zero
    have hint_Qt := hQt_lp.integrable_norm_pow two_ne_zero
    have hint_ydiff := (hy1_lp.sub hyt_lp).integrable_norm_pow two_ne_zero
    have hint_st := hst_lp.integrable_norm_pow two_ne_zero
    have hint_W1 := hint_W_of (traj.W (t + 1)) (fun i ↦ (hW1 i).2)
    have hint_Wt := hint_W_of (traj.W t) (fun i ↦ (hWt i).2)
    have hint_pos1 := hint_pos_of (t + 1) ht1T
    have hint_heval := hint_eval_of t htT
    have hint_Qx := integrable_inner_of_memLp_two hQt_lp ((memLp_const xStar).sub hx1_lp)
    have hint_sy := integrable_inner_of_memLp_two hst_lp ((memLp_const xStar).sub hyt_lp)
    obtain ⟨hint_Wlin, hWlin_le⟩ := integral_sum_W_add_h_mul_linearization_le_zero_of_bdd
      (ℱ.le t) hxFeas.2 hyt_m hyt_lp (fun i ↦ (hWt i).1) (fun i ↦ (hWt i).2)
      (fun i ↦ (hht i).1) (fun i ↦ (hht i).2) (fun i ω ↦ traj.W_add_h_nonneg htT ω i)
      (fun i ↦ hadapt.g_meas t htT i) (fun i ω ↦ hg_bdd t htT i ω)
      (fun i ↦ traj.g_subgrad t htT i)
    have hint_xyt := ((memLp_const xStar).sub hyt_lp).integrable_norm_pow two_ne_zero
    have hint_xy1 := ((memLp_const xStar).sub hy1_lp).integrable_norm_pow two_ne_zero
    let fQ := fun ω ↦ (params.η / 2) * (‖traj.Q (t + 1) ω‖ ^ 2 - ‖traj.Q t ω‖ ^ 2)
    let fY := fun ω ↦ (G ^ 2 * params.β / 2) * ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2
    let fa1 := fun ω ↦ fQ ω + fY ω
    let fa2 := fun ω ↦ fa1 ω - ‖traj.s t ω‖ ^ 2 / (2 * params.α)
    let fbW := fun ω ↦ ‖WithLp.toLp 2 (traj.W (t + 1) ω)‖ ^ 2 - ‖WithLp.toLp 2 (traj.W t ω)‖ ^ 2
    let fb0 := fun ω ↦ fbW ω - ‖vecPosPart (fun i ↦ -prob.h i (traj.y (t + 1) ω))‖ ^ 2
    let fb1 := fun ω ↦ fb0 ω + ‖vecEval prob.h (traj.y t ω)‖ ^ 2
    let fb2 := fun ω ↦ (params.β / 2) * fb1 ω
    have hfQ : Integrable fQ P := (hint_Q1.sub hint_Qt).const_mul _
    have hfY : Integrable fY P := hint_ydiff.const_mul _
    have ha1 : Integrable fa1 P := hfQ.add hfY
    have ha2 : Integrable fa2 P := ha1.sub (hint_st.div_const _)
    have hfbW : Integrable fbW P := hint_W1.sub hint_Wt
    have hfb0 : Integrable fb0 P := hfbW.sub hint_pos1
    have hb1 : Integrable fb1 P := hfb0.add hint_heval
    have hb2 : Integrable fb2 P := hb1.const_mul _
    let fc1 := fun ω ↦
      params.η * ⟪traj.Q t ω, xStar - traj.x (t + 1) ω⟫_ℝ + ⟪traj.s t ω, xStar - traj.y t ω⟫_ℝ
    let fc2 := fun ω ↦ fc1 ω + params.β * ∑ i : Fin k, (traj.W t ω i + prob.h i (traj.y t ω)) *
      constraintLinearization prob.h (traj.y t ω) (traj.g t ω) i xStar
    let fc3 := fun ω ↦ fc2 ω + params.η * D ^ 2 / 2
    let fc4 := fun ω ↦ ((params.α + 2 * G ^ 2 * params.β) / 2) *
      (‖xStar - traj.y t ω‖ ^ 2 - ‖xStar - traj.y (t + 1) ω‖ ^ 2)
    have hc1 : Integrable fc1 P := (hint_Qx.const_mul _).add hint_sy
    have hc2 : Integrable fc2 P := hc1.add (hint_Wlin.const_mul _)
    have hc3 : Integrable fc3 P := hc2.add (integrable_const _)
    have hc4 : Integrable fc4 P := (hint_xyt.sub hint_xy1).const_mul _
    have hint_mono := integral_mono (ha2.add hb2) (hc3.add hc4) hpt
    have hl1 : ∫ ω, fa2 ω ∂P =
        (params.η / 2) * (∫ ω, ‖traj.Q (t + 1) ω‖ ^ 2 ∂P - ∫ ω, ‖traj.Q t ω‖ ^ 2 ∂P) +
          (G ^ 2 * params.β / 2) * ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2 ∂P -
          (∫ ω, ‖traj.s t ω‖ ^ 2 ∂P) / (2 * params.α) := by
      rw [show (∫ ω, fa2 ω ∂P) = ∫ ω, (fa1 ω - ‖traj.s t ω‖ ^ 2 / (2 * params.α)) ∂P from rfl,
        integral_sub ha1 (hint_st.div_const _),
        show (∫ ω, fa1 ω ∂P) = ∫ ω, (fQ ω + fY ω) ∂P from rfl, integral_add hfQ hfY,
        show (∫ ω, fQ ω ∂P) = (params.η / 2) *
          (∫ ω, ‖traj.Q (t + 1) ω‖ ^ 2 ∂P - ∫ ω, ‖traj.Q t ω‖ ^ 2 ∂P) by
          rw [show (∫ ω, fQ ω ∂P) = ∫ ω, (params.η / 2) *
              (‖traj.Q (t + 1) ω‖ ^ 2 - ‖traj.Q t ω‖ ^ 2) ∂P from rfl,
            integral_const_mul, integral_sub hint_Q1 hint_Qt],
        show (∫ ω, fY ω ∂P) = (G ^ 2 * params.β / 2) *
          ∫ ω, ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2 ∂P by
          rw [show (∫ ω, fY ω ∂P) = ∫ ω, (G ^ 2 * params.β / 2) *
              ‖traj.y (t + 1) ω - traj.y t ω‖ ^ 2 ∂P from rfl, integral_const_mul], integral_div]
    have hl2 : ∫ ω, fb2 ω ∂P =
        (params.β / 2) * (∫ ω, ‖WithLp.toLp 2 (traj.W (t + 1) ω)‖ ^ 2 ∂P -
          ∫ ω, ‖WithLp.toLp 2 (traj.W t ω)‖ ^ 2 ∂P -
          ∫ ω, ‖vecPosPart (fun i ↦ -prob.h i (traj.y (t + 1) ω))‖ ^ 2 ∂P +
          ∫ ω, ‖vecEval prob.h (traj.y t ω)‖ ^ 2 ∂P) := by
      rw [show (∫ ω, fb2 ω ∂P) = ∫ ω, (params.β / 2) * fb1 ω ∂P from rfl, integral_const_mul,
        show (∫ ω, fb1 ω ∂P) = ∫ ω, (fb0 ω + ‖vecEval prob.h (traj.y t ω)‖ ^ 2) ∂P from rfl,
        integral_add hfb0 hint_heval,
        show (∫ ω, fb0 ω ∂P) = ∫ ω, (fbW ω -
          ‖vecPosPart (fun i ↦ -prob.h i (traj.y (t + 1) ω))‖ ^ 2) ∂P from rfl,
        integral_sub hfbW hint_pos1,
        show (∫ ω, fbW ω ∂P) = ∫ ω, (‖WithLp.toLp 2 (traj.W (t + 1) ω)‖ ^ 2 -
          ‖WithLp.toLp 2 (traj.W t ω)‖ ^ 2) ∂P from rfl, integral_sub hint_W1 hint_Wt]
    have hr3 : ∫ ω, fc3 ω ∂P =
        params.η * (∫ ω, ⟪traj.Q t ω, xStar - traj.x (t + 1) ω⟫_ℝ ∂P) +
          (∫ ω, ⟪traj.s t ω, xStar - traj.y t ω⟫_ℝ ∂P) +
          params.β * (∫ ω, ∑ i : Fin k, (traj.W t ω i + prob.h i (traj.y t ω)) *
            constraintLinearization prob.h (traj.y t ω) (traj.g t ω) i xStar ∂P) +
          params.η * D ^ 2 / 2 := by
      let fQx := fun ω ↦ params.η * ⟪traj.Q t ω, xStar - traj.x (t + 1) ω⟫_ℝ
      let fSy := fun ω ↦ ⟪traj.s t ω, xStar - traj.y t ω⟫_ℝ
      have hfQx : Integrable fQx P := hint_Qx.const_mul params.η
      have hfSy : Integrable fSy P := hint_sy
      rw [show (∫ ω, fc3 ω ∂P) = ∫ ω, (fc2 ω + params.η * D ^ 2 / 2) ∂P from rfl,
        integral_add hc2 (integrable_const _), integral_const, probReal_univ, one_smul,
        show (∫ ω, fc2 ω ∂P) = ∫ ω, (fc1 ω + params.β * ∑ i : Fin k,
          (traj.W t ω i + prob.h i (traj.y t ω)) *
            constraintLinearization prob.h (traj.y t ω) (traj.g t ω) i xStar) ∂P from rfl,
        integral_add hc1 (hint_Wlin.const_mul _),
        show (∫ ω, params.β * ∑ i : Fin k, (traj.W t ω i + prob.h i (traj.y t ω)) *
            constraintLinearization prob.h (traj.y t ω) (traj.g t ω) i xStar ∂P) =
          params.β * ∫ ω, ∑ i : Fin k, (traj.W t ω i + prob.h i (traj.y t ω)) *
            constraintLinearization prob.h (traj.y t ω) (traj.g t ω) i xStar ∂P from
          integral_const_mul _ _,
        show (∫ ω, fc1 ω ∂P) = ∫ ω, (fQx ω + fSy ω) ∂P from rfl,
        integral_add hfQx hfSy,
        show (∫ ω, fQx ω ∂P) = params.η * ∫ ω, ⟪traj.Q t ω, xStar - traj.x (t + 1) ω⟫_ℝ ∂P
          from integral_const_mul _ _]
    have hr4 : ∫ ω, fc4 ω ∂P = ((params.α + 2 * G ^ 2 * params.β) / 2) *
        (∫ ω, ‖xStar - traj.y t ω‖ ^ 2 ∂P - ∫ ω, ‖xStar - traj.y (t + 1) ω‖ ^ 2 ∂P) := by
      let fxyt := fun ω ↦ ‖xStar - traj.y t ω‖ ^ 2
      let fxy1 := fun ω ↦ ‖xStar - traj.y (t + 1) ω‖ ^ 2
      have hfxyt : Integrable fxyt P := hint_xyt
      have hfxy1 : Integrable fxy1 P := hint_xy1
      rw [show (∫ ω, fc4 ω ∂P) = ∫ ω, ((params.α + 2 * G ^ 2 * params.β) / 2) *
          (fxyt ω - fxy1 ω) ∂P from rfl,
        integral_const_mul,
        show (∫ ω, (fxyt ω - fxy1 ω) ∂P) =
          (∫ ω, fxyt ω ∂P) - ∫ ω, fxy1 ω ∂P from integral_sub hfxyt hfxy1]
    change ∫ ω, (fa2 ω + fb2 ω) ∂P ≤ ∫ ω, (fc3 ω + fc4 ω) ∂P at hint_mono
    rw [integral_add ha2 hb2, integral_add hc3 hc4, hl1, hl2, hr3, hr4] at hint_mono
    have hlmo_le := integral_inner_Q_sub_xNext_le (ℱ.le t) hQt_lp hx1_lp
      (traj.x_lmo t ht xStar hxFeas.1)
    nlinarith [mul_le_mul_of_nonneg_left hlmo_le hη.le,
      mul_nonpos_of_nonneg_of_nonpos hβ.le hWlin_le]
  have hsum_step := Finset.sum_le_sum hstep
  have hQ_tele : ∑ t ∈ Finset.range (T - 1),
      (∫ ω, ‖traj.Q (t + 1) ω‖ ^ 2 ∂P - ∫ ω, ‖traj.Q t ω‖ ^ 2 ∂P) =
      ∫ ω, ‖traj.Q (T - 1) ω‖ ^ 2 ∂P := by
    rw [Finset.sum_range_sub (fun t ↦ ∫ ω, ‖traj.Q t ω‖ ^ 2 ∂P) (T - 1)]; simp [traj.Q_zero]
  have hxy_tele : ∑ t ∈ Finset.range (T - 1),
      (∫ ω, ‖xStar - traj.y t ω‖ ^ 2 ∂P - ∫ ω, ‖xStar - traj.y (t + 1) ω‖ ^ 2 ∂P) =
      ∫ ω, ‖xStar - traj.y 0 ω‖ ^ 2 ∂P - ∫ ω, ‖xStar - traj.y (T - 1) ω‖ ^ 2 ∂P :=
    Finset.sum_range_sub' (fun t ↦ ∫ ω, ‖xStar - traj.y t ω‖ ^ 2 ∂P) (T - 1)
  have hy0_diam : ∫ ω, ‖xStar - traj.y 0 ω‖ ^ 2 ∂P ≤ D ^ 2 := by
    calc ∫ ω, ‖xStar - traj.y 0 ω‖ ^ 2 ∂P
        ≤ ∫ _ω, D ^ 2 ∂P := integral_mono
          (((memLp_const xStar).sub (hy_prop 0 (by omega)).2.1).integrable_norm_pow two_ne_zero)
          (integrable_const _) fun ω ↦ by
            rw [traj.y_zero ω]
            exact pow_le_pow_left₀ (norm_nonneg _)
              (hdiam xStar hxFeas.1 (traj.x 0 ω) (traj.x_mem 0 (by omega) ω)) 2
      _ = D ^ 2 := by simp
  have hW_tele : ∫ ω, (‖WithLp.toLp 2 (traj.W (T - 1) ω)‖ ^ 2 -
        ‖vecPosPart (fun i ↦ -prob.h i (traj.y (T - 1) ω))‖ ^ 2) ∂P ≤
      ∑ t ∈ Finset.range (T - 1),
        (∫ ω, ‖WithLp.toLp 2 (traj.W (t + 1) ω)‖ ^ 2 ∂P -
          ∫ ω, ‖WithLp.toLp 2 (traj.W t ω)‖ ^ 2 ∂P -
          ∫ ω, ‖vecPosPart (fun i ↦ -prob.h i (traj.y (t + 1) ω))‖ ^ 2 ∂P +
          ∫ ω, ‖vecEval prob.h (traj.y t ω)‖ ^ 2 ∂P) := by
    have hWT_int := hint_W_of (traj.W (T - 1))
      (fun i ↦ ((hy_prop (T - 1) (by omega)).2.2.2.2.2.2 i).2)
    rw [integral_sub hWT_int (hint_pos_of (T - 1) (by omega))]
    have hW0_eq : (fun ω ↦ ‖WithLp.toLp 2 (traj.W 0 ω)‖ ^ 2) =
        fun ω ↦ ‖vecPosPart (fun i ↦ -prob.h i (traj.y 0 ω))‖ ^ 2 := by
      ext ω; rw [norm_sq_vecPosPart, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change ‖traj.W 0 ω i‖ ^ 2 = _
        rw [traj.W_zero ω i, Real.norm_eq_abs, sq_abs]
    rcases eq_or_lt_of_le hT with rfl | hTgt1
    · simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty]; rw [hW0_eq, sub_self]
    · have hpos_le_eval : ∀ r < T,
          ∫ ω, ‖vecPosPart (fun i ↦ -prob.h i (traj.y r ω))‖ ^ 2 ∂P ≤
            ∫ ω, ‖vecEval prob.h (traj.y r ω)‖ ^ 2 ∂P := fun r hr ↦
        integral_mono (hint_pos_of r hr) (hint_eval_of r hr) fun ω ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (norm_vecPosPart_neg_le (fun i ↦ prob.h i (traj.y r ω))) 2
      have hW0_le : ∫ ω, ‖WithLp.toLp 2 (traj.W 0 ω)‖ ^ 2 ∂P ≤
          ∫ ω, ‖vecEval prob.h (traj.y 0 ω)‖ ^ 2 ∂P := by
        rw [hW0_eq]; exact hpos_le_eval 0 (by omega)
      have hind : ∀ n, 1 ≤ n → n ≤ T - 1 →
          ∫ ω, ‖WithLp.toLp 2 (traj.W n ω)‖ ^ 2 ∂P -
            ∫ ω, ‖vecPosPart (fun i ↦ -prob.h i (traj.y n ω))‖ ^ 2 ∂P ≤
          ∑ t ∈ Finset.range n,
            (∫ ω, ‖WithLp.toLp 2 (traj.W (t + 1) ω)‖ ^ 2 ∂P -
              ∫ ω, ‖WithLp.toLp 2 (traj.W t ω)‖ ^ 2 ∂P -
              ∫ ω, ‖vecPosPart (fun i ↦ -prob.h i (traj.y (t + 1) ω))‖ ^ 2 ∂P +
              ∫ ω, ‖vecEval prob.h (traj.y t ω)‖ ^ 2 ∂P) := by
        intro n hn1 hnT
        induction n with
        | zero => omega
        | succ m ihm =>
          rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos'
          · simp only [Finset.range_one, Finset.sum_singleton, zero_add]; linarith [hW0_le]
          · rw [Finset.sum_range_succ]; linarith [ihm hm_pos' (by omega), hpos_le_eval m (by omega)]
      exact hind (T - 1) (by omega) le_rfl
  have hextra : -(∫ ω, ⟪traj.s (T - 1) ω, xStar - traj.y (T - 1) ω⟫_ℝ ∂P) ≤
      (∫ ω, ‖traj.s (T - 1) ω‖ ^ 2 ∂P) / (2 * params.α) +
        (params.α / 2) * ∫ ω, ‖xStar - traj.y (T - 1) ω‖ ^ 2 ∂P := by
    have hsT_lp := hadapt.s_memLp (T - 1) (by omega)
    have hyT_lp := (hy_prop (T - 1) (by omega)).2.1
    have hint_in := integrable_inner_of_memLp_two hsT_lp ((memLp_const xStar).sub hyT_lp)
    have hint_s2 := hsT_lp.integrable_norm_pow two_ne_zero
    have hint_y2 := ((memLp_const xStar).sub hyT_lp).integrable_norm_pow two_ne_zero
    have hpt_extra : ∀ ω : Ω, -⟪traj.s (T - 1) ω, xStar - traj.y (T - 1) ω⟫_ℝ ≤
        ‖traj.s (T - 1) ω‖ ^ 2 / (2 * params.α) +
          (params.α / 2) * ‖xStar - traj.y (T - 1) ω‖ ^ 2 := fun ω ↦ by
      have hnn : 0 ≤ ‖params.α⁻¹ • traj.s (T - 1) ω + (xStar - traj.y (T - 1) ω)‖ ^ 2 :=
        sq_nonneg _
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le),
        real_inner_smul_left, mul_pow] at hnn
      have hmul := mul_le_mul_of_nonneg_left hnn (half_pos hα).le
      have hsimp : (params.α / 2) * (params.α⁻¹ ^ 2 * ‖traj.s (T - 1) ω‖ ^ 2 +
          2 * (params.α⁻¹ * ⟪traj.s (T - 1) ω, xStar - traj.y (T - 1) ω⟫_ℝ) +
          ‖xStar - traj.y (T - 1) ω‖ ^ 2) =
          ‖traj.s (T - 1) ω‖ ^ 2 / (2 * params.α) +
            ⟪traj.s (T - 1) ω, xStar - traj.y (T - 1) ω⟫_ℝ +
            (params.α / 2) * ‖xStar - traj.y (T - 1) ω‖ ^ 2 := by field_simp
      linarith
    have hint_le := integral_mono hint_in.neg
      ((hint_s2.div_const (2 * params.α)).add (hint_y2.const_mul (params.α / 2))) hpt_extra
    change (∫ ω, -⟪traj.s (T - 1) ω, xStar - traj.y (T - 1) ω⟫_ℝ ∂P) ≤
        ∫ ω, (‖traj.s (T - 1) ω‖ ^ 2 / (2 * params.α) +
          (params.α / 2) * ‖xStar - traj.y (T - 1) ω‖ ^ 2) ∂P at hint_le
    have hadd_int : ∫ ω, (‖traj.s (T - 1) ω‖ ^ 2 / (2 * params.α) +
          (params.α / 2) * ‖xStar - traj.y (T - 1) ω‖ ^ 2) ∂P =
        (∫ ω, ‖traj.s (T - 1) ω‖ ^ 2 ∂P) / (2 * params.α) +
          (params.α / 2) * ∫ ω, ‖xStar - traj.y (T - 1) ω‖ ^ 2 ∂P := by
      let fs := fun ω ↦ ‖traj.s (T - 1) ω‖ ^ 2 / (2 * params.α)
      let fy := fun ω ↦ (params.α / 2) * ‖xStar - traj.y (T - 1) ω‖ ^ 2
      have hfs : Integrable fs P := hint_s2.div_const (2 * params.α)
      have hfy : Integrable fy P := hint_y2.const_mul (params.α / 2)
      rw [show (∫ ω, (‖traj.s (T - 1) ω‖ ^ 2 / (2 * params.α) +
            (params.α / 2) * ‖xStar - traj.y (T - 1) ω‖ ^ 2) ∂P) =
          ∫ ω, (fs ω + fy ω) ∂P from rfl,
        integral_add hfs hfy,
        show (∫ ω, fs ω ∂P) = (∫ ω, ‖traj.s (T - 1) ω‖ ^ 2 ∂P) / (2 * params.α)
          from integral_div _ _,
        show (∫ ω, fy ω ∂P) = (params.α / 2) * ∫ ω, ‖xStar - traj.y (T - 1) ω‖ ^ 2 ∂P
          from integral_const_mul _ _]
    rw [integral_neg, hadd_int] at hint_le
    exact hint_le
  have hsplit_fn : ∀ φ : ℕ → ℝ,
      ∑ t ∈ Finset.range T, φ t = (∑ t ∈ Finset.range (T - 1), φ t) + φ (T - 1) := by
    intro φ; conv_lhs => rw [← Nat.sub_add_cancel hT, Finset.sum_range_succ]
  have hrange_split_s := hsplit_fn (fun t ↦ ∫ ω, ⟪traj.s t ω, xStar - traj.y t ω⟫_ℝ ∂P)
  have hsum_s2_le : (∑ t ∈ Finset.range (T - 1), (∫ ω, ‖traj.s t ω‖ ^ 2 ∂P) / (2 * params.α)) +
      (∫ ω, ‖traj.s (T - 1) ω‖ ^ 2 ∂P) / (2 * params.α) ≤
      (T : ℝ) * L ^ 2 / (2 * params.α) := by
    rw [← hsplit_fn (fun t ↦ (∫ ω, ‖traj.s t ω‖ ^ 2 ∂P) / (2 * params.α))]
    calc ∑ t ∈ Finset.range T, (∫ ω, ‖traj.s t ω‖ ^ 2 ∂P) / (2 * params.α)
        ≤ ∑ _t ∈ Finset.range T, L ^ 2 / (2 * params.α) :=
          Finset.sum_le_sum fun t ht ↦ div_le_div_of_nonneg_right
            (hs_mom t (Finset.mem_range.mp ht)) (by positivity)
      _ = (T : ℝ) * L ^ 2 / (2 * params.α) := by simp [mul_div_assoc]
  have hconst_sum_le : params.η * (↑(T - 1) * δ) + ↑(T - 1) * (params.η * D ^ 2 / 2) ≤
      (T : ℝ) * params.η * ((D ^ 2 + 2 * δ) / 2) := by
    have hTle : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.sub_le T 1)
    calc params.η * (↑(T - 1) * δ) + ↑(T - 1) * (params.η * D ^ 2 / 2)
        = ((T - 1 : ℕ) : ℝ) * (params.η * δ + params.η * D ^ 2 / 2) := by ring
      _ ≤ (T : ℝ) * (params.η * δ + params.η * D ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hTle (by positivity)
      _ = (T : ℝ) * params.η * ((D ^ 2 + 2 * δ) / 2) := by ring
  simp only [Finset.sum_sub_distrib] at hQ_tele hxy_tele
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hW_tele
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_step
  rw [hQ_tele, hxy_tele] at hsum_step
  have hWmul := mul_le_mul_of_nonneg_left hW_tele (half_pos hβ).le
  have hd_mul := mul_le_mul_of_nonneg_left hy0_diam
    (half_pos (by positivity : 0 < params.α + 2 * G ^ 2 * params.β)).le
  linarith [hconst_sum_le, hsum_s2_le, hrange_split_s, hextra]

end CoreTelescoping


end PFFCTrajectory

end Papers.arxiv_2311_11180
