module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Györfi, Attila Lovas, Miklós
   Rásonyi, "On the strong stability of ergodic iterations", arXiv:2304.04657,
   https://arxiv.org/abs/2304.04657, DOI: https://doi.org/10.1017/jpr.2024.70. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04657.StrongStability

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Probability.ConditionalExpectation

/-!
# Monotone Foster–Lyapunov Iterations on the Nonnegative Orthant

This module formalizes the monotone random iteration theory on `NonnegOrthant d` ($\mathbb{R}_+^d$)
from Section 2 (`Proposition 2`) of Györfi, Lovas, and Rásonyi, *On the strong
stability of ergodic iterations* (`arXiv:2304.04657`), under standard Lean axioms (see
`Papers.arxiv_2304_04657.MonotoneRandomMultipliers` for `Remark 4`):

1. **Order-preserving iteration API**: coordinatewise monotonicity of `iterSteps`, `forwardIter`,
   and `negIter`, plus monotonicity of `n ↦ negIter F Z (-(n : ℤ)) 0 0 ω` on `NonnegOrthant d`.
2. **Shift propagation and unamended Foster–Lyapunov bounded-limit theorem (`Proposition 2`, valid
   core)**: shift propagation `\eqref{Fo} → \eqref{Fo1}`, countable dyadic-ceiling integration
   without continuity assumptions on `F`, uniform bound $\mathbb{E}[|X_0^{(-n)}(0)|_p] \le
   K / (1 - \rho)$, and almost sure convergence to `monotoneLimitProcess F Z`.
3. **Counterexample to unamended `Proposition 2` (`not_isStronglyStable_unamended_prop2`)**:
   $F(x, b) = \min(x, 1)$ on `NonnegOrthant 1` driven by i.i.d. coin flips satisfies all unamended
   hypotheses of `Proposition 2`, yet fails both `IsStronglyStable` and `SatisfiesSLLNMap`.
4. **Sharp repaired `Proposition 2` (`isStronglyStable_and_slln_of_monotone_contraction`)**:
   conditional order-difference contraction $\mathbb{E}[|F(x', Z_1) - F(x, Z_1)|_p \mid
   \mathcal{F}_0] \le \rho |x' - x|_p$ ($x \le x'$) plus `\eqref{kezdoveges}`
   $\mathbb{E}[|F(0, Z_0)|_p] < \infty$ (with no uniform constant $K$ required) yields both
   `IsStronglyStable F Z μ` and `SatisfiesSLLNMap Subtype.val F Z μ`, witnessed on
   `NonnegOrthant 2` (`exists_nonvacuous_monotone_contraction_dim2`).

## Main declarations

- `Papers.arxiv_2304_04657.monotone_iterSteps`, `Papers.arxiv_2304_04657.monotone_forwardIter`,
  `Papers.arxiv_2304_04657.monotone_negIter`, `Papers.arxiv_2304_04657.monotone_negIter_zero`.
- `Papers.arxiv_2304_04657.condExp_pastFiltration_le_of_zero`,
  `Papers.arxiv_2304_04657.condExp_lpNorm_pastFiltration_le_of_zero`,
  `Papers.arxiv_2304_04657.monotoneLimitProcess`,
  `Papers.arxiv_2304_04657.bounded_negIter_and_ae_tendsto_of_fosterLyapunov`.
- `Papers.arxiv_2304_04657.not_isStronglyStable_unamended_prop2`,
  `Papers.arxiv_2304_04657.isStronglyStable_and_slln_of_monotone_contraction`,
  `Papers.arxiv_2304_04657.exists_nonvacuous_monotone_contraction_dim2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.04657`), Section 2,
lines 501–558 (`Proposition 2`).

## Formalization Notes

See `README.md#formalization-notes` for `not_isStronglyStable_unamended_prop2`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_04657

section MonotoneIterationsAPI

/-- If `x ↦ F x z` is order-preserving for every `z`, then `iterSteps F Z k m ω` is
order-preserving in the initial state. -/
theorem monotone_iterSteps {Ω S α : Type*} [Preorder S] {F : S → α → S}
    (hF : ∀ z, Monotone fun x ↦ F x z) (Z : ℤ → Ω → α) (k : ℤ) (m : ℕ) (ω : Ω) :
    Monotone (iterSteps F Z k m ω) := by
  induction m with
  | zero => intro a b h; simpa using h
  | succ m ih => intro a b h; simp only [iterSteps_succ]; exact hF (Z (k + m + 1) ω) (ih h)

/-- Monotonicity of `v ↦ forwardIter F Z v n ω` when `F` is monotone in its first argument. -/
theorem monotone_forwardIter {Ω S α : Type*} [Preorder S] {F : S → α → S}
    (hF : ∀ z, Monotone fun x ↦ F x z) (Z : ℤ → Ω → α) (n : ℕ) (ω : Ω) :
    Monotone (fun v ↦ forwardIter F Z v n ω) := fun a b h ↦ by
  simpa only [forwardIter_def] using monotone_iterSteps hF Z 0 n ω h

/-- Monotonicity of `v ↦ negIter F Z k n v ω` when `F` is monotone in its first argument. -/
theorem monotone_negIter {Ω S α : Type*} [Preorder S] {F : S → α → S}
    (hF : ∀ z, Monotone fun x ↦ F x z) (Z : ℤ → Ω → α) (k n : ℤ) (ω : Ω) :
    Monotone (fun v ↦ negIter F Z k n v ω) := fun u v huv ↦ by
  by_cases hkn : k ≤ n
  · simp only [negIter_def, hkn, ↓reduceIte]; exact monotone_iterSteps hF Z k (n - k).toNat ω huv
  · simp [negIter_def, hkn, huv]

/-- On `NonnegOrthant d`, `n ↦ negIter F Z (t - (n : ℤ)) t 0 ω` is coordinatewise increasing. -/
theorem monotone_negIter_sub_zero {Ω α : Type*} {d : ℕ} {F : NonnegOrthant d → α → NonnegOrthant d}
    (hF : ∀ z, Monotone fun x ↦ F x z) (Z : ℤ → Ω → α) (t : ℤ) (ω : Ω) :
    Monotone (fun n : ℕ ↦ negIter F Z (t - (n : ℤ)) t 0 ω) := monotone_nat_of_le_succ fun n ↦ by
  rw [show t - ((n + 1 : ℕ) : ℤ) = (t - (n : ℤ)) - 1 by omega,
    negIter_step_left F Z (by omega : t - (n : ℤ) ≤ t) 0 ω]
  exact monotone_negIter hF Z (t - (n : ℤ)) t ω (NonnegOrthant.zero_le _)

/-- On `NonnegOrthant d`, `n ↦ negIter F Z (-(n : ℤ)) 0 0 ω` is coordinatewise increasing
(`main.tex`, lines 534–540). -/
theorem monotone_negIter_zero {Ω α : Type*} {d : ℕ} {F : NonnegOrthant d → α → NonnegOrthant d}
    (hF : ∀ z, Monotone fun x ↦ F x z) (Z : ℤ → Ω → α) (ω : Ω) :
    Monotone (fun n : ℕ ↦ negIter F Z (-(n : ℤ)) 0 0 ω) := by
  simpa using monotone_negIter_sub_zero hF Z 0 ω

/-- Monotonicity of `lpNorm p` ($1 \le p$) along `≤` on `NonnegOrthant d`. -/
theorem lpNorm_mono_nonnegOrthant {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {x y : NonnegOrthant d}
    (hxy : x ≤ y) : lpNorm p x.1 ≤ lpNorm p y.1 :=
  lpNorm_mono_of_nonneg (zero_lt_one.trans_le hp) x.2 (NonnegOrthant.le_iff.mp hxy)

/-- Constant vector `(c, ..., c)` in `NonnegOrthant d` for `0 ≤ c`. -/
def constOrthant (d : ℕ) (c : ℝ) (hc : 0 ≤ c) : NonnegOrthant d :=
  ⟨WithLp.toLp 2 (fun _ : Fin d ↦ c), fun _ ↦ hc⟩

/-- Definitional expansion of `constOrthant`. -/
lemma constOrthant_def (d : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    constOrthant d c hc = ⟨WithLp.toLp 2 (fun _ : Fin d ↦ c), fun _ ↦ hc⟩ := by rfl

@[simp] lemma constOrthant_apply (d : ℕ) (c : ℝ) (hc : 0 ≤ c) (j : Fin d) :
    (constOrthant d c hc).1 j = c := by rfl

private lemma dist_le_of_sandwich {d : ℕ} {a b x y : NonnegOrthant d}
    (hax : a ≤ x) (hxb : x ≤ b) :
    dist x y ≤ Real.sqrt (d : ℝ) * (dist a y + dist b y) := by
  have hcoord : ∀ j : Fin d, |x.1 j - y.1 j| ≤ dist a y + dist b y := fun j ↦ by
    have h1 := sub_le_sub_right (NonnegOrthant.le_iff.mp hax j) (y.1 j)
    have h2 := sub_le_sub_right (NonnegOrthant.le_iff.mp hxb j) (y.1 j)
    have ha : |a.1 j - y.1 j| ≤ dist a y := by
      simpa [NonnegOrthant.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
        PiLp.norm_apply_le (a.1 - y.1) j
    have hb : |b.1 j - y.1 j| ≤ dist b y := by
      simpa [NonnegOrthant.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
        PiLp.norm_apply_le (b.1 - y.1) j
    rw [abs_le] at ha hb ⊢
    exact ⟨by linarith [dist_nonneg (x := a) (y := y), dist_nonneg (x := b) (y := y)],
      by linarith [dist_nonneg (x := a) (y := y), dist_nonneg (x := b) (y := y)]⟩
  have hdist_nn : 0 ≤ dist a y + dist b y := add_nonneg dist_nonneg dist_nonneg
  rw [NonnegOrthant.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq, ← Real.sqrt_sq hdist_nn,
    ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt <|
    (Finset.sum_le_sum (g := fun _ : Fin d ↦ (dist a y + dist b y) ^ 2) fun j _ ↦ ?_).trans_eq
      (by simp)
  rw [PiLp.sub_apply, Real.norm_eq_abs]
  exact sq_le_sq' (by linarith [abs_nonneg (x.1 j - y.1 j), hcoord j]) (hcoord j)

private lemma geom_sum_le_inv_one_sub {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, ρ ^ k ≤ (1 - ρ)⁻¹ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  rw [geom_sum_eq hρ₁.ne n, div_le_iff_of_neg (by linarith : ρ - 1 < 0)]
  have hpow : 0 ≤ ρ ^ n := pow_nonneg hρ₀ n
  have hmul : (1 - ρ)⁻¹ * (ρ - 1) = -1 := by field_simp [h1ρ.ne']; ring
  linarith

/-- Almost-sure summability of nonnegative measurable functions whose integrals are dominated by a
summable nonnegative sequence. -/
theorem ae_summable_of_integral_le_summable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : ℕ → Ω → ℝ} (hg_meas : ∀ n, Measurable (g n))
    (hg_nn : ∀ n ω, 0 ≤ g n ω) (hg_int : ∀ n, Integrable (g n) μ) {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : Summable a) (hle : ∀ n, ∫ ω, g n ω ∂μ ≤ a n) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ g n ω) := by
  let ge : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (g n ω)
  have hge_meas : ∀ n, Measurable (ge n) := fun n ↦ ENNReal.measurable_ofReal.comp (hg_meas n)
  have hlt : (∫⁻ ω, ∑' n : ℕ, ge n ω ∂μ) < ∞ := by
    rw [lintegral_tsum fun n ↦ (hge_meas n).aemeasurable]
    refine (tsum_le_tsum (g := fun n ↦ ENNReal.ofReal (a n)) fun n ↦ ?_).trans_lt ?_
    · rw [← ofReal_integral_eq_lintegral_ofReal (hg_int n) (Eventually.of_forall (hg_nn n))]
      exact ENNReal.ofReal_le_ofReal (hle n)
    · rw [← ENNReal.ofReal_tsum_of_nonneg ha_nn ha_sum]; exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hge_meas) hlt.ne] with ω hω
  exact (ENNReal.summable_toReal hω.ne).congr fun n ↦ ENNReal.toReal_ofReal (hg_nn n ω)

/-- Any measurable path-space functional composed with a two-sided stationary shift is identically
distributed with the unshifted functional. -/
theorem identDistrib_twoSidedShift {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedStationaryProcess Z μ) (hZ_meas : ∀ i : ℤ, Measurable (Z i))
    {Ψ : (ℤ → α) → β} (hΨ_meas : Measurable Ψ) (t : ℤ) :
    IdentDistrib (Ψ ∘ twoSidedProcessShift Z t) (Ψ ∘ fun ω i ↦ Z i ω) μ μ :=
  IdentDistrib.comp ⟨(Measurable.of_eval fun i ↦ hZ_meas (i + t)).aemeasurable,
    (Measurable.of_eval hZ_meas).aemeasurable,
    (hZ.map_twoSidedProcessShift_eq t).trans (twoSidedPathLaw_def μ Z)⟩ hΨ_meas

/-- Measurability of `ω ↦ lpNorm p (f ω).1` for a measurable `NonnegOrthant d`-valued map `f`. -/
theorem measurable_lpNorm_val {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : Ω → NonnegOrthant d} (hf : Measurable f) : Measurable (fun ω ↦ lpNorm p (f ω).1) :=
  (measurable_lpNorm hp).comp ((NonnegOrthant.measurable_val d).comp hf)

/-- Measurability of `ω ↦ lpNorm p ((f ω).1 - (g ω).1)` for measurable `NonnegOrthant d`-valued
maps `f` and `g`. -/
theorem measurable_lpNorm_sub {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f g : Ω → NonnegOrthant d} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ lpNorm p ((f ω).1 - (g ω).1)) :=
  (measurable_lpNorm hp).comp
    (((NonnegOrthant.measurable_val d).comp hf).sub ((NonnegOrthant.measurable_val d).comp hg))

end MonotoneIterationsAPI

section ShiftPropagationAndMonotoneLimit

private lemma condExp_ae_le_of_forall_setIntegral_le {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hg_sm : StronglyMeasurable[m] g)
    (hle : ∀ A, MeasurableSet[m] A → ∫ ω in A, f ω ∂μ ≤ ∫ ω in A, g ω ∂μ) :
    μ[f | m] ≤ᵐ[μ] g := by
  have hu_sm : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
  have htrim : μ[f | m] ≤ᵐ[μ.trim hm] g := ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim hm hu_sm) (hg.trim hm hg_sm) fun A hA _ ↦ by
      rw [← setIntegral_trim hm hu_sm hA, ← setIntegral_trim hm hg_sm hA,
        setIntegral_condExp hm hf hA]; exact hle A hA
  have hsub_sm : StronglyMeasurable[m] (fun ω ↦ max (μ[f | m] ω - g ω) 0) :=
    (continuous_id.max continuous_const).comp_stronglyMeasurable (hu_sm.sub hg_sm)
  filter_upwards [(hsub_sm.ae_eq_trim_iff hm stronglyMeasurable_const).mp
    (htrim.mono fun ω hω ↦ max_eq_right (sub_nonpos.mpr hω))] with ω hω
  exact sub_nonpos.mp ((le_max_left _ 0).trans (le_of_eq hω))

/-- Shift propagation of constant upper bounds on conditional expectations along a two-sided
strictly stationary process (`\eqref{Fo} → \eqref{Fo1}`, `main.tex`, lines 523–527). -/
theorem condExp_pastFiltration_le_of_zero {Ω α : Type*} [mΩ : MeasurableSpace Ω]
    [mα : MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedStationaryProcess Z μ) (hZ_meas : ∀ i : ℤ, Measurable (Z i))
    {g : α → ℝ} (hg : Measurable g) {C : ℝ}
    (hInt0 : Integrable (fun ω ↦ g (Z 1 ω)) μ)
    (h0 : μ[fun ω ↦ g (Z 1 ω) | pastFiltration Z 0] ≤ᵐ[μ] fun _ ↦ C) (t : ℤ) :
    Integrable (fun ω ↦ g (Z (t + 1) ω)) μ ∧
      μ[fun ω ↦ g (Z (t + 1) ω) | pastFiltration Z t] ≤ᵐ[μ] fun _ ↦ C := by
  have hInt_t : Integrable (fun ω ↦ g (Z (t + 1) ω)) μ :=
    (((hZ.identDistrib_coord (t + 1) 1).comp hg).integrable_iff).mpr hInt0
  refine ⟨hInt_t, condExp_ae_le_of_forall_setIntegral_le (pastFiltration_le hZ_meas t) hInt_t
    (integrable_const C) stronglyMeasurable_const fun A hA ↦ ?_⟩
  let ZCoord : ℤ → (ℤ → α) → α := fun i x ↦ x i
  let Φ : Ω → (ℤ → α) := fun ω i ↦ Z i ω
  let Φt : Ω → (ℤ → α) := twoSidedProcessShift Z t
  let sh : (ℤ → α) → (ℤ → α) := fun x i ↦ x (i + t)
  have hΦ_meas : Measurable Φ := Measurable.of_eval hZ_meas
  have hΦt_meas : Measurable Φt := Measurable.of_eval fun i ↦ hZ_meas (i + t)
  have hmap_eq : μ.map Φt = μ.map Φ :=
    (hZ.map_twoSidedProcessShift_eq t).trans (twoSidedPathLaw_def μ Z)
  have hle1 : pastFiltration Z t ≤ MeasurableSpace.comap Φ (pastFiltration ZCoord t) := by
    rw [pastFiltration_def]; refine iSup_le fun j ↦ ?_
    change MeasurableSpace.comap (ZCoord j.1 ∘ Φ) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by rw [pastFiltration_def]; exact le_iSup_of_le j le_rfl)
  have hle2 : pastFiltration ZCoord t ≤ MeasurableSpace.comap sh (pastFiltration ZCoord 0) := by
    rw [pastFiltration_def]; refine iSup_le fun j ↦ ?_
    rw [show ZCoord j.1 = ZCoord (j.1 - t) ∘ sh from by ext x; simp [ZCoord, sh],
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by
      rw [pastFiltration_def]
      exact le_iSup_of_le (⟨j.1 - t, by omega⟩ : {k : ℤ // k ≤ 0}) le_rfl)
  obtain ⟨A', hA', rfl⟩ := hle1 A hA; obtain ⟨B', hB', rfl⟩ := hle2 A' hA'
  have hB_m0 : MeasurableSet[pastFiltration Z 0] (Φ ⁻¹' B') := by
    have hle0 : MeasurableSpace.comap Φ (pastFiltration ZCoord 0) ≤ pastFiltration Z 0 := by
      rw [pastFiltration_def, MeasurableSpace.comap_iSup]
      exact iSup_le fun j ↦ by
        rw [MeasurableSpace.comap_comp]; exact (measurable_pastFiltration_coord Z j.2).comap_le
    exact hle0 _ ⟨B', hB', rfl⟩
  have hB'_amb : MeasurableSet B' := pastFiltration_le (fun i ↦ measurable_pi_apply i) 0 B' hB'
  have hg1_meas : Measurable (fun x : ℤ → α ↦ g (x 1)) := hg.comp (measurable_pi_apply 1)
  have h_int_eq : ∫ ω in Φt ⁻¹' B', g (Z (t + 1) ω) ∂μ = ∫ ω in Φ ⁻¹' B', g (Z 1 ω) ∂μ := by
    rw [← setIntegral_map hB'_amb hg1_meas.aestronglyMeasurable hΦ_meas.aemeasurable, ← hmap_eq,
      setIntegral_map hB'_amb hg1_meas.aestronglyMeasurable hΦt_meas.aemeasurable]
    exact setIntegral_congr_fun (hΦt_meas hB'_amb) fun ω _ ↦ by
      simp [Φt, twoSidedProcessShift_apply, add_comm]
  have h_meas_eq : μ (Φt ⁻¹' B') = μ (Φ ⁻¹' B') := by
    rw [← Measure.map_apply hΦt_meas hB'_amb, hmap_eq, Measure.map_apply hΦ_meas hB'_amb]
  change ∫ ω in Φt ⁻¹' B', g (Z (t + 1) ω) ∂μ ≤ ∫ _ω in Φt ⁻¹' B', C ∂μ
  rw [h_int_eq, ← setIntegral_condExp (pastFiltration_le hZ_meas 0) hInt0 hB_m0]
  calc ∫ ω in Φ ⁻¹' B', μ[fun ω' ↦ g (Z 1 ω') | pastFiltration Z 0] ω ∂μ
      ≤ ∫ _ω in Φ ⁻¹' B', C ∂μ := setIntegral_mono_ae_restrict
        integrable_condExp.integrableOn (integrable_const C).integrableOn (ae_restrict_of_ae h0)
    _ = ∫ _ω in Φt ⁻¹' B', C ∂μ := by simp [Measure.real, h_meas_eq]

/-- Derivation of `\eqref{Fo1}` (for all `t : ℤ`) from `\eqref{Fo}` (at `t = 0`) along any
two-sided strictly stationary driving sequence `Z` (`main.tex`, lines 523–527). -/
theorem condExp_lpNorm_pastFiltration_le_of_zero {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {F : NonnegOrthant d → α → NonnegOrthant d} (hF_meas : Measurable (Function.uncurry F))
    {Z : ℤ → Ω → α} (hZ : IsTwoSidedStationaryProcess Z μ) (hZ_meas : ∀ i : ℤ, Measurable (Z i))
    {p ρ K : ℝ} (hp : 1 ≤ p)
    (hFo : ∀ x : NonnegOrthant d,
      Integrable (fun ω ↦ lpNorm p (F x (Z 1 ω)).1) μ ∧
      μ[fun ω ↦ lpNorm p (F x (Z 1 ω)).1 | pastFiltration Z 0] ≤ᵐ[μ]
        fun _ ↦ ρ * lpNorm p x.1 + K)
    (t : ℤ) (x : NonnegOrthant d) :
    Integrable (fun ω ↦ lpNorm p (F x (Z (t + 1) ω)).1) μ ∧
      μ[fun ω ↦ lpNorm p (F x (Z (t + 1) ω)).1 | pastFiltration Z t] ≤ᵐ[μ]
        fun _ ↦ ρ * lpNorm p x.1 + K :=
  condExp_pastFiltration_le_of_zero hZ hZ_meas
    (measurable_lpNorm_val hp (hF_meas.comp (measurable_const.prodMk measurable_id)))
    (hFo x).1 (hFo x).2 t

/-- Canonical path-space factor constructing the coordinatewise supremum of the monotone
negative-start approximations `n ↦ negIter F (fun i z ↦ z i) (-(n : ℤ)) 0 0 z`. -/
noncomputable def monotoneLimitFactor {α : Type*} {d : ℕ}
    (F : NonnegOrthant d → α → NonnegOrthant d) (z : ℤ → α) : NonnegOrthant d :=
  ⟨WithLp.toLp 2 (fun j : Fin d ↦
    (⨆ n : ℕ, ENNReal.ofReal ((negIter F (fun i x ↦ x i) (-(n : ℤ)) 0 0 z).1 j)).toReal),
    fun _ ↦ ENNReal.toReal_nonneg⟩

/-- Definitional expansion of `monotoneLimitFactor`. -/
lemma monotoneLimitFactor_def {α : Type*} {d : ℕ}
    (F : NonnegOrthant d → α → NonnegOrthant d) (z : ℤ → α) :
    monotoneLimitFactor F z =
      ⟨WithLp.toLp 2 (fun j : Fin d ↦
        (⨆ n : ℕ, ENNReal.ofReal ((negIter F (fun i x ↦ x i) (-(n : ℤ)) 0 0 z).1 j)).toReal),
        fun _ ↦ ENNReal.toReal_nonneg⟩ := by rfl

@[simp, grind =] lemma monotoneLimitFactor_apply {α : Type*} {d : ℕ}
    (F : NonnegOrthant d → α → NonnegOrthant d) (z : ℤ → α) (j : Fin d) :
    (monotoneLimitFactor F z).1 j =
      (⨆ n : ℕ, ENNReal.ofReal ((negIter F (fun i x ↦ x i) (-(n : ℤ)) 0 0 z).1 j)).toReal := by
  rfl

/-- Two-sided sliding factor process $X_t^* = \lim_{n \to \infty} X_t^{(t - n)}(0)$ associated to a
monotone iteration on `NonnegOrthant d`. -/
noncomputable def monotoneLimitProcess {Ω α : Type*} {d : ℕ}
    (F : NonnegOrthant d → α → NonnegOrthant d) (Z : ℤ → Ω → α) : ℤ → Ω → NonnegOrthant d :=
  twoSidedSlidingFactor (monotoneLimitFactor F) Z

/-- Definitional expansion of `monotoneLimitProcess`. -/
lemma monotoneLimitProcess_def {Ω α : Type*} {d : ℕ}
    (F : NonnegOrthant d → α → NonnegOrthant d) (Z : ℤ → Ω → α) :
    monotoneLimitProcess F Z = twoSidedSlidingFactor (monotoneLimitFactor F) Z := by rfl

/-- Shifting a two-sided path `Z` by `r` shifts the starting index of `iterSteps` by `r`. -/
theorem iterSteps_coord_twoSidedProcessShift {Ω S α : Type*} (F : S → α → S)
    (Z : ℤ → Ω → α) (t k : ℤ) (m : ℕ) (ω : Ω) (v : S) :
    iterSteps F (fun i (x : ℤ → α) ↦ x i) k m (twoSidedProcessShift Z t ω) v =
      iterSteps F (fun i ω' ↦ Z (i + t) ω') k m ω v := by
  induction m with
  | zero => simp
  | succ m ih => simp [iterSteps_succ, ih, twoSidedProcessShift_apply]

private lemma negIter_coord_twoSidedProcessShift {Ω S α : Type*} (F : S → α → S)
    (Z : ℤ → Ω → α) (t k n : ℤ) (v : S) (ω : Ω) :
    negIter F (fun i (x : ℤ → α) ↦ x i) k n v (twoSidedProcessShift Z t ω) =
      negIter F Z (k + t) (n + t) v ω := by
  rw [← negIter_shift_int F Z t k n v ω]
  by_cases hkn : k ≤ n
  · simp [negIter_def, hkn, iterSteps_coord_twoSidedProcessShift]
  · simp [negIter_def, hkn]

@[simp, grind =] lemma monotoneLimitProcess_apply {Ω α : Type*} {d : ℕ}
    (F : NonnegOrthant d → α → NonnegOrthant d) (Z : ℤ → Ω → α) (t : ℤ) (ω : Ω) (j : Fin d) :
    (monotoneLimitProcess F Z t ω).1 j =
      (⨆ n : ℕ, ENNReal.ofReal ((negIter F Z (t - (n : ℤ)) t 0 ω).1 j)).toReal := by
  rw [monotoneLimitProcess_def, twoSidedSlidingFactor_apply, monotoneLimitFactor_apply]
  congr 1; refine iSup_congr fun n ↦ ?_
  rw [negIter_coord_twoSidedProcessShift, show -(n : ℤ) + t = t - (n : ℤ) by omega, zero_add]

private lemma measurable_monotoneLimit_aux {Ω α : Type*} [MeasurableSpace Ω] {d : ℕ}
    (F : NonnegOrthant d → α → NonnegOrthant d) (Z : ℤ → Ω → α) (t : ℤ)
    (hneg : ∀ n : ℕ, Measurable (negIter F Z (t - (n : ℤ)) t 0)) :
    Measurable (monotoneLimitProcess F Z t) := by
  rw [NonnegOrthant.measurable_iff]
  rw [show (fun ω : Ω ↦ (monotoneLimitProcess F Z t ω).1) = fun ω ↦ WithLp.toLp 2 fun j : Fin d ↦
      (⨆ n : ℕ, ENNReal.ofReal ((negIter F Z (t - (n : ℤ)) t 0 ω).1 j)).toReal from
    funext fun ω ↦ PiLp.ext fun j ↦ monotoneLimitProcess_apply F Z t ω j]
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (Measurable.of_eval fun j ↦
    ENNReal.measurable_toReal.comp (Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp ?_))
  exact (PiLp.continuous_apply 2 _ j).measurable.comp
    ((NonnegOrthant.measurable_val d).comp (hneg n))

private lemma measurable_monotoneLimitFactor {α : Type*} [MeasurableSpace α] {d : ℕ}
    {F : NonnegOrthant d → α → NonnegOrthant d} (hF_meas : Measurable (Function.uncurry F)) :
    Measurable (monotoneLimitFactor F) := by
  rw [show monotoneLimitFactor F = monotoneLimitProcess F (fun i (x : ℤ → α) ↦ x i) 0 from by
    ext z j; simp [monotoneLimitFactor_apply, monotoneLimitProcess_apply]]
  exact measurable_monotoneLimit_aux F (fun i (x : ℤ → α) ↦ x i) 0 fun n ↦
    measurable_negIter hF_meas (fun i ↦ measurable_pi_apply i) (0 - (n : ℤ)) 0 0

private lemma measurable_pastFiltration_monotoneLimitProcess {Ω α : Type*} [MeasurableSpace α]
    {d : ℕ} {F : NonnegOrthant d → α → NonnegOrthant d} (hF_meas : Measurable (Function.uncurry F))
    (Z : ℤ → Ω → α) (t : ℤ) :
    Measurable[pastFiltration Z t] (monotoneLimitProcess F Z t) :=
  @measurable_monotoneLimit_aux Ω α (pastFiltration Z t) d F Z t
    fun n ↦ measurable_pastFiltration_negIter hF_meas Z (t - (n : ℤ)) t 0

private theorem monotoneLimitProcess_properties_of_bdd_integral {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {d : ℕ}
    {F : NonnegOrthant d → α → NonnegOrthant d} (hF_meas : Measurable (Function.uncurry F))
    (hF_mono : ∀ z, Monotone fun x ↦ F x z) {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedStationaryProcess Z μ) (hZ_meas : ∀ i : ℤ, Measurable (Z i))
    {p M : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M)
    (hint : ∀ n : ℕ, Integrable (fun ω ↦ lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1) μ)
    (hbdd : ∀ n : ℕ, ∫ ω, lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1 ∂μ ≤ M) :
    IsTwoSidedStationaryProcess (monotoneLimitProcess F Z) μ ∧
      (∀ t : ℤ, ∀ᵐ ω ∂μ,
        Tendsto (fun n : ℕ ↦ negIter F Z (t - (n : ℤ)) t 0 ω) atTop
          (𝓝 (monotoneLimitProcess F Z t ω))) ∧
      Integrable (fun ω ↦ lpNorm p (monotoneLimitProcess F Z 0 ω).1) μ ∧
      ∫ ω, lpNorm p (monotoneLimitProcess F Z 0 ω).1 ∂μ ≤ M ∧
      Integrable (fun ω ↦ (monotoneLimitProcess F Z 0 ω).1) μ := by
  have hstat := hZ.twoSidedSlidingFactor (measurable_monotoneLimitFactor hF_meas)
  have htend : ∀ t : ℤ, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ negIter F Z (t - (n : ℤ)) t 0 ω) atTop
      (𝓝 (monotoneLimitProcess F Z t ω)) := fun t ↦ by
    have hmeas_n : ∀ n : ℕ,
        Measurable (fun ω ↦ ENNReal.ofReal (lpNorm p (negIter F Z (t - (n : ℤ)) t 0 ω).1)) :=
      fun n ↦ ENNReal.measurable_ofReal.comp
        (measurable_lpNorm_val hp (measurable_negIter hF_meas hZ_meas (t - (n : ℤ)) t 0))
    have hmono_n : Monotone (fun (n : ℕ) (ω : Ω) ↦
        ENNReal.ofReal (lpNorm p (negIter F Z (t - (n : ℤ)) t 0 ω).1)) := fun _ _ hab ω ↦
      ENNReal.ofReal_le_ofReal
        (lpNorm_mono_nonnegOrthant hp (monotone_negIter_sub_zero hF_mono Z t ω hab))
    have hlint_le : ∫⁻ ω,
        (⨆ n : ℕ, ENNReal.ofReal (lpNorm p (negIter F Z (t - (n : ℤ)) t 0 ω).1)) ∂μ ≤
          ENNReal.ofReal M := by
      rw [lintegral_iSup hmeas_n hmono_n]; refine iSup_le fun n ↦ ?_
      let Ψ : (ℤ → α) → ℝ := fun z ↦ lpNorm p (negIter F (fun i x ↦ x i) (-(n : ℤ)) 0 0 z).1
      have hΨ_meas : Measurable Ψ := measurable_lpNorm_val hp
        (measurable_negIter hF_meas (fun i ↦ measurable_pi_apply i) (-(n : ℤ)) 0 0)
      have heq_t : (fun ω ↦ lpNorm p (negIter F Z (t - (n : ℤ)) t 0 ω).1) =
          Ψ ∘ twoSidedProcessShift Z t := funext fun ω ↦ by
        dsimp [Ψ]; rw [negIter_coord_twoSidedProcessShift,
          show -(n : ℤ) + t = t - (n : ℤ) by omega, zero_add]
      have heq_0 : (fun ω ↦ lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1) =
          Ψ ∘ (fun ω i ↦ Z i ω) := funext fun ω ↦ by
        dsimp [Ψ]
        have hsh := negIter_coord_twoSidedProcessShift F Z 0 (-(n : ℤ)) 0 0 ω
        simp only [add_zero, twoSidedProcessShift_def] at hsh; rw [hsh]
      have hident_n : IdentDistrib (fun ω ↦ lpNorm p (negIter F Z (t - (n : ℤ)) t 0 ω).1)
          (fun ω ↦ lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1) μ μ := by
        rw [heq_t, heq_0]; exact identDistrib_twoSidedShift hZ hZ_meas hΨ_meas t
      rw [← ofReal_integral_eq_lintegral_ofReal (hident_n.integrable_iff.mpr (hint n))
        (Eventually.of_forall fun _ ↦ lpNorm_nonneg hp _), hident_n.integral_eq]
      exact ENNReal.ofReal_le_ofReal (hbdd n)
    filter_upwards [ae_lt_top (Measurable.iSup hmeas_n)
      (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top).ne] with ω hω_lt
    refine tendsto_subtype_rng.mpr ((PiLp.continuous_toLp 2 _).tendsto _ |>.comp
      (tendsto_pi_nhds.mpr fun j ↦ ?_))
    change Tendsto (fun n : ℕ ↦ (negIter F Z (t - (n : ℤ)) t 0 ω).1 j) atTop
      (𝓝 ((monotoneLimitProcess F Z t ω).1 j))
    rw [monotoneLimitProcess_apply]
    have hj_le : (⨆ n : ℕ, ENNReal.ofReal ((negIter F Z (t - (n : ℤ)) t 0 ω).1 j)) ≤
        ⨆ n : ℕ, ENNReal.ofReal (lpNorm p (negIter F Z (t - (n : ℤ)) t 0 ω).1) :=
      iSup_mono fun n ↦ ENNReal.ofReal_le_ofReal <| by
        simpa [abs_of_nonneg ((negIter F Z (t - (n : ℤ)) t 0 ω).2 j)] using
          abs_apply_le_lpNorm hp (negIter F Z (t - (n : ℤ)) t 0 ω).1 j
    have hmono_j : Monotone (fun n : ℕ ↦
        ENNReal.ofReal ((negIter F Z (t - (n : ℤ)) t 0 ω).1 j)) := fun _ _ hab ↦
      ENNReal.ofReal_le_ofReal
        (NonnegOrthant.le_iff.mp (monotone_negIter_sub_zero hF_mono Z t ω hab) j)
    exact ((ENNReal.tendsto_toReal (lt_of_le_of_lt hj_le hω_lt).ne).comp
      (tendsto_atTop_iSup hmono_j)).congr fun n ↦
        ENNReal.toReal_ofReal ((negIter F Z (t - (n : ℤ)) t 0 ω).2 j)
  have h0_lint : ∫⁻ ω, ENNReal.ofReal (lpNorm p (monotoneLimitProcess F Z 0 ω).1) ∂μ ≤
      ENNReal.ofReal M := by
    have h_ae : (fun ω ↦ ENNReal.ofReal (lpNorm p (monotoneLimitProcess F Z 0 ω).1)) =ᵐ[μ]
        fun ω ↦ liminf (fun n : ℕ ↦
          ENNReal.ofReal (lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1)) atTop := by
      filter_upwards [htend 0] with ω hω
      exact ((ENNReal.continuous_ofReal.comp ((continuous_lpNorm hp).comp
        (NonnegOrthant.continuous_val d))).tendsto _ |>.comp
        (by simpa using hω : Tendsto (fun n : ℕ ↦ negIter F Z (-(n : ℤ)) 0 0 ω) atTop
          (𝓝 (monotoneLimitProcess F Z 0 ω)))).liminf_eq.symm
    rw [lintegral_congr_ae h_ae]
    refine (lintegral_liminf_le (f := fun (n : ℕ) ω ↦
      ENNReal.ofReal (lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1))
      fun n ↦ ENNReal.measurable_ofReal.comp
        (measurable_lpNorm_val hp (measurable_negIter hF_meas hZ_meas (-(n : ℤ)) 0 0))).trans ?_
    refine liminf_le_of_frequently_le' ((Eventually.of_forall fun n ↦ ?_).frequently)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n)
      (Eventually.of_forall fun _ ↦ lpNorm_nonneg hp _)]
    exact ENNReal.ofReal_le_ofReal (hbdd n)
  have hV_meas := measurable_monotoneLimit_aux F Z 0
    fun n ↦ measurable_negIter hF_meas hZ_meas (0 - (n : ℤ)) 0 0
  have hint_V_lp : Integrable (fun ω ↦ lpNorm p (monotoneLimitProcess F Z 0 ω).1) μ :=
    (integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp (measurable_lpNorm_val hp hV_meas)).aemeasurable
      (lt_of_le_of_lt h0_lint ENNReal.ofReal_lt_top).ne).congr
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_ofReal (lpNorm_nonneg hp _))
  have h_int_V_le : ∫ ω, lpNorm p (monotoneLimitProcess F Z 0 ω).1 ∂μ ≤ M := by
    rw [← ENNReal.ofReal_le_ofReal_iff hM, ofReal_integral_eq_lintegral_ofReal hint_V_lp
      (Eventually.of_forall fun _ ↦ lpNorm_nonneg hp _)]
    exact h0_lint
  exact ⟨hstat, htend, hint_V_lp, h_int_V_le,
    Integrable.mono' (hint_V_lp.const_mul (Real.sqrt (d : ℝ)))
      ((NonnegOrthant.measurable_val d).comp hV_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_le_sqrt_dim_mul_lpNorm hp _)⟩

private theorem isStrongIterSolution_monotoneLimitProcess {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ}
    {F : NonnegOrthant d → α → NonnegOrthant d}
    (hF_cont : ∀ z, Continuous fun x ↦ F x z) {Z : ℤ → Ω → α}
    (hstat : IsTwoSidedStationaryProcess (monotoneLimitProcess F Z) μ)
    (htend : ∀ t : ℤ, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ negIter F Z (t - (n : ℤ)) t 0 ω) atTop
        (𝓝 (monotoneLimitProcess F Z t ω))) :
    IsStrongIterSolution F (monotoneLimitProcess F Z) Z μ := by
  refine isStrongIterSolution_iff.mpr ⟨hstat, fun t ↦ ?_⟩
  filter_upwards [htend t, htend (t + 1)] with ω hω_t hω_t1
  have hshift : Tendsto (fun n : ℕ ↦ negIter F Z ((t + 1) - ((n + 1 : ℕ) : ℤ)) (t + 1) 0 ω)
      atTop (𝓝 (monotoneLimitProcess F Z (t + 1) ω)) := hω_t1.comp (tendsto_add_atTop_nat 1)
  have hrec : (fun n : ℕ ↦ negIter F Z ((t + 1) - ((n + 1 : ℕ) : ℤ)) (t + 1) 0 ω) =
      fun n : ℕ ↦ F (negIter F Z (t - (n : ℤ)) t 0 ω) (Z (t + 1) ω) := funext fun n ↦ by
    rw [show (t + 1) - ((n + 1 : ℕ) : ℤ) = t - (n : ℤ) by omega,
      negIter_succ_of_le F Z (by omega : t - (n : ℤ) ≤ t) 0 ω]
  rw [hrec] at hshift
  exact tendsto_nhds_unique hshift ((hF_cont (Z (t + 1) ω)).tendsto _ |>.comp hω_t)

/-- Sandwich criterion for strong stability and SLLN of monotone iterations on `NonnegOrthant d`:
if the negative-start iterates from `0` have uniformly bounded $\ell_p$-norm integrals and
trajectories started from `0` and from `VStar + m` converge a.s. to the trajectory from `VStar`,
then `(F, Z)` is both strongly stable and satisfies `SatisfiesSLLNMap Subtype.val`. -/
theorem monotone_sandwich_stability_of_bounds {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {F : NonnegOrthant d → α → NonnegOrthant d} (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z, Continuous fun x ↦ F x z) (hF_mono : ∀ z, Monotone fun x ↦ F x z)
    {Z : ℤ → Ω → α} (hZ : IsTwoSidedErgodicProcess Z μ) (hZ_meas : ∀ i : ℤ, Measurable (Z i))
    {p M : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M)
    (hint : ∀ n : ℕ, Integrable (fun ω ↦ lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1) μ)
    (hbdd : ∀ n : ℕ, ∫ ω, lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1 ∂μ ≤ M)
    (hlo_hi : ∀ VStar : Ω → NonnegOrthant d,
      Measurable[pastFiltration Z 0] VStar →
      Integrable (fun ω ↦ lpNorm p (VStar ω).1) μ →
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
        dist (forwardIterRand F Z (fun _ ↦ 0) n ω) (forwardIterRand F Z VStar n ω)) atTop (𝓝 0)) ∧
      (∀ m : ℕ, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
        dist (forwardIterRand F Z (fun ω' ↦ VStar ω' + constOrthant d m (Nat.cast_nonneg m)) n ω)
          (forwardIterRand F Z VStar n ω)) atTop (𝓝 0))) :
    IsStronglyStable F Z μ ∧ SatisfiesSLLNMap Subtype.val F Z μ := by
  obtain ⟨hstat, htend, hint_V_lp, _, hint_V_val⟩ :=
    monotoneLimitProcess_properties_of_bdd_integral hF_meas hF_mono
      hZ.isTwoSidedStationaryProcess hZ_meas hp hM hint hbdd
  let VStar : Ω → NonnegOrthant d := monotoneLimitProcess F Z 0
  have hVStar_erg :=
    (isStrongIterSolution_monotoneLimitProcess hF_cont hstat htend).isErgodicProcess_forwardIterRand
      (hZ.twoSidedSlidingFactor (measurable_monotoneLimitFactor hF_meas))
  obtain ⟨hae_lo, hae_hi⟩ := hlo_hi VStar
    (measurable_pastFiltration_monotoneLimitProcess hF_meas Z 0) hint_V_lp
  have hconv_all : ∀ V : Ω → NonnegOrthant d, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ dist (forwardIterRand F Z V n ω) (forwardIterRand F Z VStar n ω))
        atTop (𝓝 0) := fun V ↦ by
    filter_upwards [hae_lo, ae_all_iff.mpr hae_hi] with ω hω_lo hω_hi
    let m : ℕ := Finset.univ.sup fun j : Fin d ↦ Nat.ceil ((V ω).1 j)
    have hV_le : V ω ≤ VStar ω + constOrthant d m (Nat.cast_nonneg m) := by
      rw [NonnegOrthant.le_iff]; intro j
      have hj : (V ω).1 j ≤ (m : ℝ) := (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (Finset.le_sup (f := fun j ↦ Nat.ceil ((V ω).1 j)) (Finset.mem_univ j)))
      simp only [NonnegOrthant.val_add, PiLp.add_apply, constOrthant_apply]
      linarith [(VStar ω).2 j]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hω_lo.add (hω_hi m)).const_mul (Real.sqrt (d : ℝ)))
      (fun _ ↦ dist_nonneg) fun n ↦ dist_le_of_sandwich
        (by rw [forwardIterRand_def, forwardIterRand_def]
            exact monotone_forwardIter hF_mono Z n ω (NonnegOrthant.zero_le (V ω)))
        (by rw [forwardIterRand_def, forwardIterRand_def]
            exact monotone_forwardIter hF_mono Z n ω hV_le)
  exact ⟨IsStronglyStable.of_forall_init VStar hVStar_erg hconv_all,
    satisfiesSLLNMap_of_witness_integrable (NonnegOrthant.lipschitzWith_val d)
      (NonnegOrthant.measurable_val d) hVStar_erg (fun V _ ↦ hconv_all V) hint_V_val⟩

/-- Telescoping $\ell_p$-norm integral bound for negative-start iterates `negIter F Z (-n) 0 0`
from one-step increment bounds `a k`. -/
theorem telescoping_negIter_bound {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {F : NonnegOrthant d → α → NonnegOrthant d} (hF_meas : Measurable (Function.uncurry F))
    {Z : ℤ → Ω → α} (hZ_meas : ∀ i : ℤ, Measurable (Z i)) {p : ℝ} (hp : 1 ≤ p) {a : ℕ → ℝ}
    (hgap : ∀ k : ℕ,
      Integrable (fun ω ↦ lpNorm p
        ((negIter F Z (-(k : ℤ) - 1) 0 0 ω).1 - (negIter F Z (-(k : ℤ)) 0 0 ω).1)) μ ∧
      ∫ ω, lpNorm p
        ((negIter F Z (-(k : ℤ) - 1) 0 0 ω).1 - (negIter F Z (-(k : ℤ)) 0 0 ω).1) ∂μ ≤ a k)
    (n : ℕ) :
    Integrable (fun ω ↦ lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1) μ ∧
      ∫ ω, lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1 ∂μ ≤ ∑ k ∈ Finset.range n, a k := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, negIter_self, NonnegOrthant.val_zero, lpNorm_zero hp]
    exact ⟨integrable_const 0, by simp⟩
  | succ n ih =>
    have hpt : ∀ ω, lpNorm p (negIter F Z (-((n + 1 : ℕ) : ℤ)) 0 0 ω).1 ≤
        lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1 +
          lpNorm p ((negIter F Z (-(n : ℤ) - 1) 0 0 ω).1 -
            (negIter F Z (-(n : ℤ)) 0 0 ω).1) := fun ω ↦ by
      rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega]
      simpa [add_sub_cancel] using lpNorm_add_le hp (negIter F Z (-(n : ℤ)) 0 0 ω).1
        ((negIter F Z (-(n : ℤ) - 1) 0 0 ω).1 - (negIter F Z (-(n : ℤ)) 0 0 ω).1)
    have hint_s : Integrable (fun ω ↦ lpNorm p (negIter F Z (-((n + 1 : ℕ) : ℤ)) 0 0 ω).1) μ :=
      Integrable.mono' (ih.1.add (hgap n).1) (measurable_lpNorm_val hp
        (measurable_negIter hF_meas hZ_meas (-((n + 1 : ℕ) : ℤ)) 0 0)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm_nonneg hp _)]; exact hpt ω)
    refine ⟨hint_s, ?_⟩
    rw [Finset.sum_range_succ]
    calc ∫ ω, lpNorm p (negIter F Z (-((n + 1 : ℕ) : ℤ)) 0 0 ω).1 ∂μ
        ≤ ∫ ω, (lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1 +
            lpNorm p ((negIter F Z (-(n : ℤ) - 1) 0 0 ω).1 -
              (negIter F Z (-(n : ℤ)) 0 0 ω).1)) ∂μ :=
          integral_mono hint_s (ih.1.add (hgap n).1) hpt
      _ = ∫ ω, lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1 ∂μ +
            ∫ ω, lpNorm p ((negIter F Z (-(n : ℤ) - 1) 0 0 ω).1 -
              (negIter F Z (-(n : ℤ)) 0 0 ω).1) ∂μ := integral_add ih.1 (hgap n).1
      _ ≤ ∑ k ∈ Finset.range n, a k + a n := add_le_add ih.2 (hgap n).2

end ShiftPropagationAndMonotoneLimit

section FosterLyapunovBoundedLimit

private noncomputable def dyadicCeilIdx {d : ℕ} (k : ℕ) (x : NonnegOrthant d) : Fin d → ℕ :=
  fun j ↦ Nat.ceil ((2 : ℝ) ^ k * x.1 j)

private noncomputable def dyadicPt (d k : ℕ) (n : Fin d → ℕ) : NonnegOrthant d :=
  ⟨WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 : ℝ) ^ k), fun _ ↦ by positivity⟩

private lemma measurable_natCeil : Measurable (Nat.ceil : ℝ → ℕ) := by
  refine measurable_to_countable' fun m ↦ ?_
  cases m with
  | zero =>
    rw [show Nat.ceil ⁻¹' ({0} : Set ℕ) = Set.Iic (0 : ℝ) by ext y; simp]
    exact measurableSet_Iic
  | succ m =>
    have hm : Nat.ceil ⁻¹' ({m + 1} : Set ℕ) = Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
      refine ⟨fun hy ↦ ⟨?_, hy ▸ Nat.le_ceil y⟩,
        fun ⟨hgt, hle⟩ ↦ le_antisymm (Nat.ceil_le.mpr hle) (Nat.lt_ceil.mpr hgt)⟩
      exact_mod_cast (Nat.lt_ceil.mp (by omega : m < Nat.ceil y))
    rw [hm]; exact measurableSet_Ioc

private lemma measurable_dyadicCeilIdx {d : ℕ} (k : ℕ) :
    Measurable (dyadicCeilIdx (d := d) k) :=
  Measurable.of_eval fun j ↦ measurable_natCeil.comp
    (continuous_const.mul
      ((PiLp.continuous_apply 2 _ j).comp (NonnegOrthant.continuous_val d))).measurable

private lemma le_dyadicPt_dyadicCeilIdx {d : ℕ} (k : ℕ) (x : NonnegOrthant d) :
    x ≤ dyadicPt d k (dyadicCeilIdx k x) := by
  rw [NonnegOrthant.le_iff]; intro j
  change x.1 j ≤ (Nat.ceil ((2 : ℝ) ^ k * x.1 j) : ℝ) / (2 : ℝ) ^ k
  rw [le_div_iff₀ (by positivity), mul_comm]; exact Nat.le_ceil _

private lemma lpNorm_dyadicPt_dyadicCeilIdx_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (k : ℕ)
    (x : NonnegOrthant d) :
    lpNorm p (dyadicPt d k (dyadicCeilIdx k x)).1 ≤
      lpNorm p x.1 + ((2 : ℝ) ^ k)⁻¹ * lpNorm p (constOrthant d 1 zero_le_one).1 := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcoord : ∀ j : Fin d, (dyadicPt d k (dyadicCeilIdx k x)).1 j ≤
      (x.1 + ((2 : ℝ) ^ k)⁻¹ • (constOrthant d 1 zero_le_one).1) j := fun j ↦ by
    change (Nat.ceil ((2 : ℝ) ^ k * x.1 j) : ℝ) / (2 : ℝ) ^ k ≤ x.1 j + ((2 : ℝ) ^ k)⁻¹ * 1
    rw [mul_one, div_le_iff₀ h2k, add_mul, inv_mul_cancel₀ h2k.ne', mul_comm (x.1 j)]
    exact (Nat.ceil_lt_add_one (mul_nonneg h2k.le (x.2 j))).le
  calc lpNorm p (dyadicPt d k (dyadicCeilIdx k x)).1
      ≤ lpNorm p (x.1 + ((2 : ℝ) ^ k)⁻¹ • (constOrthant d 1 zero_le_one).1) :=
        lpNorm_mono_of_nonneg (zero_lt_one.trans_le hp)
          (dyadicPt d k (dyadicCeilIdx k x)).2 hcoord
    _ ≤ lpNorm p x.1 + lpNorm p (((2 : ℝ) ^ k)⁻¹ • (constOrthant d 1 zero_le_one).1) :=
        lpNorm_add_le hp _ _
    _ = lpNorm p x.1 + ((2 : ℝ) ^ k)⁻¹ * lpNorm p (constOrthant d 1 zero_le_one).1 := by
        rw [lpNorm_smul hp, abs_of_nonneg (inv_nonneg.mpr h2k.le)]

/-- Countable-partition conditional expectation integration lemma: if `idx` is `m`-measurable into
a countable discrete space and on each atom `{idx = i}` a function `f` is bounded by an integrable
nonnegative `gi` with `μ[gi | m] ≤ ci = r` on the atom, then `∫⁻ ofReal f ≤ ofReal (∫ r)`. -/
theorem lintegral_le_of_countable_partition_condExp {Ω ι : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    [Countable ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {idx : Ω → ι} (hidx : Measurable[m] idx) {f r : Ω → ℝ}
    (hr_int : Integrable r μ) (hr_nn : ∀ ω, 0 ≤ r ω)
    (hpart : ∀ i : ι, ({ω | idx ω = i} : Set Ω).Nonempty → ∃ (gi : Ω → ℝ) (ci : ℝ),
      Measurable gi ∧ Integrable gi μ ∧ (∀ ω, 0 ≤ gi ω) ∧
      (∀ ω, idx ω = i → f ω ≤ gi ω ∧ ci = r ω) ∧ μ[gi | m] ≤ᵐ[μ] fun _ ↦ ci) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal (∫ ω, r ω ∂μ) := by
  let A : ι → Set Ω := fun i ↦ {ω | idx ω = i}
  have hA_m : ∀ i, MeasurableSet[m] (A i) := fun i ↦ hidx (MeasurableSet.singleton i)
  have hA_amb : ∀ i, MeasurableSet (A i) := fun i ↦ hm _ (hA_m i)
  have hA_disj : Pairwise (Disjoint on A) := fun _ _ huv ↦
    Set.disjoint_left.mpr fun _ hωu hωv ↦ huv (hωu.symm.trans hωv)
  have hA_univ : (⋃ i : ι, A i) = Set.univ := by ext ω; simp [A]
  have hpiece : ∀ i : ι, ∫⁻ ω in A i, ENNReal.ofReal (f ω) ∂μ ≤
      ∫⁻ ω in A i, ENNReal.ofReal (r ω) ∂μ := fun i ↦ by
    by_cases hne : (A i).Nonempty
    · obtain ⟨gi, ci, hgi_meas, hgi_int, hgi_nn, hgi_eq, hgi_ce⟩ := hpart i hne
      calc ∫⁻ ω in A i, ENNReal.ofReal (f ω) ∂μ
          ≤ ∫⁻ ω in A i, ENNReal.ofReal (gi ω) ∂μ :=
            setLIntegral_mono (ENNReal.measurable_ofReal.comp hgi_meas)
              fun ω hω ↦ ENNReal.ofReal_le_ofReal (hgi_eq ω hω).1
        _ = ENNReal.ofReal (∫ ω in A i, μ[gi | m] ω ∂μ) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hgi_int.integrableOn
              (Eventually.of_forall hgi_nn), setIntegral_condExp hm hgi_int (hA_m i)]
        _ ≤ ENNReal.ofReal (∫ _ω in A i, ci ∂μ) :=
            ENNReal.ofReal_le_ofReal (setIntegral_mono_ae_restrict
              integrable_condExp.integrableOn (integrable_const _).integrableOn
              (ae_restrict_of_ae hgi_ce))
        _ = ∫⁻ ω in A i, ENNReal.ofReal (r ω) ∂μ := by
            rw [setIntegral_congr_fun (hA_amb i) fun ω hω ↦ (hgi_eq ω hω).2,
              ofReal_integral_eq_lintegral_ofReal hr_int.integrableOn
                (Eventually.of_forall hr_nn)]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  have h1 := lintegral_iUnion (μ := μ) hA_amb hA_disj (fun ω ↦ ENNReal.ofReal (f ω))
  have h2 := lintegral_iUnion (μ := μ) hA_amb hA_disj (fun ω ↦ ENNReal.ofReal (r ω))
  rw [hA_univ, setLIntegral_univ] at h1 h2
  rw [h1, ofReal_integral_eq_lintegral_ofReal hr_int (Eventually.of_forall hr_nn), h2]
  exact tsum_le_tsum hpiece

/-- Countable dyadic-ceiling integration lemma: without any continuity assumption on `F`, any
`m`-measurable random vector `X : Ω → NonnegOrthant d` with integrable $\ell_p$ norm can be
substituted into the deterministic conditional Foster–Lyapunov bound upon taking expectations. -/
theorem integral_lpNorm_comp_le_of_condExp_le {Ω α : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {d : ℕ} {F : NonnegOrthant d → α → NonnegOrthant d}
    (hF_meas : Measurable (Function.uncurry F)) (hF_mono : ∀ z, Monotone fun x ↦ F x z)
    {W : Ω → α} (hW : Measurable W) {X : Ω → NonnegOrthant d} (hX_meas : Measurable[m] X)
    {p ρ K : ℝ} (hp : 1 ≤ p) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hX_int : Integrable (fun ω ↦ lpNorm p (X ω).1) μ)
    (hDrift : ∀ x : NonnegOrthant d,
      Integrable (fun ω ↦ lpNorm p (F x (W ω)).1) μ ∧
      μ[fun ω ↦ lpNorm p (F x (W ω)).1 | m] ≤ᵐ[μ] fun _ ↦ ρ * lpNorm p x.1 + K) :
    Integrable (fun ω ↦ lpNorm p (F (X ω) (W ω)).1) μ ∧
      ∫ ω, lpNorm p (F (X ω) (W ω)).1 ∂μ ≤ ρ * ∫ ω, lpNorm p (X ω).1 ∂μ + K := by
  let C₁ : ℝ := lpNorm p (constOrthant d 1 zero_le_one).1
  have hC₁_nn : 0 ≤ C₁ := lpNorm_nonneg hp _
  have hX_amb : Measurable X := hX_meas.mono hm le_rfl
  have hge_meas : Measurable (fun ω ↦ ENNReal.ofReal (lpNorm p (F (X ω) (W ω)).1)) :=
    ENNReal.measurable_ofReal.comp (measurable_lpNorm_val hp (hF_meas.comp (hX_amb.prodMk hW)))
  have hlint_k : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal (lpNorm p (F (X ω) (W ω)).1) ∂μ ≤
      ENNReal.ofReal (ρ * ∫ ω, lpNorm p (X ω).1 ∂μ + ρ * (((2 : ℝ) ^ k)⁻¹ * C₁) + K) := fun k ↦ by
    let rk : Ω → NonnegOrthant d := fun ω ↦ dyadicPt d k (dyadicCeilIdx k (X ω))
    have hrk_meas : Measurable rk :=
      (Measurable.of_discrete (f := dyadicPt d k)).comp ((measurable_dyadicCeilIdx k).comp hX_amb)
    have hrk_int : Integrable (fun ω ↦ ρ * lpNorm p (rk ω).1 + K) μ :=
      Integrable.add (Integrable.const_mul (Integrable.mono'
        (hX_int.add (integrable_const (((2 : ℝ) ^ k)⁻¹ * C₁)))
        (measurable_lpNorm_val hp hrk_meas).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm_nonneg hp _)]
          exact lpNorm_dyadicPt_dyadicCeilIdx_le hp k (X ω))) ρ) (integrable_const K)
    have hidx_m : Measurable[m] (fun ω ↦ dyadicCeilIdx k (X ω)) :=
      @Measurable.comp _ _ _ m _ _ (dyadicCeilIdx k) X (measurable_dyadicCeilIdx k) hX_meas
    refine (lintegral_le_of_countable_partition_condExp hm hidx_m hrk_int
      (fun _ ↦ add_nonneg (mul_nonneg hρ (lpNorm_nonneg hp _)) hK) fun n _ ↦ ?_).trans ?_
    · refine ⟨fun ω ↦ lpNorm p (F (dyadicPt d k n) (W ω)).1,
        ρ * lpNorm p (dyadicPt d k n).1 + K,
        measurable_lpNorm_val hp (hF_meas.comp (measurable_const.prodMk hW)),
        (hDrift _).1, fun _ ↦ lpNorm_nonneg hp _, fun ω hω ↦ ⟨?_, by dsimp [rk]; rw [hω]⟩,
        (hDrift _).2⟩
      exact lpNorm_mono_nonnegOrthant hp
        (hF_mono (W ω) (hω ▸ le_dyadicPt_dyadicCeilIdx k (X ω)))
    · refine ENNReal.ofReal_le_ofReal ?_
      let domk : Ω → ℝ := fun ω ↦ ρ * lpNorm p (X ω).1 + (ρ * (((2 : ℝ) ^ k)⁻¹ * C₁) + K)
      calc ∫ ω, (ρ * lpNorm p (rk ω).1 + K) ∂μ
          ≤ ∫ ω, domk ω ∂μ := integral_mono hrk_int
            ((hX_int.const_mul ρ).add (integrable_const _)) fun ω ↦ by
              have hle := mul_le_mul_of_nonneg_left (lpNorm_dyadicPt_dyadicCeilIdx_le hp k (X ω)) hρ
              dsimp [domk]; linarith
        _ = ρ * ∫ ω, lpNorm p (X ω).1 ∂μ + ρ * (((2 : ℝ) ^ k)⁻¹ * C₁) + K := by
            dsimp [domk]; rw [integral_add (hX_int.const_mul ρ) (integrable_const _),
              integral_const_mul]; simp [add_assoc]
  have hf_int : Integrable (fun ω ↦ lpNorm p (F (X ω) (W ω)).1) μ :=
    (integrable_toReal_of_lintegral_ne_top hge_meas.aemeasurable
      (lt_of_le_of_lt (hlint_k 0) ENNReal.ofReal_lt_top).ne).congr
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_ofReal (lpNorm_nonneg hp _))
  refine ⟨hf_int, ?_⟩
  have hreal_k : ∀ k : ℕ, ∫ ω, lpNorm p (F (X ω) (W ω)).1 ∂μ ≤
      ρ * ∫ ω, lpNorm p (X ω).1 ∂μ + ρ * (((2 : ℝ) ^ k)⁻¹ * C₁) + K := fun k ↦ by
    have hnn_rhs : 0 ≤ ρ * ∫ ω, lpNorm p (X ω).1 ∂μ + ρ * (((2 : ℝ) ^ k)⁻¹ * C₁) + K := by
      have hint_nn : 0 ≤ ∫ ω, lpNorm p (X ω).1 ∂μ := integral_nonneg fun _ ↦ lpNorm_nonneg hp _
      positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hnn_rhs, ofReal_integral_eq_lintegral_ofReal hf_int
      (Eventually.of_forall fun _ ↦ lpNorm_nonneg hp _)]
    exact hlint_k k
  have hpow : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
  have htend_rhs : Tendsto
      (fun k : ℕ ↦ ρ * ∫ ω, lpNorm p (X ω).1 ∂μ + ρ * (((2 : ℝ) ^ k)⁻¹ * C₁) + K)
      atTop (𝓝 (ρ * ∫ ω, lpNorm p (X ω).1 ∂μ + K)) := by
    simpa using (tendsto_const_nhds.add ((hpow.mul_const C₁).const_mul ρ)).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend_rhs hreal_k

/-- Valid unamended core of `Proposition 2` (`\label{Citthm}`, `main.tex`, lines 505–558): under
monotonicity of `F` and the conditional Foster–Lyapunov drift `\eqref{Fo}` at $t = 0$ (without
any continuity assumption on `F`), `X_0^{(-n)}(0)` satisfies the uniform moment bound
$\mathbb{E}[|X_0^{(-n)}(0)|_p] \le K / (1 - \rho)$ and converges almost surely to the integrable
stationary limit `monotoneLimitProcess F Z 0`. -/
theorem bounded_negIter_and_ae_tendsto_of_fosterLyapunov {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {F : NonnegOrthant d → α → NonnegOrthant d} (hF_meas : Measurable (Function.uncurry F))
    (hF_mono : ∀ z, Monotone fun x ↦ F x z) {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedStationaryProcess Z μ) (hZ_meas : ∀ i : ℤ, Measurable (Z i))
    {p ρ K : ℝ} (hp : 1 ≤ p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hK : 0 ≤ K)
    (hFo : ∀ x : NonnegOrthant d,
      Integrable (fun ω ↦ lpNorm p (F x (Z 1 ω)).1) μ ∧
      μ[fun ω ↦ lpNorm p (F x (Z 1 ω)).1 | pastFiltration Z 0] ≤ᵐ[μ]
        fun _ ↦ ρ * lpNorm p x.1 + K) :
    Integrable (fun ω ↦ lpNorm p (F 0 (Z 0 ω)).1) μ ∧
      (∀ n : ℕ, Integrable (fun ω ↦ lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1) μ ∧
        ∫ ω, lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1 ∂μ ≤ K / (1 - ρ)) ∧
      IsTwoSidedStationaryProcess (monotoneLimitProcess F Z) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ negIter F Z (-(n : ℤ)) 0 0 ω) atTop
        (𝓝 (monotoneLimitProcess F Z 0 ω))) ∧
      Integrable (fun ω ↦ lpNorm p (monotoneLimitProcess F Z 0 ω).1) μ ∧
      ∫ ω, lpNorm p (monotoneLimitProcess F Z 0 ω).1 ∂μ ≤ K / (1 - ρ) ∧
      Integrable (fun ω ↦ (monotoneLimitProcess F Z 0 ω).1) μ := by
  have hFo1 := condExp_lpNorm_pastFiltration_le_of_zero hF_meas hZ hZ_meas hp hFo
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hstep : ∀ (n m : ℕ), m ≤ n →
      Integrable (fun ω ↦ lpNorm p (negIter F Z (-(n : ℤ)) (-(n : ℤ) + (m : ℤ)) 0 ω).1) μ ∧
        ∫ ω, lpNorm p (negIter F Z (-(n : ℤ)) (-(n : ℤ) + (m : ℤ)) 0 ω).1 ∂μ ≤ K / (1 - ρ) := by
    intro n m hmn; induction m with
    | zero =>
      simp only [Nat.cast_zero, add_zero, negIter_self, NonnegOrthant.val_zero, lpNorm_zero hp]
      exact ⟨integrable_const 0, by simp [div_nonneg hK h1ρ.le]⟩
    | succ m ih =>
      obtain ⟨hint_m, hle_m⟩ := ih (by omega)
      let t : ℤ := -(n : ℤ) + (m : ℤ)
      have hrec : ∀ ω, negIter F Z (-(n : ℤ)) (-(n : ℤ) + ((m + 1 : ℕ) : ℤ)) 0 ω =
          F (negIter F Z (-(n : ℤ)) t 0 ω) (Z (t + 1) ω) := fun ω ↦ by
        rw [show -(n : ℤ) + ((m + 1 : ℕ) : ℤ) = t + 1 by omega,
          negIter_succ_of_le F Z (by omega : -(n : ℤ) ≤ t) 0 ω]
      obtain ⟨hint_succ, hle_succ⟩ := integral_lpNorm_comp_le_of_condExp_le
        (pastFiltration_le hZ_meas t) hF_meas hF_mono (hZ_meas (t + 1))
        (measurable_pastFiltration_negIter hF_meas Z (-(n : ℤ)) t 0) hp hρ₀ hK hint_m (hFo1 t)
      simp_rw [← hrec] at hint_succ hle_succ
      refine ⟨hint_succ, hle_succ.trans ?_⟩
      calc ρ * ∫ ω, lpNorm p (negIter F Z (-(n : ℤ)) t 0 ω).1 ∂μ + K
          ≤ ρ * (K / (1 - ρ)) + K := by gcongr
        _ = K / (1 - ρ) := by field_simp [h1ρ.ne']; ring
  have hn_bound : ∀ n : ℕ,
      Integrable (fun ω ↦ lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1) μ ∧
        ∫ ω, lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1 ∂μ ≤ K / (1 - ρ) :=
    fun n ↦ by simpa using hstep n n le_rfl
  obtain ⟨hstat, htend, hint_V_lp, hle_V, hint_V_val⟩ :=
    monotoneLimitProcess_properties_of_bdd_integral hF_meas hF_mono hZ hZ_meas hp
      (div_nonneg hK h1ρ.le) (fun n ↦ (hn_bound n).1) (fun n ↦ (hn_bound n).2)
  exact ⟨by simpa using (hFo1 (-1) 0).1, hn_bound, hstat, by simpa using htend 0,
    hint_V_lp, hle_V, hint_V_val⟩

end FosterLyapunovBoundedLimit

section CounterexampleProp2

/-- Saturation map $F(x, b) = \min(x, 1)$ on `NonnegOrthant 1` serving as the genuine-carrier
counterexample to unamended `Proposition 2`. -/
noncomputable def prop2CounterexampleMap (x : NonnegOrthant 1) (_ : Bool) : NonnegOrthant 1 :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ min (x.1 0) 1), fun _ ↦ le_min (x.2 0) zero_le_one⟩

/-- Definitional expansion of `prop2CounterexampleMap`. -/
lemma prop2CounterexampleMap_def (x : NonnegOrthant 1) (b : Bool) :
    prop2CounterexampleMap x b =
      ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ min (x.1 0) 1), fun _ ↦ le_min (x.2 0) zero_le_one⟩ := by
  rfl

@[simp, grind =] lemma prop2CounterexampleMap_apply (x : NonnegOrthant 1) (b : Bool) :
    (prop2CounterexampleMap x b).1 0 = min (x.1 0) 1 := by rfl

/-- Counterexample to unamended `Proposition 2` (`README.md#formalization-notes`): on `(ℤ → Bool)`
with i.i.d. fair
coin flips, `prop2CounterexampleMap` satisfies all unamended hypotheses of `Proposition 2`
($p = 1$, $\rho = 1/2$, $K = 2$), yet neither `IsStronglyStable` nor `SatisfiesSLLNMap` holds. -/
theorem not_isStronglyStable_unamended_prop2 :
    let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
    let Z : ℤ → (ℤ → Bool) → Bool := fun i ω ↦ ω i
    IsProbabilityMeasure μ ∧
      IsTwoSidedErgodicProcess Z μ ∧
      (∀ i : ℤ, Measurable (Z i)) ∧
      Measurable (Function.uncurry prop2CounterexampleMap) ∧
      (∀ b : Bool, Continuous fun x ↦ prop2CounterexampleMap x b) ∧
      (∀ b : Bool, Monotone fun x ↦ prop2CounterexampleMap x b) ∧
      (∀ t : ℤ, ∀ x : NonnegOrthant 1,
        Integrable (fun ω ↦ lpNorm 1 (prop2CounterexampleMap x (Z (t + 1) ω)).1) μ ∧
        μ[fun ω ↦ lpNorm 1 (prop2CounterexampleMap x (Z (t + 1) ω)).1 | pastFiltration Z t]
          ≤ᵐ[μ] fun _ ↦ (1 / 2 : ℝ) * lpNorm 1 x.1 + 2) ∧
      Integrable (fun ω ↦ lpNorm 1 (prop2CounterexampleMap 0 (Z 0 ω)).1) μ ∧
      ¬ IsStronglyStable prop2CounterexampleMap Z μ ∧
      ¬ SatisfiesSLLNMap Subtype.val prop2CounterexampleMap Z μ := by
  intro μ Z
  have hZ_erg : IsTwoSidedErgodicProcess Z μ := isTwoSidedErgodicProcess_coinFlip
  have hZ_meas : ∀ i : ℤ, Measurable (Z i) := fun i ↦ measurable_pi_apply i
  have hF_cont_u : Continuous (Function.uncurry prop2CounterexampleMap) := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ ?_)
    exact (((PiLp.continuous_apply 2 _ 0).comp
      (NonnegOrthant.continuous_val 1)).comp continuous_fst).min continuous_const
  have hF_meas : Measurable (Function.uncurry prop2CounterexampleMap) := hF_cont_u.measurable
  have hF_cont : ∀ b : Bool, Continuous fun x ↦ prop2CounterexampleMap x b := fun b ↦
    hF_cont_u.comp (continuous_id.prodMk (continuous_const (y := b)))
  have hF_mono : ∀ b : Bool, Monotone fun x ↦ prop2CounterexampleMap x b := by
    intro b x y hxy; rw [NonnegOrthant.le_iff]; intro i
    rw [Subsingleton.elim i 0, prop2CounterexampleMap_apply, prop2CounterexampleMap_apply]
    exact min_le_min_right 1 (NonnegOrthant.le_iff.mp hxy 0)
  have hlp_const : ∀ (x : NonnegOrthant 1) (b : Bool),
      lpNorm 1 (prop2CounterexampleMap x b).1 = min (x.1 0) 1 := fun x b ↦ by
    rw [lpNorm_one, Fin.sum_univ_one, prop2CounterexampleMap_apply,
      abs_of_nonneg (le_min (x.2 0) zero_le_one)]
  have hFo1 : ∀ t : ℤ, ∀ x : NonnegOrthant 1,
      Integrable (fun ω ↦ lpNorm 1 (prop2CounterexampleMap x (Z (t + 1) ω)).1) μ ∧
      μ[fun ω ↦ lpNorm 1 (prop2CounterexampleMap x (Z (t + 1) ω)).1 | pastFiltration Z t]
        ≤ᵐ[μ] fun _ ↦ (1 / 2 : ℝ) * lpNorm 1 x.1 + 2 := by
    intro t x
    simp_rw [hlp_const]
    refine ⟨integrable_const _, ?_⟩
    rw [condExp_const (pastFiltration_le hZ_meas t)]
    exact Eventually.of_forall fun _ ↦ by
      linarith [min_le_right (x.1 0) 1, lpNorm_nonneg (p := 1) le_rfl x.1]
  have hF0 : Integrable (fun ω ↦ lpNorm 1 (prop2CounterexampleMap 0 (Z 0 ω)).1) μ := by
    simp_rw [hlp_const]; exact integrable_const _
  have hnot_stab : ¬ IsStronglyStable prop2CounterexampleMap Z μ := by
    rw [isStronglyStable_iff]; rintro ⟨VStar, _, hconv⟩
    let v₀ : NonnegOrthant 1 := 0
    let v₁ : NonnegOrthant 1 := constOrthant 1 1 zero_le_one
    have hfix : ∀ (v : NonnegOrthant 1), v.1 0 ≤ 1 →
        ∀ (n : ℕ) (ω : ℤ → Bool), forwardIter prop2CounterexampleMap Z v n ω = v := by
      intro v hv n ω; induction n with
      | zero => simp
      | succ n ih =>
        rw [forwardIter_succ, ih]; ext i; rw [Subsingleton.elim i 0]
        simpa [prop2CounterexampleMap_apply] using hv
    have hae := (hconv (fun _ ↦ v₀) measurable_const).and (hconv (fun _ ↦ v₁) measurable_const)
    obtain ⟨ω, hω₀, hω₁⟩ := hae.exists
    have hω₀' : Tendsto (fun n : ℕ ↦ dist v₀ (forwardIterRand prop2CounterexampleMap Z VStar n ω))
        atTop (𝓝 0) := hω₀.congr fun n ↦ by rw [forwardIterRand_def, hfix v₀ (by simp [v₀])]
    have hω₁' : Tendsto (fun n : ℕ ↦ dist v₁ (forwardIterRand prop2CounterexampleMap Z VStar n ω))
        atTop (𝓝 0) := hω₁.congr fun n ↦ by rw [forwardIterRand_def, hfix v₁ (by simp [v₁])]
    have hdist_le : dist v₀ v₁ ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hω₀'.add hω₁') fun n ↦
        dist_triangle_right v₀ v₁ (forwardIterRand prop2CounterexampleMap Z VStar n ω)
    have hdist_one : (1 : ℝ) ≤ dist v₀ v₁ := by
      simpa [NonnegOrthant.dist_eq, dist_eq_norm, v₀, v₁, constOrthant_apply] using
        PiLp.norm_apply_le (v₀.1 - v₁.1) 0
    linarith
  exact ⟨inferInstance, hZ_erg, hZ_meas, hF_meas, hF_cont, hF_mono, hFo1, hF0,
    hnot_stab, fun hslln ↦ hnot_stab hslln.isStronglyStable⟩

end CounterexampleProp2

section RepairedProp2

private noncomputable def truncFloorIdx {d : ℕ} (k : ℕ) (x : NonnegOrthant d) :
    Fin d → Fin (k * 2 ^ k + 1) :=
  fun j ↦ ⟨min (Nat.floor ((2 : ℝ) ^ k * x.1 j)) (k * 2 ^ k),
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private noncomputable def truncFloorPt (d k : ℕ) (u : Fin d → Fin (k * 2 ^ k + 1)) :
    NonnegOrthant d :=
  ⟨WithLp.toLp 2 (fun j : Fin d ↦ ((u j : ℕ) : ℝ) / (2 : ℝ) ^ k), fun _ ↦ by positivity⟩

private noncomputable def truncFloorMap {d : ℕ} (k : ℕ) (x : NonnegOrthant d) :
    NonnegOrthant d :=
  truncFloorPt d k (truncFloorIdx k x)

private lemma measurable_natFloor : Measurable (Nat.floor : ℝ → ℕ) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hle : ∀ r : ℕ, {t : ℝ | Nat.floor t ≤ r} = Set.Iio ((r : ℝ) + 1) := fun r ↦ by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    by_cases ht : 0 ≤ t
    · rw [← Nat.lt_succ_iff, Nat.floor_lt ht]; push_cast; rfl
    · push Not at ht
      exact ⟨fun _ ↦ ht.trans (by positivity), fun _ ↦ by simp [Nat.floor_of_nonpos ht.le]⟩
  cases m with
  | zero => rw [show Nat.floor ⁻¹' ({0} : Set ℕ) = {t : ℝ | Nat.floor t ≤ 0} by ext t; simp,
      hle 0]; exact measurableSet_Iio
  | succ m =>
    have hm : Nat.floor ⁻¹' ({m + 1} : Set ℕ) =
        {t : ℝ | Nat.floor t ≤ m + 1} \ {t : ℝ | Nat.floor t ≤ m} := by
      ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      omega
    rw [hm, hle (m + 1), hle m]; exact measurableSet_Iio.diff measurableSet_Iio

private lemma measurable_truncFloorIdx {d : ℕ} (k : ℕ) :
    Measurable (truncFloorIdx (d := d) k) :=
  Measurable.of_eval fun j ↦ (Measurable.of_discrete (f := fun n : ℕ ↦
    (⟨min n (k * 2 ^ k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
      Fin (k * 2 ^ k + 1)))).comp (measurable_natFloor.comp (continuous_const.mul
        ((PiLp.continuous_apply 2 _ j).comp (NonnegOrthant.continuous_val d))).measurable)

private lemma monotone_truncFloorMap {d : ℕ} (k : ℕ) :
    Monotone (truncFloorMap (d := d) k) := by
  intro x y hxy; rw [NonnegOrthant.le_iff]; intro j
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmin : min (Nat.floor ((2 : ℝ) ^ k * x.1 j)) (k * 2 ^ k) ≤
      min (Nat.floor ((2 : ℝ) ^ k * y.1 j)) (k * 2 ^ k) := min_le_min_right _
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (NonnegOrthant.le_iff.mp hxy j) h2k.le))
  change ((min (Nat.floor ((2 : ℝ) ^ k * x.1 j)) (k * 2 ^ k) : ℕ) : ℝ) / (2 : ℝ) ^ k ≤
    ((min (Nat.floor ((2 : ℝ) ^ k * y.1 j)) (k * 2 ^ k) : ℕ) : ℝ) / (2 : ℝ) ^ k
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hmin) h2k.le

private lemma truncFloorMap_apply_eq_min {d : ℕ} (k : ℕ) (x : NonnegOrthant d) (j : Fin d) :
    (truncFloorMap k x).1 j =
      min ((Nat.floor ((2 : ℝ) ^ k * x.1 j) : ℝ) / (2 : ℝ) ^ k) (k : ℝ) := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let m : ℕ := Nat.floor ((2 : ℝ) ^ k * x.1 j)
  change ((min m (k * 2 ^ k) : ℕ) : ℝ) / (2 : ℝ) ^ k = min ((m : ℝ) / (2 : ℝ) ^ k) (k : ℝ)
  rw [Nat.cast_min, ← min_div_div_right h2k.le]
  congr 1; push_cast; exact mul_div_cancel_right₀ (k : ℝ) h2k.ne'

private lemma tendsto_truncFloorMap {d : ℕ} (x : NonnegOrthant d) :
    Tendsto (fun k : ℕ ↦ truncFloorMap k x) atTop (𝓝 x) := by
  refine tendsto_subtype_rng.mpr ((PiLp.continuous_toLp 2 _).tendsto _ |>.comp
    (tendsto_pi_nhds.mpr fun j ↦ ?_))
  have hev_lo : ∀ᶠ k : ℕ in atTop, x.1 j - ((2 : ℝ) ^ k)⁻¹ ≤ (truncFloorMap k x).1 j := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (x.1 j))] with k hk
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hx_le_k : x.1 j ≤ (k : ℝ) := (Nat.le_ceil (x.1 j)).trans (by exact_mod_cast hk)
    rw [truncFloorMap_apply_eq_min, le_min_iff]
    refine ⟨?_, by linarith [inv_nonneg.mpr h2k.le]⟩
    rw [le_div_iff₀ h2k, sub_mul, inv_mul_cancel₀ h2k.ne', mul_comm]
    exact (Nat.sub_one_lt_floor ((2 : ℝ) ^ k * x.1 j)).le
  have hev_hi : ∀ k : ℕ, (truncFloorMap k x).1 j ≤ x.1 j := fun k ↦ by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [truncFloorMap_apply_eq_min]
    exact (min_le_left _ _).trans ((div_le_iff₀ h2k).mpr
      ((Nat.floor_le (mul_nonneg h2k.le (x.2 j))).trans_eq (mul_comm _ _)))
  have h0 : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub h0)
    tendsto_const_nhds hev_lo (Eventually.of_forall hev_hi)

private lemma lpNorm_truncFloorMap_sub_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (k : ℕ)
    {x x' : NonnegOrthant d} (hxx' : x ≤ x') :
    lpNorm p ((truncFloorMap k x').1 - (truncFloorMap k x).1) ≤
      lpNorm p (x'.1 - x.1) + lpNorm p (constOrthant d 1 zero_le_one).1 := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hnn : ∀ j : Fin d, 0 ≤ ((truncFloorMap k x').1 - (truncFloorMap k x).1) j := fun j ↦
    sub_nonneg.mpr (NonnegOrthant.le_iff.mp (monotone_truncFloorMap k hxx') j)
  have hcoord : ∀ j : Fin d, ((truncFloorMap k x').1 - (truncFloorMap k x).1) j ≤
      ((x'.1 - x.1) + (constOrthant d 1 zero_le_one).1) j := fun j ↦ by
    change (truncFloorMap k x').1 j - (truncFloorMap k x).1 j ≤ (x'.1 j - x.1 j) + 1
    rw [truncFloorMap_apply_eq_min, truncFloorMap_apply_eq_min]
    set u : ℝ := (Nat.floor ((2 : ℝ) ^ k * x.1 j) : ℝ) / (2 : ℝ) ^ k
    set v : ℝ := (Nat.floor ((2 : ℝ) ^ k * x'.1 j) : ℝ) / (2 : ℝ) ^ k
    have hfl : Nat.floor ((2 : ℝ) ^ k * x.1 j) ≤ Nat.floor ((2 : ℝ) ^ k * x'.1 j) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (NonnegOrthant.le_iff.mp hxx' j) h2k.le)
    have huv : u ≤ v := div_le_div_of_nonneg_right (by exact_mod_cast hfl) h2k.le
    have hmin_sub : min v (k : ℝ) - min u (k : ℝ) ≤ v - u := by
      cases le_total v (k : ℝ) with
      | inl hv => rw [min_eq_left hv, min_eq_left (huv.trans hv)]
      | inr hv =>
        rw [min_eq_right hv]
        cases le_total u (k : ℝ) with
        | inl hu => rw [min_eq_left hu]; linarith
        | inr hu => rw [min_eq_right hu]; linarith
    have hv_le : v ≤ x'.1 j := (div_le_iff₀ h2k).mpr
      ((Nat.floor_le (mul_nonneg h2k.le (x'.2 j))).trans_eq (mul_comm _ _))
    have hu_ge : x.1 j - ((2 : ℝ) ^ k)⁻¹ ≤ u := by
      rw [le_div_iff₀ h2k, sub_mul, inv_mul_cancel₀ h2k.ne', mul_comm]
      exact (Nat.sub_one_lt_floor ((2 : ℝ) ^ k * x.1 j)).le
    have hinv_le : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  exact (lpNorm_mono_of_nonneg (zero_lt_one.trans_le hp) hnn hcoord).trans (lpNorm_add_le hp _ _)

private theorem integral_lpNorm_diff_comp_le_of_condExp_le {Ω α : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {d : ℕ} {F : NonnegOrthant d → α → NonnegOrthant d}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z, Continuous fun x ↦ F x z) {W : Ω → α} (hW : Measurable W)
    {X X' : Ω → NonnegOrthant d} (hX_meas : Measurable[m] X) (hX'_meas : Measurable[m] X')
    (hXX' : ∀ ω, X ω ≤ X' ω) {p ρ : ℝ} (hp : 1 ≤ p) (hρ : 0 ≤ ρ)
    (hDiff_int : Integrable (fun ω ↦ lpNorm p ((X' ω).1 - (X ω).1)) μ)
    (hContract : ∀ x x' : NonnegOrthant d, x ≤ x' →
      Integrable (fun ω ↦ lpNorm p ((F x' (W ω)).1 - (F x (W ω)).1)) μ ∧
      μ[fun ω ↦ lpNorm p ((F x' (W ω)).1 - (F x (W ω)).1) | m] ≤ᵐ[μ]
        fun _ ↦ ρ * lpNorm p (x'.1 - x.1)) :
    Integrable (fun ω ↦ lpNorm p ((F (X' ω) (W ω)).1 - (F (X ω) (W ω)).1)) μ ∧
      ∫ ω, lpNorm p ((F (X' ω) (W ω)).1 - (F (X ω) (W ω)).1) ∂μ ≤
        ρ * ∫ ω, lpNorm p ((X' ω).1 - (X ω).1) ∂μ := by
  have hX_amb : Measurable X := hX_meas.mono hm le_rfl
  have hX'_amb : Measurable X' := hX'_meas.mono hm le_rfl
  have hdiff_Fe_meas :
      Measurable (fun ω ↦ ENNReal.ofReal (lpNorm p ((F (X' ω) (W ω)).1 - (F (X ω) (W ω)).1))) :=
    ENNReal.measurable_ofReal.comp (measurable_lpNorm_sub hp
      (hF_meas.comp (hX'_amb.prodMk hW)) (hF_meas.comp (hX_amb.prodMk hW)))
  have htrunc_meas : ∀ k : ℕ, Measurable (truncFloorMap (d := d) k) := fun k ↦
    (Measurable.of_discrete (f := truncFloorPt d k)).comp (measurable_truncFloorIdx k)
  have hlevel : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal (lpNorm p
        ((F (truncFloorMap k (X' ω)) (W ω)).1 - (F (truncFloorMap k (X ω)) (W ω)).1)) ∂μ ≤
      ENNReal.ofReal (ρ * ∫ ω,
        lpNorm p ((truncFloorMap k (X' ω)).1 - (truncFloorMap k (X ω)).1) ∂μ) := fun k ↦ by
    let idx : Ω → (Fin d → Fin (k * 2 ^ k + 1)) × (Fin d → Fin (k * 2 ^ k + 1)) :=
      fun ω ↦ (truncFloorIdx k (X ω), truncFloorIdx k (X' ω))
    have hidx_m : Measurable[m] idx :=
      (@Measurable.comp _ _ _ m _ _ (truncFloorIdx k) X
        (measurable_truncFloorIdx k) hX_meas).prodMk
        (@Measurable.comp _ _ _ m _ _ (truncFloorIdx k) X'
          (measurable_truncFloorIdx k) hX'_meas)
    have hdom_k : Integrable (fun ω ↦
        lpNorm p ((truncFloorMap k (X' ω)).1 - (truncFloorMap k (X ω)).1)) μ :=
      Integrable.mono'
        (hDiff_int.add (integrable_const (lpNorm p (constOrthant d 1 zero_le_one).1)))
        (measurable_lpNorm_sub hp ((htrunc_meas k).comp hX'_amb)
          ((htrunc_meas k).comp hX_amb)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm_nonneg hp _)]
          exact lpNorm_truncFloorMap_sub_le hp k (hXX' ω))
    rw [← integral_const_mul]
    refine lintegral_le_of_countable_partition_condExp hm hidx_m (hdom_k.const_mul ρ)
      (fun _ ↦ mul_nonneg hρ (lpNorm_nonneg hp _)) fun uv ⟨ω₀, hω₀⟩ ↦ ?_
    obtain ⟨hω₀1, hω₀2⟩ := Prod.ext_iff.mp hω₀
    change truncFloorIdx k (X ω₀) = uv.1 at hω₀1
    change truncFloorIdx k (X' ω₀) = uv.2 at hω₀2
    have huv_le : truncFloorPt d k uv.1 ≤ truncFloorPt d k uv.2 := by
      have hm₀ := monotone_truncFloorMap k (hXX' ω₀)
      dsimp [truncFloorMap] at hm₀; rwa [hω₀1, hω₀2] at hm₀
    refine ⟨fun ω ↦ lpNorm p
        ((F (truncFloorPt d k uv.2) (W ω)).1 - (F (truncFloorPt d k uv.1) (W ω)).1),
      ρ * lpNorm p ((truncFloorPt d k uv.2).1 - (truncFloorPt d k uv.1).1),
      measurable_lpNorm_sub hp (hF_meas.comp (measurable_const.prodMk hW))
        (hF_meas.comp (measurable_const.prodMk hW)),
      (hContract _ _ huv_le).1, fun _ ↦ lpNorm_nonneg hp _, fun ω hω ↦ ?_,
      (hContract _ _ huv_le).2⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hω
    change truncFloorIdx k (X ω) = uv.1 at h1
    change truncFloorIdx k (X' ω) = uv.2 at h2
    exact ⟨by dsimp [truncFloorMap]; rw [h1, h2], by dsimp [truncFloorMap]; rw [h1, h2]⟩
  have htend_rhs_int : Tendsto (fun k : ℕ ↦
      ∫ ω, lpNorm p ((truncFloorMap k (X' ω)).1 - (truncFloorMap k (X ω)).1) ∂μ) atTop
      (𝓝 (∫ ω, lpNorm p ((X' ω).1 - (X ω).1) ∂μ)) :=
    tendsto_integral_of_dominated_convergence
      (fun ω ↦ lpNorm p ((X' ω).1 - (X ω).1) + lpNorm p (constOrthant d 1 zero_le_one).1)
      (fun k ↦ (measurable_lpNorm_sub hp ((htrunc_meas k).comp hX'_amb)
        ((htrunc_meas k).comp hX_amb)).aestronglyMeasurable)
      (hDiff_int.add (integrable_const _))
      (fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm_nonneg hp _)]
        exact lpNorm_truncFloorMap_sub_le hp k (hXX' ω))
      (Eventually.of_forall fun ω ↦ (continuous_lpNorm hp).tendsto _ |>.comp
        (((NonnegOrthant.continuous_val d).tendsto _ |>.comp (tendsto_truncFloorMap (X' ω))).sub
          ((NonnegOrthant.continuous_val d).tendsto _ |>.comp (tendsto_truncFloorMap (X ω)))))
  have hlint_final : ∫⁻ ω, ENNReal.ofReal
      (lpNorm p ((F (X' ω) (W ω)).1 - (F (X ω) (W ω)).1)) ∂μ ≤
        ENNReal.ofReal (ρ * ∫ ω, lpNorm p ((X' ω).1 - (X ω).1) ∂μ) := by
    have hpt_lim : ∀ ω, ENNReal.ofReal (lpNorm p ((F (X' ω) (W ω)).1 - (F (X ω) (W ω)).1)) =
        liminf (fun k : ℕ ↦ ENNReal.ofReal (lpNorm p
          ((F (truncFloorMap k (X' ω)) (W ω)).1 - (F (truncFloorMap k (X ω)) (W ω)).1))) atTop :=
      fun ω ↦ (ENNReal.continuous_ofReal.tendsto _ |>.comp ((continuous_lpNorm hp).tendsto _ |>.comp
        (((NonnegOrthant.continuous_val d).tendsto _ |>.comp
          ((hF_cont (W ω)).tendsto _ |>.comp (tendsto_truncFloorMap (X' ω)))).sub
          ((NonnegOrthant.continuous_val d).tendsto _ |>.comp
            ((hF_cont (W ω)).tendsto _ |>.comp (tendsto_truncFloorMap (X ω))))))).liminf_eq.symm
    have hmeas_seq : ∀ k : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (lpNorm p
        ((F (truncFloorMap k (X' ω)) (W ω)).1 - (F (truncFloorMap k (X ω)) (W ω)).1))) := fun k ↦
      ENNReal.measurable_ofReal.comp (measurable_lpNorm_sub hp
        (hF_meas.comp (((htrunc_meas k).comp hX'_amb).prodMk hW))
        (hF_meas.comp (((htrunc_meas k).comp hX_amb).prodMk hW)))
    simp_rw [hpt_lim]
    refine (lintegral_liminf_le hmeas_seq).trans ?_
    have hrhs_tend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (ρ * ∫ ω,
        lpNorm p ((truncFloorMap k (X' ω)).1 - (truncFloorMap k (X ω)).1) ∂μ)) atTop
        (𝓝 (ENNReal.ofReal (ρ * ∫ ω, lpNorm p ((X' ω).1 - (X ω).1) ∂μ))) :=
      ENNReal.continuous_ofReal.tendsto _ |>.comp (htend_rhs_int.const_mul ρ)
    rw [← hrhs_tend.liminf_eq]; exact liminf_le_liminf (Eventually.of_forall hlevel)
  have hf_int : Integrable (fun ω ↦ lpNorm p ((F (X' ω) (W ω)).1 - (F (X ω) (W ω)).1)) μ :=
    (integrable_toReal_of_lintegral_ne_top hdiff_Fe_meas.aemeasurable
      (lt_of_le_of_lt hlint_final ENNReal.ofReal_lt_top).ne).congr
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_ofReal (lpNorm_nonneg hp _))
  refine ⟨hf_int, ?_⟩
  have hnn_rhs : 0 ≤ ρ * ∫ ω, lpNorm p ((X' ω).1 - (X ω).1) ∂μ :=
    mul_nonneg hρ (integral_nonneg fun _ ↦ lpNorm_nonneg hp _)
  rw [← ENNReal.ofReal_le_ofReal_iff hnn_rhs, ofReal_integral_eq_lintegral_ofReal hf_int
    (Eventually.of_forall fun _ ↦ lpNorm_nonneg hp _)]
  exact hlint_final

private theorem ae_tendsto_dist_forwardIterRand_of_pastFiltration_le {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {F : NonnegOrthant d → α → NonnegOrthant d} (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z, Continuous fun x ↦ F x z) (hF_mono : ∀ z, Monotone fun x ↦ F x z)
    {Z : ℤ → Ω → α} (hZ_meas : ∀ i : ℤ, Measurable (Z i)) {p ρ : ℝ}
    (hp : 1 ≤ p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hContractAll : ∀ t : ℤ, ∀ x x' : NonnegOrthant d, x ≤ x' →
      Integrable (fun ω ↦ lpNorm p ((F x' (Z (t + 1) ω)).1 - (F x (Z (t + 1) ω)).1)) μ ∧
      μ[fun ω ↦ lpNorm p ((F x' (Z (t + 1) ω)).1 - (F x (Z (t + 1) ω)).1) | pastFiltration Z t]
        ≤ᵐ[μ] fun _ ↦ ρ * lpNorm p (x'.1 - x.1))
    {X X' : Ω → NonnegOrthant d} (hX_meas : Measurable[pastFiltration Z 0] X)
    (hX'_meas : Measurable[pastFiltration Z 0] X') (hXX' : ∀ ω, X ω ≤ X' ω)
    (hDiff_int : Integrable (fun ω ↦ lpNorm p ((X' ω).1 - (X ω).1)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      dist (forwardIterRand F Z X' n ω) (forwardIterRand F Z X n ω)) atTop (𝓝 0) := by
  let C₀ : ℝ := ∫ ω, lpNorm p ((X' ω).1 - (X ω).1) ∂μ
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ lpNorm_nonneg hp _
  have hstep : ∀ n : ℕ,
      Integrable (fun ω ↦
        lpNorm p ((forwardIterRand F Z X' n ω).1 - (forwardIterRand F Z X n ω).1)) μ ∧
      ∫ ω, lpNorm p ((forwardIterRand F Z X' n ω).1 - (forwardIterRand F Z X n ω).1) ∂μ ≤
        ρ ^ n * C₀ := by
    intro n; induction n with
    | zero => simp only [forwardIterRand_zero, pow_zero, one_mul]; exact ⟨hDiff_int, le_rfl⟩
    | succ n ih =>
      have hXn_meas : Measurable[pastFiltration Z (n : ℤ)] (forwardIterRand F Z X n) := by
        have heq : forwardIterRand F Z X n = fun ω ↦ iterSteps F Z 0 n ω (X ω) :=
          funext fun ω ↦ (forwardIterRand_def F Z X n ω).trans (forwardIter_def F Z (X ω) n ω)
        rw [heq]; exact measurable_pastFiltration_iterSteps hF_meas Z (by omega) hX_meas
      have hX'n_meas : Measurable[pastFiltration Z (n : ℤ)] (forwardIterRand F Z X' n) := by
        have heq : forwardIterRand F Z X' n = fun ω ↦ iterSteps F Z 0 n ω (X' ω) :=
          funext fun ω ↦ (forwardIterRand_def F Z X' n ω).trans (forwardIter_def F Z (X' ω) n ω)
        rw [heq]; exact measurable_pastFiltration_iterSteps hF_meas Z (by omega) hX'_meas
      have hle_n : ∀ ω, forwardIterRand F Z X n ω ≤ forwardIterRand F Z X' n ω := fun ω ↦ by
        rw [forwardIterRand_def, forwardIterRand_def]
        exact monotone_forwardIter hF_mono Z n ω (hXX' ω)
      obtain ⟨hint_succ, hle_succ⟩ := integral_lpNorm_diff_comp_le_of_condExp_le
        (pastFiltration_le hZ_meas (n : ℤ)) hF_meas hF_cont (hZ_meas ((n : ℤ) + 1))
        hXn_meas hX'n_meas hle_n hp hρ₀ ih.1 (hContractAll (n : ℤ))
      simp_rw [← forwardIterRand_succ] at hint_succ hle_succ
      refine ⟨hint_succ, hle_succ.trans ?_⟩
      calc ρ * ∫ ω, lpNorm p ((forwardIterRand F Z X' n ω).1 - (forwardIterRand F Z X n ω).1) ∂μ
          ≤ ρ * (ρ ^ n * C₀) := by gcongr; exact ih.2
        _ = ρ ^ (n + 1) * C₀ := by rw [pow_succ', mul_assoc]
  have hg_meas : ∀ n : ℕ, Measurable (fun ω ↦
      lpNorm p ((forwardIterRand F Z X' n ω).1 - (forwardIterRand F Z X n ω).1)) := fun n ↦
    measurable_lpNorm_sub hp
      (measurable_forwardIterRand hF_meas hZ_meas
        (hX'_meas.mono (pastFiltration_le hZ_meas 0) le_rfl) n)
      (measurable_forwardIterRand hF_meas hZ_meas
        (hX_meas.mono (pastFiltration_le hZ_meas 0) le_rfl) n)
  have hae_sum := ae_summable_of_integral_le_summable hg_meas
    (fun _ _ ↦ lpNorm_nonneg hp _) (fun n ↦ (hstep n).1)
    (fun n ↦ mul_nonneg (pow_nonneg hρ₀ n) hC₀_nn)
    ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_right C₀) (fun n ↦ (hstep n).2)
  filter_upwards [hae_sum] with ω hsumm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hsumm.tendsto_atTop_zero.const_mul (Real.sqrt (d : ℝ)))
    (fun _ ↦ dist_nonneg) fun n ↦ ?_
  rw [NonnegOrthant.dist_eq, dist_eq_norm]; exact norm_le_sqrt_dim_mul_lpNorm hp _

/-- Sharp repaired `Proposition 2`: if `Z` is two-sided ergodic, `F` is
jointly measurable, continuous and coordinatewise monotone in its state argument,
`Integrable (fun ω ↦ lpNorm p (F 0 (Z 0 ω)).1) μ` (`\eqref{kezdoveges}`) holds, and `F` satisfies
conditional order-difference contraction $\mathbb{E}[|F(x', Z_1) - F(x, Z_1)|_p \mid
\mathcal{F}_0] \le \rho |x' - x|_p$ for all $x \le x'$ in `NonnegOrthant d` ($0 \le \rho < 1$,
with no uniform constant $K$ required), then `(F, Z)` is both strongly stable and satisfies the
strong law of large numbers. -/
theorem isStronglyStable_and_slln_of_monotone_contraction {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {F : NonnegOrthant d → α → NonnegOrthant d} (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z, Continuous fun x ↦ F x z) (hF_mono : ∀ z, Monotone fun x ↦ F x z)
    {Z : ℤ → Ω → α} (hZ : IsTwoSidedErgodicProcess Z μ) (hZ_meas : ∀ i : ℤ, Measurable (Z i))
    {p ρ : ℝ} (hp : 1 ≤ p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hF0 : Integrable (fun ω ↦ lpNorm p (F 0 (Z 0 ω)).1) μ)
    (hContract : ∀ x x' : NonnegOrthant d, x ≤ x' →
      Integrable (fun ω ↦ lpNorm p ((F x' (Z 1 ω)).1 - (F x (Z 1 ω)).1)) μ ∧
      μ[fun ω ↦ lpNorm p ((F x' (Z 1 ω)).1 - (F x (Z 1 ω)).1) | pastFiltration Z 0] ≤ᵐ[μ]
        fun _ ↦ ρ * lpNorm p (x'.1 - x.1)) :
    IsStronglyStable F Z μ ∧ SatisfiesSLLNMap Subtype.val F Z μ := by
  have hZ_stat := hZ.isTwoSidedStationaryProcess
  have hContractAll : ∀ t : ℤ, ∀ x x' : NonnegOrthant d, x ≤ x' →
      Integrable (fun ω ↦ lpNorm p ((F x' (Z (t + 1) ω)).1 - (F x (Z (t + 1) ω)).1)) μ ∧
      μ[fun ω ↦ lpNorm p ((F x' (Z (t + 1) ω)).1 - (F x (Z (t + 1) ω)).1) | pastFiltration Z t]
        ≤ᵐ[μ] fun _ ↦ ρ * lpNorm p (x'.1 - x.1) := fun t x x' hxx' ↦
    condExp_pastFiltration_le_of_zero hZ_stat hZ_meas
      (measurable_lpNorm_sub hp (hF_meas.comp (measurable_const.prodMk measurable_id))
        (hF_meas.comp (measurable_const.prodMk measurable_id)))
      (hContract x x' hxx').1 (hContract x x' hxx').2 t
  let C₀ : ℝ := ∫ ω, lpNorm p (F 0 (Z 0 ω)).1 ∂μ
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ lpNorm_nonneg hp _
  have hgap : ∀ k : ℕ,
      Integrable (fun ω ↦ lpNorm p
        ((negIter F Z (-(k : ℤ) - 1) 0 0 ω).1 - (negIter F Z (-(k : ℤ)) 0 0 ω).1)) μ ∧
      ∫ ω, lpNorm p
        ((negIter F Z (-(k : ℤ) - 1) 0 0 ω).1 - (negIter F Z (-(k : ℤ)) 0 0 ω).1) ∂μ ≤
        ρ ^ k * C₀ := fun k ↦ by
    have hm_step : ∀ m : ℕ, m ≤ k →
        Integrable (fun ω ↦ lpNorm p
          ((negIter F Z (-(k : ℤ) - 1) (-(k : ℤ) + (m : ℤ)) 0 ω).1 -
            (negIter F Z (-(k : ℤ)) (-(k : ℤ) + (m : ℤ)) 0 ω).1)) μ ∧
        ∫ ω, lpNorm p
          ((negIter F Z (-(k : ℤ) - 1) (-(k : ℤ) + (m : ℤ)) 0 ω).1 -
            (negIter F Z (-(k : ℤ)) (-(k : ℤ) + (m : ℤ)) 0 ω).1) ∂μ ≤ ρ ^ m * C₀ := by
      intro m hmk; induction m with
      | zero =>
        have h1 : ∀ ω, negIter F Z (-(k : ℤ) - 1) (-(k : ℤ) + (0 : ℕ)) 0 ω =
            F 0 (Z (-(k : ℤ)) ω) := fun ω ↦ by
          have hs := negIter_succ_of_le F Z (le_refl (-(k : ℤ) - 1)) 0 ω
          rw [negIter_self, show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at hs; simpa using hs
        have h2 : ∀ ω, negIter F Z (-(k : ℤ)) (-(k : ℤ) + (0 : ℕ)) 0 ω = 0 := fun ω ↦ by simp
        simp_rw [h1, h2, NonnegOrthant.val_zero, sub_zero, pow_zero, one_mul]
        have hid := (hZ_stat.identDistrib_coord (-(k : ℤ)) 0).comp (measurable_lpNorm_val hp
          (hF_meas.comp ((measurable_const (a := (0 : NonnegOrthant d))).prodMk measurable_id)))
        exact ⟨hid.integrable_iff.mpr hF0, le_of_eq hid.integral_eq⟩
      | succ m ih =>
        obtain ⟨hint_m, hle_m⟩ := ih (by omega)
        let t : ℤ := -(k : ℤ) + (m : ℤ)
        have hle_pt : ∀ ω, negIter F Z (-(k : ℤ)) t 0 ω ≤
            negIter F Z (-(k : ℤ) - 1) t 0 ω := fun ω ↦ by
          rw [negIter_step_left F Z (by omega : -(k : ℤ) ≤ t) 0 ω]
          exact monotone_negIter hF_mono Z (-(k : ℤ)) t ω (NonnegOrthant.zero_le _)
        obtain ⟨hint_s, hle_s⟩ := integral_lpNorm_diff_comp_le_of_condExp_le
          (pastFiltration_le hZ_meas t) hF_meas hF_cont (hZ_meas (t + 1))
          (measurable_pastFiltration_negIter hF_meas Z (-(k : ℤ)) t 0)
          (measurable_pastFiltration_negIter hF_meas Z (-(k : ℤ) - 1) t 0)
          hle_pt hp hρ₀ hint_m (hContractAll t)
        have hr1 : ∀ ω, negIter F Z (-(k : ℤ) - 1) (-(k : ℤ) + ((m + 1 : ℕ) : ℤ)) 0 ω =
            F (negIter F Z (-(k : ℤ) - 1) t 0 ω) (Z (t + 1) ω) := fun ω ↦ by
          rw [show -(k : ℤ) + ((m + 1 : ℕ) : ℤ) = t + 1 by omega,
            negIter_succ_of_le F Z (by omega : -(k : ℤ) - 1 ≤ t) 0 ω]
        have hr2 : ∀ ω, negIter F Z (-(k : ℤ)) (-(k : ℤ) + ((m + 1 : ℕ) : ℤ)) 0 ω =
            F (negIter F Z (-(k : ℤ)) t 0 ω) (Z (t + 1) ω) := fun ω ↦ by
          rw [show -(k : ℤ) + ((m + 1 : ℕ) : ℤ) = t + 1 by omega,
            negIter_succ_of_le F Z (by omega : -(k : ℤ) ≤ t) 0 ω]
        simp_rw [← hr1, ← hr2] at hint_s hle_s
        refine ⟨hint_s, hle_s.trans ?_⟩
        calc ρ * ∫ ω, lpNorm p
              ((negIter F Z (-(k : ℤ) - 1) t 0 ω).1 - (negIter F Z (-(k : ℤ)) t 0 ω).1) ∂μ
            ≤ ρ * (ρ ^ m * C₀) := by gcongr
          _ = ρ ^ (m + 1) * C₀ := by rw [pow_succ', mul_assoc]
    simpa using hm_step k le_rfl
  have htel := telescoping_negIter_bound hF_meas hZ_meas hp hgap
  have hn_bound : ∀ n : ℕ, ∫ ω, lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1 ∂μ ≤ C₀ / (1 - ρ) :=
    fun n ↦ (htel n).2.trans <| by
      rw [← Finset.sum_mul, div_eq_mul_inv, mul_comm C₀]
      exact mul_le_mul_of_nonneg_right (geom_sum_le_inv_one_sub hρ₀ hρ₁ n) hC₀_nn
  refine monotone_sandwich_stability_of_bounds hF_meas hF_cont hF_mono hZ hZ_meas hp
    (div_nonneg hC₀_nn (sub_pos.mpr hρ₁).le) (fun n ↦ (htel n).1) hn_bound
    fun VStar hVStar_m0 hint_V_lp ↦ ⟨?_, fun m ↦ ?_⟩
  · simpa [dist_comm] using ae_tendsto_dist_forwardIterRand_of_pastFiltration_le hF_meas hF_cont
      hF_mono hZ_meas hp hρ₀ hρ₁ hContractAll (@measurable_const _ _ _ (pastFiltration Z 0) 0)
      hVStar_m0 (fun _ ↦ NonnegOrthant.zero_le _) (by simpa using hint_V_lp)
  · let addC : NonnegOrthant d → NonnegOrthant d :=
      fun v ↦ v + constOrthant d m (Nat.cast_nonneg m)
    have haddC : Continuous addC :=
      Continuous.subtype_mk ((NonnegOrthant.continuous_val d).add continuous_const) _
    have hm_meas : Measurable[pastFiltration Z 0] (fun ω' ↦ addC (VStar ω')) :=
      @Measurable.comp _ _ _ (pastFiltration Z 0) _ _ addC VStar haddC.measurable hVStar_m0
    have hm_int : Integrable (fun ω ↦ lpNorm p ((addC (VStar ω)).1 - (VStar ω).1)) μ := by
      simp only [addC, NonnegOrthant.val_add, add_sub_cancel_left]; exact integrable_const _
    exact ae_tendsto_dist_forwardIterRand_of_pastFiltration_le hF_meas hF_cont hF_mono hZ_meas
      hp hρ₀ hρ₁ hContractAll hVStar_m0 hm_meas (fun ω ↦ by
        rw [NonnegOrthant.le_iff]; intro j; dsimp [addC]; simp [Nat.cast_nonneg m]) hm_int

/-- Coupled 2-dimensional random monotone iteration on `NonnegOrthant 2` witnessing joint
non-vacuity of all hypotheses of `isStronglyStable_and_slln_of_monotone_contraction`. -/
noncomputable def monotoneWitnessMap2D (x : NonnegOrthant 2) (b : Bool) : NonnegOrthant 2 :=
  ⟨WithLp.toLp 2 (fun i : Fin 2 ↦
    (1 / 4 : ℝ) * (x.1 0 + x.1 1) +
      if i = 0 then (if b then 1 else 0) else (if b then 0 else 1)),
    fun i ↦ by
      have h0 := x.2 0; have h1 := x.2 1
      fin_cases i <;> cases b <;> dsimp <;> linarith⟩

/-- Definitional expansion of `monotoneWitnessMap2D`. -/
lemma monotoneWitnessMap2D_def (x : NonnegOrthant 2) (b : Bool) :
    monotoneWitnessMap2D x b =
      ⟨WithLp.toLp 2 (fun i : Fin 2 ↦
        (1 / 4 : ℝ) * (x.1 0 + x.1 1) +
          if i = 0 then (if b then 1 else 0) else (if b then 0 else 1)),
        fun i ↦ by
          have h0 := x.2 0; have h1 := x.2 1
          fin_cases i <;> cases b <;> dsimp <;> linarith⟩ := by rfl

/-- Joint non-vacuity witness on `NonnegOrthant 2` for
`isStronglyStable_and_slln_of_monotone_contraction`. -/
theorem exists_nonvacuous_monotone_contraction_dim2 :
    let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
    let Z : ℤ → (ℤ → Bool) → Bool := fun i ω ↦ ω i
    IsStronglyStable monotoneWitnessMap2D Z μ ∧
      SatisfiesSLLNMap Subtype.val monotoneWitnessMap2D Z μ := by
  intro μ Z
  have hZ : IsTwoSidedErgodicProcess Z μ := isTwoSidedErgodicProcess_coinFlip
  have hZ_meas : ∀ i : ℤ, Measurable (Z i) := fun i ↦ measurable_pi_apply i
  have hF_cont_u : Continuous (Function.uncurry monotoneWitnessMap2D) := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ (continuous_const.mul
        ((((PiLp.continuous_apply 2 _ 0).comp (NonnegOrthant.continuous_val 2)).add
          ((PiLp.continuous_apply 2 _ 1).comp (NonnegOrthant.continuous_val 2))).comp
          continuous_fst)).add ((continuous_of_discreteTopology (f := fun b : Bool ↦
            if i = 0 then (if b then (1 : ℝ) else 0) else (if b then 0 else 1))).comp
            continuous_snd))) _
  have hF_meas := hF_cont_u.measurable
  have hF_cont : ∀ b : Bool, Continuous fun x ↦ monotoneWitnessMap2D x b := fun b ↦
    hF_cont_u.comp (continuous_id.prodMk (continuous_const (y := b)))
  have hF_mono : ∀ b : Bool, Monotone fun x ↦ monotoneWitnessMap2D x b := by
    intro b x y hxy; rw [NonnegOrthant.le_iff]; intro i
    have h0 := NonnegOrthant.le_iff.mp hxy 0; have h1 := NonnegOrthant.le_iff.mp hxy 1
    change (1 / 4 : ℝ) * (x.1 0 + x.1 1) + _ ≤ (1 / 4 : ℝ) * (y.1 0 + y.1 1) + _; linarith
  have hF0 : Integrable (fun ω ↦ lpNorm 1 (monotoneWitnessMap2D 0 (Z 0 ω)).1) μ := by
    refine Integrable.of_bound (measurable_lpNorm_val le_rfl
      (hF_meas.comp (measurable_const.prodMk (hZ_meas 0)))).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm_nonneg le_rfl _), lpNorm_one, Fin.sum_univ_two]
    cases Z 0 ω <;> simp [monotoneWitnessMap2D_def]
  refine isStronglyStable_and_slln_of_monotone_contraction hF_meas hF_cont hF_mono hZ hZ_meas
    (p := 1) (ρ := 1 / 2) le_rfl (by norm_num) (by norm_num) hF0 fun x x' hxx' ↦ ?_
  have hdiff_eq : ∀ b : Bool, lpNorm 1 ((monotoneWitnessMap2D x' b).1 -
      (monotoneWitnessMap2D x b).1) = (1 / 2 : ℝ) * lpNorm 1 (x'.1 - x.1) := fun b ↦ by
    have h0 : 0 ≤ x'.1 0 - x.1 0 := sub_nonneg.mpr (NonnegOrthant.le_iff.mp hxx' 0)
    have h1 : 0 ≤ x'.1 1 - x.1 1 := sub_nonneg.mpr (NonnegOrthant.le_iff.mp hxx' 1)
    rw [lpNorm_one, lpNorm_one, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, abs_of_nonneg h0, abs_of_nonneg h1]
    have hc0 : (monotoneWitnessMap2D x' b).1 0 - (monotoneWitnessMap2D x b).1 0 =
        (1 / 4 : ℝ) * ((x'.1 0 - x.1 0) + (x'.1 1 - x.1 1)) := by
      simp [monotoneWitnessMap2D_def]; ring
    have hc1 : (monotoneWitnessMap2D x' b).1 1 - (monotoneWitnessMap2D x b).1 1 =
        (1 / 4 : ℝ) * ((x'.1 0 - x.1 0) + (x'.1 1 - x.1 1)) := by
      simp [monotoneWitnessMap2D_def]; ring
    rw [hc0, hc1, abs_of_nonneg (by positivity)]; ring
  simp_rw [hdiff_eq]
  exact ⟨integrable_const _, by rw [condExp_const (pastFiltration_le hZ_meas 0)]⟩

end RepairedProp2

end Papers.arxiv_2304_04657
