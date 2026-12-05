module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_00660.BanachFieldSpace
public import Papers.arxiv_2309_00660.MemorylessModel
public import Papers.arxiv_2309_00660.MemoryModel
public import Papers.arxiv_2309_00660.MemoryOperators
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Invariance of the Admissible Set $S$ Under the Memory Operator $\mathcal{T}$

Formalization in Lean 4 (under standard Lean axioms) of Property 4.1, Property 4.2, and the
invariance $\mathcal{T}(S) \subseteq S$ in Appendix Subsection "Existence and uniqueness of
solutions II" of Roberto Beneduci and Giovanni Mascali, *Forest fire spreading: a nonlinear
stochastic model continuous in space and time* (`arXiv:2309.00660v1`).

## Main declarations

* `Papers.arxiv_2309_00660.memoryOperatorTG_antitoneOn_and_bounds`,
  `Papers.arxiv_2309_00660.memoryOperatorTF_bounds`.
* `Papers.arxiv_2309_00660.continuousOn_fireSpreadingFlux`,
  `Papers.arxiv_2309_00660.measurable_fireSpreadingFlux`,
  `Papers.arxiv_2309_00660.measurable_uncurry_fireSpreadingFlux_max_zero`,
  `Papers.arxiv_2309_00660.intervalIntegrable_fireSpreadingFlux_of_admissible`,
  `Papers.arxiv_2309_00660.continuousOn_memoryOperatorRG_TG`,
  `Papers.arxiv_2309_00660.continuousOn_memoryOperatorRF_TF`,
  `Papers.arxiv_2309_00660.le_memoryCutoffTime_iff_forall_rat`,
  `Papers.arxiv_2309_00660.measurable_memoryOperatorRG_TG_RF_TF`.
* `Papers.arxiv_2309_00660.memoryOperatorT_mapsTo_memoryAdmissibleSet`.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Appendix Subsection "Existence and uniqueness of
  solutions II" (lines 1294–1303):
  - Property 4.1 (lines 1294–1297): `memoryOperatorTG_antitoneOn_and_bounds`.
  - Property 4.2 (lines 1298–1302): `memoryOperatorTF_bounds`.
  - Regularity and invariance $\mathcal{T}(S) \subseteq S$ (line 1303):
    `continuousOn_fireSpreadingFlux`, `measurable_fireSpreadingFlux`,
    `measurable_uncurry_fireSpreadingFlux_max_zero`,
    `intervalIntegrable_fireSpreadingFlux_of_admissible`,
    `continuousOn_memoryOperatorRG_TG`, `continuousOn_memoryOperatorRF_TF`,
    `le_memoryCutoffTime_iff_forall_rat`, `measurable_memoryOperatorRG_TG_RF_TF`,
    `memoryOperatorT_mapsTo_memoryAdmissibleSet`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set
open scoped Topology Interval

namespace Papers.arxiv_2309_00660

/-! ### 1. Monotonicity and Uniform Bounds for $R_G$, $R_F$, and $\mathcal{T}$ -/

section PropertiesAndInvariance

variable {X : Type*} [MeasurableSpace X]

private lemma monotoneOn_cumulativeIgnitedDensity_of_flux_nonneg {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {x : X}
    (ha_nn : ∀ tau ≥ 0, 0 ≤ fireSpreadingFlux μ psiG W psiF tau x)
    (hint : ∀ t ≥ 0, IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x)
      volume 0 t) :
    MonotoneOn (fun t ↦ cumulativeIgnitedDensity μ psiG W psiF t x) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rw [cumulativeIgnitedDensity_def, cumulativeIgnitedDensity_def]
  have hsub : uIcc t₁ t₂ ⊆ uIcc 0 t₂ := by
    rw [uIcc_of_le hle, uIcc_of_le ht₂]; exact Icc_subset_Icc ht₁ le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint t₁ ht₁)
    ((hint t₂ ht₂).mono_set hsub)]
  have hrem : 0 ≤ ∫ tau in t₁..t₂, fireSpreadingFlux μ psiG W psiF tau x :=
    intervalIntegral.integral_nonneg hle fun tau htau ↦ ha_nn tau (ht₁.trans htau.1)
  linarith

/-- Monotonicity and uniform bounds for $R_G$ and $\widetilde{\psi}^G$: for any $(\psi^F, \psi^G)$
with $0 \le \psi^G(0, \mathbf{x}) \le M(\mathbf{x}) \le \overline{M}$ and
$\tau \mapsto a(\tau, \mathbf{x}) \ge 0$ locally interval-integrable on $[0, \infty)$,
$t \mapsto \widetilde{\psi}^G(t, \mathbf{x})$ is nonincreasing on $[0, \infty)$,
$0 \le R_G(\psi^F, \psi^G)(t, \mathbf{x}) \le \psi^G(0, \mathbf{x})$, and
$0 \le \widetilde{\psi}^G(t, \mathbf{x}) \le \psi^G(0, \mathbf{x}) \le M(\mathbf{x}) \le
\overline{M}$. -/
theorem memoryOperatorTG_antitoneOn_and_bounds {μ : Measure X} {W : ℝ → X → X → ℝ}
    {M : X → ℝ} {psiF psiG : ℝ → X → ℝ} {M_bar : ℝ} {x : X}
    (hG0_nn : 0 ≤ psiG 0 x) (hG0_le : psiG 0 x ≤ M x) (hM_le : M x ≤ M_bar)
    (ha_nn : ∀ tau ≥ 0, 0 ≤ fireSpreadingFlux μ psiG W psiF tau x)
    (ha_int : ∀ s ≥ 0, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s) :
    AntitoneOn (fun t ↦ memoryOperatorTG μ W psiF psiG t x) (Ici 0) ∧
      (∀ t ≥ 0, 0 ≤ memoryOperatorRG μ W psiF psiG t x ∧
        memoryOperatorRG μ W psiF psiG t x ≤ psiG 0 x) ∧
      (∀ t ≥ 0, 0 ≤ memoryOperatorTG μ W psiF psiG t x ∧
        memoryOperatorTG μ W psiF psiG t x ≤ psiG 0 x ∧
        psiG 0 x ≤ M x ∧ M x ≤ M_bar) := by
  have hI_mono := monotoneOn_cumulativeIgnitedDensity_of_flux_nonneg ha_nn ha_int
  have hRG_bounds : ∀ t ≥ 0,
      0 ≤ memoryOperatorRG μ W psiF psiG t x ∧ memoryOperatorRG μ W psiF psiG t x ≤ psiG 0 x := by
    intro t ht
    rw [memoryOperatorRG_eq_min hG0_nn ha_nn ha_int ht]
    have hI_nn : 0 ≤ cumulativeIgnitedDensity μ psiG W psiF t x := by
      simpa using hI_mono self_mem_Ici ht ht
    exact ⟨le_min hI_nn hG0_nn, min_le_right _ _⟩
  refine ⟨fun t1 ht1 t2 ht2 hle ↦ ?_, hRG_bounds, fun t ht ↦ ?_⟩
  · dsimp only
    rw [memoryOperatorTG_def, memoryOperatorTG_def,
      memoryOperatorRG_eq_min hG0_nn ha_nn ha_int ht1,
      memoryOperatorRG_eq_min hG0_nn ha_nn ha_int ht2]
    linarith [min_le_min_right (psiG 0 x) (hI_mono ht1 ht2 hle)]
  · obtain ⟨hRG_nn, hRG_le⟩ := hRG_bounds t ht
    rw [memoryOperatorTG_def]
    exact ⟨by linarith, by linarith, hG0_le, hM_le⟩

/-- Comparison and uniform bounds for $R_F$ and $\widetilde{\psi}^F$: when $0 \le \pi(s) \le 1$,
$0 \le R_F(\psi^F, \psi^G)(t, \mathbf{x}) \le R_G(\psi^F, \psi^G)(t, \mathbf{x}) \le
\psi^G(0, \mathbf{x})$ and
$0 \le \widetilde{\psi}^F(t, \mathbf{x}) \le \psi^F(0, \mathbf{x}) +
R_G(\psi^F, \psi^G)(t, \mathbf{x}) \le M(\mathbf{x}) \le \overline{M}$. -/
theorem memoryOperatorTF_bounds {μ : Measure X} {W : ℝ → X → X → ℝ} {pi : ℝ → ℝ}
    {M : X → ℝ} {psiF psiG : ℝ → X → ℝ} {M_bar : ℝ} {x : X}
    (hF0_nn : 0 ≤ psiF 0 x) (hG0_nn : 0 ≤ psiG 0 x)
    (hinit_sum : psiF 0 x + psiG 0 x = M x) (hM_le : M x ≤ M_bar)
    (ha_nn : ∀ tau ≥ 0, 0 ≤ fireSpreadingFlux μ psiG W psiF tau x)
    (ha_int : ∀ s ≥ 0, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s)
    (hpi_cont : Continuous pi) (hpi_bounds : ∀ s ≥ 0, 0 ≤ pi s ∧ pi s ≤ 1) :
    (∀ t ≥ 0, 0 ≤ memoryOperatorRF μ W pi psiF psiG t x ∧
      memoryOperatorRF μ W pi psiF psiG t x ≤ memoryOperatorRG μ W psiF psiG t x ∧
      memoryOperatorRG μ W psiF psiG t x ≤ psiG 0 x) ∧
    (∀ t ≥ 0, 0 ≤ memoryOperatorTF μ W pi psiF psiG t x ∧
      memoryOperatorTF μ W pi psiF psiG t x ≤
        psiF 0 x + memoryOperatorRG μ W psiF psiG t x ∧
      psiF 0 x + memoryOperatorRG μ W psiF psiG t x ≤ M x ∧ M x ≤ M_bar) := by
  have hRG_bounds :=
    (memoryOperatorTG_antitoneOn_and_bounds hG0_nn (by linarith) hM_le ha_nn ha_int).2.1
  have hRF_bounds : ∀ t ≥ 0,
      0 ≤ memoryOperatorRF μ W pi psiF psiG t x ∧
        memoryOperatorRF μ W pi psiF psiG t x ≤ memoryOperatorRG μ W psiF psiG t x ∧
        memoryOperatorRG μ W psiF psiG t x ≤ psiG 0 x := by
    intro t ht
    have hRG_le := (hRG_bounds t ht).2
    rw [memoryOperatorRG_def] at hRG_le
    rw [memoryOperatorRF_def, memoryOperatorRG_def]
    have hRF_nn : 0 ≤ ∫ tau in (0 : ℝ)..t,
        fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau) *
          memoryCutoffIndicator μ psiG W psiF tau x :=
      intervalIntegral.integral_nonneg ht fun tau htau ↦
        mul_nonneg
          (mul_nonneg (ha_nn tau htau.1) (hpi_bounds (t - tau) (by linarith [htau.2])).1)
          (memoryCutoffIndicator_nonneg μ psiG W psiF tau x)
    have hpi_sub : Continuous (fun tau ↦ pi (t - tau)) :=
      hpi_cont.comp (continuous_const.sub continuous_id)
    have hapi_int := (ha_int t ht).mul_continuousOn hpi_sub.continuousOn
    have hRF_int := intervalIntegrable_mul_memoryCutoffIndicator hapi_int μ psiG W psiF x
    have hRG_int := intervalIntegrable_mul_memoryCutoffIndicator (ha_int t ht) μ psiG W psiF x
    have hRF_le_RG := intervalIntegral.integral_mono_on ht hRF_int hRG_int fun tau htau ↦
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (ha_nn tau htau.1)
          (hpi_bounds (t - tau) (by linarith [htau.2])).2)
        (memoryCutoffIndicator_nonneg μ psiG W psiF tau x)
    exact ⟨hRF_nn, hRF_le_RG, hRG_le⟩
  refine ⟨hRF_bounds, fun t ht ↦ ?_⟩
  obtain ⟨hRF_nn, hRF_le_RG, hRG_le⟩ := hRF_bounds t ht
  obtain ⟨hpi_nn, hpi_le⟩ := hpi_bounds t ht
  rw [memoryOperatorTF_def]
  have hF0_pi_nn : 0 ≤ psiF 0 x * pi t := mul_nonneg hF0_nn hpi_nn
  have hF0_pi_le : psiF 0 x * pi t ≤ psiF 0 x := mul_le_of_le_one_right hF0_nn hpi_le
  exact ⟨by linarith, by linarith, by linarith, hM_le⟩

/-- Supremum-form monotonicity and uniform bounds for $\widetilde{\psi}^G$ with
$\overline{M} = \sup_{\mathbf{y} \in X} M(\mathbf{y})$ under `BddAbove (Set.range M)`. -/
theorem memoryOperatorTG_antitoneOn_and_bounds_sSup {μ : Measure X} {W : ℝ → X → X → ℝ}
    {M : X → ℝ} {psiF psiG : ℝ → X → ℝ} {x : X}
    (hG0_nn : 0 ≤ psiG 0 x) (hG0_le : psiG 0 x ≤ M x) (hM_bdd : BddAbove (Set.range M))
    (ha_nn : ∀ tau ≥ 0, 0 ≤ fireSpreadingFlux μ psiG W psiF tau x)
    (ha_int : ∀ s ≥ 0, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s) :
    AntitoneOn (fun t ↦ memoryOperatorTG μ W psiF psiG t x) (Ici 0) ∧
      (∀ t ≥ 0, 0 ≤ memoryOperatorRG μ W psiF psiG t x ∧
        memoryOperatorRG μ W psiF psiG t x ≤ psiG 0 x) ∧
      (∀ t ≥ 0, 0 ≤ memoryOperatorTG μ W psiF psiG t x ∧
        memoryOperatorTG μ W psiF psiG t x ≤ psiG 0 x ∧
        psiG 0 x ≤ M x ∧ M x ≤ sSup (Set.range M)) :=
  memoryOperatorTG_antitoneOn_and_bounds hG0_nn hG0_le (le_csSup hM_bdd (Set.mem_range_self x))
    ha_nn ha_int

/-- Supremum-form uniform bounds for $\widetilde{\psi}^F$ with
$\overline{M} = \sup_{\mathbf{y} \in X} M(\mathbf{y})$ under `BddAbove (Set.range M)`. -/
theorem memoryOperatorTF_bounds_sSup {μ : Measure X} {W : ℝ → X → X → ℝ} {pi : ℝ → ℝ}
    {M : X → ℝ} {psiF psiG : ℝ → X → ℝ} {x : X}
    (hF0_nn : 0 ≤ psiF 0 x) (hG0_nn : 0 ≤ psiG 0 x)
    (hinit_sum : psiF 0 x + psiG 0 x = M x) (hM_bdd : BddAbove (Set.range M))
    (ha_nn : ∀ tau ≥ 0, 0 ≤ fireSpreadingFlux μ psiG W psiF tau x)
    (ha_int : ∀ s ≥ 0, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s)
    (hpi_cont : Continuous pi) (hpi_bounds : ∀ s ≥ 0, 0 ≤ pi s ∧ pi s ≤ 1) :
    (∀ t ≥ 0, 0 ≤ memoryOperatorRF μ W pi psiF psiG t x ∧
      memoryOperatorRF μ W pi psiF psiG t x ≤ memoryOperatorRG μ W psiF psiG t x ∧
      memoryOperatorRG μ W psiF psiG t x ≤ psiG 0 x) ∧
    (∀ t ≥ 0, 0 ≤ memoryOperatorTF μ W pi psiF psiG t x ∧
      memoryOperatorTF μ W pi psiF psiG t x ≤
        psiF 0 x + memoryOperatorRG μ W psiF psiG t x ∧
      psiF 0 x + memoryOperatorRG μ W psiF psiG t x ≤ M x ∧ M x ≤ sSup (Set.range M)) :=
  memoryOperatorTF_bounds hF0_nn hG0_nn hinit_sum (le_csSup hM_bdd (Set.mem_range_self x))
    ha_nn ha_int hpi_cont hpi_bounds

/-! #### 2. Regularity of `fireSpreadingFlux`, $R_G$, $R_F$, and $\mathcal{T}(S) \subseteq S$ -/

/-- Continuity in time $t \in [0, \infty)$ of `fireSpreadingFlux` for any admissible pair
$(\psi^F, \psi^G) \in S$ when $W$ is also time-continuous. -/
theorem continuousOn_fireSpreadingFlux {μ : Measure X} [IsFiniteMeasure μ]
    {W : ℝ → X → X → ℝ} {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ}
    {M_bar W_bar : ℝ} {x : X} (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    (hM_bar : ∀ y, M y ≤ M_bar) (hW_bounds : ∀ t ≥ 0, ∀ y, 0 ≤ W t x y ∧ W t x y ≤ W_bar)
    (hW_cont : ∀ y, ContinuousOn (fun t ↦ W t x y) (Ici 0))
    (hW_meas : ∀ t ≥ 0, Measurable (fun y ↦ W t x y)) :
    ContinuousOn (fun t ↦ fireSpreadingFlux μ psiG W psiF t x) (Ici 0) := by
  have hW_nn : 0 ≤ W_bar := (hW_bounds 0 le_rfl x).1.trans (hW_bounds 0 le_rfl x).2
  have hint_cont : ContinuousOn (fun t ↦ ∫ y, W t x y * psiF t y ∂μ) (Ici 0) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun _ ↦ W_bar * M_bar) ?_ ?_ (integrable_const _) ?_
    · exact fun t ht ↦ ((hW_meas t ht).mul (hS.measurable_F t ht)).aestronglyMeasurable
    · intro t ht
      refine Filter.Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hW_bounds t ht y).1 (hS.bounds_F t ht y).1)]
      exact mul_le_mul (hW_bounds t ht y).2 ((hS.bounds_F t ht y).2.trans (hM_bar y))
        (hS.bounds_F t ht y).1 hW_nn
    · exact Filter.Eventually.of_forall fun y ↦ (hW_cont y).mul (hS.continuousOn_F y)
  exact ((hS.continuousOn_G x).mul hint_cont).congr fun t _ ↦
    fireSpreadingFlux_eq_mul_integral μ psiG W psiF t x

/-- Spatial measurability of
$\mathbf{x} \mapsto \mathrm{fireSpreadingFlux}\,\mu\,\psi^G\,W\,\psi^F\,t\,\mathbf{x}$. -/
theorem measurable_fireSpreadingFlux {μ : Measure X} [SFinite μ]
    {W : ℝ → X → X → ℝ} {psiF psiG : ℝ → X → ℝ} {t : ℝ}
    (hW_meas : Measurable (fun p : X × X ↦ W t p.1 p.2))
    (hF_meas : Measurable (psiF t)) (hG_meas : Measurable (psiG t)) :
    Measurable (fun x ↦ fireSpreadingFlux μ psiG W psiF t x) := by
  simp only [fireSpreadingFlux_def]
  have hprod : StronglyMeasurable (fun p : X × X ↦ psiG t p.1 * W t p.1 p.2 * psiF t p.2) :=
    (((hG_meas.comp measurable_fst).mul hW_meas).mul
      (hF_meas.comp measurable_snd)).stronglyMeasurable
  exact (hprod.integral_prod_right' (ν := μ)).measurable

/-- Joint space-time measurability of $(t, \mathbf{x}) \mapsto a(\max(0, t), \mathbf{x})$ for any
admissible pair $(\psi^F, \psi^G) \in S$ and jointly measurable kernel $W$, without assuming
time-continuity of $W$. -/
theorem measurable_uncurry_fireSpreadingFlux_max_zero {μ : Measure X} [SFinite μ]
    {W : ℝ → X → X → ℝ} {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ}
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × X ↦ fireSpreadingFlux μ psiG W psiF (max 0 p.1) p.2) := by
  have hF_m : Measurable (fun p : ℝ × X ↦ psiF (max 0 p.1) p.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x ↦ (hS.continuousOn_F x).comp_continuous (continuous_const.max continuous_id)
        (fun t ↦ le_max_left 0 t))
      (fun t ↦ hS.measurable_F (max 0 t) (le_max_left 0 t))
  have hG_m : Measurable (fun p : ℝ × X ↦ psiG (max 0 p.1) p.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x ↦ (hS.continuousOn_G x).comp_continuous (continuous_const.max continuous_id)
        (fun t ↦ le_max_left 0 t))
      (fun t ↦ hS.measurable_G (max 0 t) (le_max_left 0 t))
  simp_rw [fireSpreadingFlux_def]
  have h1 : Measurable (fun q : (ℝ × X) × X ↦ psiG (max 0 q.1.1) q.1.2) :=
    hG_m.comp measurable_fst
  have h2 : Measurable (fun q : (ℝ × X) × X ↦ W (max 0 q.1.1) q.1.2 q.2) :=
    hW_meas.comp ((measurable_const.max measurable_fst.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd))
  have h3 : Measurable (fun q : (ℝ × X) × X ↦ psiF (max 0 q.1.1) q.2) :=
    hF_m.comp (measurable_fst.fst.prodMk measurable_snd)
  exact (((h1.mul h2).mul h3).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- Local interval integrability in time of $\tau \mapsto a(\tau, \mathbf{x})$ for any admissible
pair $(\psi^F, \psi^G) \in S$ and bounded jointly measurable kernel $W$, without assuming
time-continuity of $W$. -/
theorem intervalIntegrable_fireSpreadingFlux_of_admissible {μ : Measure X} [IsFiniteMeasure μ]
    {W : ℝ → X → X → ℝ} {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ}
    {M_bar W_bar : ℝ} (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    (hM_bar : ∀ y, M y ≤ M_bar) (hW_bounds : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y ∧ W t x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (x : X) {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s := by
  have hM_nn : 0 ≤ M_bar :=
    ((hS.bounds_F 0 le_rfl x).1.trans (hS.bounds_F 0 le_rfl x).2).trans (hM_bar x)
  have hW_nn : 0 ≤ W_bar := (hW_bounds 0 le_rfl x x).1.trans (hW_bounds 0 le_rfl x x).2
  have hmeas_max : Measurable (fun tau ↦ fireSpreadingFlux μ psiG W psiF (max 0 tau) x) :=
    (measurable_uncurry_fireSpreadingFlux_max_zero hS hW_meas).comp
      (measurable_id.prodMk measurable_const)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
  have hint_max : IntegrableOn (fun tau ↦ fireSpreadingFlux μ psiG W psiF (max 0 tau) x)
      (Ioc 0 s) volume := by
    refine Integrable.mono' (integrable_const (M_bar * (M_bar * (μ univ).toReal * W_bar)))
      hmeas_max.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun tau htau ↦ ?_
    have htau_nn : 0 ≤ tau := htau.1.le
    rw [max_eq_right htau_nn, Real.norm_eq_abs, abs_of_nonneg
      (fireSpreadingFlux_nonneg (hS.bounds_G tau htau_nn x).1
        (fun y ↦ (hW_bounds tau htau_nn x y).1) (fun y ↦ (hS.bounds_F tau htau_nn y).1))]
    have hle := fireSpreadingFlux_le_mul (μ := μ) (hS.bounds_G tau htau_nn x).1
      (fun y ↦ hW_bounds tau htau_nn x y)
      (fun y ↦ ⟨(hS.bounds_F tau htau_nn y).1, (hS.bounds_F tau htau_nn y).2.trans (hM_bar y)⟩)
    exact hle.trans (mul_le_mul_of_nonneg_right
      ((hS.bounds_G tau htau_nn x).2.trans (hM_bar x)) (by positivity))
  exact hint_max.congr_fun (fun tau htau ↦ by dsimp only; rw [max_eq_right htau.1.le])
    measurableSet_Ioc

/-- Continuity in time $t \in [0, \infty)$ of $R_G(\psi^F, \psi^G)(t, \mathbf{x})$ and
$\widetilde{\psi}^G(t, \mathbf{x})$. -/
theorem continuousOn_memoryOperatorRG_TG {μ : Measure X} {W : ℝ → X → X → ℝ}
    {psiF psiG : ℝ → X → ℝ} {x : X} (hG0 : 0 ≤ psiG 0 x)
    (ha_nn : ∀ tau ≥ 0, 0 ≤ fireSpreadingFlux μ psiG W psiF tau x)
    (ha_int : ∀ s ≥ 0, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s) :
    ContinuousOn (fun t ↦ memoryOperatorRG μ W psiF psiG t x) (Ici 0) ∧
      ContinuousOn (fun t ↦ memoryOperatorTG μ W psiF psiG t x) (Ici 0) := by
  have hRG : ContinuousOn (fun t ↦ memoryOperatorRG μ W psiF psiG t x) (Ici 0) :=
    ((continuousOn_cumulativeIgnitedDensity ha_int).inf continuousOn_const).congr fun t ht ↦
      memoryOperatorRG_eq_min hG0 ha_nn ha_int ht
  simp_rw [memoryOperatorTG_def]
  exact ⟨hRG, continuousOn_const.sub hRG⟩

/-- Continuity in time $t \in [0, \infty)$ of $R_F(\psi^F, \psi^G)(t, \mathbf{x})$ and
$\widetilde{\psi}^F(t, \mathbf{x})$ for measurable locally bounded spreading flux $a$. -/
theorem continuousOn_memoryOperatorRF_TF {μ : Measure X} {W : ℝ → X → X → ℝ} {pi : ℝ → ℝ}
    {psiF psiG : ℝ → X → ℝ} {x : X}
    (ha_meas : Measurable (fun tau ↦ fireSpreadingFlux μ psiG W psiF (max 0 tau) x))
    (ha_bdd : ∀ R ≥ 0, ∃ C ≥ 0, ∀ tau ∈ Icc 0 R,
      |fireSpreadingFlux μ psiG W psiF tau x| ≤ C)
    (hpi_cont : Continuous pi) :
    ContinuousOn (fun t ↦ memoryOperatorRF μ W pi psiF psiG t x) (Ici 0) ∧
      ContinuousOn (fun t ↦ memoryOperatorTF μ W pi psiF psiG t x) (Ici 0) := by
  let a0 : ℝ → ℝ := fun tau ↦ fireSpreadingFlux μ psiG W psiF (max 0 tau) x
  let g : ℝ → ℝ := fun tau ↦ a0 tau * memoryCutoffIndicator μ psiG W psiF tau x
  have hg_meas : Measurable g :=
    ha_meas.mul (measurable_memoryCutoffIndicator_left μ psiG W psiF x)
  have hg_bdd : ∀ R ≥ 0, ∃ C ≥ 0, ∀ tau ∈ Icc 0 R, |g tau| ≤ C := by
    intro R hR
    obtain ⟨C, hC_nn, hC⟩ := ha_bdd R hR
    refine ⟨C, hC_nn, fun tau htau ↦ ?_⟩
    dsimp [g, a0]; rw [max_eq_right htau.1, abs_mul]
    simpa using mul_le_mul (hC tau htau)
      (abs_memoryCutoffIndicator_le_one μ psiG W psiF tau x) (abs_nonneg _) hC_nn
  have hRF : ContinuousOn (fun t ↦ memoryOperatorRF μ W pi psiF psiG t x) (Ici 0) := by
    refine (continuousOn_volterra_of_locally_bdd hg_meas hg_bdd hpi_cont).congr fun t ht ↦ ?_
    rw [memoryOperatorRF_def]
    refine intervalIntegral.integral_congr fun tau htau ↦ ?_
    rw [uIcc_of_le ht] at htau; dsimp [g, a0]; rw [max_eq_right htau.1]; ring
  simp_rw [memoryOperatorTF_def]
  exact ⟨hRF, (continuousOn_const.mul hpi_cont.continuousOn).add hRF⟩

/-- Rational characterization of $(\tau : \mathrm{WithTop}\ \mathbb{R}) \le T(\mathbf{x})$. -/
theorem le_memoryCutoffTime_iff_forall_rat {μ : Measure X} {psiG : ℝ → X → ℝ}
    {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {x : X} {tau : ℝ} (hG0 : 0 ≤ psiG 0 x)
    (hI_cont : ContinuousOn (fun s ↦ cumulativeIgnitedDensity μ psiG W psiF s x) (Ici 0))
    (hI_mono : MonotoneOn (fun s ↦ cumulativeIgnitedDensity μ psiG W psiF s x) (Ici 0)) :
    (tau : WithTop ℝ) ≤ memoryCutoffTime μ psiG W psiF x ↔
      ∀ q : ℚ, (0 ≤ (q : ℝ) ∧ (q : ℝ) < tau) →
        cumulativeIgnitedDensity μ psiG W psiF q x < psiG 0 x := by
  constructor
  · intro hle q ⟨hq_nn, hq_lt⟩
    cases hT : memoryCutoffTime μ psiG W psiF x with
    | top => exact cumulativeIgnitedDensity_lt_of_memoryCutoffTime_eq_top hT hq_nn
    | coe t0 =>
      rw [hT, WithTop.coe_le_coe] at hle
      exact (memoryCutoffTime_eq_coe_spec hG0 hI_cont hT).2.2 q ⟨hq_nn, hq_lt.trans_le hle⟩
  · intro hrat
    cases hT : memoryCutoffTime μ psiG W psiF x with
    | top => exact le_top
    | coe t0 =>
      rw [WithTop.coe_le_coe]
      obtain ⟨ht0_nn, ht0_eq, _⟩ := memoryCutoffTime_eq_coe_spec hG0 hI_cont hT
      by_contra hgt; push Not at hgt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
      have hq_nn : 0 ≤ (q : ℝ) := ht0_nn.trans hq1.le
      have hmono := hI_mono ht0_nn hq_nn hq1.le
      dsimp only at hmono
      linarith [hrat q ⟨hq_nn, hq2⟩, ht0_eq]

/-- Spatial measurability of $R_G(\psi^F, \psi^G)(t, \cdot)$, $\widetilde{\psi}^G(t, \cdot)$,
$R_F(\psi^F, \psi^G)(t, \cdot)$, and $\widetilde{\psi}^F(t, \cdot)$ for any $t \ge 0$. -/
theorem measurable_memoryOperatorRG_TG_RF_TF {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {psiF psiG : ℝ → X → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hF0_meas : Measurable (psiF 0)) (hG0_meas : Measurable (psiG 0))
    (hG0_nn : ∀ x, 0 ≤ psiG 0 x)
    (ha_nn : ∀ x, ∀ tau ≥ 0, 0 ≤ fireSpreadingFlux μ psiG W psiF tau x)
    (ha_joint : Measurable (fun p : ℝ × X ↦ fireSpreadingFlux μ psiG W psiF (max 0 p.1) p.2))
    (ha_int : ∀ x, ∀ s ≥ 0, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s)
    (hpi_cont : Continuous pi) :
    Measurable (memoryOperatorRG μ W psiF psiG t) ∧
      Measurable (memoryOperatorTG μ W psiF psiG t) ∧
      Measurable (memoryOperatorRF μ W pi psiF psiG t) ∧
      Measurable (memoryOperatorTF μ W pi psiF psiG t) := by
  classical
  let a0 : ℝ → X → ℝ := fun tau x ↦ fireSpreadingFlux μ psiG W psiF (max 0 tau) x
  have hI_meas : ∀ s ≥ 0, Measurable (fun x ↦ cumulativeIgnitedDensity μ psiG W psiF s x) := by
    intro s hs
    have heq : (fun x ↦ cumulativeIgnitedDensity μ psiG W psiF s x) =
        fun x ↦ ∫ tau in Ioc 0 s, a0 tau x := by
      ext x; rw [cumulativeIgnitedDensity_def, intervalIntegral.integral_of_le hs]
      exact setIntegral_congr_fun measurableSet_Ioc fun tau htau ↦ by
        dsimp [a0]; rw [max_eq_right htau.1.le]
    rw [heq]
    exact ha_joint.stronglyMeasurable.integral_prod_left.measurable
  have hRG_eq : memoryOperatorRG μ W psiF psiG t =
      fun x ↦ min (cumulativeIgnitedDensity μ psiG W psiF t x) (psiG 0 x) := by
    ext x; exact memoryOperatorRG_eq_min (hG0_nn x) (ha_nn x) (ha_int x) ht
  have hRG_meas : Measurable (memoryOperatorRG μ W psiF psiG t) := by
    rw [hRG_eq]; exact (hI_meas t ht).min hG0_meas
  let pred : ℝ × X → Prop := fun p ↦ ∀ q : ℚ, (0 ≤ (q : ℝ) ∧ (q : ℝ) < p.1) →
    cumulativeIgnitedDensity μ psiG W psiF (max 0 (q : ℝ)) p.2 < psiG 0 p.2
  have hpred_meas : MeasurableSet {p : ℝ × X | pred p} := by
    rw [measurableSet_setOfPred]
    refine Measurable.forall fun q ↦ Measurable.imp
      (measurable_const.and (measurable_const.lt measurable_fst))
      (((hI_meas (max 0 (q : ℝ)) (le_max_left 0 _)).comp measurable_snd).lt
        (hG0_meas.comp measurable_snd))
  let eta0 : ℝ × X → ℝ := fun p ↦ if pred p then 1 else 0
  have heta0_meas : Measurable eta0 := Measurable.ite hpred_meas measurable_const measurable_const
  have hpi_joint : Measurable (fun p : ℝ × X ↦ pi (t - p.1)) :=
    ((hpi_cont.comp (continuous_const.sub continuous_id)).measurable).comp measurable_fst
  have hF_joint : StronglyMeasurable (fun p : ℝ × X ↦ a0 p.1 p.2 * pi (t - p.1) * eta0 p) :=
    ((ha_joint.mul hpi_joint).mul heta0_meas).stronglyMeasurable
  have hRF_congr : memoryOperatorRF μ W pi psiF psiG t =
      fun x ↦ ∫ tau in Ioc 0 t, a0 tau x * pi (t - tau) * eta0 (tau, x) := by
    ext x; rw [memoryOperatorRF_def, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun tau htau ↦ ?_
    have hI_cont := continuousOn_cumulativeIgnitedDensity (ha_int x)
    have hI_mono := monotoneOn_cumulativeIgnitedDensity_of_flux_nonneg (ha_nn x) (ha_int x)
    have heta_eq : memoryCutoffIndicator μ psiG W psiF tau x = eta0 (tau, x) := by
      dsimp [eta0, pred]
      have hiff : (tau : WithTop ℝ) ≤ memoryCutoffTime μ psiG W psiF x ↔
          ∀ q : ℚ, (0 ≤ (q : ℝ) ∧ (q : ℝ) < tau) →
            cumulativeIgnitedDensity μ psiG W psiF (max 0 (q : ℝ)) x < psiG 0 x := by
        rw [le_memoryCutoffTime_iff_forall_rat (hG0_nn x) hI_cont hI_mono]
        exact forall_congr' fun q ↦ imp_congr_right fun hq ↦ by rw [max_eq_right hq.1]
      simp [memoryCutoffIndicator_def, hiff]
    dsimp [a0]; rw [max_eq_right htau.1.le, heta_eq]
  have hRF_meas : Measurable (memoryOperatorRF μ W pi psiF psiG t) := by
    rw [hRF_congr]; exact hF_joint.integral_prod_left.measurable
  have hTG_meas : Measurable (memoryOperatorTG μ W psiF psiG t) := by
    rw [show memoryOperatorTG μ W psiF psiG t =
        fun x ↦ psiG 0 x - memoryOperatorRG μ W psiF psiG t x by
      ext x; exact memoryOperatorTG_def μ W psiF psiG t x]
    exact hG0_meas.sub hRG_meas
  have hTF_meas : Measurable (memoryOperatorTF μ W pi psiF psiG t) := by
    rw [show memoryOperatorTF μ W pi psiF psiG t =
        fun x ↦ psiF 0 x * pi t + memoryOperatorRF μ W pi psiF psiG t x by
      ext x; exact memoryOperatorTF_def μ W pi psiF psiG t x]
    exact (hF0_meas.mul measurable_const).add hRF_meas
  exact ⟨hRG_meas, hTG_meas, hRF_meas, hTF_meas⟩

/-- Invariance $\mathcal{T}(S) \subseteq S$ of the global admissible function set under the
memory fixed-point operator $\mathcal{T}$ for any bounded jointly measurable kernel $W$. -/
theorem memoryOperatorT_mapsTo_memoryAdmissibleSet
    {μ : Measure X} [IsFiniteMeasure μ] {W : ℝ → X → X → ℝ} {pi : ℝ → ℝ}
    {M psiF0 psiG0 : X → ℝ} {M_bar W_bar : ℝ} (hM_bar : ∀ x, M x ≤ M_bar)
    (hW_bounds : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y ∧ W t x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (hpi_cont : Continuous pi) (hpi_zero : pi 0 = 1)
    (hpi_bounds : ∀ s ≥ 0, 0 ≤ pi s ∧ pi s ≤ 1) :
    MapsTo (memoryOperatorT μ W pi)
      (memoryAdmissibleSet M psiF0 psiG0) (memoryAdmissibleSet M psiF0 psiG0) := by
  rintro ⟨psiF, psiG⟩ hS
  rw [mem_memoryAdmissibleSet_iff] at hS ⊢; dsimp only at hS ⊢
  have ha_nn : ∀ x, ∀ tau ≥ 0, 0 ≤ fireSpreadingFlux μ psiG W psiF tau x :=
    fun x tau htau ↦ fireSpreadingFlux_nonneg (hS.bounds_G tau htau x).1
      (fun y ↦ (hW_bounds tau htau x y).1) (fun y ↦ (hS.bounds_F tau htau y).1)
  have ha_joint := measurable_uncurry_fireSpreadingFlux_max_zero (μ := μ) hS hW_meas
  have ha_int : ∀ x, ∀ s ≥ 0,
      IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s :=
    fun x _ hs ↦ intervalIntegrable_fireSpreadingFlux_of_admissible hS hM_bar hW_bounds hW_meas x hs
  have ha_bdd : ∀ x, ∀ R ≥ 0, ∃ C ≥ 0, ∀ tau ∈ Icc 0 R,
      |fireSpreadingFlux μ psiG W psiF tau x| ≤ C := by
    intro x R _
    have hM_nn : 0 ≤ M_bar :=
      ((hS.bounds_F 0 le_rfl x).1.trans (hS.bounds_F 0 le_rfl x).2).trans (hM_bar x)
    have hW_nn : 0 ≤ W_bar := (hW_bounds 0 le_rfl x x).1.trans (hW_bounds 0 le_rfl x x).2
    refine ⟨M_bar * (M_bar * (μ univ).toReal * W_bar), by positivity, fun tau htau ↦ ?_⟩
    rw [abs_of_nonneg (ha_nn x tau htau.1)]
    have hle := fireSpreadingFlux_le_mul (μ := μ) (hS.bounds_G tau htau.1 x).1
      (fun y ↦ hW_bounds tau htau.1 x y)
      (fun y ↦ ⟨(hS.bounds_F tau htau.1 y).1, (hS.bounds_F tau htau.1 y).2.trans (hM_bar y)⟩)
    exact hle.trans (mul_le_mul_of_nonneg_right
      ((hS.bounds_G tau htau.1 x).2.trans (hM_bar x)) (by positivity))
  have hmeas_all := fun (t : ℝ) (ht : 0 ≤ t) ↦ measurable_memoryOperatorRG_TG_RF_TF ht
    (hS.measurable_F 0 le_rfl) (hS.measurable_G 0 le_rfl)
    (fun x ↦ (hS.bounds_G 0 le_rfl x).1) ha_nn ha_joint ha_int hpi_cont
  simp only [memoryOperatorT_fst, memoryOperatorT_snd]
  refine
    { continuousOn_F := fun x ↦ (continuousOn_memoryOperatorRF_TF
        (ha_joint.comp (measurable_id.prodMk measurable_const)) (ha_bdd x) hpi_cont).2
      continuousOn_G := fun x ↦
        (continuousOn_memoryOperatorRG_TG (hS.bounds_G 0 le_rfl x).1 (ha_nn x) (ha_int x)).2
      measurable_F := fun t ht ↦ (hmeas_all t ht).2.2.2
      measurable_G := fun t ht ↦ (hmeas_all t ht).2.1
      antitoneOn_G := fun x ↦
        (memoryOperatorTG_antitoneOn_and_bounds (hS.bounds_G 0 le_rfl x).1
          (hS.bounds_G 0 le_rfl x).2 (hM_bar x) (ha_nn x) (ha_int x)).1
      bounds_F := fun t ht x ↦ by
        obtain ⟨h1, h2, h3, _⟩ := (memoryOperatorTF_bounds (hS.bounds_F 0 le_rfl x).1
          (hS.bounds_G 0 le_rfl x).1 (hS.init_sum x) (hM_bar x) (ha_nn x) (ha_int x)
          hpi_cont hpi_bounds).2 t ht
        exact ⟨h1, h2.trans h3⟩
      bounds_G := fun t ht x ↦ by
        obtain ⟨h1, h2, h3, _⟩ := (memoryOperatorTG_antitoneOn_and_bounds
          (hS.bounds_G 0 le_rfl x).1 (hS.bounds_G 0 le_rfl x).2 (hM_bar x)
          (ha_nn x) (ha_int x)).2.2 t ht
        exact ⟨h1, h2.trans h3⟩
      init_F := fun x ↦ by simp [memoryOperatorTF_zero, hpi_zero, hS.init_F x]
      init_G := fun x ↦ by simp [memoryOperatorTG_zero, hS.init_G x]
      init_sum := fun x ↦ by
        simp [memoryOperatorTF_zero, memoryOperatorTG_zero, hpi_zero, hS.init_sum x] }

end PropertiesAndInvariance

end Papers.arxiv_2309_00660

end
