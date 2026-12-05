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

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2309_00660.BanachFieldSpace
public import Papers.arxiv_2309_00660.MemorylessModel
public import Papers.arxiv_2309_00660.MemoryModel
public import Papers.arxiv_2309_00660.MemoryOperators
public import Papers.arxiv_2309_00660.MemoryInvariance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local Window Contraction and Banach Fixed Point for the Memory Model

Formalization in Lean 4 (under standard Lean axioms) of the local Banach contraction estimate on
short time windows $[0, \overline{t}]$ and $[a, a + \overline{t}]$ in Appendix Subsection
"Existence and uniqueness of solutions II" of Roberto Beneduci and Giovanni Mascali,
*Forest fire spreading: a nonlinear stochastic model continuous in space and time*
(`arXiv:2309.00660v1`).

## Main declarations

* `Papers.arxiv_2309_00660.MemoryWindowAssumptions`,
  `Papers.arxiv_2309_00660.MemoryWindowAssumptions.isFiniteMeasure`:
  bundled hypotheses for a short time window $[a, b]$ with history forcing $H_F$ and initial
  green density $g_a$.
* `Papers.arxiv_2309_00660.memoryWindowOpF`, `Papers.arxiv_2309_00660.memoryWindowOpG`:
  shifted Volterra integral operators on $[a, b]$.
* `Papers.arxiv_2309_00660.memoryWindowInvariantSet`,
  `Papers.arxiv_2309_00660.isClosed_memoryWindowInvariantSet`,
  `Papers.arxiv_2309_00660.isComplete_memoryWindowInvariantSet`,
  `Papers.arxiv_2309_00660.nonempty_memoryWindowInvariantSet`,
  `Papers.arxiv_2309_00660.memoryWindowMap`:
  complete nonempty invariant metric subset of `BoundedTimePair X a b` and self-map
  $\mathcal{T}_{[a, b]}$.
* `Papers.arxiv_2309_00660.abs_memoryWindowOpF_sub_le`,
  `Papers.arxiv_2309_00660.abs_memoryWindowOpG_sub_le`,
  `Papers.arxiv_2309_00660.memoryContractionFactor`,
  `Papers.arxiv_2309_00660.memoryWindowMap_contractingWith`,
  `Papers.arxiv_2309_00660.memoryWindowFixedPt`,
  `Papers.arxiv_2309_00660.memoryWindowFixedPt_isFixedPt`,
  `Papers.arxiv_2309_00660.memoryWindowFixedPt_unique`,
  `Papers.arxiv_2309_00660.memoryWindowFixedPt_eq`:
  bilinear contraction estimate and unique local Banach fixed point on $[a, b]$.
* `Papers.arxiv_2309_00660.memoryWindowOp_zero_eq_memoryOperatorT`:
  identification of `memoryWindowOpF` and `memoryWindowOpG` on $[0, \overline{t}]$ with the
  cutoff memory operator components `memoryOperatorTF` and `memoryOperatorTG`.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Appendix Subsection "Existence and uniqueness of
  solutions II" (lines 1303–1322):
  - Bilinear difference estimates and contraction factor
    $2\overline{M}|\Sigma|\overline{W}\overline{t} < 1$ (lines 1304–1320):
    `abs_memoryWindowOpF_sub_le`, `abs_memoryWindowOpG_sub_le`, `memoryContractionFactor`,
    `memoryWindowMap_contractingWith`.
  - Local fixed-point existence and uniqueness on $[0, \overline{t}]$ and shifted intervals
    $[a, a + \overline{t}]$ (lines 1320–1322): `memoryWindowFixedPt`,
    `memoryWindowFixedPt_isFixedPt`, `memoryWindowFixedPt_unique`, `memoryWindowFixedPt_eq`,
    `memoryWindowOp_zero_eq_memoryOperatorT`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set Function
open scoped Topology Interval NNReal ENNReal BoundedContinuousFunction

namespace Papers.arxiv_2309_00660

/-! ### 1. Window Assumptions, Invariant Set, and Self-Map $\mathcal{T}_{[a, b]}$ -/

section WindowSelfMap

variable {X : Type*} [MeasurableSpace X]

/-- Hypotheses on a time window $[a, b]$ with history forcing $H_F$ and window-initial green
density $g_a$ ensuring self-map invariance and strict contraction of the shifted memory
Volterra operator. -/
structure MemoryWindowAssumptions (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (M : X → ℝ) (a b M_bar W_bar : ℝ) (H_F : ℝ → X → ℝ) (ga : X → ℝ) : Prop where
  /-- Left endpoint $a \ge 0$ of the time window $[a, b]$. -/
  a_nonneg : 0 ≤ a
  /-- Strict positivity $a < b$ of the window length. -/
  a_lt_b : a < b
  /-- Nonnegativity of the uniform spatial mass bound $\overline{M}$. -/
  M_bar_nonneg : 0 ≤ M_bar
  /-- Nonnegativity of the uniform kernel bound $\overline{W}$. -/
  W_bar_nonneg : 0 ≤ W_bar
  /-- Finiteness of the total spatial measure $\mu(X) < \infty$. -/
  univ_ne_top : μ Set.univ ≠ ⊤
  /-- Pointwise nonnegativity of the spatial mass bound $M(\mathbf{x})$. -/
  M_nonneg : ∀ x, 0 ≤ M x
  /-- Uniform upper bound $M(\mathbf{x}) \le \overline{M}$. -/
  M_le : ∀ x, M x ≤ M_bar
  /-- Spatial measurability of $M$. -/
  M_meas : Measurable M
  /-- Pointwise nonnegativity of the window-initial green density $g_a(\mathbf{x})$. -/
  ga_nonneg : ∀ x, 0 ≤ ga x
  /-- Spatial measurability of $g_a$. -/
  ga_meas : Measurable ga
  /-- Time continuity of the history forcing term $H_F(\cdot, \mathbf{x})$ on $[a, b]$. -/
  HF_cont : ∀ x, ContinuousOn (fun t ↦ H_F t x) (Icc a b)
  /-- Spatial measurability of $H_F(t, \cdot)$ for each $t \in [a, b]$. -/
  HF_meas : ∀ t ∈ Icc a b, Measurable (H_F t)
  /-- Pointwise nonnegativity of $H_F(t, \mathbf{x})$ on $[a, b] \times X$. -/
  HF_nonneg : ∀ t ∈ Icc a b, ∀ x, 0 ≤ H_F t x
  /-- Compatibility bound $H_F(t, \mathbf{x}) + g_a(\mathbf{x}) \le M(\mathbf{x})$ on $[a, b]$. -/
  HF_add_ga_le : ∀ t ∈ Icc a b, ∀ x, H_F t x + ga x ≤ M x
  /-- Nonnegativity of the spreading kernel $W(\tau, \mathbf{x}, \mathbf{y})$ on $[a, b]$. -/
  W_nonneg : ∀ tau ∈ Icc a b, ∀ x y, 0 ≤ W tau x y
  /-- Uniform upper bound $W(\tau, \mathbf{x}, \mathbf{y}) \le \overline{W}$ on $[a, b]$. -/
  W_le : ∀ tau ∈ Icc a b, ∀ x y, W tau x y ≤ W_bar
  /-- Joint measurability of $W$ on $\mathbb{R} \times X \times X$. -/
  W_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2)
  /-- Continuity of the survival function $\pi$ on $\mathbb{R}$. -/
  pi_cont : Continuous pi
  /-- Initial survival normalization $\pi(0) = 1$. -/
  pi_zero : pi 0 = 1
  /-- Survival bounds $0 \le \pi(s) \le 1$ for $s \ge 0$. -/
  pi_bounds : ∀ s ≥ 0, 0 ≤ pi s ∧ pi s ≤ 1
  /-- Short-step contraction condition $2 \overline{M} \mu.\mathrm{real}(X) \overline{W}
  (b - a) < 1$. -/
  step_contraction : 2 * M_bar * μ.real Set.univ * W_bar * (b - a) < 1

/-- Finiteness of `μ` deduced from `MemoryWindowAssumptions.univ_ne_top`. -/
theorem MemoryWindowAssumptions.isFiniteMeasure {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga) :
    IsFiniteMeasure μ :=
  ⟨hp.univ_ne_top.lt_top⟩

private lemma MemoryWindowAssumptions.half_step_lt {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga) :
    M_bar * μ.real Set.univ * W_bar * (b - a) < 1 / 2 := by
  nlinarith [hp.step_contraction, hp.M_bar_nonneg, hp.W_bar_nonneg, sub_pos.mpr hp.a_lt_b]

/-- Shifted memory firing operator on $[a, b]$ with history forcing $H_F$:
$\widetilde{\psi}^F(t, \mathbf{x}) = H_F(t, \mathbf{x}) +
\int_a^t a(\tau, \mathbf{x})\,\pi(t - \tau)\,d\tau$. -/
noncomputable def memoryWindowOpF (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (a : ℝ) (H_F : ℝ → X → ℝ) (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  H_F t x + ∫ tau in a..t, fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau)

/-- Definitional unfolding of `memoryWindowOpF`. -/
theorem memoryWindowOpF_def (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (a : ℝ) (H_F : ℝ → X → ℝ) (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memoryWindowOpF μ W pi a H_F psiF psiG t x =
      H_F t x + ∫ tau in a..t, fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau) := by rfl

/-- Shifted memory green operator on $[a, b]$ with initial green density $g_a$:
$\widetilde{\psi}^G(t, \mathbf{x}) = g_a(\mathbf{x}) -
\int_a^t a(\tau, \mathbf{x})\,d\tau$. -/
noncomputable def memoryWindowOpG (μ : Measure X) (W : ℝ → X → X → ℝ)
    (a : ℝ) (ga : X → ℝ) (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ga x - ∫ tau in a..t, fireSpreadingFlux μ psiG W psiF tau x

/-- Definitional unfolding of `memoryWindowOpG`. -/
theorem memoryWindowOpG_def (μ : Measure X) (W : ℝ → X → X → ℝ)
    (a : ℝ) (ga : X → ℝ) (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memoryWindowOpG μ W a ga psiF psiG t x =
      ga x - ∫ tau in a..t, fireSpreadingFlux μ psiG W psiF tau x := by rfl

/-- Invariant subset $S_{[a, b]} \subset \mathcal{L}^\infty([a, b])$ for the shifted memory
fixed-point iteration on $[a, b]$. -/
def memoryWindowInvariantSet (a b : ℝ) (M ga : X → ℝ) : Set (BoundedTimePair X a b) :=
  {psi |
    (∀ (t : Icc a b) (x : X), 0 ≤ psi.2 x t ∧ psi.2 x t ≤ ga x) ∧
    (∀ (x : X), Antitone (fun t : Icc a b ↦ psi.2 x t)) ∧
    (∀ (t : Icc a b) (x : X), 0 ≤ psi.1 x t ∧ psi.1 x t ≤ M x) ∧
    (∀ t : Icc a b, Measurable (fun x ↦ psi.1 x t)) ∧
    (∀ t : Icc a b, Measurable (fun x ↦ psi.2 x t))}

/-- Membership characterization for `memoryWindowInvariantSet`. -/
@[simp, grind =]
theorem mem_memoryWindowInvariantSet_iff (a b : ℝ) (M ga : X → ℝ)
    (psi : BoundedTimePair X a b) :
    psi ∈ memoryWindowInvariantSet a b M ga ↔
      (∀ (t : Icc a b) (x : X), 0 ≤ psi.2 x t ∧ psi.2 x t ≤ ga x) ∧
      (∀ (x : X), Antitone (fun t : Icc a b ↦ psi.2 x t)) ∧
      (∀ (t : Icc a b) (x : X), 0 ≤ psi.1 x t ∧ psi.1 x t ≤ M x) ∧
      (∀ t : Icc a b, Measurable (fun x ↦ psi.1 x t)) ∧
      (∀ t : Icc a b, Measurable (fun x ↦ psi.2 x t)) := Iff.rfl

omit [MeasurableSpace X] in
private lemma continuous_eval_fst (a b : ℝ) (t : Icc a b) (x : X) :
    Continuous (fun psi : BoundedTimePair X a b ↦ psi.1 x t) := by
  refine continuous_iff_continuousAt.mpr fun psi ↦ ?_
  refine Metric.continuousAt_iff.mpr fun eps heps ↦ ⟨eps, heps, fun psi' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  refine (abs_sub_apply_le_norm_boundedTimeField psi'.1 psi.1 x t).trans_lt ?_
  calc ‖psi'.1 - psi.1‖ ≤ ‖psi' - psi‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    _ = dist psi' psi := (dist_eq_norm _ _).symm
    _ < eps := hdist

omit [MeasurableSpace X] in
private lemma continuous_eval_snd (a b : ℝ) (t : Icc a b) (x : X) :
    Continuous (fun psi : BoundedTimePair X a b ↦ psi.2 x t) := by
  refine continuous_iff_continuousAt.mpr fun psi ↦ ?_
  refine Metric.continuousAt_iff.mpr fun eps heps ↦ ⟨eps, heps, fun psi' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  refine (abs_sub_apply_le_norm_boundedTimeField psi'.2 psi.2 x t).trans_lt ?_
  calc ‖psi'.2 - psi.2‖ ≤ ‖psi' - psi‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    _ = dist psi' psi := (dist_eq_norm _ _).symm
    _ < eps := hdist

/-- `memoryWindowInvariantSet a b M ga` is a closed subset of `BoundedTimePair X a b`. -/
theorem isClosed_memoryWindowInvariantSet (a b : ℝ) (M ga : X → ℝ) :
    IsClosed (memoryWindowInvariantSet a b M ga) := by
  have h1 : IsClosed
      {psi : BoundedTimePair X a b |
        ∀ (t : Icc a b) (x : X), 0 ≤ psi.2 x t ∧ psi.2 x t ≤ ga x} := by
    rw [show {psi : BoundedTimePair X a b |
          ∀ (t : Icc a b) (x : X), 0 ≤ psi.2 x t ∧ psi.2 x t ≤ ga x} =
        ⋂ (t : Icc a b) (x : X),
          ((fun psi : BoundedTimePair X a b ↦ psi.2 x t) ⁻¹' Ici 0 ∩
            (fun psi : BoundedTimePair X a b ↦ psi.2 x t) ⁻¹' Iic (ga x)) by ext; simp]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun x ↦
      (isClosed_Ici.preimage (continuous_eval_snd a b t x)).inter
        (isClosed_Iic.preimage (continuous_eval_snd a b t x))
  have h2 : IsClosed
      {psi : BoundedTimePair X a b | ∀ (x : X), Antitone (fun t : Icc a b ↦ psi.2 x t)} := by
    rw [show {psi : BoundedTimePair X a b |
          ∀ (x : X), Antitone (fun t : Icc a b ↦ psi.2 x t)} =
        ⋂ (x : X) (t1 : Icc a b) (t2 : Icc a b) (_ : t1 ≤ t2),
          {psi : BoundedTimePair X a b | psi.2 x t2 ≤ psi.2 x t1} by
      ext psi; simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h x t1 t2 hle ↦ h x hle, fun h x t1 t2 hle ↦ h x t1 t2 hle⟩]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun t1 ↦ isClosed_iInter fun t2 ↦
      isClosed_iInter fun _ ↦
        isClosed_le (continuous_eval_snd a b t2 x) (continuous_eval_snd a b t1 x)
  have h3 : IsClosed
      {psi : BoundedTimePair X a b |
        ∀ (t : Icc a b) (x : X), 0 ≤ psi.1 x t ∧ psi.1 x t ≤ M x} := by
    rw [show {psi : BoundedTimePair X a b |
          ∀ (t : Icc a b) (x : X), 0 ≤ psi.1 x t ∧ psi.1 x t ≤ M x} =
        ⋂ (t : Icc a b) (x : X),
          ((fun psi : BoundedTimePair X a b ↦ psi.1 x t) ⁻¹' Ici 0 ∩
            (fun psi : BoundedTimePair X a b ↦ psi.1 x t) ⁻¹' Iic (M x)) by ext; simp]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun x ↦
      (isClosed_Ici.preimage (continuous_eval_fst a b t x)).inter
        (isClosed_Iic.preimage (continuous_eval_fst a b t x))
  have h4 : IsClosed
      {psi : BoundedTimePair X a b | ∀ t : Icc a b, Measurable (fun x ↦ psi.1 x t)} := by
    refine isSeqClosed_iff_isClosed.mp fun u l hu hlim t ↦ ?_
    refine measurable_of_tendsto_metrizable (fun n ↦ hu n t) (tendsto_pi_nhds.mpr fun x ↦ ?_)
    exact tendsto_boundedTimeField_apply ((continuous_fst.tendsto l).comp hlim) t x
  have h5 : IsClosed
      {psi : BoundedTimePair X a b | ∀ t : Icc a b, Measurable (fun x ↦ psi.2 x t)} := by
    refine isSeqClosed_iff_isClosed.mp fun u l hu hlim t ↦ ?_
    refine measurable_of_tendsto_metrizable (fun n ↦ hu n t) (tendsto_pi_nhds.mpr fun x ↦ ?_)
    exact tendsto_boundedTimeField_apply ((continuous_snd.tendsto l).comp hlim) t x
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- `memoryWindowInvariantSet a b M ga` is a complete subset of `BoundedTimePair X a b`. -/
theorem isComplete_memoryWindowInvariantSet (a b : ℝ) (M ga : X → ℝ) :
    IsComplete (memoryWindowInvariantSet a b M ga) :=
  (isClosed_memoryWindowInvariantSet a b M ga).isComplete

/-- Under `MemoryWindowAssumptions`, `memoryWindowInvariantSet a b M ga` is nonempty, witnessed
by `(H_F, ga)`. -/
theorem nonempty_memoryWindowInvariantSet {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga) :
    Nonempty (memoryWindowInvariantSet a b M ga) := by
  refine ⟨⟨(boundedTimeFieldMk H_F hp.HF_cont M_bar fun t ht x ↦ by
      rw [abs_of_nonneg (hp.HF_nonneg t ht x)]
      linarith [hp.ga_nonneg x, hp.HF_add_ga_le t ht x, hp.M_le x],
    boundedTimeFieldMk (fun _ x ↦ ga x) (fun _ ↦ continuousOn_const) M_bar fun _ _ x ↦ by
      rw [abs_of_nonneg (hp.ga_nonneg x)]
      linarith [hp.HF_nonneg a (left_mem_Icc.mpr hp.a_lt_b.le) x,
        hp.HF_add_ga_le a (left_mem_Icc.mpr hp.a_lt_b.le) x, hp.M_le x]), ?_⟩⟩
  refine ⟨fun t x ↦ ⟨hp.ga_nonneg x, le_rfl⟩, fun _ _ _ _ ↦ le_rfl, fun t x ↦ ?_,
    fun t ↦ hp.HF_meas t.1 t.2, fun _ ↦ hp.ga_meas⟩
  rw [boundedTimeFieldMk_apply]
  exact ⟨hp.HF_nonneg t.1 t.2 x, by linarith [hp.ga_nonneg x, hp.HF_add_ga_le t.1 t.2 x]⟩

private lemma integrable_window_flux_y {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga)
    {psi : BoundedTimePair X a b} (hpsi : psi ∈ memoryWindowInvariantSet a b M ga)
    {tau : ℝ} (htau : tau ∈ Icc a b) (x : X) :
    Integrable (fun y ↦ boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x * W tau x y *
      boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y) μ := by
  have : IsFiniteMeasure μ := hp.isFiniteMeasure
  have hmeas : AEStronglyMeasurable (fun y ↦
      boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x * W tau x y *
        boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y) μ := by
    have hW_m : Measurable (fun y ↦ W tau x y) :=
      hp.W_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hF_m : Measurable (fun y ↦ boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y) := by
      simpa only [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.1 htau] using
        hpsi.2.2.2.1 ⟨tau, htau⟩
    exact ((measurable_const.mul hW_m).mul hF_m).aestronglyMeasurable
  refine Integrable.mono' (integrable_const (M_bar * W_bar * M_bar)) hmeas
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have hGx : 0 ≤ boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x ∧
      boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x ≤ M_bar := by
    rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.2 htau]
    have hg := hpsi.1 ⟨tau, htau⟩ x
    exact ⟨hg.1, hg.2.trans (by
      linarith [hp.HF_nonneg a (left_mem_Icc.mpr hp.a_lt_b.le) x,
        hp.HF_add_ga_le a (left_mem_Icc.mpr hp.a_lt_b.le) x, hp.M_le x])⟩
  have hFy : 0 ≤ boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y ∧
      boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y ≤ M_bar := by
    rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.1 htau]
    have hf := hpsi.2.2.1 ⟨tau, htau⟩ y
    exact ⟨hf.1, hf.2.trans (hp.M_le y)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (mul_nonneg hGx.1 (hp.W_nonneg tau htau x y)) hFy.1)]
  exact mul_le_mul (mul_le_mul hGx.2 (hp.W_le tau htau x y) (hp.W_nonneg tau htau x y)
    hp.M_bar_nonneg) hFy.2 hFy.1 (mul_nonneg hp.M_bar_nonneg hp.W_bar_nonneg)

private lemma measurable_window_flux {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga)
    {psi : BoundedTimePair X a b} (hpsi : psi ∈ memoryWindowInvariantSet a b M ga) :
    Measurable (fun p : ℝ × X ↦ fireSpreadingFlux μ
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1) p.1 p.2) := by
  have : IsFiniteMeasure μ := hp.isFiniteMeasure
  simp_rw [fireSpreadingFlux_def]
  have hG_m : Measurable (Function.uncurry (boundedTimeFieldExtend hp.a_lt_b.le psi.2)) :=
    measurable_boundedTimeFieldExtend_of_measurable hp.a_lt_b.le hpsi.2.2.2.2
  have hF_m : Measurable (Function.uncurry (boundedTimeFieldExtend hp.a_lt_b.le psi.1)) :=
    measurable_boundedTimeFieldExtend_of_measurable hp.a_lt_b.le hpsi.2.2.2.1
  have hprod : StronglyMeasurable (fun q : (ℝ × X) × X ↦
      boundedTimeFieldExtend hp.a_lt_b.le psi.2 q.1.1 q.1.2 * W q.1.1 q.1.2 q.2 *
        boundedTimeFieldExtend hp.a_lt_b.le psi.1 q.1.1 q.2) := by
    have h1 : Measurable (fun q : (ℝ × X) × X ↦
        boundedTimeFieldExtend hp.a_lt_b.le psi.2 q.1.1 q.1.2) := hG_m.comp measurable_fst
    have h2 : Measurable (fun q : (ℝ × X) × X ↦ W q.1.1 q.1.2 q.2) :=
      hp.W_meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have h3 : Measurable (fun q : (ℝ × X) × X ↦
        boundedTimeFieldExtend hp.a_lt_b.le psi.1 q.1.1 q.2) :=
      hF_m.comp (measurable_fst.fst.prodMk measurable_snd)
    exact ((h1.mul h2).mul h3).stronglyMeasurable
  exact (hprod.integral_prod_right' (ν := μ)).measurable

private lemma intervalIntegrable_window_flux {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga)
    {psi : BoundedTimePair X a b} (hpsi : psi ∈ memoryWindowInvariantSet a b M ga) (x : X) :
    IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x) volume a b := by
  have : IsFiniteMeasure μ := hp.isFiniteMeasure
  have hmeas : Measurable (fun tau ↦ fireSpreadingFlux μ
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x) :=
    (measurable_window_flux hp hpsi).comp (measurable_id.prodMk measurable_const)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp.a_lt_b.le]
  refine Integrable.mono' (integrable_const (M_bar * (M_bar * μ.real Set.univ * W_bar)))
    hmeas.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun tau htau ↦ ?_
  have htau_ab : tau ∈ Icc a b := ⟨htau.1.le, htau.2⟩
  have hGx : 0 ≤ boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x ∧
      boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x ≤ M_bar := by
    rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.2 htau_ab]
    have hg := hpsi.1 ⟨tau, htau_ab⟩ x
    exact ⟨hg.1, hg.2.trans (by
      linarith [hp.HF_nonneg a (left_mem_Icc.mpr hp.a_lt_b.le) x,
        hp.HF_add_ga_le a (left_mem_Icc.mpr hp.a_lt_b.le) x, hp.M_le x])⟩
  have hF_bounds : ∀ y,
      0 ≤ boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y ∧
      boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y ≤ M_bar := fun y ↦ by
    rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.1 htau_ab]
    have hf := hpsi.2.2.1 ⟨tau, htau_ab⟩ y
    exact ⟨hf.1, hf.2.trans (hp.M_le y)⟩
  have hnn := fireSpreadingFlux_nonneg (μ := μ) hGx.1 (hp.W_nonneg tau htau_ab x)
    fun y ↦ (hF_bounds y).1
  have hle := fireSpreadingFlux_le_mul (μ := μ) hGx.1
    (fun y ↦ ⟨hp.W_nonneg tau htau_ab x y, hp.W_le tau htau_ab x y⟩) hF_bounds
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle.trans (mul_le_mul_of_nonneg_right hGx.2
    (mul_nonneg (mul_nonneg hp.M_bar_nonneg ENNReal.toReal_nonneg) hp.W_bar_nonneg))

/-- Continuity, monotonicity, uniform bounds, and spatial measurability of `memoryWindowOpF` and
`memoryWindowOpG` on `memoryWindowInvariantSet a b M ga`. -/
theorem memoryWindowOp_self_properties {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga)
    {psi : BoundedTimePair X a b} (hpsi : psi ∈ memoryWindowInvariantSet a b M ga) :
    (∀ x, ContinuousOn (fun t ↦ memoryWindowOpF μ W pi a H_F
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x) (Icc a b)) ∧
    (∀ x, ContinuousOn (fun t ↦ memoryWindowOpG μ W a ga
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x) (Icc a b)) ∧
    (∀ t ∈ Icc a b, ∀ x, 0 ≤ memoryWindowOpG μ W a ga
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x ∧
      memoryWindowOpG μ W a ga
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x ≤ ga x) ∧
    (∀ x, AntitoneOn (fun t ↦ memoryWindowOpG μ W a ga
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x) (Icc a b)) ∧
    (∀ t ∈ Icc a b, ∀ x, 0 ≤ memoryWindowOpF μ W pi a H_F
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x ∧
      memoryWindowOpF μ W pi a H_F
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x ≤ M x) ∧
    (∀ t ∈ Icc a b, Measurable (fun x ↦ memoryWindowOpF μ W pi a H_F
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x)) ∧
    (∀ t ∈ Icc a b, Measurable (fun x ↦ memoryWindowOpG μ W a ga
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x)) := by
  have : IsFiniteMeasure μ := hp.isFiniteMeasure
  have hflux_ab := intervalIntegrable_window_flux hp hpsi
  have hflux_bounds : ∀ tau ∈ Icc a b, ∀ x,
      0 ≤ fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x ∧
      fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x ≤
        ga x * (M_bar * μ.real Set.univ * W_bar) := by
    intro tau htau x
    have hGx : 0 ≤ boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x ∧
        boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x ≤ ga x := by
      simpa only [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.2 htau] using
        hpsi.1 ⟨tau, htau⟩ x
    have hF_bounds : ∀ y,
        0 ≤ boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y ∧
        boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y ≤ M_bar := fun y ↦ by
      rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.1 htau]
      have hf := hpsi.2.2.1 ⟨tau, htau⟩ y
      exact ⟨hf.1, hf.2.trans (hp.M_le y)⟩
    have hnn := fireSpreadingFlux_nonneg (μ := μ) hGx.1 (hp.W_nonneg tau htau x)
      fun y ↦ (hF_bounds y).1
    have hle := fireSpreadingFlux_le_mul (μ := μ) hGx.1
      (fun y ↦ ⟨hp.W_nonneg tau htau x y, hp.W_le tau htau x y⟩) hF_bounds
    exact ⟨hnn, hle.trans (mul_le_mul_of_nonneg_right hGx.2
      (mul_nonneg (mul_nonneg hp.M_bar_nonneg ENNReal.toReal_nonneg) hp.W_bar_nonneg))⟩
  have hI_bounds : ∀ t ∈ Icc a b, ∀ x,
      0 ≤ (∫ tau in a..t, fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x) ∧
      (∫ tau in a..t, fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x) ≤ ga x := by
    intro t ht x
    have hint_at : IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x) volume a t :=
      (hflux_ab x).mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le hp.a_lt_b.le]; exact ht))
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun tau htau ↦
      (hflux_bounds tau ⟨htau.1, htau.2.trans ht.2⟩ x).1, ?_⟩
    have hmono := intervalIntegral.integral_mono_on ht.1 hint_at intervalIntegrable_const
      fun tau htau ↦ (hflux_bounds tau ⟨htau.1, htau.2.trans ht.2⟩ x).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hcoeff : 0 ≤ ga x * (M_bar * μ.real Set.univ * W_bar) :=
      mul_nonneg (hp.ga_nonneg x)
        (mul_nonneg (mul_nonneg hp.M_bar_nonneg ENNReal.toReal_nonneg) hp.W_bar_nonneg)
    have hlen : (t - a) * (ga x * (M_bar * μ.real Set.univ * W_bar)) ≤
        (b - a) * (ga x * (M_bar * μ.real Set.univ * W_bar)) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) hcoeff
    have hhalf := hp.half_step_lt
    nlinarith [hp.ga_nonneg x, hmono, hlen]
  have hF_cont : ∀ x, ContinuousOn (fun t ↦ memoryWindowOpF μ W pi a H_F
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x) (Icc a b) := by
    intro x
    let g : ℝ → ℝ := fun tau ↦ if tau ∈ Icc a b then fireSpreadingFlux μ
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x else 0
    have hg_meas : Measurable g :=
      Measurable.ite measurableSet_Icc
        ((measurable_window_flux hp hpsi).comp (measurable_id.prodMk measurable_const))
        measurable_const
    have hg_bdd : ∀ R ≥ 0, ∃ C ≥ 0, ∀ tau ∈ Icc a (a + R), |g tau| ≤ C := by
      refine fun R _ ↦ ⟨M_bar * (M_bar * μ.real Set.univ * W_bar),
        mul_nonneg hp.M_bar_nonneg
          (mul_nonneg (mul_nonneg hp.M_bar_nonneg ENNReal.toReal_nonneg) hp.W_bar_nonneg),
        fun tau _ ↦ ?_⟩
      dsimp [g]; split_ifs with htau
      · have hb := hflux_bounds tau htau x
        rw [abs_of_nonneg hb.1]
        exact hb.2.trans (mul_le_mul_of_nonneg_right
          (by linarith [hp.HF_nonneg a (left_mem_Icc.mpr hp.a_lt_b.le) x,
            hp.HF_add_ga_le a (left_mem_Icc.mpr hp.a_lt_b.le) x, hp.M_le x])
          (mul_nonneg (mul_nonneg hp.M_bar_nonneg ENNReal.toReal_nonneg) hp.W_bar_nonneg))
      · simp only [abs_zero]
        exact mul_nonneg hp.M_bar_nonneg
          (mul_nonneg (mul_nonneg hp.M_bar_nonneg ENNReal.toReal_nonneg) hp.W_bar_nonneg)
    have hvol := (continuousOn_volterra_shifted_of_locally_bdd a hg_meas hg_bdd hp.pi_cont).mono
      (fun _ h ↦ h.1 : Icc a b ⊆ Ici a)
    refine ((hp.HF_cont x).add hvol).congr fun t ht ↦ ?_
    rw [memoryWindowOpF_def]; dsimp only [Pi.add_apply]; congr 1
    refine intervalIntegral.integral_congr fun tau htau ↦ ?_
    rw [uIcc_of_le ht.1] at htau
    have htau_ab : tau ∈ Icc a b := ⟨htau.1, htau.2.trans ht.2⟩
    dsimp [g]; simp [htau_ab]
  have hG_cont : ∀ x, ContinuousOn (fun t ↦ memoryWindowOpG μ W a ga
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x) (Icc a b) := by
    intro x
    have hI_c : ContinuousOn (fun t ↦ ∫ tau in a..t, fireSpreadingFlux μ
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x) (Icc a b) := by
      rw [← uIcc_of_le hp.a_lt_b.le]
      exact intervalIntegral.continuousOn_primitive_interval' (hflux_ab x) left_mem_uIcc
    simp_rw [memoryWindowOpG_def]
    exact continuousOn_const.sub hI_c
  have hF_meas : ∀ t ∈ Icc a b, Measurable (fun x ↦ memoryWindowOpF μ W pi a H_F
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x) := by
    intro t ht
    have hprod_m : StronglyMeasurable (fun p : X × ℝ ↦
        (Ioc a t).indicator (fun tau ↦ fireSpreadingFlux μ
          (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
          (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau p.1 * pi (t - tau)) p.2) := by
      have hf_m : Measurable (fun p : X × ℝ ↦ fireSpreadingFlux μ
          (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
          (boundedTimeFieldExtend hp.a_lt_b.le psi.1) p.2 p.1 * pi (t - p.2)) :=
        ((measurable_window_flux hp hpsi).comp measurable_swap).mul
          ((hp.pi_cont.comp (continuous_const.sub continuous_id)).measurable.comp measurable_snd)
      exact (hf_m.indicator (measurableSet_Ioc.preimage measurable_snd)).stronglyMeasurable
    have hint_m : Measurable (fun x ↦ ∫ tau in a..t, fireSpreadingFlux μ
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x * pi (t - tau)) := by
      have h := (hprod_m.integral_prod_right' (ν := volume)).measurable
      have hcongr : (fun x ↦ ∫ tau in a..t, fireSpreadingFlux μ
          (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
          (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x * pi (t - tau)) =
          fun x ↦ ∫ tau : ℝ, (Ioc a t).indicator (fun tau ↦ fireSpreadingFlux μ
            (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
            (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x * pi (t - tau)) tau := by
        ext x; rw [intervalIntegral.integral_of_le ht.1, integral_indicator measurableSet_Ioc]
      rw [hcongr]; exact h
    simp_rw [memoryWindowOpF_def]
    exact (hp.HF_meas t ht).add hint_m
  have hG_meas : ∀ t ∈ Icc a b, Measurable (fun x ↦ memoryWindowOpG μ W a ga
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x) := by
    intro t ht
    have hprod_m : StronglyMeasurable (fun p : X × ℝ ↦
        (Ioc a t).indicator (fun tau ↦ fireSpreadingFlux μ
          (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
          (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau p.1) p.2) :=
      (((measurable_window_flux hp hpsi).comp measurable_swap).indicator
        (measurableSet_Ioc.preimage measurable_snd)).stronglyMeasurable
    have hint_m : Measurable (fun x ↦ ∫ tau in a..t, fireSpreadingFlux μ
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x) := by
      have h := (hprod_m.integral_prod_right' (ν := volume)).measurable
      have hcongr : (fun x ↦ ∫ tau in a..t, fireSpreadingFlux μ
          (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
          (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x) =
          fun x ↦ ∫ tau : ℝ, (Ioc a t).indicator (fun tau ↦ fireSpreadingFlux μ
            (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
            (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x) tau := by
        ext x; rw [intervalIntegral.integral_of_le ht.1, integral_indicator measurableSet_Ioc]
      rw [hcongr]; exact h
    simp_rw [memoryWindowOpG_def]
    exact hp.ga_meas.sub hint_m
  refine ⟨hF_cont, hG_cont, fun t ht x ↦ ?_, fun x t1 ht1 t2 ht2 hle ↦ ?_,
    fun t ht x ↦ ?_, hF_meas, hG_meas⟩
  · obtain ⟨h0, h1⟩ := hI_bounds t ht x
    rw [memoryWindowOpG_def]; exact ⟨by linarith, by linarith⟩
  · dsimp only
    rw [memoryWindowOpG_def, memoryWindowOpG_def]
    have h1 := (hflux_ab x).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hp.a_lt_b.le]; exact ht1))
    have h2 : IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x) volume t1 t2 := by
      refine (hflux_ab x).mono_set ?_
      rw [uIcc_of_le hp.a_lt_b.le, uIcc_of_le hle]
      exact Icc_subset_Icc ht1.1 ht2.2
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have hrem : 0 ≤ ∫ tau in t1..t2, fireSpreadingFlux μ
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x :=
      intervalIntegral.integral_nonneg hle fun tau htau ↦
        (hflux_bounds tau ⟨ht1.1.trans htau.1, htau.2.trans ht2.2⟩ x).1
    linarith
  · obtain ⟨hI0, hI1⟩ := hI_bounds t ht x
    have hint_at := (hflux_ab x).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hp.a_lt_b.le]; exact ht))
    have hpi_cont : ContinuousOn (fun tau ↦ pi (t - tau)) (uIcc a t) :=
      (hp.pi_cont.comp (continuous_const.sub continuous_id)).continuousOn
    have hint_pi := hint_at.mul_continuousOn hpi_cont
    have hnn : 0 ≤ ∫ tau in a..t, fireSpreadingFlux μ
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x * pi (t - tau) :=
      intervalIntegral.integral_nonneg ht.1 fun tau htau ↦
        mul_nonneg (hflux_bounds tau ⟨htau.1, htau.2.trans ht.2⟩ x).1
          (hp.pi_bounds (t - tau) (sub_nonneg.mpr htau.2)).1
    have hle : (∫ tau in a..t, fireSpreadingFlux μ
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x * pi (t - tau)) ≤
        ∫ tau in a..t, fireSpreadingFlux μ
          (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
          (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau x :=
      intervalIntegral.integral_mono_on ht.1 hint_pi hint_at fun tau htau ↦
        mul_le_of_le_one_right (hflux_bounds tau ⟨htau.1, htau.2.trans ht.2⟩ x).1
          (hp.pi_bounds (t - tau) (sub_nonneg.mpr htau.2)).2
    rw [memoryWindowOpF_def]
    exact ⟨by linarith [hp.HF_nonneg t ht x], by linarith [hp.HF_add_ga_le t ht x]⟩

/-- Shifted memory integral operator $\mathcal{T}_{[a, b]}$ acting as a self-map on the
complete nonempty invariant subset $S_{[a, b]}$. -/
@[expose] noncomputable def memoryWindowMap {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga)
    (psi : memoryWindowInvariantSet a b M ga) :
    memoryWindowInvariantSet a b M ga :=
  let hprop := memoryWindowOp_self_properties hp psi.2
  have hF_bdd : ∀ t ∈ Icc a b, ∀ x, |memoryWindowOpF μ W pi a H_F
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.2) t x| ≤ M_bar := fun _ ht x ↦ by
    have hb := hprop.2.2.2.2.1 _ ht x
    rw [abs_of_nonneg hb.1]; exact hb.2.trans (hp.M_le x)
  have hG_bdd : ∀ t ∈ Icc a b, ∀ x, |memoryWindowOpG μ W a ga
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.2) t x| ≤ M_bar := fun _ ht x ↦ by
    have hb := hprop.2.2.1 _ ht x
    rw [abs_of_nonneg hb.1]
    exact hb.2.trans (by
      linarith [hp.HF_nonneg a (left_mem_Icc.mpr hp.a_lt_b.le) x,
        hp.HF_add_ga_le a (left_mem_Icc.mpr hp.a_lt_b.le) x, hp.M_le x])
  ⟨(boundedTimeFieldMk (memoryWindowOpF μ W pi a H_F
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.2)) hprop.1 M_bar hF_bdd,
    boundedTimeFieldMk (memoryWindowOpG μ W a ga
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.2)) hprop.2.1 M_bar hG_bdd),
    (mem_memoryWindowInvariantSet_iff a b M ga _).mpr
      ⟨fun t x ↦ hprop.2.2.1 t.1 t.2 x,
       fun x t1 t2 hle ↦ hprop.2.2.2.1 x t1.2 t2.2 hle,
       fun t x ↦ hprop.2.2.2.2.1 t.1 t.2 x,
       fun t ↦ hprop.2.2.2.2.2.1 t.1 t.2,
       fun t ↦ hprop.2.2.2.2.2.2 t.1 t.2⟩⟩

/-- Pointwise evaluation of the firing component of `memoryWindowMap`. -/
@[simp, grind =]
theorem memoryWindowMap_fst_apply {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga)
    (psi : memoryWindowInvariantSet a b M ga) (x : X) (t : Icc a b) :
    (memoryWindowMap hp psi).1.1 x t =
      memoryWindowOpF μ W pi a H_F
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1.2) t.1 x := rfl

/-- Pointwise evaluation of the green component of `memoryWindowMap`. -/
@[simp, grind =]
theorem memoryWindowMap_snd_apply {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga)
    (psi : memoryWindowInvariantSet a b M ga) (x : X) (t : Icc a b) :
    (memoryWindowMap hp psi).1.2 x t =
      memoryWindowOpG μ W a ga
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1.2) t.1 x := rfl

end WindowSelfMap

/-! ### 2. Bilinear Contraction Estimate, Local Fixed Point, and Short-Time Bridge -/

section WindowContraction

variable {X : Type*} [MeasurableSpace X]

private lemma abs_window_flux_sub_le {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga)
    {psi1 psi2 : BoundedTimePair X a b}
    (h1 : psi1 ∈ memoryWindowInvariantSet a b M ga)
    (h2 : psi2 ∈ memoryWindowInvariantSet a b M ga)
    {tau : ℝ} (htau : tau ∈ Icc a b) (x : X) :
    |fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi1.1) tau x -
      fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi2.1) tau x| ≤
      2 * M_bar * μ.real Set.univ * W_bar * ‖psi1 - psi2‖ := by
  have : IsFiniteMeasure μ := hp.isFiniteMeasure
  have hy1 := integrable_window_flux_y hp h1 htau x
  have hy2 := integrable_window_flux_y hp h2 htau x
  rw [fireSpreadingFlux_def, fireSpreadingFlux_def, ← integral_sub hy1 hy2]
  have hpt : ∀ y,
      ‖boundedTimeFieldExtend hp.a_lt_b.le psi1.2 tau x * W tau x y *
          boundedTimeFieldExtend hp.a_lt_b.le psi1.1 tau y -
        boundedTimeFieldExtend hp.a_lt_b.le psi2.2 tau x * W tau x y *
          boundedTimeFieldExtend hp.a_lt_b.le psi2.1 tau y‖ ≤
        2 * M_bar * W_bar * ‖psi1 - psi2‖ := by
    intro y
    set g1 := boundedTimeFieldExtend hp.a_lt_b.le psi1.2 tau x
    set g2 := boundedTimeFieldExtend hp.a_lt_b.le psi2.2 tau x
    set f1 := boundedTimeFieldExtend hp.a_lt_b.le psi1.1 tau y
    set f2 := boundedTimeFieldExtend hp.a_lt_b.le psi2.1 tau y
    have hg_diff : |g1 - g2| ≤ ‖psi1 - psi2‖ :=
      (abs_sub_boundedTimeFieldExtend_le_norm hp.a_lt_b.le psi1.2 psi2.2 tau x).trans
        (by rw [Prod.norm_def]; exact le_max_right _ _)
    have hf_diff : |f1 - f2| ≤ ‖psi1 - psi2‖ :=
      (abs_sub_boundedTimeFieldExtend_le_norm hp.a_lt_b.le psi1.1 psi2.1 tau y).trans
        (by rw [Prod.norm_def]; exact le_max_left _ _)
    have hf2_b : 0 ≤ f2 ∧ f2 ≤ M_bar := by
      rw [show f2 = boundedTimeFieldExtend hp.a_lt_b.le psi2.1 tau y from rfl,
        boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi2.1 htau]
      have hf := h2.2.2.1 ⟨tau, htau⟩ y
      exact ⟨hf.1, hf.2.trans (hp.M_le y)⟩
    have hg1_b : 0 ≤ g1 ∧ g1 ≤ M_bar := by
      rw [show g1 = boundedTimeFieldExtend hp.a_lt_b.le psi1.2 tau x from rfl,
        boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi1.2 htau]
      have hg := h1.1 ⟨tau, htau⟩ x
      exact ⟨hg.1, hg.2.trans (by
        linarith [hp.HF_nonneg a (left_mem_Icc.mpr hp.a_lt_b.le) x,
          hp.HF_add_ga_le a (left_mem_Icc.mpr hp.a_lt_b.le) x, hp.M_le x])⟩
    have hW_b : 0 ≤ W tau x y ∧ W tau x y ≤ W_bar :=
      ⟨hp.W_nonneg tau htau x y, hp.W_le tau htau x y⟩
    have hid : g1 * W tau x y * f1 - g2 * W tau x y * f2 =
        (g1 - g2) * f2 * W tau x y + (f1 - f2) * g1 * W tau x y := by ring
    rw [Real.norm_eq_abs, hid]
    calc |(g1 - g2) * f2 * W tau x y + (f1 - f2) * g1 * W tau x y|
        ≤ |g1 - g2| * f2 * W tau x y + |f1 - f2| * g1 * W tau x y := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hf2_b.1, abs_of_nonneg hW_b.1,
            abs_mul, abs_mul, abs_of_nonneg hg1_b.1, abs_of_nonneg hW_b.1]
      _ ≤ ‖psi1 - psi2‖ * M_bar * W_bar + ‖psi1 - psi2‖ * M_bar * W_bar :=
          add_le_add
            (mul_le_mul (mul_le_mul hg_diff hf2_b.2 hf2_b.1 (norm_nonneg _)) hW_b.2 hW_b.1
              (mul_nonneg (norm_nonneg _) hp.M_bar_nonneg))
            (mul_le_mul (mul_le_mul hf_diff hg1_b.2 hg1_b.1 (norm_nonneg _)) hW_b.2 hW_b.1
              (mul_nonneg (norm_nonneg _) hp.M_bar_nonneg))
      _ = 2 * M_bar * W_bar * ‖psi1 - psi2‖ := by ring
  calc |∫ y, (boundedTimeFieldExtend hp.a_lt_b.le psi1.2 tau x * W tau x y *
            boundedTimeFieldExtend hp.a_lt_b.le psi1.1 tau y -
          boundedTimeFieldExtend hp.a_lt_b.le psi2.2 tau x * W tau x y *
            boundedTimeFieldExtend hp.a_lt_b.le psi2.1 tau y) ∂μ|
      ≤ ∫ y, ‖boundedTimeFieldExtend hp.a_lt_b.le psi1.2 tau x * W tau x y *
            boundedTimeFieldExtend hp.a_lt_b.le psi1.1 tau y -
          boundedTimeFieldExtend hp.a_lt_b.le psi2.2 tau x * W tau x y *
            boundedTimeFieldExtend hp.a_lt_b.le psi2.1 tau y‖ ∂μ :=
        (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ _, (2 * M_bar * W_bar * ‖psi1 - psi2‖) ∂μ :=
        integral_mono (hy1.sub hy2).norm (integrable_const _) hpt
    _ = 2 * M_bar * μ.real Set.univ * W_bar * ‖psi1 - psi2‖ := by
        rw [integral_const, smul_eq_mul]; ring

/-- Bilinear difference bound on `memoryWindowOpF`: for any $\psi_1, \psi_2 \in S_{[a, b]}$,
$t \in [a, b]$, and $\mathbf{x} \in X$:
$|\widetilde{\psi}_1^F(t, \mathbf{x}) - \widetilde{\psi}_2^F(t, \mathbf{x})| \le
2 \overline{M}\,\mu.\mathrm{real}(X)\,\overline{W}\,(b - a)\,\|\psi_1 - \psi_2\|_\infty$. -/
theorem abs_memoryWindowOpF_sub_le {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga)
    {psi1 psi2 : BoundedTimePair X a b}
    (h1 : psi1 ∈ memoryWindowInvariantSet a b M ga)
    (h2 : psi2 ∈ memoryWindowInvariantSet a b M ga)
    {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    |memoryWindowOpF μ W pi a H_F
        (boundedTimeFieldExtend hp.a_lt_b.le psi1.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) t x -
      memoryWindowOpF μ W pi a H_F
        (boundedTimeFieldExtend hp.a_lt_b.le psi2.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) t x| ≤
      2 * M_bar * μ.real Set.univ * W_bar * (b - a) * ‖psi1 - psi2‖ := by
  have : IsFiniteMeasure μ := hp.isFiniteMeasure
  have hpi_cont : ContinuousOn (fun tau ↦ pi (t - tau)) (uIcc a t) :=
    (hp.pi_cont.comp (continuous_const.sub continuous_id)).continuousOn
  have hint1 : IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ
      (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) W
      (boundedTimeFieldExtend hp.a_lt_b.le psi1.1) tau x * pi (t - tau)) volume a t :=
    ((intervalIntegrable_window_flux hp h1 x).mono_set
      (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le hp.a_lt_b.le]; exact ht))).mul_continuousOn hpi_cont
  have hint2 : IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ
      (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) W
      (boundedTimeFieldExtend hp.a_lt_b.le psi2.1) tau x * pi (t - tau)) volume a t :=
    ((intervalIntegrable_window_flux hp h2 x).mono_set
      (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le hp.a_lt_b.le]; exact ht))).mul_continuousOn hpi_cont
  rw [memoryWindowOpF_def, memoryWindowOpF_def, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub hint1 hint2]
  calc |∫ tau in a..t, (fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) W
            (boundedTimeFieldExtend hp.a_lt_b.le psi1.1) tau x * pi (t - tau) -
          fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) W
            (boundedTimeFieldExtend hp.a_lt_b.le psi2.1) tau x * pi (t - tau))|
      ≤ ∫ tau in a..t, ‖fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) W
            (boundedTimeFieldExtend hp.a_lt_b.le psi1.1) tau x * pi (t - tau) -
          fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) W
            (boundedTimeFieldExtend hp.a_lt_b.le psi2.1) tau x * pi (t - tau)‖ :=
        (Real.norm_eq_abs _).symm ▸ intervalIntegral.norm_integral_le_integral_norm ht.1
    _ ≤ ∫ _ in a..t, (2 * M_bar * μ.real Set.univ * W_bar * ‖psi1 - psi2‖) := by
        refine intervalIntegral.integral_mono_on ht.1 (hint1.sub hint2).norm
          intervalIntegrable_const fun tau htau ↦ ?_
        have hpi_b := hp.pi_bounds (t - tau) (sub_nonneg.mpr htau.2)
        rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpi_b.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hpi_b.2 |>.trans
          (abs_window_flux_sub_le hp h1 h2 ⟨htau.1, htau.2.trans ht.2⟩ x)
    _ = (t - a) * (2 * M_bar * μ.real Set.univ * W_bar * ‖psi1 - psi2‖) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (b - a) * (2 * M_bar * μ.real Set.univ * W_bar * ‖psi1 - psi2‖) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a)
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hp.M_bar_nonneg)
            ENNReal.toReal_nonneg) hp.W_bar_nonneg) (norm_nonneg _))
    _ = 2 * M_bar * μ.real Set.univ * W_bar * (b - a) * ‖psi1 - psi2‖ := by ring

/-- Bilinear difference bound on `memoryWindowOpG`: for any $\psi_1, \psi_2 \in S_{[a, b]}$,
$t \in [a, b]$, and $\mathbf{x} \in X$:
$|\widetilde{\psi}_1^G(t, \mathbf{x}) - \widetilde{\psi}_2^G(t, \mathbf{x})| \le
2 \overline{M}\,\mu.\mathrm{real}(X)\,\overline{W}\,(b - a)\,\|\psi_1 - \psi_2\|_\infty$. -/
theorem abs_memoryWindowOpG_sub_le {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga)
    {psi1 psi2 : BoundedTimePair X a b}
    (h1 : psi1 ∈ memoryWindowInvariantSet a b M ga)
    (h2 : psi2 ∈ memoryWindowInvariantSet a b M ga)
    {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    |memoryWindowOpG μ W a ga
        (boundedTimeFieldExtend hp.a_lt_b.le psi1.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) t x -
      memoryWindowOpG μ W a ga
        (boundedTimeFieldExtend hp.a_lt_b.le psi2.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) t x| ≤
      2 * M_bar * μ.real Set.univ * W_bar * (b - a) * ‖psi1 - psi2‖ := by
  have : IsFiniteMeasure μ := hp.isFiniteMeasure
  have hint1 : IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ
      (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) W
      (boundedTimeFieldExtend hp.a_lt_b.le psi1.1) tau x) volume a t :=
    (intervalIntegrable_window_flux hp h1 x).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hp.a_lt_b.le]; exact ht))
  have hint2 : IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ
      (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) W
      (boundedTimeFieldExtend hp.a_lt_b.le psi2.1) tau x) volume a t :=
    (intervalIntegrable_window_flux hp h2 x).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hp.a_lt_b.le]; exact ht))
  rw [memoryWindowOpG_def, memoryWindowOpG_def, sub_sub_sub_cancel_left, abs_sub_comm,
    ← intervalIntegral.integral_sub hint1 hint2]
  calc |∫ tau in a..t, (fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) W
            (boundedTimeFieldExtend hp.a_lt_b.le psi1.1) tau x -
          fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) W
            (boundedTimeFieldExtend hp.a_lt_b.le psi2.1) tau x)|
      ≤ ∫ tau in a..t, ‖fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) W
            (boundedTimeFieldExtend hp.a_lt_b.le psi1.1) tau x -
          fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) W
            (boundedTimeFieldExtend hp.a_lt_b.le psi2.1) tau x‖ :=
        (Real.norm_eq_abs _).symm ▸ intervalIntegral.norm_integral_le_integral_norm ht.1
    _ ≤ ∫ _ in a..t, (2 * M_bar * μ.real Set.univ * W_bar * ‖psi1 - psi2‖) := by
        refine intervalIntegral.integral_mono_on ht.1 (hint1.sub hint2).norm
          intervalIntegrable_const fun tau htau ↦ ?_
        simpa only [Real.norm_eq_abs] using
          abs_window_flux_sub_le hp h1 h2 ⟨htau.1, htau.2.trans ht.2⟩ x
    _ = (t - a) * (2 * M_bar * μ.real Set.univ * W_bar * ‖psi1 - psi2‖) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (b - a) * (2 * M_bar * μ.real Set.univ * W_bar * ‖psi1 - psi2‖) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a)
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hp.M_bar_nonneg)
            ENNReal.toReal_nonneg) hp.W_bar_nonneg) (norm_nonneg _))
    _ = 2 * M_bar * μ.real Set.univ * W_bar * (b - a) * ‖psi1 - psi2‖ := by ring

/-- Nonnegative contraction constant
$K = \max(2 \overline{M} \cdot \mathrm{area} \cdot \overline{W} \cdot \Delta t, 0) \in
\mathbb{R}_{\ge 0}$ for the shifted memory window operator. -/
def memoryContractionFactor (M_bar area W_bar dt : ℝ) : ℝ≥0 :=
  ⟨max (2 * M_bar * area * W_bar * dt) 0, le_max_right _ _⟩

/-- Strict contraction of `memoryWindowMap hp` on `memoryWindowInvariantSet a b M ga` with
contraction factor $K = 2 \overline{M}\,\mu.\mathrm{real}(X)\,\overline{W}\,(b - a) < 1$. -/
theorem memoryWindowMap_contractingWith {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga) :
    ContractingWith (memoryContractionFactor M_bar (μ.real Set.univ) W_bar (b - a))
      (memoryWindowMap hp) := by
  have hK_eq :
      (memoryContractionFactor M_bar (μ.real Set.univ) W_bar (b - a) : ℝ) =
        2 * M_bar * μ.real Set.univ * W_bar * (b - a) :=
    max_eq_left (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hp.M_bar_nonneg)
      ENNReal.toReal_nonneg) hp.W_bar_nonneg) (sub_nonneg.mpr hp.a_lt_b.le))
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun psi1 psi2 ↦ ?_⟩
  · rw [← NNReal.coe_lt_coe, hK_eq]; exact hp.step_contraction
  · change dist (memoryWindowMap hp psi1).1 (memoryWindowMap hp psi2).1 ≤
      (memoryContractionFactor M_bar (μ.real Set.univ) W_bar (b - a) : ℝ) * dist psi1.1 psi2.1
    rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, hK_eq]
    have hcoeff : 0 ≤ 2 * M_bar * μ.real Set.univ * W_bar * (b - a) := by
      rw [← hK_eq]; exact NNReal.coe_nonneg _
    exact max_le
      (norm_sub_boundedTimeField_le_of_forall_le (mul_nonneg hcoeff (norm_nonneg _)) fun t x ↦ by
        rw [memoryWindowMap_fst_apply, memoryWindowMap_fst_apply]
        exact abs_memoryWindowOpF_sub_le hp psi1.2 psi2.2 t.2 x)
      (norm_sub_boundedTimeField_le_of_forall_le (mul_nonneg hcoeff (norm_nonneg _)) fun t x ↦ by
        rw [memoryWindowMap_snd_apply, memoryWindowMap_snd_apply]
        exact abs_memoryWindowOpG_sub_le hp psi1.2 psi2.2 t.2 x)

/-- Unique local fixed point on $[a, b]$ in $S_{[a, b]}$ obtained from Banach's fixed-point
theorem. -/
@[expose] noncomputable def memoryWindowFixedPt {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga) :
    memoryWindowInvariantSet a b M ga :=
  let : CompleteSpace (memoryWindowInvariantSet a b M ga) :=
    (isComplete_memoryWindowInvariantSet a b M ga).completeSpace_coe
  let : Nonempty (memoryWindowInvariantSet a b M ga) := nonempty_memoryWindowInvariantSet hp
  (memoryWindowMap_contractingWith hp).fixedPoint (memoryWindowMap hp)

/-- `memoryWindowFixedPt hp` is a fixed point of `memoryWindowMap hp`. -/
theorem memoryWindowFixedPt_isFixedPt {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga) :
    IsFixedPt (memoryWindowMap hp) (memoryWindowFixedPt hp) := by
  let : CompleteSpace (memoryWindowInvariantSet a b M ga) :=
    (isComplete_memoryWindowInvariantSet a b M ga).completeSpace_coe
  let : Nonempty (memoryWindowInvariantSet a b M ga) := nonempty_memoryWindowInvariantSet hp
  exact (memoryWindowMap_contractingWith hp).fixedPoint_isFixedPt

/-- Any fixed point of `memoryWindowMap hp` in $S_{[a, b]}$ equals `memoryWindowFixedPt hp`. -/
theorem memoryWindowFixedPt_unique {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga)
    {psi : memoryWindowInvariantSet a b M ga} (hpsi : IsFixedPt (memoryWindowMap hp) psi) :
    psi = memoryWindowFixedPt hp := by
  let : CompleteSpace (memoryWindowInvariantSet a b M ga) :=
    (isComplete_memoryWindowInvariantSet a b M ga).completeSpace_coe
  let : Nonempty (memoryWindowInvariantSet a b M ga) := nonempty_memoryWindowInvariantSet hp
  exact (memoryWindowMap_contractingWith hp).fixedPoint_unique hpsi

/-- Pointwise shifted integral equations satisfied by `memoryWindowFixedPt hp` for all
$t \in [a, b]$ and $\mathbf{x} \in X$. -/
theorem memoryWindowFixedPt_eq {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {a b M_bar W_bar : ℝ} {H_F : ℝ → X → ℝ} {ga : X → ℝ}
    (hp : MemoryWindowAssumptions μ W pi M a b M_bar W_bar H_F ga)
    {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    boundedTimeFieldExtend hp.a_lt_b.le (memoryWindowFixedPt hp).1.1 t x =
      memoryWindowOpF μ W pi a H_F
        (boundedTimeFieldExtend hp.a_lt_b.le (memoryWindowFixedPt hp).1.1)
        (boundedTimeFieldExtend hp.a_lt_b.le (memoryWindowFixedPt hp).1.2) t x ∧
    boundedTimeFieldExtend hp.a_lt_b.le (memoryWindowFixedPt hp).1.2 t x =
      memoryWindowOpG μ W a ga
        (boundedTimeFieldExtend hp.a_lt_b.le (memoryWindowFixedPt hp).1.1)
        (boundedTimeFieldExtend hp.a_lt_b.le (memoryWindowFixedPt hp).1.2) t x := by
  have hfix := memoryWindowFixedPt_isFixedPt hp
  have heq1 : (memoryWindowMap hp (memoryWindowFixedPt hp)).1.1 =
      (memoryWindowFixedPt hp).1.1 :=
    congr_arg (fun z : memoryWindowInvariantSet a b M ga ↦ z.1.1) hfix.eq
  have heq2 : (memoryWindowMap hp (memoryWindowFixedPt hp)).1.2 =
      (memoryWindowFixedPt hp).1.2 :=
    congr_arg (fun z : memoryWindowInvariantSet a b M ga ↦ z.1.2) hfix.eq
  refine ⟨?_, ?_⟩
  · rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le _ ht]
    conv_lhs => rw [← heq1]
    exact memoryWindowMap_fst_apply hp (memoryWindowFixedPt hp) x ⟨t, ht⟩
  · rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le _ ht]
    conv_lhs => rw [← heq2]
    exact memoryWindowMap_snd_apply hp (memoryWindowFixedPt hp) x ⟨t, ht⟩

/-- Bridge on the initial short window $[0, \overline{t}]$: for any globally admissible extension
$(\psi^F, \psi^G) \in S$ coinciding on $[0, \overline{t}]$ with a window field pair
$(\psi_1, \psi_2)$, `memoryWindowOpF` and `memoryWindowOpG` agree identically on
$[0, \overline{t}]$ with the cutoff memory operators `memoryOperatorTF` and
`memoryOperatorTG`. -/
theorem memoryWindowOp_zero_eq_memoryOperatorT {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M psiF0 psiG0 : X → ℝ} {t_bar M_bar W_bar : ℝ}
    (hp : MemoryWindowAssumptions μ W pi M 0 t_bar M_bar W_bar
      (fun t x ↦ psiF0 x * pi t) psiG0)
    (hW_all : ∀ s ≥ 0, ∀ x y, 0 ≤ W s x y ∧ W s x y ≤ W_bar)
    {psiF psiG : ℝ → X → ℝ} (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    {psi : BoundedTimePair X 0 t_bar}
    (hext : ∀ t ∈ Icc 0 t_bar, ∀ x,
      psiF t x = boundedTimeFieldExtend hp.a_lt_b.le psi.1 t x ∧
      psiG t x = boundedTimeFieldExtend hp.a_lt_b.le psi.2 t x)
    {t : ℝ} (ht : t ∈ Icc 0 t_bar) (x : X) :
    memoryWindowOpF μ W pi 0 (fun s y ↦ psiF0 y * pi s)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x =
      memoryOperatorTF μ W pi psiF psiG t x ∧
    memoryWindowOpG μ W 0 psiG0
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x =
      memoryOperatorTG μ W psiF psiG t x := by
  have : IsFiniteMeasure μ := hp.isFiniteMeasure
  have hflux_eq : ∀ tau ∈ Icc 0 t_bar, ∀ y,
      fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1) tau y =
      fireSpreadingFlux μ psiG W psiF tau y := by
    intro tau htau y
    rw [fireSpreadingFlux_def, fireSpreadingFlux_def]
    congr 1; ext z
    rw [(hext tau htau y).2, (hext tau htau z).1]
  have ha_int : ∀ s ≥ 0,
      IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s :=
    fun _ hs ↦ intervalIntegrable_fireSpreadingFlux_of_admissible hS hp.M_le hW_all hp.W_meas x hs
  have hshort : M_bar * (μ univ).toReal * W_bar * t_bar ≤ 1 := by
    have hhalf := hp.half_step_lt
    rw [sub_zero, Measure.real_def] at hhalf
    linarith
  obtain ⟨_, _, hTF, hTG⟩ := memoryOperatorT_eq_uncut_of_short_time
    (M := M) (psiF0 := psiF0) (psiG0 := psiG0) (M_bar := M_bar) (W_bar := W_bar)
    hS hp.M_le (fun s hs z ↦ hW_all s hs x z) ha_int hp.pi_cont hshort ht
  refine ⟨?_, ?_⟩
  · rw [memoryWindowOpF_def, hTF, hS.init_F x, memorySurvivingIgnited_def]
    congr 1
    refine intervalIntegral.integral_congr fun tau htau ↦ ?_
    rw [uIcc_of_le ht.1] at htau
    rw [hflux_eq tau ⟨htau.1, htau.2.trans ht.2⟩ x]
  · rw [memoryWindowOpG_def, hTG, hS.init_G x, cumulativeIgnitedDensity_def]
    congr 1
    refine intervalIntegral.integral_congr fun tau htau ↦ ?_
    rw [uIcc_of_le ht.1] at htau
    rw [hflux_eq tau ⟨htau.1, htau.2.trans ht.2⟩ x]

end WindowContraction

end Papers.arxiv_2309_00660

end
