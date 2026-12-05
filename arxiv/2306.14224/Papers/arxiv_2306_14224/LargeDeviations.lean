module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Papers.arxiv_2306_14224.RiskSensitiveUpper

/-!
# Large Deviation Upper Bounds for Discounted Empirical Measures (`Section 5`, Appendix)

Formalization of the Appendix (`\label{secA1}`, Lemma `\ref{alem1}`, Theorem `\ref{athm1}`,
Lemma `\ref{linv}`, and Lemma `\ref{alem3}`) of Łukasz Stettner, *Long run stochastic control
problems with general discounting* (`arXiv:2306.14224`, Section 5 lines 783–900).

## Main declarations

- `Papers.«arxiv-2306.14224».discountedEmpiricalMeasure`: the normalized discounted empirical
  occupation measure $S_k^n(\omega) \in \mathcal{P}(E)$.
- `Papers.«arxiv-2306.14224».discountedEmpiricalLaw`: the pushforward law $Q_{k,x}^n$ of $S_k^n$
  in $\mathcal{P}(\mathcal{P}(E))$.
- `Papers.«arxiv-2306.14224».dvRateFunctional` & `dvRateFunctionalBounded`: the Donsker–Varadhan
  rate functionals $I(\nu)$ and $I_d(\nu)$.
- `Papers.«arxiv-2306.14224».SatisfiesD1`: absolute continuity with continuous positive density
  bounded away from $0$ and $\infty$ (`\eqref{D.1}`).
- `Papers.«arxiv-2306.14224».alem1`: compactness of sublevel sets $\{\zeta \in \mathcal{P}(E) :
  I(\zeta) \le q\}$ when $E$ is compact or Polish with `\eqref{D.1}`.
- `Papers.«arxiv-2306.14224».athm1_compact` & `athm1_closed`: Donsker–Varadhan large deviation
  upper bound (`\label{athm1}`) for compact sets $C \subset \mathcal{P}(E)$ and for closed sets
  $C \subset \mathcal{P}(E)$ under `\eqref{D.1}`.
- `Papers.«arxiv-2306.14224».linv`: characterization $I(\nu) = 0 \iff \nu$ is invariant for the
  transition operator (`\label{linv}`).
- `Papers.«arxiv-2306.14224».alem3`: strict positivity $\inf_{\zeta \in C} I(\zeta) > 0$ on
  nonempty closed sets $C \subset \mathcal{P}(E)$ avoiding the unique invariant measure
  (`\label{alem3}`).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2306_14224

/-! ### 1. Discounted Empirical Measures $S_k^n$ and Laws $Q_{k,x}^n$ -/

section EmpiricalMeasures

variable {E U : Type*} [MeasurableSpace E]

/-- Raw measure underlying the discounted empirical occupation measure
$$S_k^n(\omega)(B) = \left(\sum_{i=k}^{n+k-1} \phi(i)\right)^{-1}
  \sum_{i=k}^{n+k-1} \phi(i) \mathbf{1}_B(X_{i-k}).$$ -/
def discountedEmpiricalRawMeasure (φ : ℕ → ℝ) (k n : ℕ) (ω : ℕ → E × U) : Measure E :=
  ENNReal.ofReal (discountPartialSum φ k n)⁻¹ •
    ∑ j ∈ Finset.range n, ENNReal.ofReal (φ (k + j)) • Measure.dirac (ω j).1

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (B : Set α) :
    (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

lemma isProbabilityMeasure_discountedEmpiricalRawMeasure {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ)
    (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → E × U) :
    IsProbabilityMeasure (discountedEmpiricalRawMeasure φ k n ω) := by
  have hsum_pos := hφ.partialSum_pos k hn
  refine ⟨?_⟩
  unfold discountedEmpiricalRawMeasure
  rw [smul_apply, finset_sum_measure_apply, smul_eq_mul]
  have hsum_enn :
      (∑ j ∈ Finset.range n, (ENNReal.ofReal (φ (k + j)) • Measure.dirac (ω j).1) Set.univ) =
        ENNReal.ofReal (discountPartialSum φ k n) := by
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hφ.nonneg (k + j)),
      discountPartialSum_def, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_right]
  rw [hsum_enn, ← ENNReal.ofReal_mul (inv_nonneg.mpr hsum_pos.le),
    inv_mul_cancel₀ hsum_pos.ne', ENNReal.ofReal_one]

/-- Discounted empirical occupation measure $S_k^n(\omega) \in \mathcal{P}(E)$. -/
def discountedEmpiricalMeasure {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ)
    (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → E × U) : ProbabilityMeasure E :=
  ⟨discountedEmpiricalRawMeasure φ k n ω,
    isProbabilityMeasure_discountedEmpiricalRawMeasure hφ k hn ω⟩

private lemma integrable_finset_sum_smul_dirac [MeasurableSingletonClass E]
    (s : Finset ℕ) (w : ℕ → ℝ) (pt : ℕ → E) (g : E → ℝ) :
    Integrable g (∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (pt j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

private lemma integral_finset_sum_smul_dirac [MeasurableSingletonClass E]
    (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (pt : ℕ → E) (g : E → ℝ) :
    ∫ y, g y ∂(∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (pt j)) =
      ∑ j ∈ s, w j * g (pt j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (hw a), smul_eq_mul, integral_dirac, ih, Finset.sum_insert ha]
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · exact integrable_finset_sum_smul_dirac s w pt g

lemma integral_discountedEmpiricalMeasure [MeasurableSingletonClass E]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ)
    (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → E × U) (g : E → ℝ) :
    ∫ y, g y ∂(discountedEmpiricalMeasure hφ k hn ω : Measure E) =
      (discountPartialSum φ k n)⁻¹ * ∑ j ∈ Finset.range n, φ (k + j) * g (ω j).1 := by
  have hsum_pos := hφ.partialSum_pos k hn
  change ∫ y, g y ∂discountedEmpiricalRawMeasure φ k n ω = _
  unfold discountedEmpiricalRawMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hsum_pos.le), smul_eq_mul,
    integral_finset_sum_smul_dirac _ _ (fun j ↦ hφ.nonneg (k + j))]

lemma measurable_discountedEmpiricalMeasure
    [MeasurableSpace U]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ)
    (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (discountedEmpiricalMeasure (E := E) (U := U) hφ k hn) := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  let coord : ℕ → (ℕ → E × U) → E := fun j ω ↦ (ω j).1
  have hcoord : ∀ j : ℕ, Measurable (coord j) := fun j ↦
    measurable_fst.comp (measurable_pi_apply j)
  have heq : (fun ω : ℕ → E × U ↦ (discountedEmpiricalRawMeasure φ k n ω) B) =
      fun ω ↦ ENNReal.ofReal (discountPartialSum φ k n)⁻¹ *
        ∑ j ∈ Finset.range n, ENNReal.ofReal (φ (k + j)) *
          ((coord j) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    ext ω
    unfold discountedEmpiricalRawMeasure
    rw [smul_apply, finset_sum_measure_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ hB]
    by_cases hx : (ω j).1 ∈ B <;> simp [coord, hx]
  rw [heq]
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum (Finset.range n) fun j _ ↦ ?_
  refine Measurable.const_mul ?_ _
  exact measurable_const.indicator ((hcoord j) hB)

/-- Pushforward distribution $Q_{k,x}^n \in \mathcal{P}(\mathcal{P}(E))$ of the discounted
empirical occupation measure $S_k^n$ (`Ge.tex`, `\eqref{792}`). -/
def discountedEmpiricalLaw
    [MeasurableSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (x : E) (V : AdmissibleStrategy E U) : ProbabilityMeasure (ProbabilityMeasure E) :=
  (trajMeasure P x V).toProbabilityMeasure.map
    (discountedEmpiricalMeasure (E := E) (U := U) hφ k hn)

lemma discountedEmpiricalLaw_def
    [MeasurableSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (x : E) (V : AdmissibleStrategy E U) :
    discountedEmpiricalLaw P hφ k hn x V =
      (trajMeasure P x V).toProbabilityMeasure.map
        (discountedEmpiricalMeasure (E := E) (U := U) hφ k hn) := rfl

end EmpiricalMeasures

/-! ### 2. Donsker–Varadhan Rate Functionals $I(\nu)$ and $I_d(\nu)$, and Assumption `(D.1)` -/

section RateFunctionals

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Class $F = \{f \in C_b(E) : \exists a > 0, \forall x, f(x) \ge a\}$ of positive bounded
continuous functions separated from $0$ (`Ge.tex`, line 794). -/
structure IsDVTestFun (f : E →ᵇ ℝ) : Prop where
  pos : ∃ a : ℝ, 0 < a ∧ ∀ x : E, a ≤ f x

/-- Bounded-oscillation subclass $F_d = \{f \in F : \forall x, x', f(x) \le d f(x')\}$
(`Ge.tex`, line 794). -/
def IsDVBoundedTestFun (d : ℝ) (f : E →ᵇ ℝ) : Prop :=
  IsDVTestFun f ∧ ∀ x x' : E, f x ≤ d * f x'

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
lemma isDVTestFun_const_one : IsDVTestFun (1 : E →ᵇ ℝ) :=
  ⟨⟨1, zero_lt_one, fun _ ↦ le_rfl⟩⟩

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
lemma isDVBoundedTestFun_const_one {d : ℝ} (hd : 1 ≤ d) : IsDVBoundedTestFun d (1 : E →ᵇ ℝ) :=
  ⟨isDVTestFun_const_one, fun _ _ ↦ by simpa using hd⟩

lemma IsDVTestFun.integral_pos (K : Kernel E E) [IsMarkovKernel K]
    {f : E →ᵇ ℝ} (hf : IsDVTestFun f) (x : E) :
    0 < ∫ y, f y ∂K x := by
  obtain ⟨a, ha0, hfa⟩ := hf.pos
  have hint : Integrable f (K x) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun y ↦ f.norm_coe_le_norm y)
  have hle : a ≤ ∫ y, f y ∂K x := by
    calc
      a = ∫ _y, a ∂K x := by simp
      _ ≤ ∫ y, f y ∂K x := integral_mono (integrable_const a) hint hfa
  exact lt_of_lt_of_le ha0 hle

/-- Bounded continuous log-ratio $x \mapsto \ln \frac{f(x)}{(Kf)(x)}$ for $f \in F$ and a Feller
Markov kernel $K$. -/
def dvLogRatio (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    (f : E →ᵇ ℝ) (hf : IsDVTestFun f) : E →ᵇ ℝ where
  toFun x := Real.log (f x / ∫ y, f y ∂K x)
  continuous_toFun := by
    refine Continuous.log ?_ ?_
    · exact f.continuous.div (hFeller f) fun x ↦ (hf.integral_pos K x).ne'
    · intro x
      obtain ⟨a, ha0, hfa⟩ := hf.pos
      exact (div_pos (lt_of_lt_of_le ha0 (hfa x)) (hf.integral_pos K x)).ne'
  map_bounded' := by
    obtain ⟨a, ha0, hfa⟩ := hf.pos
    let C : ℝ := max (|Real.log (a / (‖f‖ + 1))|) (|Real.log ((‖f‖ + 1) / a)|)
    refine ⟨2 * C, fun x₁ x₂ ↦ ?_⟩
    have hb : ∀ x : E, |Real.log (f x / ∫ y, f y ∂K x)| ≤ C := by
      intro x
      have hZ_pos := hf.integral_pos K x
      have hZ_ge : a ≤ ∫ y, f y ∂K x := by
        calc
          a = ∫ _y, a ∂K x := by simp
          _ ≤ ∫ y, f y ∂K x :=
            integral_mono (integrable_const a)
              (Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
                (ae_of_all _ fun y ↦ f.norm_coe_le_norm y)) hfa
      have hZ_le : ∫ y, f y ∂K x ≤ ‖f‖ + 1 := by
        calc
          ∫ y, f y ∂K x ≤ ∫ _y, ‖f‖ + 1 ∂K x :=
            integral_mono
              (Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
                (ae_of_all _ fun y ↦ f.norm_coe_le_norm y))
              (integrable_const _) fun y ↦
                ((le_abs_self _).trans (f.norm_coe_le_norm y)).trans (by linarith)
          _ = ‖f‖ + 1 := by simp
      have hfx_le : f x ≤ ‖f‖ + 1 :=
        ((le_abs_self _).trans (f.norm_coe_le_norm x)).trans (by linarith)
      have hnorm_pos : 0 < ‖f‖ + 1 := by linarith [norm_nonneg f]
      have hlow_rat : a / (‖f‖ + 1) ≤ f x / ∫ y, f y ∂K x :=
        div_le_div₀ (ha0.trans_le (hfa x)).le (hfa x) hZ_pos hZ_le
      have hhigh_rat : f x / ∫ y, f y ∂K x ≤ (‖f‖ + 1) / a :=
        div_le_div₀ hnorm_pos.le hfx_le ha0 hZ_ge
      have hpos_low : 0 < a / (‖f‖ + 1) := div_pos ha0 hnorm_pos
      rw [abs_le]
      constructor
      · have h1 := Real.log_le_log hpos_low hlow_rat
        have h2 := neg_abs_le (Real.log (a / (‖f‖ + 1)))
        linarith [le_max_left (|Real.log (a / (‖f‖ + 1))|) (|Real.log ((‖f‖ + 1) / a)|)]
      · have h1 := Real.log_le_log (div_pos (lt_of_lt_of_le ha0 (hfa x)) hZ_pos) hhigh_rat
        have h2 := le_abs_self (Real.log ((‖f‖ + 1) / a))
        linarith [le_max_right (|Real.log (a / (‖f‖ + 1))|) (|Real.log ((‖f‖ + 1) / a)|)]
    rw [Real.dist_eq]
    linarith [abs_sub (Real.log (f x₁ / ∫ y, f y ∂K x₁)) (Real.log (f x₂ / ∫ y, f y ∂K x₂)),
      hb x₁, hb x₂]

@[simp]
lemma dvLogRatio_apply (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    (f : E →ᵇ ℝ) (hf : IsDVTestFun f) (x : E) :
    dvLogRatio K hFeller f hf x = Real.log (f x / ∫ y, f y ∂K x) := rfl

/-- Donsker–Varadhan rate functional $I(\nu) = \sup_{f \in F} \int_E \ln\frac{f(x)}{Kf(x)}\,\nu(dx)$
(`Ge.tex`, `\eqref{797}`). -/
def dvRateFunctional (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    (ν : ProbabilityMeasure E) : ℝ :=
  ⨆ f : {f : E →ᵇ ℝ // IsDVTestFun f}, ∫ x, dvLogRatio K hFeller f.1 f.2 x ∂(ν : Measure E)

/-- Truncated Donsker–Varadhan rate functional
$I_d(\nu) = \sup_{f \in F_d} \int_E \ln\frac{f(x)}{Kf(x)}\,\nu(dx)$ (`Ge.tex`, `\eqref{801}`). -/
def dvRateFunctionalBounded (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    (d : ℝ) (ν : ProbabilityMeasure E) : ℝ :=
  ⨆ f : {f : E →ᵇ ℝ // IsDVBoundedTestFun d f},
    ∫ x, dvLogRatio K hFeller f.1 f.2.1 x ∂(ν : Measure E)

lemma dvRateFunctionalBounded_bddAbove (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    {d : ℝ} (hd : 1 ≤ d) (ν : ProbabilityMeasure E) :
    BddAbove (Set.range fun f : {f : E →ᵇ ℝ // IsDVBoundedTestFun d f} ↦
      ∫ x, dvLogRatio K hFeller f.1 f.2.1 x ∂(ν : Measure E)) := by
  refine ⟨Real.log d, ?_⟩
  rintro _ ⟨⟨f, hf_div, hf_osc⟩, rfl⟩
  obtain ⟨a, ha0, hfa⟩ := hf_div.pos
  have hle_pt : ∀ x : E, dvLogRatio K hFeller f hf_div x ≤ Real.log d := by
    intro x
    dsimp only [dvLogRatio, BoundedContinuousFunction.coe_mk]
    have hZ_pos := hf_div.integral_pos K x
    have hZ_ge : f x / d ≤ ∫ y, f y ∂K x := by
      calc
        f x / d = ∫ _y, f x / d ∂K x := by simp
        _ ≤ ∫ y, f y ∂K x :=
          integral_mono (integrable_const _)
            (Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
              (ae_of_all _ fun y ↦ f.norm_coe_le_norm y)) fun y ↦
                (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)).mpr (by
                  rw [mul_comm]; exact hf_osc x y)
    have hrat_le : f x / ∫ y, f y ∂K x ≤ d := by
      rw [div_le_iff₀ hZ_pos]
      have hmul := mul_le_mul_of_nonneg_left hZ_ge (lt_of_lt_of_le zero_lt_one hd).le
      have hd_ne : d ≠ 0 := (lt_of_lt_of_le zero_lt_one hd).ne'
      have heq : d * (f x / d) = f x := mul_div_cancel₀ _ hd_ne
      linarith
    exact Real.log_le_log (div_pos (lt_of_lt_of_le ha0 (hfa x)) hZ_pos) hrat_le
  calc
    ∫ x, dvLogRatio K hFeller f hf_div x ∂(ν : Measure E)
      ≤ ∫ _x, Real.log d ∂(ν : Measure E) :=
        integral_mono ((dvLogRatio K hFeller f hf_div).integrable _) (integrable_const _) hle_pt
    _ = Real.log d := by simp

lemma dvRateFunctionalBounded_nonneg (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    {d : ℝ} (hd : 1 ≤ d) (ν : ProbabilityMeasure E) :
    0 ≤ dvRateFunctionalBounded K hFeller d ν := by
  let f1 : {f : E →ᵇ ℝ // IsDVBoundedTestFun d f} := ⟨1, isDVBoundedTestFun_const_one hd⟩
  have hzero : ∫ x, dvLogRatio K hFeller f1.1 f1.2.1 x ∂(ν : Measure E) = 0 := by
    have heq : (dvLogRatio K hFeller f1.1 f1.2.1 : E → ℝ) = fun _ ↦ 0 := by
      ext x
      dsimp only [dvLogRatio, BoundedContinuousFunction.coe_mk, f1]
      simp
    rw [heq, integral_zero]
  rw [← hzero]
  exact le_ciSup (dvRateFunctionalBounded_bddAbove K hFeller hd ν) f1

/-- Assumption `(D.1)` (`Ge.tex`, `\eqref{D.1}`): $K(x, B) = \int_B p(x, y)\,\eta(dy)$ with $p$
continuous in $x$ and $M^{-1} \le p(x, y) \le M$ for all $x, y \in E$. -/
structure SatisfiesD1 (K : Kernel E E) (η : ProbabilityMeasure E)
    (p : E → E → ℝ) (M : ℝ) : Prop where
  M_pos : 0 < M
  measurable_p : Measurable (Function.uncurry p)
  continuous_p_left : ∀ y : E, Continuous (fun x : E ↦ p x y)
  lower_bound : ∀ x y : E, M⁻¹ ≤ p x y
  upper_bound : ∀ x y : E, p x y ≤ M
  kernel_eq : ∀ (x : E) {B : Set E}, MeasurableSet B →
    (K x B).toReal = ∫ y in B, p x y ∂(η : Measure E)

lemma isLowerSemicontinuous_dvRateFunctional
    (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    (hBdd : ∀ ν : ProbabilityMeasure E,
      BddAbove (Set.range fun f : {f : E →ᵇ ℝ // IsDVTestFun f} ↦
        ∫ x, dvLogRatio K hFeller f.1 f.2 x ∂(ν : Measure E))) :
    LowerSemicontinuous (dvRateFunctional K hFeller) := by
  refine lowerSemicontinuous_ciSup (fun ν ↦ hBdd ν) fun f ↦ ?_
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (dvLogRatio K hFeller f.1 f.2)).lowerSemicontinuous

lemma measurable_integral_boundedContinuousFunction (g : E →ᵇ ℝ) :
    Measurable (fun ζ : ProbabilityMeasure E ↦ ∫ y, g y ∂(ζ : Measure E)) := by
  have heq : (fun ζ : ProbabilityMeasure E ↦ ∫ y, g y ∂(ζ : Measure E)) =
      fun ζ : ProbabilityMeasure E ↦
        (∫⁻ y, ENNReal.ofReal (g y + ‖g‖) ∂(ζ : Measure E)).toReal - ‖g‖ := by
    ext ζ
    have hnonneg : 0 ≤ᵐ[(ζ : Measure E)] fun y ↦ g y + ‖g‖ :=
      ae_of_all _ fun y ↦
        show (0 : ℝ) ≤ g y + ‖g‖ by linarith [(abs_le.mp (g.norm_coe_le_norm y)).1]
    have hint : Integrable (fun y ↦ g y + ‖g‖) (ζ : Measure E) :=
      (g.integrable _).add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg),
      integral_add (g.integrable _) (integrable_const _), integral_const, probReal_univ, one_smul]
    ring
  rw [heq]
  have hmeas_lint : Measurable (fun μ : Measure E ↦
      ∫⁻ y, ENNReal.ofReal (g y + ‖g‖) ∂μ) :=
    Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp (g.continuous.measurable.add measurable_const))
  exact ((hmeas_lint.comp measurable_subtype_coe).ennreal_toReal).sub measurable_const

end RateFunctionals

/-! ### 3. Donsker–Varadhan Upper Bound on Compact Sets (`Theorem A.1`, Compact Case) -/

section CompactUpperBound

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace (E × U)]

/-- Exponential moment bound `\eqref{aa4}`: for any $f \in F_d$ ($d \ge 1$) and general discount
$\phi$,
$$\mathbb{E}_{k, x}^V\left[\exp\left(\sum_{j=0}^{n-1} \phi(k+j)
  \ln\frac{f(X_j)}{(K f)(X_j)}\right)\right] \le d.$$ -/
lemma integral_exp_dvLogRatio_le [MeasurableSingletonClass E] [MeasurableEq U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u)
    (K : Kernel E E) [IsMarkovKernel K]
    (hK_eq : ∀ x : E, K x = P (x, u x))
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ)
    {d : ℝ} (hd : 1 ≤ d) {f : E →ᵇ ℝ} (hf : IsDVBoundedTestFun d f)
    (k n : ℕ) (x : E) :
    ∫ ω, Real.exp (∑ j ∈ Finset.range n,
        φ (k + j) * dvLogRatio K hFeller f hf.1 (ω j).1)
      ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu) ≤ d := by
  have : Nonempty E := ⟨x⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp [hd]
  · obtain ⟨a, ha0, hfa⟩ := hf.1.pos
    let m : ℝ := ⨅ y : E, f y
    have hm_ge : a ≤ m := le_ciInf hfa
    have hm_pos : 0 < m := lt_of_lt_of_le ha0 hm_ge
    let g : E →ᵇ ℝ := m⁻¹ • f
    have hg_low : ∀ y : E, 1 ≤ g y := by
      intro y
      change 1 ≤ m⁻¹ * f y
      rw [inv_mul_eq_div, one_le_div hm_pos]
      exact ciInf_le f.isBounded_range.bddBelow y
    have hg_high : ∀ y : E, g y ≤ d := by
      intro y
      change m⁻¹ * f y ≤ d
      rw [inv_mul_eq_div, div_le_iff₀ hm_pos, mul_comm]
      have hbdd : BddBelow (Set.range f) := f.isBounded_range.bddBelow
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
      have hinf_lt : ⨅ z : E, f z < m + ε / d := lt_add_of_pos_right m (div_pos hε hd_pos)
      obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt hinf_lt
      have hfz : f y ≤ d * f z := hf.2 y z
      have hmul : d * f z ≤ d * (m + ε / d) := mul_le_mul_of_nonneg_left hz.le hd_pos.le
      have heq : d * (m + ε / d) = d * m + ε := by field_simp [hd_pos.ne']
      linarith
    have hg_div : IsDVTestFun g := ⟨⟨1, zero_lt_one, hg_low⟩⟩
    have hlog_eq : dvLogRatio K hFeller f hf.1 = dvLogRatio K hFeller g hg_div := by
      ext y
      dsimp only [dvLogRatio, BoundedContinuousFunction.coe_mk, g]
      have hZ_eq : ∫ z, (m⁻¹ • f) z ∂K y = m⁻¹ * ∫ z, f z ∂K y := by
        change ∫ z, m⁻¹ * f z ∂K y = _
        rw [integral_const_mul]
      rw [hZ_eq]
      change Real.log (f y / ∫ z, f z ∂K y) = Real.log ((m⁻¹ * f y) / (m⁻¹ * ∫ z, f z ∂K y))
      rw [mul_div_mul_left _ _ (inv_ne_zero hm_pos.ne')]
    rw [hlog_eq]
    let Kf : E →ᵇ ℝ :=
      { toFun := fun y ↦ ∫ z, g z ∂K y
        continuous_toFun := hFeller g
        map_bounded' := ⟨2 * d, fun y₁ y₂ ↦ by
          have hb : ∀ y : E, |∫ z, g z ∂K y| ≤ d := fun y ↦ by
            have h1 : 1 ≤ ∫ z, g z ∂K y := by
              calc
                (1 : ℝ) = ∫ _z, (1 : ℝ) ∂K y := by simp
                _ ≤ ∫ z, g z ∂K y :=
                  integral_mono (integrable_const 1) (g.integrable _) hg_low
            have h2 : ∫ z, g z ∂K y ≤ d := by
              calc
                ∫ z, g z ∂K y ≤ ∫ _z, d ∂K y :=
                  integral_mono (g.integrable _) (integrable_const d) hg_high
                _ = d := by simp
            rw [abs_of_nonneg (zero_le_one.trans h1)]
            exact h2
          rw [Real.dist_eq]
          linarith [abs_sub (∫ z, g z ∂K y₁) (∫ z, g z ∂K y₂), hb y₁, hb y₂]⟩ }
    have hKf_low : ∀ y : E, 1 ≤ Kf y := fun y ↦ by
      calc
        (1 : ℝ) = ∫ _z, (1 : ℝ) ∂K y := by simp
        _ ≤ ∫ z, g z ∂K y := integral_mono (integrable_const 1) (g.integrable _) hg_low
    have hKf_high : ∀ y : E, Kf y ≤ d := fun y ↦ by
      calc
        ∫ z, g z ∂K y ≤ ∫ _z, d ∂K y :=
          integral_mono (g.integrable _) (integrable_const d) hg_high
        _ = d := by simp
    let w : E → ℝ := fun y ↦ Real.log (g y)
    have hw_meas : Measurable w := g.continuous.measurable.log
    have hw_nonneg : ∀ y : E, 0 ≤ w y := fun y ↦ Real.log_nonneg (hg_low y)
    have hw_bd : ∀ y : E, w y ≤ Real.log d := fun y ↦
      Real.log_le_log (zero_lt_one.trans_le (hg_low y)) (hg_high y)
    let c0 : (E × U) →ᵇ ℝ :=
      { toFun := fun q ↦ Real.log (g q.1 / Kf q.1)
        continuous_toFun :=
          (g.continuous.comp continuous_fst |>.div (Kf.continuous.comp continuous_fst)
            fun q ↦ (zero_lt_one.trans_le (hKf_low q.1)).ne').log
            fun q ↦ (div_pos (zero_lt_one.trans_le (hg_low q.1))
              (zero_lt_one.trans_le (hKf_low q.1))).ne'
        map_bounded' := ⟨2 * Real.log d, fun q₁ q₂ ↦ by
          have hb : ∀ q : E × U, |Real.log (g q.1 / Kf q.1)| ≤ Real.log d := by
            intro q
            rw [abs_le]
            constructor
            · have hrat : d⁻¹ ≤ g q.1 / Kf q.1 := by
                rw [inv_eq_one_div]
                exact div_le_div₀ (zero_le_one.trans (hg_low q.1)) (hg_low q.1)
                  (zero_lt_one.trans_le (hKf_low q.1)) (hKf_high q.1)
              have h1 := Real.log_le_log (inv_pos.mpr (zero_lt_one.trans_le hd)) hrat
              rwa [Real.log_inv] at h1
            · have hrat : g q.1 / Kf q.1 ≤ d := by
                calc
                  g q.1 / Kf q.1 ≤ d / 1 :=
                    div_le_div₀ (zero_lt_one.trans_le hd).le (hg_high q.1) zero_lt_one (hKf_low q.1)
                  _ = d := div_one d
              exact Real.log_le_log
                (div_pos (zero_lt_one.trans_le (hg_low q.1)) (zero_lt_one.trans_le (hKf_low q.1)))
                hrat
          rw [Real.dist_eq]
          linarith [abs_sub (Real.log (g q₁.1 / Kf q₁.1)) (Real.log (g q₂.1 / Kf q₂.1)),
            hb q₁, hb q₂]⟩ }
    have hstep : ∀ j : ℕ, ∀ y : E,
        Real.exp (1 * φ (k + j) * (c0 (y, u y) - 0)) *
          (∫ z, Real.exp (w z) ∂P (y, u y)) ^ φ (k + j) ≤
        Real.exp (φ (k + j) * w y) := by
      intro j y
      have hexp_w : (fun z : E ↦ Real.exp (w z)) = (g : E → ℝ) := by
        ext z; exact Real.exp_log (zero_lt_one.trans_le (hg_low z))
      have hint_w : ∫ z, Real.exp (w z) ∂P (y, u y) = Kf y := by
        rw [hexp_w, ← hK_eq y]; rfl
      rw [hint_w, sub_zero, one_mul]
      have hc0_eq : c0 (y, u y) = w y - Real.log (Kf y) :=
        Real.log_div (zero_lt_one.trans_le (hg_low y)).ne' (zero_lt_one.trans_le (hKf_low y)).ne'
      rw [hc0_eq, mul_sub, Real.exp_sub, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
      have hpow_eq : Real.exp (φ (k + j) * Real.log (Kf y)) = (Kf y) ^ φ (k + j) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (zero_lt_one.trans_le (hKf_low y))]
      rw [hpow_eq]
    have hsuper :
        ∫ ω, Real.exp ((∑ j ∈ Finset.range n, 1 * φ (k + j) * (c0 (ω j) - 0)) +
          φ (k + n) * w (ω n).1) ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu) ≤
        Real.exp (φ k * w x) :=
      integral_exp_discounted_supermartingale_ofStationary (P := P) (Cw := Real.log d)
        hφ c0 1 0 hw_meas hw_nonneg hw_bd u hu k hstep n x
    let μ := trajMeasure P x (AdmissibleStrategy.ofStationary u hu)
    have hle_lhs :
        ∫ ω, Real.exp (∑ j ∈ Finset.range n,
          φ (k + j) * dvLogRatio K hFeller g hg_div (ω j).1) ∂μ ≤
        ∫ ω, Real.exp ((∑ j ∈ Finset.range n, 1 * φ (k + j) * (c0 (ω j) - 0)) +
          φ (k + n) * w (ω n).1) ∂μ := by
      refine integral_mono
        (Integrable.of_bound
          (Real.continuous_exp.measurable.comp
            (Finset.measurable_sum (Finset.range n) fun j _ ↦
              ((dvLogRatio K hFeller g hg_div).continuous.measurable.comp
                (measurable_fst.comp (measurable_pi_apply j))).const_mul _)).aestronglyMeasurable
          (Real.exp (∑ _j ∈ Finset.range n, ‖dvLogRatio K hFeller g hg_div‖))
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            refine Real.exp_le_exp.mpr ((le_abs_self _).trans
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)))
            rw [abs_mul, abs_of_nonneg (hφ.nonneg _)]
            exact (mul_le_mul (hφ.le_one _)
              ((dvLogRatio K hFeller g hg_div).norm_coe_le_norm _)
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
        (Integrable.of_bound
          (Real.continuous_exp.measurable.comp
            ((Finset.measurable_sum (Finset.range n) fun j _ ↦
              ((c0.continuous.measurable.comp (measurable_pi_apply j)).sub
                measurable_const).const_mul _).add
              ((hw_meas.const_mul _).comp
                (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
          (Real.exp ((∑ _j ∈ Finset.range n, ‖c0‖) + Real.log d))
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            refine Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_add_le _ _).trans
              (add_le_add ?_ ?_)))
            · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              simp only [one_mul, sub_zero, abs_mul, abs_of_nonneg (hφ.nonneg _)]
              exact (mul_le_mul (hφ.le_one _) (c0.norm_coe_le_norm _)
                (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            · rw [abs_of_nonneg (mul_nonneg (hφ.nonneg _) (hw_nonneg _))]
              calc
                φ (k + n) * w (ω n).1 ≤ 1 * Real.log d :=
                  mul_le_mul (hφ.le_one _) (hw_bd _) (hw_nonneg _) zero_le_one
                _ = Real.log d := one_mul _))
        fun ω ↦ Real.exp_le_exp.mpr ?_
      have hsum_eq :
          (∑ j ∈ Finset.range n, φ (k + j) * dvLogRatio K hFeller g hg_div (ω j).1) =
            ∑ j ∈ Finset.range n, 1 * φ (k + j) * (c0 (ω j) - 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [c0, dvLogRatio, Kf]
      rw [hsum_eq]
      exact le_add_of_nonneg_right (mul_nonneg (hφ.nonneg _) (hw_nonneg _))
    have hexp_wx : Real.exp (φ k * w x) ≤ d := by
      calc
        Real.exp (φ k * w x) ≤ Real.exp (1 * Real.log d) :=
          Real.exp_le_exp.mpr (mul_le_mul (hφ.le_one k) (hw_bd x) (hw_nonneg x) zero_le_one)
        _ = d := by rw [one_mul, Real.exp_log (zero_lt_one.trans_le hd)]
    exact hle_lhs.trans (hsuper.trans hexp_wx)

/-- Chernoff upper estimate `\eqref{aa6}` on any measurable set $B \subseteq \mathcal{P}(E)$:
$$Q_{k, x}^n(B) \le d \exp\left(-\left(\sum_{j=0}^{n-1} \phi(k+j)\right)
  \inf_{\zeta \in B} \int_E \ln\frac{f(y)}{(Kf)(y)}\,\zeta(dy)\right).$$ -/
lemma discountedEmpiricalLaw_apply_le [MeasurableSingletonClass E] [MeasurableEq U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u)
    (K : Kernel E E) [IsMarkovKernel K]
    (hK_eq : ∀ x : E, K x = P (x, u x))
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ)
    {d : ℝ} (hd : 1 ≤ d) {f : E →ᵇ ℝ} (hf : IsDVBoundedTestFun d f)
    (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : E)
    {B : Set (ProbabilityMeasure E)} (hB : MeasurableSet B)
    {κ : ℝ} (hκ : ∀ ζ ∈ B, κ ≤ ∫ y, dvLogRatio K hFeller f hf.1 y ∂(ζ : Measure E)) :
    ((discountedEmpiricalLaw P hφ k hn x (AdmissibleStrategy.ofStationary u hu) :
      Measure (ProbabilityMeasure E)) B).toReal ≤
      d * Real.exp (-discountPartialSum φ k n * κ) := by
  have hsum_pos := hφ.partialSum_pos k hn
  let μ := trajMeasure P x (AdmissibleStrategy.ofStationary u hu)
  let S_emp := discountedEmpiricalMeasure (E := E) (U := U) hφ k hn
  have hmeas_S := measurable_discountedEmpiricalMeasure (E := E) (U := U) hφ k hn
  have hsub : S_emp ⁻¹' B ⊆
      {ω : ℕ → E × U |
        Real.exp (discountPartialSum φ k n * κ) ≤
          Real.exp (∑ j ∈ Finset.range n,
            φ (k + j) * dvLogRatio K hFeller f hf.1 (ω j).1)} := by
    intro ω hω
    change Real.exp (discountPartialSum φ k n * κ) ≤ _
    refine Real.exp_le_exp.mpr ?_
    have h1 := hκ (S_emp ω) hω
    rw [integral_discountedEmpiricalMeasure hφ k hn ω] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hsum_pos.le
    have hne : discountPartialSum φ k n ≠ 0 := hsum_pos.ne'
    have heq : discountPartialSum φ k n *
        ((discountPartialSum φ k n)⁻¹ *
          ∑ j ∈ Finset.range n, φ (k + j) * dvLogRatio K hFeller f hf.1 (ω j).1) =
        ∑ j ∈ Finset.range n, φ (k + j) * dvLogRatio K hFeller f hf.1 (ω j).1 := by
      field_simp [hne]
    linarith
  have hmarkov :
      Real.exp (discountPartialSum φ k n * κ) * (μ (S_emp ⁻¹' B)).toReal ≤
        ∫ ω, Real.exp (∑ j ∈ Finset.range n,
          φ (k + j) * dvLogRatio K hFeller f hf.1 (ω j).1) ∂μ := by
    have hint_rhs : Integrable (fun ω : ℕ → E × U ↦
        Real.exp (∑ j ∈ Finset.range n,
          φ (k + j) * dvLogRatio K hFeller f hf.1 (ω j).1)) μ :=
      Integrable.of_bound
        (Real.continuous_exp.measurable.comp
          (Finset.measurable_sum (Finset.range n) fun j _ ↦
            ((dvLogRatio K hFeller f hf.1).continuous.measurable.comp
              (measurable_fst.comp (measurable_pi_apply j))).const_mul _)).aestronglyMeasurable
        (Real.exp (∑ _j ∈ Finset.range n, ‖dvLogRatio K hFeller f hf.1‖))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          refine Real.exp_le_exp.mpr ((le_abs_self _).trans
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)))
          rw [abs_mul, abs_of_nonneg (hφ.nonneg _)]
          exact (mul_le_mul (hφ.le_one _)
            ((dvLogRatio K hFeller f hf.1).norm_coe_le_norm _) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul _))
    calc
      Real.exp (discountPartialSum φ k n * κ) * (μ (S_emp ⁻¹' B)).toReal
        = ∫ ω in S_emp ⁻¹' B, Real.exp (discountPartialSum φ k n * κ) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      _ ≤ ∫ ω in S_emp ⁻¹' B,
            Real.exp (∑ j ∈ Finset.range n,
              φ (k + j) * dvLogRatio K hFeller f hf.1 (ω j).1) ∂μ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            hint_rhs.integrableOn (hmeas_S hB) hsub
      _ ≤ ∫ ω, Real.exp (∑ j ∈ Finset.range n,
            φ (k + j) * dvLogRatio K hFeller f hf.1 (ω j).1) ∂μ :=
          setIntegral_le_integral hint_rhs (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hexp_le := integral_exp_dvLogRatio_le u hu K hK_eq hFeller hφ hd hf k n x
  have hQ_eq :
      ((discountedEmpiricalLaw P hφ k hn x (AdmissibleStrategy.ofStationary u hu) :
        Measure (ProbabilityMeasure E)) B).toReal = (μ (S_emp ⁻¹' B)).toReal := by
    unfold discountedEmpiricalLaw
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hmeas_S hB]
    rfl
  rw [hQ_eq]
  have hmul_inv := mul_le_mul_of_nonneg_left (hmarkov.trans hexp_le)
    (Real.exp_pos (-discountPartialSum φ k n * κ)).le
  have hexp_cancel :
      Real.exp (-discountPartialSum φ k n * κ) * Real.exp (discountPartialSum φ k n * κ) = 1 := by
    rw [← Real.exp_add]; simp [neg_mul]
  have heq_lhs :
      Real.exp (-discountPartialSum φ k n * κ) *
        (Real.exp (discountPartialSum φ k n * κ) * (μ (S_emp ⁻¹' B)).toReal) =
      (μ (S_emp ⁻¹' B)).toReal := by
    rw [← mul_assoc, hexp_cancel, one_mul]
  have heq_rhs :
      Real.exp (-discountPartialSum φ k n * κ) * d =
      d * Real.exp (-discountPartialSum φ k n * κ) := by ring
  linarith

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Theorem A.1 (Compact case)** (`Ge.tex`, `\label{athm1}`, lines 820–880): For any compact
subset $C \subset \mathcal{P}(E)$,
$$\limsup_{n\to\infty} \left(\sum_{i=k}^{n+k-1}\phi(i)\right)^{-1}
  \sup_{x \in E} \ln Q_{k,x}^n(C) \le -\inf_{\nu \in C} I(\nu).$$
Formulated uniformly in $x \in E$: for every $\kappa < \inf_{\nu \in C} I(\nu)$, there exists
$N \in \mathbb{N}$ such that for all $n \ge N$ and all $x \in E$,
$Q_{k,x}^n(C) \le \exp\left(-\left(\sum_{j=0}^{n-1}\phi(k+j)\right)\kappa\right)$. -/
theorem athm1_compact [MeasurableSingletonClass E] [MeasurableEq U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u)
    (K : Kernel E E) [IsMarkovKernel K]
    (hK_eq : ∀ x : E, K x = P (x, u x))
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ)
    (k : ℕ) {C : Set (ProbabilityMeasure E)} (hC : IsCompact C) (hC_meas : MeasurableSet C)
    {κ : ℝ}
    (hκ : ∀ ζ ∈ C, ∃ f : {f : E →ᵇ ℝ // IsDVTestFun f},
      κ < ∫ y, dvLogRatio K hFeller f.1 f.2 y ∂(ζ : Measure E)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {n : ℕ} (hn : 1 ≤ n), N ≤ n → ∀ x : E,
      ((discountedEmpiricalLaw P hφ k hn x (AdmissibleStrategy.ofStationary u hu) :
        Measure (ProbabilityMeasure E)) C).toReal ≤
        Real.exp (-discountPartialSum φ k n * κ) := by
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · refine ⟨1, le_rfl, fun hn _ x ↦ ?_⟩
    simp [(Real.exp_pos _).le]
  · have : Nonempty E := hC_ne.some.nonempty
    have : Nonempty {f : E →ᵇ ℝ // IsDVTestFun f} := ⟨⟨1, isDVTestFun_const_one⟩⟩
    have hcov : C ⊆ ⋃ f : {f : E →ᵇ ℝ // IsDVTestFun f},
        {ζ : ProbabilityMeasure E |
          κ < ∫ y, dvLogRatio K hFeller f.1 f.2 y ∂(ζ : Measure E)} := by
      intro ζ hζC
      obtain ⟨f, hf_gt⟩ := hκ ζ hζC
      exact Set.mem_iUnion.mpr ⟨f, hf_gt⟩
    have hopen : ∀ f : {f : E →ᵇ ℝ // IsDVTestFun f},
        IsOpen {ζ : ProbabilityMeasure E |
          κ < ∫ y, dvLogRatio K hFeller f.1 f.2 y ∂(ζ : Measure E)} := fun f ↦
      isOpen_lt continuous_const
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
          (dvLogRatio K hFeller f.1 f.2))
    obtain ⟨s, hs_cov⟩ := hC.elim_finite_subcover _ hopen hcov
    have hs_ne : s.Nonempty := by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
          Set.subset_empty_iff] at hs_cov
        exact absurd hs_cov hC_ne.ne_empty
      · exact hne
    let Φ : ProbabilityMeasure E → ℝ := fun ζ ↦
      ∑ f ∈ s, max 0 (∫ y, dvLogRatio K hFeller f.1 f.2 y ∂(ζ : Measure E) - κ)
    have hΦ_cont : Continuous Φ :=
      continuous_finset_sum_real s _ fun f _ ↦ continuous_const.max
        ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
          (dvLogRatio K hFeller f.1 f.2)).sub continuous_const)
    obtain ⟨ζ₀, hζ₀C, hζ₀_min⟩ := hC.exists_isMinOn hC_ne hΦ_cont.continuousOn
    have hΦ_pos : 0 < Φ ζ₀ := by
      have hmem := hs_cov hζ₀C
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨f₀, hf₀s, hf₀_gt⟩ := hmem
      have hterm_pos :
          0 < max 0 (∫ y, dvLogRatio K hFeller f₀.1 f₀.2 y ∂(ζ₀ : Measure E) - κ) :=
        lt_max_of_lt_right (sub_pos.mpr hf₀_gt)
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (f := fun f : {f : E →ᵇ ℝ // IsDVTestFun f} ↦
          max 0 (∫ y, dvLogRatio K hFeller f.1 f.2 y ∂(ζ₀ : Measure E) - κ))
          (fun _ _ ↦ le_max_left _ _) hf₀s)
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    let δ : ℝ := Φ ζ₀ / (2 * (s.card : ℝ))
    have hδ_pos : 0 < δ := div_pos hΦ_pos (by positivity)
    let κ' : ℝ := κ + δ
    have hcov' : ∀ ζ ∈ C, ∃ f ∈ s,
        κ' ≤ ∫ y, dvLogRatio K hFeller f.1 f.2 y ∂(ζ : Measure E) := by
      intro ζ hζC
      by_contra hall
      push Not at hall
      have hsum_lt : Φ ζ < Φ ζ₀ := by
        calc
          Φ ζ ≤ ∑ _f ∈ s, (Φ ζ₀ / (2 * (s.card : ℝ))) := by
            refine Finset.sum_le_sum fun f hfs ↦ ?_
            refine max_le hδ_pos.le ?_
            linarith [hall f hfs]
          _ = (s.card : ℝ) * (Φ ζ₀ / (2 * (s.card : ℝ))) := by simp
          _ = Φ ζ₀ / 2 := by field_simp [hcard_pos.ne']
          _ < Φ ζ₀ := half_lt_self hΦ_pos
      exact not_lt_of_ge (hζ₀_min hζC) hsum_lt
    let d_of : {f : E →ᵇ ℝ // IsDVTestFun f} → ℝ := fun f ↦
      (‖f.1‖ + 1) / f.2.pos.choose
    have hd_ge_one : ∀ f : {f : E →ᵇ ℝ // IsDVTestFun f}, 1 ≤ d_of f := by
      intro f
      have ha0 : 0 < f.2.pos.choose := f.2.pos.choose_spec.1
      rw [one_le_div ha0]
      have hx0 : E := Classical.arbitrary E
      have h1 := f.2.pos.choose_spec.2 hx0
      have h2 := ((le_abs_self _).trans (f.1.norm_coe_le_norm hx0)).trans
        (by linarith : ‖f.1‖ ≤ ‖f.1‖ + 1)
      linarith
    let D : ℝ := s.sup' hs_ne d_of
    have hD_ge_one : 1 ≤ D := by
      obtain ⟨f₀, hf₀⟩ := hs_ne
      exact (hd_ge_one f₀).trans (Finset.le_sup' d_of hf₀)
    have hf_in_Fd : ∀ f ∈ s, IsDVBoundedTestFun D f.1 := by
      intro f hfs
      refine ⟨f.2, fun x x' ↦ ?_⟩
      have ha0 : 0 < f.2.pos.choose := f.2.pos.choose_spec.1
      have h1 : f.1 x ≤ d_of f * f.1 x' := by
        calc
          f.1 x ≤ ‖f.1‖ + 1 := ((le_abs_self _).trans (f.1.norm_coe_le_norm x)).trans (by linarith)
          _ = d_of f * f.2.pos.choose := by dsimp only [d_of]; field_simp [ha0.ne']
          _ ≤ d_of f * f.1 x' :=
            mul_le_mul_of_nonneg_left (f.2.pos.choose_spec.2 x')
              (le_trans zero_le_one (hd_ge_one f))
      exact h1.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' d_of hfs)
        (ha0.trans_le (f.2.pos.choose_spec.2 x')).le)
    let W_f : {f : E →ᵇ ℝ // IsDVTestFun f} → Set (ProbabilityMeasure E) := fun f ↦
      {ζ : ProbabilityMeasure E | κ' ≤ ∫ y, dvLogRatio K hFeller f.1 f.2 y ∂(ζ : Measure E)}
    have hW_meas : ∀ f, MeasurableSet (W_f f) := fun f ↦
      measurableSet_le measurable_const
        (measurable_integral_boundedContinuousFunction (dvLogRatio K hFeller f.1 f.2))
    have hC_union : C = ⋃ f ∈ s, (C ∩ W_f f) := by
      ext ζ
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hζ ↦ ?_, fun ⟨_, _, hζ, _⟩ ↦ hζ⟩
      obtain ⟨f, hfs, hWf⟩ := hcov' ζ hζ
      exact ⟨f, hfs, hζ, hWf⟩
    have hQ_sum : ∀ {n : ℕ} (hn : 1 ≤ n) (x : E),
        ((discountedEmpiricalLaw P hφ k hn x (AdmissibleStrategy.ofStationary u hu) :
          Measure (ProbabilityMeasure E)) C).toReal ≤
          ((s.card : ℝ) * D) * Real.exp (-discountPartialSum φ k n * κ') := by
      intro n hn x
      let Q := (discountedEmpiricalLaw P hφ k hn x (AdmissibleStrategy.ofStationary u hu) :
        Measure (ProbabilityMeasure E))
      have hmeas_union : Q C ≤ ∑ f ∈ s, Q (C ∩ W_f f) := by
        conv_lhs => rw [hC_union]
        exact measure_biUnion_finset_le _ _
      have hfin_sum : (∑ f ∈ s, Q (C ∩ W_f f)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
      have hreal_le : (Q C).toReal ≤ ∑ f ∈ s, (Q (C ∩ W_f f)).toReal := by
        rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
        exact ENNReal.toReal_mono hfin_sum hmeas_union
      have hterm : ∀ f ∈ s,
          (Q (C ∩ W_f f)).toReal ≤ D * Real.exp (-discountPartialSum φ k n * κ') := by
        intro f hfs
        exact discountedEmpiricalLaw_apply_le u hu K hK_eq hFeller hφ hD_ge_one
          (hf_in_Fd f hfs) k hn x (hC_meas.inter (hW_meas f)) fun ζ hζ ↦ hζ.2
      calc
        (Q C).toReal ≤ ∑ f ∈ s, (Q (C ∩ W_f f)).toReal := hreal_le
        _ ≤ ∑ _f ∈ s, D * Real.exp (-discountPartialSum φ k n * κ') := Finset.sum_le_sum hterm
        _ = ((s.card : ℝ) * D) * Real.exp (-discountPartialSum φ k n * κ') := by
          simp [mul_assoc]
    have htend := (hφ.tendsto_partialSum_atTop k).atTop_mul_const hδ_pos
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      (htend (Filter.mem_atTop (Real.log (max 1 ((s.card : ℝ) * D)))))
    refine ⟨max N₀ 1, le_max_right N₀ 1, fun {n} hn hNn x ↦ ?_⟩
    have hlog_le : Real.log (max 1 ((s.card : ℝ) * D)) ≤ discountPartialSum φ k n * δ :=
      hN₀ n ((le_max_left N₀ 1).trans hNn)
    have hpref_pos : 0 < max 1 ((s.card : ℝ) * D) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hexp_pref : ((s.card : ℝ) * D) ≤ Real.exp (discountPartialSum φ k n * δ) := by
      calc
        (s.card : ℝ) * D ≤ max 1 ((s.card : ℝ) * D) := le_max_right _ _
        _ = Real.exp (Real.log (max 1 ((s.card : ℝ) * D))) := (Real.exp_log hpref_pos).symm
        _ ≤ Real.exp (discountPartialSum φ k n * δ) := Real.exp_le_exp.mpr hlog_le
    calc
      ((discountedEmpiricalLaw P hφ k hn x (AdmissibleStrategy.ofStationary u hu) :
        Measure (ProbabilityMeasure E)) C).toReal
        ≤ ((s.card : ℝ) * D) * Real.exp (-discountPartialSum φ k n * κ') := hQ_sum hn x
      _ ≤ Real.exp (discountPartialSum φ k n * δ) * Real.exp (-discountPartialSum φ k n * κ') :=
          mul_le_mul_of_nonneg_right hexp_pref (Real.exp_pos _).le
      _ = Real.exp (-discountPartialSum φ k n * κ) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [κ']
          ring

end CompactUpperBound

end Papers.arxiv_2306_14224
