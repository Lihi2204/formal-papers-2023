module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Continuous Rankin Bound
   for Hilbert and Banach Spaces", arXiv:2311.07606 (v1), https://arxiv.org/abs/2311.07606v1, DOI:
   https://doi.org/10.7153/mia-2025-28-20. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import PaperLib.Analysis.ContinuousFrame.Defs
public import PaperLib.MeasureTheory.Integral.PettisDunford

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Functional Continuous Rankin Bound for Banach Spaces

Formalization of Section 3 of K. Mahesh Krishna, *Continuous Rankin Bound for Hilbert and Banach
Spaces* (`arXiv:2311.07606v1`), under standard Lean axioms.

Given a measure space $(\Omega, \mu)$, an exponent $p \in [1, \infty)$, a real Banach space
$\mathcal{X}$, a dual family $\{f_\alpha\}_{\alpha \in \Omega} \subseteq \mathcal{X}^*$, and a
vector family $\{\tau_\alpha\}_{\alpha \in \Omega} \subseteq \mathcal{X}$, we formalize continuous
$p$-Bessel families via bounded continuous analysis and Pettis-integral synthesis operators
$\theta_f : \mathcal{X} \to L^p(\Omega, \mu)$ and $\theta_\tau : L^p(\Omega, \mu) \to \mathcal{X}$,
automatic operator continuity via the sequential closed graph theorem, Bochner and Hilbert bridges,
the cleared-denominator and divided functional continuous Rankin bounds, the discrete Banach Rankin
bound, and concrete non-Hilbert witnesses on $\ell^1(\mathbb{N})$.

## Main declarations

- Off-diagonal domain and functional supremum:
  `banachOffDiagPairs`, `functionalMaxOffDiag`, `bddAbove_banachOffDiag_image`,
  `apply_le_functionalMaxOffDiag`, `functionalMaxOffDiag_le_iff`.
- Continuous $p$-Bessel families and frame operators:
  `IsContinuousPBessel`, `banachAnalysisCLM`, `banachSynthesisCLM`, `banachFrameCLM`,
  `banachConstOneLp`, `isContinuousPBessel_of_memLp_and_hasPettisExpectation`,
  `IsContinuousPBessel.of_bounded_aestronglyMeasurable`,
  `IsContinuousPBessel.of_hilbertContinuousBessel`.
- Functional continuous Rankin bounds:
  `aestronglyMeasurable_banachProdEval`, `integrable_banachProdEval`,
  `integral_eval_banachSynthesisCLM_constOneLp`,
  `functional_continuous_rankin_bound_mul_of_integral_nonneg`,
  `functional_continuous_rankin_bound_mul`,
  `functional_continuous_rankin_bound_of_integral_nonneg`,
  `functional_continuous_rankin_bound`.
- Off-diagonal denominator counterexamples on $\ell^1(\mathbb{N})$:
  `banachEllOneCoordCLM`, `counterexample_zero_offDiag_measure_banach`,
  `counterexample_zero_offDiag_measure_banach_zero_measure`.
- Finite-collection Banach Rankin bound and $\ell^1(\mathbb{N})$ witnesses:
  `banachFinOffDiag_nonempty`, `finset_sup'_offDiag_eq_functionalMaxOffDiag`,
  `finite_banach_rankin_bound_sSup`, `finite_banach_rankin_bound`,
  `finite_banach_rankin_bound_unbounded`,
  `sharp_finite_banach_rankin_l1_three`,
  `exists_sum_nonneg_not_analysis_nonneg_l1`,
  `exists_continuous_banach_rankin_witness_Icc_l1`.

## Source correspondence

From `RANKIN.tex` (`arXiv:2311.07606v1`, Section 3):

- Definition 3.1 (lines 213–229): `IsContinuousPBessel`, `banachAnalysisCLM`,
  `banachSynthesisCLM` (note that Theorem 3.2 line 231 refers to the dual-vector pair
  $(\{f_\alpha\}, \{\tau_\alpha\})$ of Definition 3.1 as a continuous $p$-approximate Bessel
  family following `[KRISHNA2]`).
- Theorem 3.2 (lines 230–256): `functional_continuous_rankin_bound_mul` (line 254, unconditional
  for all finite measures), `functional_continuous_rankin_bound_of_integral_nonneg` (integral
  positivity form used at line 249), and `functional_continuous_rankin_bound` (sharp repaired
  divided bound under positive off-diagonal product measure).
- Corollary 3.3 (lines 257–268): `finite_banach_rankin_bound`, `finite_banach_rankin_bound_sSup`,
  and `finite_banach_rankin_bound_unbounded`.

## Formalization Notes

- In Theorem 3.2 (`arXiv:2311.07606v1`, Section 3, p. 4, lines 239 and 254), passing from the
  valid product-measure inequality
  $0 \le (\mu \times \mu)(\Delta) + (\sup_{\alpha \ne \beta} f_\alpha(\tau_\beta))
  (\mu \times \mu)((\Omega \times \Omega) \setminus \Delta)$ to the divided bound requires
  $(\mu \times \mu)((\Omega \times \Omega) \setminus \Delta) > 0$. When the off-diagonal set has
  zero product measure (for instance on $\Omega = \{0, 1\}$ with $\mu = \delta_0$ or $\mu = 0$),
  the denominator vanishes while all stated hypotheses hold with
  $\sup_{\alpha \ne \beta} f_\alpha(\tau_\beta) = -1$; see
  `counterexample_zero_offDiag_measure_banach` and
  `counterexample_zero_offDiag_measure_banach_zero_measure`.
- Minor typographical slips in Section 3 (`1 \le \alpha \in \Omega` on line 234 for
  `\alpha \in \Omega`, and inner differential `d\mu(\alpha)` on line 249 corrected to
  `d\mu(\beta)` on line 250) are formalized with their intended mathematical variables.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2311_07606

/-! ### Off-diagonal domain and functional off-diagonal supremum -/

/-- The off-diagonal subset $(\Omega \times \Omega) \setminus \Delta$ of distinct ordered pairs in
$\Omega \times \Omega$. -/
def banachOffDiagPairs (Ω : Type*) : Set (Ω × Ω) :=
  (Set.univ ×ˢ Set.univ) \ Set.diagonal Ω

/-- Definitional equation for `banachOffDiagPairs`. -/
lemma banachOffDiagPairs_def (Ω : Type*) :
    banachOffDiagPairs Ω = (Set.univ ×ˢ Set.univ) \ Set.diagonal Ω := rfl

/-- Membership in `banachOffDiagPairs Ω` holds iff the two coordinates are distinct. -/
@[simp, grind =]
lemma mem_banachOffDiagPairs {Ω : Type*} {z : Ω × Ω} :
    z ∈ banachOffDiagPairs Ω ↔ z.1 ≠ z.2 := by
  simp [banachOffDiagPairs]

/-- `banachOffDiagPairs Ω` coincides with the complement `(Set.diagonal Ω)ᶜ`. -/
lemma banachOffDiagPairs_eq_compl_diagonal (Ω : Type*) :
    banachOffDiagPairs Ω = (Set.diagonal Ω)ᶜ := by
  ext z; simp [banachOffDiagPairs]

/-- Measurability of `banachOffDiagPairs Ω` from measurability of `Set.diagonal Ω`. -/
lemma measurableSet_banachOffDiagPairs {Ω : Type*} [MeasurableSpace Ω]
    (hΔ : MeasurableSet (Set.diagonal Ω)) : MeasurableSet (banachOffDiagPairs Ω) := by
  rw [banachOffDiagPairs_eq_compl_diagonal]
  exact hΔ.compl

/-- Positive measure on `banachOffDiagPairs Ω` implies that `banachOffDiagPairs Ω` is nonempty. -/
lemma nonempty_banachOffDiagPairs_of_measure_pos {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure (Ω × Ω)} (hpos : 0 < ν (banachOffDiagPairs Ω)) :
    (banachOffDiagPairs Ω).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hpos
  exact lt_irrefl 0 hpos

/-- The functional off-diagonal supremum $\sup_{\alpha \ne \beta} f_\alpha(\tau_\beta)$ for a dual
family $f : \Omega \to \mathcal{X}^*$ and vector family $\tau : \Omega \to \mathcal{X}$. -/
noncomputable def functionalMaxOffDiag {Ω X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (f : Ω → StrongDual ℝ X) (τ : Ω → X) : ℝ :=
  sSup ((fun z : Ω × Ω ↦ f z.1 (τ z.2)) '' banachOffDiagPairs Ω)

/-- Definitional equation for `functionalMaxOffDiag`. -/
lemma functionalMaxOffDiag_def {Ω X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (f : Ω → StrongDual ℝ X) (τ : Ω → X) :
    functionalMaxOffDiag f τ =
      sSup ((fun z : Ω × Ω ↦ f z.1 (τ z.2)) '' banachOffDiagPairs Ω) := rfl

/-- When $\|f_\alpha\| \le 1$ and $\|\tau_\alpha\| \le 1$ for all $\alpha \in \Omega$, the set of
off-diagonal evaluations $\{f_\alpha(\tau_\beta) : \alpha \ne \beta\}$ is bounded above by $1$. -/
lemma bddAbove_banachOffDiag_image {Ω X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Ω → StrongDual ℝ X} {τ : Ω → X}
    (hf : ∀ α : Ω, ‖f α‖ ≤ 1) (hτ : ∀ α : Ω, ‖τ α‖ ≤ 1) :
    BddAbove ((fun z : Ω × Ω ↦ f z.1 (τ z.2)) '' banachOffDiagPairs Ω) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨z, -, rfl⟩
  calc f z.1 (τ z.2) ≤ ‖f z.1 (τ z.2)‖ := Real.le_norm_self _
    _ ≤ ‖f z.1‖ * ‖τ z.2‖ := (f z.1).le_opNorm (τ z.2)
    _ ≤ 1 * 1 := mul_le_mul (hf z.1) (hτ z.2) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Every off-diagonal pairing $f_\alpha(\tau_\beta)$ ($\alpha \ne \beta$) is bounded above by
`functionalMaxOffDiag f τ` when $f$ and $\tau$ lie in the closed unit balls. -/
lemma apply_le_functionalMaxOffDiag {Ω X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Ω → StrongDual ℝ X} {τ : Ω → X}
    (hf : ∀ α : Ω, ‖f α‖ ≤ 1) (hτ : ∀ α : Ω, ‖τ α‖ ≤ 1)
    {α β : Ω} (hne : α ≠ β) :
    f α (τ β) ≤ functionalMaxOffDiag f τ :=
  le_csSup (bddAbove_banachOffDiag_image hf hτ) ⟨(α, β), mem_banachOffDiagPairs.mpr hne, rfl⟩

/-- Upper-bound characterization of `functionalMaxOffDiag f τ` when `banachOffDiagPairs Ω` is
nonempty and $f, \tau$ have norms at most $1$. -/
lemma functionalMaxOffDiag_le_iff {Ω X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Ω → StrongDual ℝ X} {τ : Ω → X}
    (hne : (banachOffDiagPairs Ω).Nonempty)
    (hf : ∀ α : Ω, ‖f α‖ ≤ 1) (hτ : ∀ α : Ω, ‖τ α‖ ≤ 1) {c : ℝ} :
    functionalMaxOffDiag f τ ≤ c ↔ ∀ α β : Ω, α ≠ β → f α (τ β) ≤ c := by
  refine ⟨fun hc α β hab ↦ (apply_le_functionalMaxOffDiag hf hτ hab).trans hc, fun hc ↦ ?_⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨⟨α, β⟩, hab, rfl⟩
  exact hc α β (mem_banachOffDiagPairs.mp hab)

/-! ### Continuous $p$-Bessel families and analysis/synthesis operators -/

private lemma isDunfordIntegrable_congr_ae {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Y₁ Y₂ : Ω → X} (h : Y₁ =ᵐ[μ] Y₂) :
    IsDunfordIntegrable Y₁ μ ↔ IsDunfordIntegrable Y₂ μ :=
  forall_congr' fun xStar ↦ integrable_congr (h.mono fun _ hω ↦ congr_arg xStar hω)

private lemma hasPettisExpectation_congr_ae {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Y₁ Y₂ : Ω → X} (h : Y₁ =ᵐ[μ] Y₂) :
    HasPettisExpectation Y₁ μ ↔ HasPettisExpectation Y₂ μ := by
  refine and_congr (isDunfordIntegrable_congr_ae h)
    (exists_congr fun y ↦ forall_congr' fun xStar ↦ ?_)
  rw [integral_congr_ae (h.mono fun _ hω ↦ congr_arg xStar hω)]

private lemma pettisExpectation_congr_ae {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Y₁ Y₂ : Ω → X} (h : Y₁ =ᵐ[μ] Y₂) :
    pettisExpectation Y₁ μ = pettisExpectation Y₂ μ := by
  by_cases hY₁ : HasPettisExpectation Y₁ μ
  · have hY₂ : HasPettisExpectation Y₂ μ := (hasPettisExpectation_congr_ae h).mp hY₁
    refine eq_pettisExpectation_of_forall_apply_eq hY₂.isDunfordIntegrable fun xStar ↦ ?_
    rw [apply_pettisExpectation hY₁ xStar]
    exact integral_congr_ae (h.mono fun _ hω ↦ congr_arg xStar hω)
  · have hY₂ : ¬ HasPettisExpectation Y₂ μ :=
      fun h₂ ↦ hY₁ ((hasPettisExpectation_congr_ae h).mpr h₂)
    rw [pettisExpectation_eq_zero_of_not_hasPettisExpectation hY₁,
      pettisExpectation_eq_zero_of_not_hasPettisExpectation hY₂]

/-- A dual-vector pair $(f, \tau)$ with $f : \Omega \to \mathcal{X}^*$ and
$\tau : \Omega \to \mathcal{X}$ over a measure space $(\Omega, \mu)$ is a **continuous $p$-Bessel
family** ($1 \le p < \infty$) for $\mathcal{X}$ if:
1. $p \ne \infty$ ($p \in [1, \infty)$),
2. for every $x \in \mathcal{X}$, $\alpha \mapsto f_\alpha(x)$ is measurable,
3. for every $u \in L^p(\Omega, \mu)$, $\alpha \mapsto u(\alpha) \tau_\alpha$ is $\mu$-almost
   everywhere weakly measurable,
4. there exists a bounded linear analysis operator $\theta_f : \mathcal{X} \to L^p(\Omega, \mu)$
   representing $\alpha \mapsto f_\alpha(x)$ $\mu$-almost everywhere, and
5. for every $u \in L^p(\Omega, \mu)$, $\alpha \mapsto u(\alpha) \tau_\alpha$ admits a Pettis
   expectation in $\mathcal{X}$ and $u \mapsto \int_\Omega u(\alpha) \tau_\alpha\,d\mu(\alpha)$
   defines a bounded linear synthesis operator $\theta_\tau : L^p(\Omega, \mu) \to \mathcal{X}$. -/
def IsContinuousPBessel {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure Ω)
    (f : Ω → StrongDual ℝ X) (τ : Ω → X) : Prop :=
  p ≠ ⊤ ∧
  (∀ x : X, Measurable (fun α ↦ f α x)) ∧
  (∀ u : Lp ℝ p μ, IsAEWeaklyMeasurable (fun α ↦ (u : Ω → ℝ) α • τ α) μ) ∧
  (∃ θf : X →L[ℝ] Lp ℝ p μ, ∀ x : X, (θf x : Ω → ℝ) =ᵐ[μ] fun α ↦ f α x) ∧
  ((∀ u : Lp ℝ p μ, HasPettisExpectation (fun α ↦ (u : Ω → ℝ) α • τ α) μ) ∧
    ∃ θτ : Lp ℝ p μ →L[ℝ] X, ∀ u : Lp ℝ p μ,
      θτ u = pettisExpectation (fun α ↦ (u : Ω → ℝ) α • τ α) μ)

/-- Definitional equation for `IsContinuousPBessel`. -/
lemma isContinuousPBessel_def {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure Ω)
    (f : Ω → StrongDual ℝ X) (τ : Ω → X) :
    IsContinuousPBessel p μ f τ =
      (p ≠ ⊤ ∧
        (∀ x : X, Measurable (fun α ↦ f α x)) ∧
        (∀ u : Lp ℝ p μ, IsAEWeaklyMeasurable (fun α ↦ (u : Ω → ℝ) α • τ α) μ) ∧
        (∃ θf : X →L[ℝ] Lp ℝ p μ, ∀ x : X, (θf x : Ω → ℝ) =ᵐ[μ] fun α ↦ f α x) ∧
        ((∀ u : Lp ℝ p μ, HasPettisExpectation (fun α ↦ (u : Ω → ℝ) α • τ α) μ) ∧
          ∃ θτ : Lp ℝ p μ →L[ℝ] X, ∀ u : Lp ℝ p μ,
            θτ u = pettisExpectation (fun α ↦ (u : Ω → ℝ) α • τ α) μ)) := rfl

/-- Unfolding equivalence for `IsContinuousPBessel`. -/
@[simp, grind =]
lemma isContinuousPBessel_iff {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω}
    {f : Ω → StrongDual ℝ X} {τ : Ω → X} :
    IsContinuousPBessel p μ f τ ↔
      p ≠ ⊤ ∧
      (∀ x : X, Measurable (fun α ↦ f α x)) ∧
      (∀ u : Lp ℝ p μ, IsAEWeaklyMeasurable (fun α ↦ (u : Ω → ℝ) α • τ α) μ) ∧
      (∃ θf : X →L[ℝ] Lp ℝ p μ, ∀ x : X, (θf x : Ω → ℝ) =ᵐ[μ] fun α ↦ f α x) ∧
      ((∀ u : Lp ℝ p μ, HasPettisExpectation (fun α ↦ (u : Ω → ℝ) α • τ α) μ) ∧
        ∃ θτ : Lp ℝ p μ →L[ℝ] X, ∀ u : Lp ℝ p μ,
          θτ u = pettisExpectation (fun α ↦ (u : Ω → ℝ) α • τ α) μ) := Iff.rfl

section PBesselProjectionsAndOperators

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Continuous Banach analysis operator** $\theta_f : \mathcal{X} \to L^p(\Omega, \mu)$ sending
$x \in \mathcal{X}$ to the $L^p$ equivalence class of $\alpha \mapsto f_\alpha(x)$ when $(f, \tau)$
is a continuous $p$-Bessel family, and $0$ otherwise. -/
noncomputable def banachAnalysisCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure Ω)
    (f : Ω → StrongDual ℝ X) (τ : Ω → X) : X →L[ℝ] Lp ℝ p μ := by
  classical
  exact if hb : IsContinuousPBessel p μ f τ then hb.2.2.2.1.choose else 0

/-- **Continuous Banach synthesis operator** $\theta_\tau : L^p(\Omega, \mu) \to \mathcal{X}$
sending $u \in L^p(\Omega, \mu)$ to the Pettis integral
$\int_\Omega u(\alpha) \tau_\alpha\,d\mu(\alpha)$ when $(f, \tau)$ is a continuous $p$-Bessel
family, and $0$ otherwise. -/
noncomputable def banachSynthesisCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure Ω)
    (f : Ω → StrongDual ℝ X) (τ : Ω → X) : Lp ℝ p μ →L[ℝ] X := by
  classical
  exact if hb : IsContinuousPBessel p μ f τ then hb.2.2.2.2.2.choose else 0

/-- **Continuous Banach frame operator** $S_{f,\tau} := \theta_\tau \circ \theta_f :
\mathcal{X} \to \mathcal{X}$. -/
noncomputable def banachFrameCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure Ω)
    (f : Ω → StrongDual ℝ X) (τ : Ω → X) : X →L[ℝ] X :=
  (banachSynthesisCLM p μ f τ).comp (banachAnalysisCLM p μ f τ)

/-- Definitional equation for `banachFrameCLM`. -/
lemma banachFrameCLM_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure Ω)
    (f : Ω → StrongDual ℝ X) (τ : Ω → X) :
    banachFrameCLM p μ f τ = (banachSynthesisCLM p μ f τ).comp (banachAnalysisCLM p μ f τ) := rfl

/-- Pointwise evaluation of `banachFrameCLM` as `banachSynthesisCLM` composed with
`banachAnalysisCLM`. -/
@[simp, grind =]
lemma banachFrameCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure Ω)
    (f : Ω → StrongDual ℝ X) (τ : Ω → X) (x : X) :
    banachFrameCLM p μ f τ x = banachSynthesisCLM p μ f τ (banachAnalysisCLM p μ f τ x) := rfl

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω} {f : Ω → StrongDual ℝ X} {τ : Ω → X}

/-- A continuous $p$-Bessel family has finite exponent $p \ne \infty$. -/
lemma IsContinuousPBessel.ne_top (hb : IsContinuousPBessel p μ f τ) : p ≠ ⊤ := hb.1

/-- Pointwise measurability of $\alpha \mapsto f_\alpha(x)$ for a continuous $p$-Bessel family. -/
lemma IsContinuousPBessel.measurable_eval (hb : IsContinuousPBessel p μ f τ) (x : X) :
    Measurable (fun α ↦ f α x) := hb.2.1 x

/-- $\mu$-a.e. weak measurability of $\alpha \mapsto u(\alpha) \tau_\alpha$ for
$u \in L^p(\mu)$. -/
lemma IsContinuousPBessel.isAEWeaklyMeasurable_smul (hb : IsContinuousPBessel p μ f τ)
    (u : Lp ℝ p μ) : IsAEWeaklyMeasurable (fun α ↦ (u : Ω → ℝ) α • τ α) μ := hb.2.2.1 u

/-- Every evaluation $\alpha \mapsto f_\alpha(x)$ of a continuous $p$-Bessel family belongs to
`MemLp · p μ`. -/
lemma IsContinuousPBessel.memLp_eval (hb : IsContinuousPBessel p μ f τ) (x : X) :
    MemLp (fun α ↦ f α x) p μ := by
  obtain ⟨θf, hθf⟩ := hb.2.2.2.1
  exact (Lp.memLp (θf x)).ae_eq (hθf x)

/-- Existence of Pettis expectation for $\alpha \mapsto u(\alpha) \tau_\alpha$ when $(f, \tau)$ is
continuous $p$-Bessel. -/
lemma IsContinuousPBessel.hasPettisExpectation_smul (hb : IsContinuousPBessel p μ f τ)
    (u : Lp ℝ p μ) : HasPettisExpectation (fun α ↦ (u : Ω → ℝ) α • τ α) μ := hb.2.2.2.2.1 u

/-- For a continuous $p$-Bessel family, `banachAnalysisCLM p μ f τ x` agrees $\mu$-a.e. with
$\alpha \mapsto f_\alpha(x)$. -/
lemma coeFn_banachAnalysisCLM (hb : IsContinuousPBessel p μ f τ) (x : X) :
    (banachAnalysisCLM p μ f τ x : Ω → ℝ) =ᵐ[μ] fun α ↦ f α x := by
  classical
  simp only [banachAnalysisCLM, hb, ↓reduceDIte]
  exact hb.2.2.2.1.choose_spec x

/-- For a continuous $p$-Bessel family, `banachAnalysisCLM p μ f τ x` equals the `MemLp.toLp`
class of $\alpha \mapsto f_\alpha(x)$. -/
lemma banachAnalysisCLM_apply_toLp (hb : IsContinuousPBessel p μ f τ) (x : X) :
    banachAnalysisCLM p μ f τ x = (hb.memLp_eval x).toLp (fun α ↦ f α x) := by
  rw [Lp.ext_iff]
  exact (coeFn_banachAnalysisCLM hb x).trans (hb.memLp_eval x).coeFn_toLp.symm

/-- Uniqueness of `banachAnalysisCLM`: any bounded operator representing
$\alpha \mapsto f_\alpha(x)$ $\mu$-a.e. equals `banachAnalysisCLM p μ f τ`. -/
lemma eq_banachAnalysisCLM_of_ae_eq (hb : IsContinuousPBessel p μ f τ)
    {T : X →L[ℝ] Lp ℝ p μ} (hT : ∀ x : X, (T x : Ω → ℝ) =ᵐ[μ] fun α ↦ f α x) :
    T = banachAnalysisCLM p μ f τ := by
  ext1 x
  rw [Lp.ext_iff]
  exact (hT x).trans (coeFn_banachAnalysisCLM hb x).symm

/-- Outside the continuous $p$-Bessel regime, `banachAnalysisCLM` vanishes. -/
lemma banachAnalysisCLM_of_not (hnot : ¬ IsContinuousPBessel p μ f τ) :
    banachAnalysisCLM p μ f τ = 0 := by
  classical simp only [banachAnalysisCLM, hnot, ↓reduceDIte]

/-- Evaluation of `banachSynthesisCLM p μ f τ u` as the Pettis expectation of
$\alpha \mapsto u(\alpha) \tau_\alpha$. -/
@[grind =]
lemma banachSynthesisCLM_apply (hb : IsContinuousPBessel p μ f τ) (u : Lp ℝ p μ) :
    banachSynthesisCLM p μ f τ u =
      pettisExpectation (fun α ↦ (u : Ω → ℝ) α • τ α) μ := by
  classical
  simp only [banachSynthesisCLM, hb, ↓reduceDIte]
  exact hb.2.2.2.2.2.choose_spec u

/-- Dual pairing formula $x^*(\theta_\tau u) = \int_\Omega u(\alpha) x^*(\tau_\alpha)\,d\mu(\alpha)$
for any $x^* \in \mathcal{X}^*$ and $u \in L^p(\Omega, \mu)$. -/
lemma dual_apply_banachSynthesisCLM (hb : IsContinuousPBessel p μ f τ) (u : Lp ℝ p μ)
    (xStar : StrongDual ℝ X) :
    xStar (banachSynthesisCLM p μ f τ u) =
      ∫ α, (u : Ω → ℝ) α * xStar (τ α) ∂μ := by
  rw [banachSynthesisCLM_apply hb u, apply_pettisExpectation (hb.hasPettisExpectation_smul u)]
  refine integral_congr_ae (Eventually.of_forall fun α ↦ ?_)
  dsimp only
  rw [map_smul, smul_eq_mul]

/-- On a Banach space, when $\alpha \mapsto u(\alpha) \tau_\alpha$ is Bochner integrable,
`banachSynthesisCLM p μ f τ u` agrees with the Bochner integral
$\int_\Omega u(\alpha) \tau_\alpha\,d\mu(\alpha)$. -/
lemma banachSynthesisCLM_eq_integral [CompleteSpace X] (hb : IsContinuousPBessel p μ f τ)
    (u : Lp ℝ p μ) (hu : Integrable (fun α ↦ (u : Ω → ℝ) α • τ α) μ) :
    banachSynthesisCLM p μ f τ u = ∫ α, (u : Ω → ℝ) α • τ α ∂μ := by
  rw [banachSynthesisCLM_apply hb u, pettisExpectation_eq_integral hu]

/-- Outside the continuous $p$-Bessel regime, `banachSynthesisCLM` vanishes. -/
lemma banachSynthesisCLM_of_not (hnot : ¬ IsContinuousPBessel p μ f τ) :
    banachSynthesisCLM p μ f τ = 0 := by
  classical simp only [banachSynthesisCLM, hnot, ↓reduceDIte]

/-- Dual evaluation $x^*(S_{f,\tau} x) = \int_\Omega f_\alpha(x) x^*(\tau_\alpha)\,d\mu(\alpha)$
for a continuous $p$-Bessel family. -/
lemma dual_apply_banachFrameCLM (hb : IsContinuousPBessel p μ f τ) (x : X)
    (xStar : StrongDual ℝ X) :
    xStar (banachFrameCLM p μ f τ x) = ∫ α, f α x * xStar (τ α) ∂μ := by
  rw [banachFrameCLM, ContinuousLinearMap.comp_apply, dual_apply_banachSynthesisCLM hb]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_banachAnalysisCLM hb x] with α hα
  rw [hα]

end PBesselProjectionsAndOperators

/-! ### Closed-graph automatic continuity, Bochner constructor, and Hilbert bridge -/

section PBesselConstructors

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

/-- On a real Banach space $\mathcal{X}$, pointwise $L^p$ membership of $\alpha \mapsto f_\alpha(x)$
and pointwise existence of Pettis expectations for $\alpha \mapsto u(\alpha) \tau_\alpha$ imply
automatic continuity of both $\theta_f$ and $\theta_\tau$ via the sequential closed graph theorem,
yielding `IsContinuousPBessel p μ f τ`. -/
theorem isContinuousPBessel_of_memLp_and_hasPettisExpectation {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure Ω} {f : Ω → StrongDual ℝ X} {τ : Ω → X}
    (hp : p ≠ ⊤)
    (hf_meas : ∀ x : X, Measurable (fun α ↦ f α x))
    (hτ_meas : ∀ u : Lp ℝ p μ, IsAEWeaklyMeasurable (fun α ↦ (u : Ω → ℝ) α • τ α) μ)
    (hf_memLp : ∀ x : X, MemLp (fun α ↦ f α x) p μ)
    (hτ_pettis : ∀ u : Lp ℝ p μ, HasPettisExpectation (fun α ↦ (u : Ω → ℝ) α • τ α) μ) :
    IsContinuousPBessel p μ f τ := by
  let gf : X →ₗ[ℝ] Lp ℝ p μ :=
    { toFun := fun x ↦ (hf_memLp x).toLp (fun α ↦ f α x)
      map_add' := fun x y ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun α ↦ map_add (f α) x y)
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun α ↦ map_smul (f α) c x) }
  let θf : X →L[ℝ] Lp ℝ p μ :=
    ContinuousLinearMap.ofSeqClosedGraph (g := gf) fun xn x y hxn hy ↦ by
      obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
      rw [Lp.ext_iff]
      filter_upwards [hφ_ae, ae_all_iff.mpr fun k ↦ (hf_memLp (xn (φ k))).coeFn_toLp,
        (hf_memLp x).coeFn_toLp] with α hα_y hα_u hα_x
      exact tendsto_nhds_unique (hα_y.congr hα_u)
        (hα_x.symm ▸ ((f α).continuous.tendsto x).comp (hxn.comp hφ_mono.tendsto_atTop))
  have h_mul_memLp : ∀ (xStar : StrongDual ℝ X) (u : Lp ℝ p μ),
      MemLp (fun α ↦ (u : Ω → ℝ) α * xStar (τ α)) 1 μ := fun xStar u ↦ by
    refine memLp_one_iff_integrable.mpr ?_
    simpa only [map_smul, smul_eq_mul] using (hτ_pettis u).isDunfordIntegrable xStar
  have h_scalar_cont : ∀ xStar : StrongDual ℝ X,
      Continuous (fun u : Lp ℝ p μ ↦ ∫ α, (u : Ω → ℝ) α * xStar (τ α) ∂μ) := fun xStar ↦ by
    let gm : Lp ℝ p μ →ₗ[ℝ] Lp ℝ 1 μ :=
      { toFun := fun u ↦ (h_mul_memLp xStar u).toLp (fun α ↦ (u : Ω → ℝ) α * xStar (τ α))
        map_add' := fun u v ↦ by
          rw [← MemLp.toLp_add]
          refine MemLp.toLp_congr _ _ ?_
          filter_upwards [Lp.coeFn_add u v] with α hα
          dsimp only [Pi.add_apply]
          rw [hα, Pi.add_apply, add_mul]
        map_smul' := fun c u ↦ by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          refine MemLp.toLp_congr _ _ ?_
          filter_upwards [Lp.coeFn_smul c u] with α hα
          dsimp only [Pi.smul_apply, smul_eq_mul]
          rw [hα, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    let M : Lp ℝ p μ →L[ℝ] Lp ℝ 1 μ :=
      ContinuousLinearMap.ofSeqClosedGraph (g := gm) fun un u w hun hw ↦ by
        obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hun).exists_seq_tendsto_ae
        have hw_sub : Tendsto (fun k ↦ gm (un (φ k))) atTop (𝓝 w) :=
          hw.comp hφ_mono.tendsto_atTop
        obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
          (tendstoInMeasure_of_tendsto_Lp hw_sub).exists_seq_tendsto_ae
        rw [Lp.ext_iff]
        filter_upwards [hφ_ae, hψ_ae,
          ae_all_iff.mpr fun k ↦ (h_mul_memLp xStar (un (φ (ψ k)))).coeFn_toLp,
          (h_mul_memLp xStar u).coeFn_toLp] with α hα_u hα_w hα_gm hα_gu
        have h_u_ψ : Tendsto (fun k ↦ (un (φ (ψ k)) : Ω → ℝ) α) atTop (𝓝 ((u : Ω → ℝ) α)) :=
          hα_u.comp hψ_mono.tendsto_atTop
        exact tendsto_nhds_unique (hα_w.congr hα_gm)
          (hα_gu.symm ▸ h_u_ψ.mul_const (xStar (τ α)))
    have h_eq : (fun u : Lp ℝ p μ ↦ ∫ α, (u : Ω → ℝ) α * xStar (τ α) ∂μ) =
        fun u : Lp ℝ p μ ↦ ∫ α, (M u : Ω → ℝ) α ∂μ := by
      ext u
      exact (integral_congr_ae (h_mul_memLp xStar u).coeFn_toLp).symm
    rw [h_eq]
    exact MeasureTheory.continuous_integral.comp M.continuous
  let gτ : Lp ℝ p μ →ₗ[ℝ] X :=
    { toFun := fun u ↦ pettisExpectation (fun α ↦ (u : Ω → ℝ) α • τ α) μ
      map_add' := fun u v ↦ by
        have h_ae : (fun α ↦ ((u + v : Lp ℝ p μ) : Ω → ℝ) α • τ α) =ᵐ[μ]
            (fun α ↦ (u : Ω → ℝ) α • τ α) + (fun α ↦ (v : Ω → ℝ) α • τ α) := by
          filter_upwards [Lp.coeFn_add u v] with α hα
          rw [hα, Pi.add_apply, add_smul, Pi.add_apply]
        rw [pettisExpectation_congr_ae h_ae,
          pettisExpectation_add (hτ_pettis u) (hτ_pettis v)]
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply]
        have h_ae : (fun α ↦ ((c • u : Lp ℝ p μ) : Ω → ℝ) α • τ α) =ᵐ[μ]
            fun α ↦ c • ((u : Ω → ℝ) α • τ α) := by
          filter_upwards [Lp.coeFn_smul c u] with α hα
          rw [hα, Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [pettisExpectation_congr_ae h_ae, pettisExpectation_const_smul (hτ_pettis u) c] }
  let θτ : Lp ℝ p μ →L[ℝ] X :=
    ContinuousLinearMap.ofSeqClosedGraph (g := gτ) fun un u y hun hy ↦ by
      rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
      intro xStar
      have h1 : Tendsto (fun n ↦ xStar (gτ (un n))) atTop (𝓝 (xStar y)) :=
        (xStar.continuous.tendsto y).comp hy
      have h2 : Tendsto (fun n ↦ xStar (gτ (un n))) atTop (𝓝 (xStar (gτ u))) := by
        have h_eval : ∀ v : Lp ℝ p μ,
            xStar (gτ v) = ∫ α, (v : Ω → ℝ) α * xStar (τ α) ∂μ := fun v ↦ by
          change xStar (pettisExpectation (fun α ↦ (v : Ω → ℝ) α • τ α) μ) = _
          rw [apply_pettisExpectation (hτ_pettis v)]
          refine integral_congr_ae (Eventually.of_forall fun α ↦ ?_)
          dsimp only
          rw [map_smul, smul_eq_mul]
        simp_rw [h_eval]
        exact ((h_scalar_cont xStar).tendsto u).comp hun
      exact tendsto_nhds_unique h1 h2
  exact ⟨hp, hf_meas, hτ_meas, ⟨θf, fun x ↦ (hf_memLp x).coeFn_toLp⟩,
    ⟨hτ_pettis, θτ, fun _ ↦ rfl⟩⟩

/-- On a finite measure space $(\Omega, \mu)$ and Banach space $\mathcal{X}$, any uniformly
norm-bounded pair $(f, \tau)$ with measurable scalar evaluations $\alpha \mapsto f_\alpha(x)$ and
$\mu$-a.e. strongly measurable $\tau$ forms a continuous $p$-Bessel family ($p \in [1, \infty)$)
whose synthesis operator is given by the Bochner integral. -/
theorem IsContinuousPBessel.of_bounded_aestronglyMeasurable {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → StrongDual ℝ X} {τ : Ω → X}
    (hp : p ≠ ⊤)
    (hf_meas : ∀ x : X, Measurable (fun α ↦ f α x))
    (hτ_meas : AEStronglyMeasurable τ μ)
    (hf_bdd : ∃ Cf : ℝ, ∀ α : Ω, ‖f α‖ ≤ Cf)
    (hτ_bdd : ∃ Cτ : ℝ, ∀ α : Ω, ‖τ α‖ ≤ Cτ) :
    IsContinuousPBessel p μ f τ := by
  obtain ⟨Cf, hCf⟩ := hf_bdd
  obtain ⟨Cτ, hCτ⟩ := hτ_bdd
  refine isContinuousPBessel_of_memLp_and_hasPettisExpectation hp hf_meas
    (fun u ↦ ((Lp.aestronglyMeasurable u).smul hτ_meas).isAEWeaklyMeasurable)
    (fun x ↦ ?_) (fun u ↦ ?_)
  · refine MemLp.of_bound (hf_meas x).aestronglyMeasurable (max Cf 0 * ‖x‖)
      (Eventually.of_forall fun α ↦ ?_)
    calc ‖f α x‖ ≤ ‖f α‖ * ‖x‖ := (f α).le_opNorm x
      _ ≤ max Cf 0 * ‖x‖ :=
          mul_le_mul_of_nonneg_right ((hCf α).trans (le_max_left Cf 0)) (norm_nonneg x)
  · refine Integrable.hasPettisExpectation ?_
    have hu_int : Integrable (u : Ω → ℝ) μ := (Lp.memLp u).integrable Fact.out
    refine (hu_int.norm.const_mul (max Cτ 0)).mono' ((Lp.aestronglyMeasurable u).smul hτ_meas)
      (Eventually.of_forall fun α ↦ ?_)
    rw [norm_smul]
    calc ‖(u : Ω → ℝ) α‖ * ‖τ α‖
        ≤ ‖(u : Ω → ℝ) α‖ * max Cτ 0 :=
          mul_le_mul_of_nonneg_left ((hCτ α).trans (le_max_left Cτ 0)) (norm_nonneg _)
      _ = max Cτ 0 * ‖(u : Ω → ℝ) α‖ := mul_comm _ _

/-- Every weakly measurable continuous Bessel family $\tau : \Omega \to \mathcal{H}$ on a real
Hilbert space $\mathcal{H}$ induces a Banach continuous $2$-Bessel family
$(\alpha \mapsto \langle \tau_\alpha, \cdot \rangle_{\mathbb{R}}, \tau)$. -/
theorem IsContinuousPBessel.of_hilbertContinuousBessel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ : Measure Ω} {τ : Ω → H}
    (hτ_eval : ∀ h : H, Measurable (fun α ↦ ⟪τ α, h⟫_ℝ))
    (hbess : InnerProductSpace.IsContinuousBessel ℝ μ τ) :
    IsContinuousPBessel 2 μ (fun α ↦ innerSL ℝ (τ α)) τ := by
  obtain ⟨B, -, hB⟩ := hbess
  have h_memLp : ∀ h : H, MemLp (fun α ↦ ⟪τ α, h⟫_ℝ) 2 μ := fun h ↦
    (memLp_two_iff_integrable_sq_norm (hτ_eval h).aestronglyMeasurable).mpr (hB h).1
  have h_pettis : ∀ u : Lp ℝ 2 μ, HasPettisExpectation (fun α ↦ (u : Ω → ℝ) α • τ α) μ :=
    fun u ↦ by
      rw [hasPettisExpectation_iff_isDunfordIntegrable_of_surjective]
      · intro xStar
        let v : H := (InnerProductSpace.toDual ℝ H).symm xStar
        have hv_mem : MemLp (fun α ↦ xStar (τ α)) 2 μ := by
          have h_eq : (fun α ↦ xStar (τ α)) = fun α ↦ ⟪τ α, v⟫_ℝ := by
            ext α
            dsimp only [v]
            rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
          exact h_eq ▸ h_memLp v
        have h_mul : Integrable (fun α ↦ (u : Ω → ℝ) α * xStar (τ α)) μ :=
          (Lp.memLp u).integrable_mul hv_mem
        simpa only [map_smul, smul_eq_mul] using h_mul
      · intro F
        let w : H := (InnerProductSpace.toDual ℝ H).symm
          (F.comp (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap)
        refine ⟨w, ContinuousLinearMap.ext fun xStar ↦ ?_⟩
        change xStar w = F xStar
        have hx : xStar =
            InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm xStar) :=
          ((InnerProductSpace.toDual ℝ H).apply_symm_apply xStar).symm
        conv_lhs => rw [hx]
        change ⟪(InnerProductSpace.toDual ℝ H).symm xStar, w⟫_ℝ = F xStar
        rw [real_inner_comm]
        simp [w]
  exact isContinuousPBessel_of_memLp_and_hasPettisExpectation ENNReal.ofNat_ne_top hτ_eval
    (fun u ↦ (h_pettis u).isDunfordIntegrable.isAEWeaklyMeasurable) h_memLp h_pettis

end PBesselConstructors

/-! ### Functional continuous Rankin bound -/

section FunctionalContinuousRankinBound

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The constant function $\chi_\Omega = 1$ in $L^p(\Omega, \mu)$ on a finite measure space. -/
noncomputable def banachConstOneLp (p : ℝ≥0∞) (μ : Measure Ω)
    [IsFiniteMeasure μ] : Lp ℝ p μ :=
  (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ))

/-- Definitional equation for `banachConstOneLp`. -/
lemma banachConstOneLp_def (p : ℝ≥0∞) (μ : Measure Ω) [IsFiniteMeasure μ] :
    banachConstOneLp p μ = (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ)) := rfl

/-- `banachConstOneLp p μ` equals $1$ $\mu$-almost everywhere. -/
lemma coeFn_banachConstOneLp (p : ℝ≥0∞) (μ : Measure Ω) [IsFiniteMeasure μ] :
    (banachConstOneLp p μ : Ω → ℝ) =ᵐ[μ] fun _ : Ω ↦ (1 : ℝ) :=
  (memLp_const (1 : ℝ)).coeFn_toLp

/-- On a finite measure space, a continuous $p$-Bessel family has $\mu$-a.e. weakly measurable
vector family $\tau$ and Pettis-integrable $\tau$ with
$\theta_\tau \chi_\Omega = \mathbb{E}_{\mathrm{P}}[\tau]$. -/
lemma hasPettisExpectation_and_synthesis_constOneLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → StrongDual ℝ X} {τ : Ω → X}
    (hb : IsContinuousPBessel p μ f τ) :
    IsAEWeaklyMeasurable τ μ ∧ HasPettisExpectation τ μ ∧
      banachSynthesisCLM p μ f τ (banachConstOneLp p μ) = pettisExpectation τ μ := by
  have h_ae : (fun α ↦ (banachConstOneLp p μ : Ω → ℝ) α • τ α) =ᵐ[μ] τ := by
    filter_upwards [coeFn_banachConstOneLp p μ] with α hα
    rw [hα, one_smul]
  have hP : HasPettisExpectation τ μ :=
    (hasPettisExpectation_congr_ae h_ae).mp (hb.hasPettisExpectation_smul (banachConstOneLp p μ))
  refine ⟨hP.isDunfordIntegrable.isAEWeaklyMeasurable, hP, ?_⟩
  rw [banachSynthesisCLM_apply hb (banachConstOneLp p μ)]
  exact pettisExpectation_congr_ae h_ae

/-- Dual evaluation $x^*(\theta_\tau \chi_\Omega) = \int_\Omega x^*(\tau_\beta)\,d\mu(\beta)$ on a
finite measure space. -/
lemma dual_apply_banachSynthesisCLM_constOneLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → StrongDual ℝ X} {τ : Ω → X}
    (hb : IsContinuousPBessel p μ f τ) (xStar : StrongDual ℝ X) :
    xStar (banachSynthesisCLM p μ f τ (banachConstOneLp p μ)) = ∫ β, xStar (τ β) ∂μ := by
  obtain ⟨-, hP, h_eq⟩ := hasPettisExpectation_and_synthesis_constOneLp hb
  rw [h_eq, apply_pettisExpectation hP]

/-- Joint $\mu \times \mu$-almost everywhere strong measurability of
$(\alpha, \beta) \mapsto f_\alpha(\tau_\beta)$ from pointwise measurability of $f_\alpha(x)$ and
$\mu$-a.e. strong measurability of $\tau$. -/
lemma aestronglyMeasurable_banachProdEval {μ : Measure Ω}
    {f : Ω → StrongDual ℝ X} {τ : Ω → X}
    (hf_meas : ∀ x : X, Measurable (fun α ↦ f α x))
    (hτ_meas : AEStronglyMeasurable τ μ) :
    AEStronglyMeasurable (fun z : Ω × Ω ↦ f z.1 (τ z.2)) (μ.prod μ) := by
  let τ₀ : Ω → X := hτ_meas.mk τ
  have hτ₀_sm : StronglyMeasurable τ₀ := hτ_meas.stronglyMeasurable_mk
  have h_simple : ∀ s : SimpleFunc Ω X, Measurable (fun z : Ω × Ω ↦ f z.1 (s z.2)) := fun s ↦ by
    refine @SimpleFunc.induction Ω X _ _ (fun g ↦ Measurable (fun z : Ω × Ω ↦ f z.1 (g z.2)))
      (fun c E hE ↦ ?_) (fun g₁ g₂ _ hg₁ hg₂ ↦ ?_) s
    · classical
      have h_ite : (fun z : Ω × Ω ↦
          f z.1 ((SimpleFunc.piecewise E hE (SimpleFunc.const Ω c) (SimpleFunc.const Ω 0)) z.2)) =
          fun z : Ω × Ω ↦ if z.2 ∈ E then f z.1 c else 0 := by
        ext z; by_cases hz : z.2 ∈ E <;> simp [hz]
      exact h_ite ▸ Measurable.ite (hE.preimage measurable_snd)
        ((hf_meas c).comp measurable_fst) measurable_const
    · exact (funext fun z : Ω × Ω ↦ map_add (f z.1) (g₁ z.2) (g₂ z.2)) ▸ hg₁.add hg₂
  have hτ₀_joint : Measurable (fun z : Ω × Ω ↦ f z.1 (τ₀ z.2)) :=
    measurable_of_tendsto_metrizable (fun n ↦ h_simple (hτ₀_sm.approx n))
      (tendsto_pi_nhds.mpr fun z ↦
        ((f z.1).continuous.tendsto (τ₀ z.2)).comp (hτ₀_sm.tendsto_approx z.2))
  refine hτ₀_joint.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp hτ_meas.ae_eq_mk.symm] with z hz
  exact congr_arg (f z.1) hz

/-- Joint Bochner integrability of $(\alpha, \beta) \mapsto f_\alpha(\tau_\beta)$ on
$(\Omega \times \Omega, \mu \times \mu)$ when $\mu$ is finite and
$\|f_\alpha\|, \|\tau_\alpha\| \le 1$. -/
lemma integrable_banachProdEval {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → StrongDual ℝ X} {τ : Ω → X}
    (hf_meas : ∀ x : X, Measurable (fun α ↦ f α x))
    (hτ_meas : AEStronglyMeasurable τ μ)
    (hf_norm : ∀ α : Ω, ‖f α‖ ≤ 1)
    (hτ_norm : ∀ α : Ω, ‖τ α‖ ≤ 1) :
    Integrable (fun z : Ω × Ω ↦ f z.1 (τ z.2)) (μ.prod μ) := by
  refine (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_banachProdEval hf_meas hτ_meas)
    (Eventually.of_forall fun z ↦ ?_)
  calc ‖f z.1 (τ z.2)‖ ≤ ‖f z.1‖ * ‖τ z.2‖ := (f z.1).le_opNorm (τ z.2)
    _ ≤ 1 * 1 := mul_le_mul (hf_norm z.1) (hτ_norm z.2) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Bochner–Fubini–Pettis identity
$\int_\Omega f_\alpha(\theta_\tau \chi_\Omega)\,d\mu(\alpha) =
\int_{\Omega \times \Omega} f_\alpha(\tau_\beta)\,d(\mu \times \mu)(\alpha, \beta)$ when $\tau$ is
$\mu$-almost everywhere strongly measurable. -/
theorem integral_eval_banachSynthesisCLM_constOneLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → StrongDual ℝ X} {τ : Ω → X}
    (hb : IsContinuousPBessel p μ f τ)
    (hτ_meas : AEStronglyMeasurable τ μ)
    (hf_norm : ∀ α : Ω, ‖f α‖ ≤ 1)
    (hτ_norm : ∀ α : Ω, ‖τ α‖ ≤ 1) :
    (∫ α, f α (banachSynthesisCLM p μ f τ (banachConstOneLp p μ)) ∂μ) =
      ∫ z : Ω × Ω, f z.1 (τ z.2) ∂(μ.prod μ) := by
  have h_int := integrable_banachProdEval hb.measurable_eval hτ_meas hf_norm hτ_norm
  simp_rw [dual_apply_banachSynthesisCLM_constOneLp hb]
  exact (integral_prod (fun z : Ω × Ω ↦ f z.1 (τ z.2)) h_int).symm

private lemma integral_measureReal_prodMk_preimage (μ : Measure Ω) [IsFiniteMeasure μ]
    {s : Set (Ω × Ω)} (hs : MeasurableSet s) :
    (∫ α, μ.real (Prod.mk α ⁻¹' s) ∂μ) = (μ.prod μ).real s := by
  simp_rw [measureReal_def,
    integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
      (MeasureTheory.Measure.ae_measure_lt_top hs (measure_ne_top (μ.prod μ) s)),
    Measure.prod_apply hs]

/-- **Cleared-denominator Functional Continuous Rankin Bound** (integral-nonnegativity form):
holds unconditionally on every finite measure space $(\Omega, \mu)$ with measurable diagonal, even
when $(\mu \times \mu)((\Omega \times \Omega) \setminus \Delta) = 0$. -/
theorem functional_continuous_rankin_bound_mul_of_integral_nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → StrongDual ℝ X} {τ : Ω → X}
    (hb : IsContinuousPBessel p μ f τ)
    (h_diag : ∀ α : Ω, f α (τ α) = 1)
    (hf_norm : ∀ α : Ω, ‖f α‖ ≤ 1)
    (hτ_norm : ∀ α : Ω, ‖τ α‖ ≤ 1)
    (h_int_nonneg : 0 ≤ ∫ α, f α (banachSynthesisCLM p μ f τ (banachConstOneLp p μ)) ∂μ)
    (hΔ : MeasurableSet (Set.diagonal Ω)) :
    0 ≤ (μ.prod μ).real (Set.diagonal Ω) +
      functionalMaxOffDiag f τ * (μ.prod μ).real (banachOffDiagPairs Ω) := by
  let v : X := banachSynthesisCLM p μ f τ (banachConstOneLp p μ)
  obtain ⟨-, hP, -⟩ := hasPettisExpectation_and_synthesis_constOneLp hb
  have hoff_meas : MeasurableSet (banachOffDiagPairs Ω) := measurableSet_banachOffDiagPairs hΔ
  have hint_diag : Integrable (fun α ↦ μ.real (Prod.mk α ⁻¹' Set.diagonal Ω)) μ :=
    MeasureTheory.Measure.integrable_measure_prodMk_left hΔ (measure_ne_top (μ.prod μ) _)
  have hint_off : Integrable (fun α ↦ μ.real (Prod.mk α ⁻¹' banachOffDiagPairs Ω)) μ :=
    MeasureTheory.Measure.integrable_measure_prodMk_left hoff_meas (measure_ne_top (μ.prod μ) _)
  have hslice_le : ∀ α : Ω, f α v ≤ μ.real (Prod.mk α ⁻¹' Set.diagonal Ω) +
      functionalMaxOffDiag f τ * μ.real (Prod.mk α ⁻¹' banachOffDiagPairs Ω) := fun α ↦ by
    have hpre_diag : Prod.mk α ⁻¹' Set.diagonal Ω = ({α} : Set Ω) := by ext β; simp [eq_comm]
    have hpre_off : Prod.mk α ⁻¹' banachOffDiagPairs Ω = ({α} : Set Ω)ᶜ := by
      ext β; simp [banachOffDiagPairs, eq_comm]
    have hsing : MeasurableSet ({α} : Set Ω) := hpre_diag ▸ measurable_prodMk_left hΔ
    have hint_α : Integrable (fun β ↦ f α (τ β)) μ := hP.isDunfordIntegrable (f α)
    dsimp only [v]
    rw [dual_apply_banachSynthesisCLM_constOneLp hb (f α),
      hpre_diag, hpre_off, ← integral_add_compl hsing hint_α]
    have h_on : (∫ β in ({α} : Set Ω), f α (τ β) ∂μ) = μ.real {α} := by
      have hc : EqOn (fun β ↦ f α (τ β)) (fun _ ↦ (1 : ℝ)) {α} :=
        fun β hβ ↦ by dsimp only; rw [Set.mem_singleton_iff.mp hβ, h_diag α]
      rw [setIntegral_congr_fun hsing hc, setIntegral_const, smul_eq_mul, mul_one]
    have h_off : (∫ β in ({α} : Set Ω)ᶜ, f α (τ β) ∂μ) ≤
        functionalMaxOffDiag f τ * μ.real ({α} : Set Ω)ᶜ := by
      have hmono := setIntegral_mono_on hint_α.integrableOn integrableOn_const hsing.compl
        fun β hβ ↦ apply_le_functionalMaxOffDiag hf_norm hτ_norm (Ne.symm hβ)
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    linarith
  calc (0 : ℝ) ≤ ∫ α, f α v ∂μ := h_int_nonneg
    _ ≤ ∫ α, (μ.real (Prod.mk α ⁻¹' Set.diagonal Ω) +
          functionalMaxOffDiag f τ * μ.real (Prod.mk α ⁻¹' banachOffDiagPairs Ω)) ∂μ :=
        integral_mono ((hb.memLp_eval v).integrable Fact.out)
          (hint_diag.add (hint_off.const_mul _)) hslice_le
    _ = (μ.prod μ).real (Set.diagonal Ω) +
          functionalMaxOffDiag f τ * (μ.prod μ).real (banachOffDiagPairs Ω) := by
        rw [integral_add hint_diag (hint_off.const_mul _), integral_const_mul,
          integral_measureReal_prodMk_preimage μ hΔ,
          integral_measureReal_prodMk_preimage μ hoff_meas]

/-- **Cleared-denominator Functional Continuous Rankin Bound**: under
$\theta_f \theta_\tau \chi_\Omega \ge 0$ in $L^p(\Omega, \mu)$, holds unconditionally for every
finite measure $\mu$. -/
theorem functional_continuous_rankin_bound_mul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → StrongDual ℝ X} {τ : Ω → X}
    (hb : IsContinuousPBessel p μ f τ)
    (h_diag : ∀ α : Ω, f α (τ α) = 1)
    (hf_norm : ∀ α : Ω, ‖f α‖ ≤ 1)
    (hτ_norm : ∀ α : Ω, ‖τ α‖ ≤ 1)
    (h_nonneg : 0 ≤ banachAnalysisCLM p μ f τ
      (banachSynthesisCLM p μ f τ (banachConstOneLp p μ)))
    (hΔ : MeasurableSet (Set.diagonal Ω)) :
    0 ≤ (μ.prod μ).real (Set.diagonal Ω) +
      functionalMaxOffDiag f τ * (μ.prod μ).real (banachOffDiagPairs Ω) := by
  refine functional_continuous_rankin_bound_mul_of_integral_nonneg hb h_diag hf_norm hτ_norm ?_ hΔ
  let g := banachAnalysisCLM p μ f τ
    (banachSynthesisCLM p μ f τ (banachConstOneLp p μ))
  have h_ae_nonneg : 0 ≤ᵐ[μ] fun α ↦
      f α (banachSynthesisCLM p μ f τ (banachConstOneLp p μ)) := by
    have h_lp : 0 ≤ᵐ[μ] (g : Ω → ℝ) := (Lp.coeFn_nonneg g).mpr h_nonneg
    filter_upwards [h_lp, coeFn_banachAnalysisCLM hb
      (banachSynthesisCLM p μ f τ (banachConstOneLp p μ))] with α h0 h_eq
    simpa [g, h_eq] using h0
  exact integral_nonneg_of_ae h_ae_nonneg

/-- **Functional Continuous Rankin Bound** (integral-nonnegativity form): under positive
off-diagonal product measure and
$0 \le \int_\Omega f_\alpha(\theta_\tau \chi_\Omega)\,d\mu(\alpha)$,
$\sup_{\alpha \ne \beta} f_\alpha(\tau_\beta) \ge
-(\mu \times \mu)(\Delta) / (\mu \times \mu)((\Omega \times \Omega) \setminus \Delta)$. -/
theorem functional_continuous_rankin_bound_of_integral_nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → StrongDual ℝ X} {τ : Ω → X}
    (hb : IsContinuousPBessel p μ f τ)
    (h_diag : ∀ α : Ω, f α (τ α) = 1)
    (hf_norm : ∀ α : Ω, ‖f α‖ ≤ 1)
    (hτ_norm : ∀ α : Ω, ‖τ α‖ ≤ 1)
    (h_int_nonneg : 0 ≤ ∫ α, f α (banachSynthesisCLM p μ f τ (banachConstOneLp p μ)) ∂μ)
    (hΔ : MeasurableSet (Set.diagonal Ω))
    (h_off_pos : 0 < (μ.prod μ) (banachOffDiagPairs Ω)) :
    -(μ.prod μ).real (Set.diagonal Ω) / (μ.prod μ).real (banachOffDiagPairs Ω) ≤
      functionalMaxOffDiag f τ := by
  have h_mul := functional_continuous_rankin_bound_mul_of_integral_nonneg
    hb h_diag hf_norm hτ_norm h_int_nonneg hΔ
  have h_real_pos : 0 < (μ.prod μ).real (banachOffDiagPairs Ω) :=
    ENNReal.toReal_pos h_off_pos.ne' (measure_ne_top _ _)
  rw [div_le_iff₀ h_real_pos]
  linarith

/-- **Functional Continuous Rankin Bound** for normed and Banach spaces: for any finite measure
space $(\Omega, \mu)$ with measurable diagonal $\Delta$ and positive off-diagonal product measure
$(\mu \times \mu)((\Omega \times \Omega) \setminus \Delta) > 0$, if $(f, \tau)$ is a continuous
$p$-Bessel family ($1 \le p < \infty$) for a real normed space $\mathcal{X}$ satisfying
$f_\alpha(\tau_\alpha) = 1$, $\|f_\alpha\| \le 1$, $\|\tau_\alpha\| \le 1$, and
$\theta_f \theta_\tau \chi_\Omega \ge 0$, then
$\sup_{\alpha \ne \beta} f_\alpha(\tau_\beta) \ge
-(\mu \times \mu)(\Delta) / (\mu \times \mu)((\Omega \times \Omega) \setminus \Delta)$. -/
theorem functional_continuous_rankin_bound {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → StrongDual ℝ X} {τ : Ω → X}
    (hb : IsContinuousPBessel p μ f τ)
    (h_diag : ∀ α : Ω, f α (τ α) = 1)
    (hf_norm : ∀ α : Ω, ‖f α‖ ≤ 1)
    (hτ_norm : ∀ α : Ω, ‖τ α‖ ≤ 1)
    (h_nonneg : 0 ≤ banachAnalysisCLM p μ f τ
      (banachSynthesisCLM p μ f τ (banachConstOneLp p μ)))
    (hΔ : MeasurableSet (Set.diagonal Ω))
    (h_off_pos : 0 < (μ.prod μ) (banachOffDiagPairs Ω)) :
    -(μ.prod μ).real (Set.diagonal Ω) / (μ.prod μ).real (banachOffDiagPairs Ω) ≤
      functionalMaxOffDiag f τ := by
  have h_mul := functional_continuous_rankin_bound_mul
    hb h_diag hf_norm hτ_norm h_nonneg hΔ
  have h_real_pos : 0 < (μ.prod μ).real (banachOffDiagPairs Ω) :=
    ENNReal.toReal_pos h_off_pos.ne' (measure_ne_top _ _)
  rw [div_le_iff₀ h_real_pos]
  linarith

end FunctionalContinuousRankinBound

/-! ### Coordinate functionals on $\ell^1(\mathbb{N})$ and denominator counterexamples -/

/-- The $k$-th coordinate bounded linear functional $x \mapsto x_k$ on $\ell^1(\mathbb{N})$. -/
noncomputable def banachEllOneCoordCLM (k : ℕ) : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      change ‖x k‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact lp.norm_apply_le_norm one_ne_zero x k

/-- Evaluating `banachEllOneCoordCLM k` at $x \in \ell^1(\mathbb{N})$ returns $x_k$. -/
@[simp, grind =]
lemma banachEllOneCoordCLM_apply (k : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    banachEllOneCoordCLM k x = x k := rfl

/-- The operator norm of `banachEllOneCoordCLM k` is at most $1$. -/
lemma norm_banachEllOneCoordCLM_le_one (k : ℕ) : ‖banachEllOneCoordCLM k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma abs_first_two_add_le_norm_l1 (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    |x 0| + |x 1| ≤ ‖x‖ := by
  have hsum : HasSum (fun i : ℕ ↦ |x i|) ‖x‖ := by
    simpa [ENNReal.toReal_one, Real.rpow_one] using lp.hasSum_norm (p := 1) zero_lt_one x
  have hle := sum_le_hasSum ({0, 1} : Finset ℕ) (fun i _ ↦ abs_nonneg (x i)) hsum
  have hfin : (∑ i ∈ ({0, 1} : Finset ℕ), |x i|) = |x 0| + |x 1| := by
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  linarith

private lemma abs_first_three_add_le_norm_l1 (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    |x 0| + |x 1| + |x 2| ≤ ‖x‖ := by
  have hsum : HasSum (fun i : ℕ ↦ |x i|) ‖x‖ := by
    simpa [ENNReal.toReal_one, Real.rpow_one] using lp.hasSum_norm (p := 1) zero_lt_one x
  have hle := sum_le_hasSum ({0, 1, 2} : Finset ℕ) (fun i _ ↦ abs_nonneg (x i)) hsum
  have hfin : (∑ i ∈ ({0, 1, 2} : Finset ℕ), |x i|) = |x 0| + |x 1| + |x 2| := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      add_assoc]
  linarith

private noncomputable def boolCounterexampleTau (b : Bool) : lp (fun _ : ℕ ↦ ℝ) 1 :=
  if b then -lp.single 1 0 1 else lp.single 1 0 1

private noncomputable def boolCounterexampleF (b : Bool) :
    StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  if b then -banachEllOneCoordCLM 0 else banachEllOneCoordCLM 0

private lemma boolCounterexample_props (μ : Measure Bool) [IsFiniteMeasure μ] :
    IsContinuousPBessel 1 μ boolCounterexampleF boolCounterexampleTau ∧
    (∀ α : Bool, boolCounterexampleF α (boolCounterexampleTau α) = 1) ∧
    (∀ α : Bool, ‖boolCounterexampleF α‖ ≤ 1) ∧
    (∀ α : Bool, ‖boolCounterexampleTau α‖ ≤ 1) ∧
    functionalMaxOffDiag boolCounterexampleF boolCounterexampleTau = -1 := by
  have hf_norm : ∀ α : Bool, ‖boolCounterexampleF α‖ ≤ 1 := by
    intro α; cases α <;> simpa [boolCounterexampleF] using norm_banachEllOneCoordCLM_le_one 0
  have hτ_norm : ∀ α : Bool, ‖boolCounterexampleTau α‖ ≤ 1 := by
    intro α; cases α <;> simp [boolCounterexampleTau, lp.norm_single zero_lt_one]
  have hb : IsContinuousPBessel 1 μ boolCounterexampleF boolCounterexampleTau :=
    IsContinuousPBessel.of_bounded_aestronglyMeasurable ENNReal.one_ne_top
      (fun _ ↦ Measurable.of_discrete) StronglyMeasurable.of_discrete.aestronglyMeasurable
      ⟨1, hf_norm⟩ ⟨1, hτ_norm⟩
  have h_img : (fun z : Bool × Bool ↦ boolCounterexampleF z.1 (boolCounterexampleTau z.2)) ''
      banachOffDiagPairs Bool = {-1} := by
    ext r
    simp only [mem_image, mem_banachOffDiagPairs, mem_singleton_iff, Prod.exists]
    refine ⟨?_, fun hr ↦ hr ▸ ⟨false, true, by decide,
      by simp [boolCounterexampleF, boolCounterexampleTau]⟩⟩
    rintro ⟨a, b, hab, rfl⟩
    cases a <;> cases b <;> simp [boolCounterexampleF, boolCounterexampleTau] at hab ⊢
  refine ⟨hb, fun α ↦ by cases α <;> simp [boolCounterexampleF, boolCounterexampleTau],
    hf_norm, hτ_norm, ?_⟩
  rw [functionalMaxOffDiag, h_img, csSup_singleton]

/-- **Counterexample for vanishing off-diagonal product measure** (probability-measure case): on
$(\Omega, \mu) = (\mathrm{Bool}, \delta_{\mathrm{false}})$ and the infinite-dimensional non-Hilbert
Banach space $\mathcal{X} = \ell^1(\mathbb{N})$ with $p = 1$, there exists a continuous $1$-Bessel
family $(f, \tau)$ satisfying every hypothesis of the functional continuous Rankin bound except
$(\mu \times \mu)((\Omega \times \Omega) \setminus \Delta) > 0$, for which
$(\mu \times \mu)(\Delta) = 1$, $(\mu \times \mu)((\Omega \times \Omega) \setminus \Delta) = 0$,
and $\sup_{\alpha \ne \beta} f_\alpha(\tau_\beta) = -1$. -/
theorem counterexample_zero_offDiag_measure_banach :
    let μ : Measure Bool := Measure.dirac false
    ∃ (f : Bool → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
      (τ : Bool → lp (fun _ : ℕ ↦ ℝ) 1),
      IsProbabilityMeasure μ ∧
      MeasurableSet (Set.diagonal Bool) ∧
      (banachOffDiagPairs Bool).Nonempty ∧
      IsContinuousPBessel 1 μ f τ ∧
      (∀ α : Bool, f α (τ α) = 1) ∧
      (∀ α : Bool, ‖f α‖ ≤ 1) ∧
      (∀ α : Bool, ‖τ α‖ ≤ 1) ∧
      0 ≤ banachAnalysisCLM 1 μ f τ
        (banachSynthesisCLM 1 μ f τ (banachConstOneLp 1 μ)) ∧
      (μ.prod μ) (Set.diagonal Bool) = 1 ∧
      (μ.prod μ) (banachOffDiagPairs Bool) = 0 ∧
      functionalMaxOffDiag f τ = -1 ∧
      ¬ (-(μ.prod μ).real (Set.diagonal Bool) / (μ.prod μ).real (banachOffDiagPairs Bool) ≤
          functionalMaxOffDiag f τ) := by
  intro μ
  obtain ⟨hb, h_diag, hf_norm, hτ_norm, h_sup⟩ := boolCounterexample_props μ
  have h_synth : banachSynthesisCLM 1 μ boolCounterexampleF boolCounterexampleTau
      (banachConstOneLp 1 μ) = lp.single 1 0 1 := by
    obtain ⟨-, -, h_eq⟩ := hasPettisExpectation_and_synthesis_constOneLp hb
    rw [h_eq, pettisExpectation_eq_integral Integrable.of_finite]
    simp [μ, boolCounterexampleTau]
  have h_nonneg : 0 ≤ banachAnalysisCLM 1 μ boolCounterexampleF boolCounterexampleTau
      (banachSynthesisCLM 1 μ boolCounterexampleF boolCounterexampleTau
        (banachConstOneLp 1 μ)) := by
    have hfalse_ae : ∀ᵐ α ∂μ, α = false := by
      rw [ae_iff]
      have hset : {α : Bool | ¬ α = false} = {true} := by ext b; cases b <;> simp
      rw [hset]
      simp [μ]
    rw [← Lp.coeFn_nonneg]
    filter_upwards [coeFn_banachAnalysisCLM hb
      (banachSynthesisCLM 1 μ boolCounterexampleF boolCounterexampleTau
        (banachConstOneLp 1 μ)), hfalse_ae] with α hα hfalse
    subst hfalse
    dsimp only [Pi.zero_apply]
    rw [hα, h_synth]
    simp [boolCounterexampleF]
  have h_prod : μ.prod μ = Measure.dirac (false, false) := Measure.dirac_prod_dirac
  have h_diag_meas : (μ.prod μ) (Set.diagonal Bool) = 1 := by
    rw [h_prod, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp
  have h_off_meas : (μ.prod μ) (banachOffDiagPairs Bool) = 0 := by
    rw [h_prod, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp [banachOffDiagPairs]
  refine ⟨boolCounterexampleF, boolCounterexampleTau, inferInstance,
    MeasurableSet.of_discrete, ⟨(false, true), by simp⟩, hb, h_diag, hf_norm, hτ_norm,
    h_nonneg, h_diag_meas, h_off_meas, h_sup, ?_⟩
  simp only [h_sup, measureReal_def, h_off_meas, ENNReal.toReal_zero, div_zero]
  norm_num

/-- **Counterexample for vanishing off-diagonal product measure** (zero-measure case): on
$(\mathrm{Bool}, 0)$ and $\ell^1(\mathbb{N})$, even pointwise everywhere positivity
$\forall \alpha,\, 0 \le f_\alpha(\theta_\tau \chi_\Omega)$ holds while
$\sup_{\alpha \ne \beta} f_\alpha(\tau_\beta) = -1$ and both product-measure terms vanish. -/
theorem counterexample_zero_offDiag_measure_banach_zero_measure :
    let μ : Measure Bool := 0
    ∃ (f : Bool → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
      (τ : Bool → lp (fun _ : ℕ ↦ ℝ) 1),
      IsFiniteMeasure μ ∧
      MeasurableSet (Set.diagonal Bool) ∧
      (banachOffDiagPairs Bool).Nonempty ∧
      IsContinuousPBessel 1 μ f τ ∧
      (∀ α : Bool, f α (τ α) = 1) ∧
      (∀ α : Bool, ‖f α‖ ≤ 1) ∧
      (∀ α : Bool, ‖τ α‖ ≤ 1) ∧
      (∀ α : Bool, 0 ≤ f α (banachSynthesisCLM 1 μ f τ (banachConstOneLp 1 μ))) ∧
      0 ≤ banachAnalysisCLM 1 μ f τ
        (banachSynthesisCLM 1 μ f τ (banachConstOneLp 1 μ)) ∧
      (μ.prod μ) (Set.diagonal Bool) = 0 ∧
      (μ.prod μ) (banachOffDiagPairs Bool) = 0 ∧
      functionalMaxOffDiag f τ = -1 := by
  intro μ
  obtain ⟨hb, h_diag, hf_norm, hτ_norm, h_sup⟩ := boolCounterexample_props μ
  have h_synth : banachSynthesisCLM 1 μ boolCounterexampleF boolCounterexampleTau
      (banachConstOneLp 1 μ) = 0 := by
    obtain ⟨-, -, h_eq⟩ := hasPettisExpectation_and_synthesis_constOneLp hb
    rw [h_eq, pettisExpectation_eq_integral Integrable.of_finite]
    simp [μ]
  refine ⟨boolCounterexampleF, boolCounterexampleTau, inferInstance,
    MeasurableSet.of_discrete, ⟨(false, true), by simp⟩, hb, h_diag, hf_norm, hτ_norm,
    (fun α ↦ by simp [h_synth]), ?_, by simp [μ], by simp [μ], h_sup⟩
  rw [h_synth, map_zero]

/-! ### Finite-collection Banach Rankin bound -/

/-- For $n \ge 2$, the finite off-diagonal set `(Finset.univ : Finset (Fin n)).offDiag` is
nonempty. -/
lemma banachFinOffDiag_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ : Finset (Fin n)).offDiag.Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp

/-- For $n \ge 2$, the finite maximum over `(Finset.univ : Finset (Fin n)).offDiag` coincides with
`functionalMaxOffDiag f τ`. -/
lemma finset_sup'_offDiag_eq_functionalMaxOffDiag {n : ℕ} {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (hn : 2 ≤ n)
    (f : Fin n → StrongDual ℝ X) (τ : Fin n → X) :
    (Finset.univ : Finset (Fin n)).offDiag.sup' (banachFinOffDiag_nonempty hn)
      (fun z ↦ f z.1 (τ z.2)) = functionalMaxOffDiag f τ := by
  have h_coe : ((Finset.univ : Finset (Fin n)).offDiag : Set (Fin n × Fin n)) =
      banachOffDiagPairs (Fin n) := by
    ext z; simp [banachOffDiagPairs]
  rw [functionalMaxOffDiag, ← h_coe]
  exact (Finset.univ : Finset (Fin n)).offDiag.sup'_eq_csSup_image
    (banachFinOffDiag_nonempty hn) (fun z : Fin n × Fin n ↦ f z.1 (τ z.2))

private lemma count_prod_diagonal_fin (n : ℕ) :
    ((Measure.count : Measure (Fin n)).prod Measure.count) (Set.diagonal (Fin n)) = n := by
  rw [Measure.prod_apply MeasurableSet.of_discrete]
  have h_sec : ∀ j : Fin n,
      (Measure.count : Measure (Fin n)) (Prod.mk j ⁻¹' Set.diagonal (Fin n)) = 1 := fun j ↦ by
    have h_eq : Prod.mk j ⁻¹' Set.diagonal (Fin n) = {j} := by
      ext k; simp [eq_comm]
    rw [h_eq, Measure.count_singleton]
  simp_rw [h_sec]
  simp

/-- **Finite Banach Rankin Bound** (`functionalMaxOffDiag` formulation): deduced directly as a
corollary of `functional_continuous_rankin_bound_of_integral_nonneg` on $(\mathrm{Fin}\,n, \mu)$
with counting measure $\mu$ and $p = 1$. -/
theorem finite_banach_rankin_bound_sSup {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hn : 2 ≤ n)
    (f : Fin n → StrongDual ℝ X) (τ : Fin n → X)
    (h_diag : ∀ j : Fin n, f j (τ j) = 1)
    (hf_norm : ∀ j : Fin n, ‖f j‖ ≤ 1)
    (hτ_norm : ∀ j : Fin n, ‖τ j‖ ≤ 1)
    (h_sum_nonneg : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, f j (τ k)) :
    -(1 : ℝ) / ((n : ℝ) - 1) ≤ functionalMaxOffDiag f τ := by
  let μ : Measure (Fin n) := Measure.count
  have hb : IsContinuousPBessel 1 μ f τ :=
    IsContinuousPBessel.of_bounded_aestronglyMeasurable ENNReal.one_ne_top
      (fun _ ↦ Measurable.of_discrete) StronglyMeasurable.of_discrete.aestronglyMeasurable
      ⟨1, hf_norm⟩ ⟨1, hτ_norm⟩
  have h_int_nonneg : 0 ≤ ∫ j, f j (banachSynthesisCLM 1 μ f τ (banachConstOneLp 1 μ)) ∂μ := by
    have h_eq : (∫ j, f j (banachSynthesisCLM 1 μ f τ (banachConstOneLp 1 μ)) ∂μ) =
        ∑ j : Fin n, ∑ k : Fin n, f j (τ k) := by
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [μ, measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      rw [dual_apply_banachSynthesisCLM_constOneLp hb (f j),
        integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [μ, measureReal_def]
    rwa [h_eq]
  have h_off_pos : 0 < (μ.prod μ) (banachOffDiagPairs (Fin n)) := by
    have h01 : ((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin n × Fin n) ∈ banachOffDiagPairs (Fin n) := by
      simp
    have h_sub : ({(⟨0, by omega⟩, ⟨1, by omega⟩)} : Set (Fin n × Fin n)) ⊆
        banachOffDiagPairs (Fin n) := Set.singleton_subset_iff.mpr h01
    refine lt_of_lt_of_le ?_ (measure_mono h_sub)
    simp [← Set.singleton_prod_singleton, Measure.prod_prod, μ]
  have h_cont := functional_continuous_rankin_bound_of_integral_nonneg
    hb h_diag hf_norm hτ_norm h_int_nonneg MeasurableSet.of_discrete h_off_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h_diag_real : (μ.prod μ).real (Set.diagonal (Fin n)) = (n : ℝ) := by
    rw [measureReal_def, count_prod_diagonal_fin]
    simp
  have h_off_real : (μ.prod μ).real (banachOffDiagPairs (Fin n)) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    have h_compl : (μ.prod μ).real (banachOffDiagPairs (Fin n)) =
        (μ.prod μ).real Set.univ - (μ.prod μ).real (Set.diagonal (Fin n)) := by
      rw [banachOffDiagPairs_eq_compl_diagonal,
        measureReal_compl MeasurableSet.of_discrete]
    have h_univ_real : (μ.prod μ).real Set.univ = (n : ℝ) * (n : ℝ) := by
      rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod]
      simp [μ]
    rw [h_compl, h_univ_real, h_diag_real]
    ring
  rw [h_diag_real, h_off_real] at h_cont
  have h_frac : -(n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = -(1 : ℝ) / ((n : ℝ) - 1) := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  rwa [h_frac] at h_cont

/-- **Finite Banach Rankin Bound**: for any $n \ge 2$, vectors $\tau_1, \dots, \tau_n$ in a real
Banach space $\mathcal{X}$, and dual functionals $f_1, \dots, f_n \in \mathcal{X}^*$ satisfying
$f_j(\tau_j) = 1$, $\|f_j\| \le 1$, $\|\tau_j\| \le 1$, and $\sum_{j, k} f_j(\tau_k) \ge 0$, we
have $\max_{j \ne k} f_j(\tau_k) \ge -1 / (n - 1)$. -/
theorem finite_banach_rankin_bound {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hn : 2 ≤ n)
    (f : Fin n → StrongDual ℝ X) (τ : Fin n → X)
    (h_diag : ∀ j : Fin n, f j (τ j) = 1)
    (hf_norm : ∀ j : Fin n, ‖f j‖ ≤ 1)
    (hτ_norm : ∀ j : Fin n, ‖τ j‖ ≤ 1)
    (h_sum_nonneg : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, f j (τ k)) :
    -(1 : ℝ) / ((n : ℝ) - 1) ≤
      (Finset.univ : Finset (Fin n)).offDiag.sup' (banachFinOffDiag_nonempty hn)
        (fun z ↦ f z.1 (τ z.2)) := by
  rw [finset_sup'_offDiag_eq_functionalMaxOffDiag hn]
  exact finite_banach_rankin_bound_sSup hn f τ h_diag hf_norm hτ_norm h_sum_nonneg

/-- Algebraic generalization of `finite_banach_rankin_bound` to arbitrary real seminormed spaces
without completeness or unit-ball norm bounds. -/
theorem finite_banach_rankin_bound_unbounded {n : ℕ} {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (hn : 2 ≤ n) (f : Fin n → StrongDual ℝ X) (τ : Fin n → X)
    (h_diag : ∀ j : Fin n, f j (τ j) = 1)
    (h_sum_nonneg : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, f j (τ k)) :
    -(1 : ℝ) / ((n : ℝ) - 1) ≤
      (Finset.univ : Finset (Fin n)).offDiag.sup' (banachFinOffDiag_nonempty hn)
        (fun z ↦ f z.1 (τ z.2)) := by
  let M := (Finset.univ : Finset (Fin n)).offDiag.sup' (banachFinOffDiag_nonempty hn)
    (fun z ↦ f z.1 (τ z.2))
  have h_split : (∑ j : Fin n, ∑ k : Fin n, f j (τ k)) =
      (n : ℝ) + ∑ z ∈ (Finset.univ : Finset (Fin n)).offDiag, f z.1 (τ z.2) := by
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag (Finset.univ : Finset (Fin n)),
      Finset.sum_union (Finset.disjoint_diag_offDiag (Finset.univ : Finset (Fin n)))]
    congr 1
    have h_diag_img : (Finset.univ : Finset (Fin n)).diag =
        (Finset.univ : Finset (Fin n)).image (fun j ↦ (j, j)) := by
      ext ⟨j, k⟩; simp
    rw [h_diag_img, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    simp [h_diag]
  have h_le : (∑ z ∈ (Finset.univ : Finset (Fin n)).offDiag, f z.1 (τ z.2)) ≤
      ((Finset.univ : Finset (Fin n)).offDiag.card : ℝ) * M := by
    calc (∑ z ∈ (Finset.univ : Finset (Fin n)).offDiag, f z.1 (τ z.2))
        ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).offDiag, M :=
          Finset.sum_le_sum fun z hz ↦ Finset.le_sup' (fun w : Fin n × Fin n ↦ f w.1 (τ w.2)) hz
      _ = ((Finset.univ : Finset (Fin n)).offDiag.card : ℝ) * M := by
          simp
  have h_card : ((Finset.univ : Finset (Fin n)).offDiag.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]
    ring
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [h_card] at h_le
  rw [div_le_iff₀ hn1_pos]
  nlinarith

/-! ### Non-Hilbert polyhedral and continuum witnesses on $\ell^1(\mathbb{N})$ -/

private lemma norm_eq_one_of_apply_eq_one {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : StrongDual ℝ X} {v : X}
    (hφ : ‖φ‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h1 : φ v = 1) : ‖φ‖ = 1 ∧ ‖v‖ = 1 := by
  have hle : (1 : ℝ) ≤ ‖φ‖ * ‖v‖ := by simpa [h1] using φ.le_opNorm v
  refine ⟨le_antisymm hφ ?_, le_antisymm hv ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hv (norm_nonneg φ)]
  · linarith [mul_le_mul_of_nonneg_right hφ (norm_nonneg v)]

/-- **Sharp non-Hilbert equiangular witness on $\mathrm{Fin}\,3$ in $\ell^1(\mathbb{N})$**:
explicit unit vectors $\tau_0, \tau_1, \tau_2 \in \ell^1(\mathbb{N})$ and norm-$1$ functionals
$f_0, f_1, f_2 \in \ell^1(\mathbb{N})^*$ satisfying every hypothesis of both the continuous and
finite Banach Rankin bounds on $(\mathrm{Fin}\,3, \mu_{\mathrm{count}})$ and achieving exact
equality $\max_{j \ne k} f_j(\tau_k) = -1 / 2 = -1 / (3 - 1)$ with every off-diagonal pairing
equal to $-1 / 2$. -/
theorem sharp_finite_banach_rankin_l1_three :
    let μ : Measure (Fin 3) := Measure.count
    ∃ (f : Fin 3 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
      (τ : Fin 3 → lp (fun _ : ℕ ↦ ℝ) 1),
      IsContinuousPBessel 1 μ f τ ∧
      (∀ j : Fin 3, f j (τ j) = 1) ∧
      (∀ j : Fin 3, ‖f j‖ = 1) ∧
      (∀ j : Fin 3, ‖τ j‖ = 1) ∧
      banachSynthesisCLM 1 μ f τ (banachConstOneLp 1 μ) = 0 ∧
      0 ≤ banachAnalysisCLM 1 μ f τ
        (banachSynthesisCLM 1 μ f τ (banachConstOneLp 1 μ)) ∧
      (∀ j k : Fin 3, j ≠ k → f j (τ k) = -(1 / 2 : ℝ)) ∧
      functionalMaxOffDiag f τ = -(1 : ℝ) / ((3 : ℝ) - 1) := by
  intro μ
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 1
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 1 1
  let e₂ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 2 1
  let τ : Fin 3 → lp (fun _ : ℕ ↦ ℝ) 1 := fun j ↦ match j with
    | 0 => (1 / 2 : ℝ) • e₀ - (1 / 2 : ℝ) • e₁
    | 1 => (1 / 2 : ℝ) • e₁ - (1 / 2 : ℝ) • e₂
    | 2 => (1 / 2 : ℝ) • e₂ - (1 / 2 : ℝ) • e₀
  let f : Fin 3 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := fun j ↦ match j with
    | 0 => banachEllOneCoordCLM 0 - banachEllOneCoordCLM 1
    | 1 => banachEllOneCoordCLM 1 - banachEllOneCoordCLM 2
    | 2 => banachEllOneCoordCLM 2 - banachEllOneCoordCLM 0
  have he_norm : ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 :=
    ⟨by simp [e₀, lp.norm_single zero_lt_one],
     by simp [e₁, lp.norm_single zero_lt_one],
     by simp [e₂, lp.norm_single zero_lt_one]⟩
  have h_diag : ∀ j : Fin 3, f j (τ j) = 1 := by
    intro j
    fin_cases j <;> simp [f, τ, e₀, e₁, e₂, map_sub, map_smul] <;> norm_num
  have hf_le : ∀ j : Fin 3, ‖f j‖ ≤ 1 := by
    intro j
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have h3 := abs_first_three_add_le_norm_l1 x
    fin_cases j
    · change |x 0 - x 1| ≤ 1 * ‖x‖
      linarith [abs_sub (x 0) (x 1), abs_nonneg (x 2)]
    · change |x 1 - x 2| ≤ 1 * ‖x‖
      linarith [abs_sub (x 1) (x 2), abs_nonneg (x 0)]
    · change |x 2 - x 0| ≤ 1 * ‖x‖
      linarith [abs_sub (x 2) (x 0), abs_nonneg (x 1)]
  have hτ_le : ∀ j : Fin 3, ‖τ j‖ ≤ 1 := by
    intro j
    fin_cases j
    · calc ‖(1 / 2 : ℝ) • e₀ - (1 / 2 : ℝ) • e₁‖
          ≤ ‖(1 / 2 : ℝ) • e₀‖ + ‖(1 / 2 : ℝ) • e₁‖ := norm_sub_le _ _
        _ = 1 := by rw [norm_smul, norm_smul, he_norm.1, he_norm.2.1]; norm_num
    · calc ‖(1 / 2 : ℝ) • e₁ - (1 / 2 : ℝ) • e₂‖
          ≤ ‖(1 / 2 : ℝ) • e₁‖ + ‖(1 / 2 : ℝ) • e₂‖ := norm_sub_le _ _
        _ = 1 := by rw [norm_smul, norm_smul, he_norm.2.1, he_norm.2.2]; norm_num
    · calc ‖(1 / 2 : ℝ) • e₂ - (1 / 2 : ℝ) • e₀‖
          ≤ ‖(1 / 2 : ℝ) • e₂‖ + ‖(1 / 2 : ℝ) • e₀‖ := norm_sub_le _ _
        _ = 1 := by rw [norm_smul, norm_smul, he_norm.2.2, he_norm.1]; norm_num
  have hf_eq : ∀ j : Fin 3, ‖f j‖ = 1 := fun j ↦
    (norm_eq_one_of_apply_eq_one (hf_le j) (hτ_le j) (h_diag j)).1
  have hτ_eq : ∀ j : Fin 3, ‖τ j‖ = 1 := fun j ↦
    (norm_eq_one_of_apply_eq_one (hf_le j) (hτ_le j) (h_diag j)).2
  have hb : IsContinuousPBessel 1 μ f τ :=
    IsContinuousPBessel.of_bounded_aestronglyMeasurable ENNReal.one_ne_top
      (fun _ ↦ Measurable.of_discrete) StronglyMeasurable.of_discrete.aestronglyMeasurable
      ⟨1, hf_le⟩ ⟨1, hτ_le⟩
  have h_synth : banachSynthesisCLM 1 μ f τ (banachConstOneLp 1 μ) = 0 := by
    obtain ⟨-, -, h_eq⟩ := hasPettisExpectation_and_synthesis_constOneLp hb
    rw [h_eq, pettisExpectation_eq_integral Integrable.of_finite,
      integral_fintype Integrable.of_finite]
    have h_sum_eq : (∑ j : Fin 3, μ.real {j} • τ j) = τ 0 + τ 1 + τ 2 := by
      rw [Fin.sum_univ_three]
      simp [μ]
    rw [h_sum_eq]
    ext n
    simp only [τ, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_zero,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring
  have h_off : ∀ j k : Fin 3, j ≠ k → f j (τ k) = -(1 / 2 : ℝ) := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;>
      first
      | exact absurd rfl hjk
      | simp [f, τ, e₀, e₁, e₂, map_sub, map_smul]
  have h_sup : functionalMaxOffDiag f τ = -(1 : ℝ) / ((3 : ℝ) - 1) := by
    have h_ne : (banachOffDiagPairs (Fin 3)).Nonempty :=
      ⟨(0, 1), by simp⟩
    have h_le : functionalMaxOffDiag f τ ≤ -(1 / 2 : ℝ) :=
      (functionalMaxOffDiag_le_iff h_ne hf_le hτ_le).mpr fun j k hjk ↦ (h_off j k hjk).le
    have h_ge : -(1 / 2 : ℝ) ≤ functionalMaxOffDiag f τ := by
      have h01 := apply_le_functionalMaxOffDiag hf_le hτ_le (α := (0 : Fin 3))
        (β := (1 : Fin 3)) (by decide)
      rwa [h_off 0 1 (by decide)] at h01
    have h_val : functionalMaxOffDiag f τ = -(1 / 2 : ℝ) := le_antisymm h_le h_ge
    rw [h_val]
    norm_num
  refine ⟨f, τ, hb, h_diag, hf_eq, hτ_eq, h_synth, ?_, h_off, h_sup⟩
  rw [h_synth, map_zero]

/-- **Strict weakness of the finite sum hypothesis**: on $(\mathrm{Fin}\,3, \mu_{\mathrm{count}})$
and $\ell^1(\mathbb{N})$, there exists a normalized continuous $1$-Bessel family $(f, \tau)$
satisfying $\sum_{j, k} f_j(\tau_k) = 3 \ge 0$ (all hypotheses of `finite_banach_rankin_bound`)
while $\theta_f \theta_\tau \chi_\Omega \ge 0$ fails because
$(\theta_f \theta_\tau \chi_\Omega)(0) = -1 < 0$. -/
theorem exists_sum_nonneg_not_analysis_nonneg_l1 :
    let μ : Measure (Fin 3) := Measure.count
    ∃ (f : Fin 3 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
      (τ : Fin 3 → lp (fun _ : ℕ ↦ ℝ) 1),
      IsContinuousPBessel 1 μ f τ ∧
      (∀ j : Fin 3, f j (τ j) = 1) ∧
      (∀ j : Fin 3, ‖f j‖ ≤ 1) ∧
      (∀ j : Fin 3, ‖τ j‖ ≤ 1) ∧
      (∑ j : Fin 3, ∑ k : Fin 3, f j (τ k)) = 3 ∧
      ¬ (0 ≤ banachAnalysisCLM 1 μ f τ
          (banachSynthesisCLM 1 μ f τ (banachConstOneLp 1 μ))) := by
  intro μ
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 1
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 1 1
  let τ : Fin 3 → lp (fun _ : ℕ ↦ ℝ) 1 := fun j ↦ match j with
    | 0 => e₀
    | 1 => e₁
    | 2 => e₁
  let f : Fin 3 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := fun j ↦ match j with
    | 0 => banachEllOneCoordCLM 0 - banachEllOneCoordCLM 1
    | 1 => banachEllOneCoordCLM 1
    | 2 => banachEllOneCoordCLM 1
  have hf_le : ∀ j : Fin 3, ‖f j‖ ≤ 1 := by
    intro j
    fin_cases j
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      have h2 := abs_first_two_add_le_norm_l1 x
      change |x 0 - x 1| ≤ 1 * ‖x‖
      linarith [abs_sub (x 0) (x 1)]
    · exact norm_banachEllOneCoordCLM_le_one 1
    · exact norm_banachEllOneCoordCLM_le_one 1
  have hτ_le : ∀ j : Fin 3, ‖τ j‖ ≤ 1 := by
    intro j
    fin_cases j <;> simp [τ, e₀, e₁, lp.norm_single zero_lt_one]
  have hb : IsContinuousPBessel 1 μ f τ :=
    IsContinuousPBessel.of_bounded_aestronglyMeasurable ENNReal.one_ne_top
      (fun _ ↦ Measurable.of_discrete) StronglyMeasurable.of_discrete.aestronglyMeasurable
      ⟨1, hf_le⟩ ⟨1, hτ_le⟩
  have h_diag : ∀ j : Fin 3, f j (τ j) = 1 := by
    intro j; fin_cases j <;> simp [f, τ, e₀, e₁]
  have h_sum : (∑ j : Fin 3, ∑ k : Fin 3, f j (τ k)) = 3 := by
    simp [Fin.sum_univ_three, f, τ, e₀, e₁]
    norm_num
  have h_not : ¬ (0 ≤ banachAnalysisCLM 1 μ f τ
      (banachSynthesisCLM 1 μ f τ (banachConstOneLp 1 μ))) := by
    intro h_nonneg
    let g := banachAnalysisCLM 1 μ f τ
      (banachSynthesisCLM 1 μ f τ (banachConstOneLp 1 μ))
    have h_ae : ∀ᵐ j ∂μ, 0 ≤ f j (banachSynthesisCLM 1 μ f τ (banachConstOneLp 1 μ)) := by
      filter_upwards [(Lp.coeFn_nonneg g).mpr h_nonneg,
        coeFn_banachAnalysisCLM hb
          (banachSynthesisCLM 1 μ f τ (banachConstOneLp 1 μ))] with j hj h_eq
      dsimp only [Pi.zero_apply] at hj
      rwa [← h_eq]
    have h0 : 0 ≤ f 0 (banachSynthesisCLM 1 μ f τ (banachConstOneLp 1 μ)) :=
      (Measure.ae_count_iff.mp h_ae) 0
    rw [dual_apply_banachSynthesisCLM_constOneLp hb (f 0),
      integral_fintype Integrable.of_finite] at h0
    simp [Fin.sum_univ_three, μ, f, τ, e₀, e₁, measureReal_def] at h0
    linarith
  exact ⟨f, τ, hb, h_diag, hf_le, hτ_le, h_sum, h_not⟩

/-- **Infinite-dimensional continuum witness on $[0, 1]$ and $\ell^1(\mathbb{N})$**: on
$\Omega = [0, 1]$ equipped with $\mu = \lambda|_{[0, 1]} + \delta_0 + \delta_1$ and the
non-reflexive Banach space $\mathcal{X} = \ell^1(\mathbb{N})$, for every $p \in [1, \infty)$ there
exists a continuous $p$-Bessel family $(f, \tau)$ satisfying every hypothesis of
`functional_continuous_rankin_bound` simultaneously, with both $(\mu \times \mu)(\Delta) > 0$ and
$(\mu \times \mu)((\Omega \times \Omega) \setminus \Delta) > 0$. -/
theorem exists_continuous_banach_rankin_witness_Icc_l1 (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    let z₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
    let μ : Measure (Set.Icc (0 : ℝ) 1) :=
      (volume : Measure (Set.Icc (0 : ℝ) 1)) + Measure.dirac z₀ + Measure.dirac z₁
    ∃ (f : Set.Icc (0 : ℝ) 1 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
      (τ : Set.Icc (0 : ℝ) 1 → lp (fun _ : ℕ ↦ ℝ) 1),
      IsFiniteMeasure μ ∧
      MeasurableSet (Set.diagonal (Set.Icc (0 : ℝ) 1)) ∧
      0 < (μ.prod μ) (Set.diagonal (Set.Icc (0 : ℝ) 1)) ∧
      0 < (μ.prod μ) (banachOffDiagPairs (Set.Icc (0 : ℝ) 1)) ∧
      IsContinuousPBessel p μ f τ ∧
      (∀ t : Set.Icc (0 : ℝ) 1, f t (τ t) = 1) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, ‖f t‖ = 1) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, ‖τ t‖ = 1) ∧
      banachSynthesisCLM p μ f τ (banachConstOneLp p μ) = 0 ∧
      0 ≤ banachAnalysisCLM p μ f τ
        (banachSynthesisCLM p μ f τ (banachConstOneLp p μ)) ∧
      -(μ.prod μ).real (Set.diagonal (Set.Icc (0 : ℝ) 1)) /
          (μ.prod μ).real (banachOffDiagPairs (Set.Icc (0 : ℝ) 1)) ≤
        functionalMaxOffDiag f τ := by
  intro z₀ z₁ μ
  let Ω := Set.Icc (0 : ℝ) 1
  have h_fin_μ : IsFiniteMeasure μ := inferInstance
  let L : Set Ω := {t : Ω | (t : ℝ) ≤ 1 / 2}
  have hL_meas : MeasurableSet L :=
    measurableSet_Iic.preimage measurable_subtype_coe
  have h_vol_L : (volume : Measure Ω) L = ENNReal.ofReal (1 / 2) := by
    rw [unitInterval.volume_apply]
    have h_img : (Subtype.val : Ω → ℝ) '' L = Set.Icc (0 : ℝ) (1 / 2) := by
      ext r
      simp only [L, mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨⟨x, hx0, _⟩, hx_half, rfl⟩
        exact ⟨hx0, hx_half⟩
      · rintro ⟨hr0, hr_half⟩
        exact ⟨⟨r, hr0, by linarith⟩, hr_half, rfl⟩
    rw [h_img, Real.volume_Icc, sub_zero]
  have h_vol_Lc : (volume : Measure Ω) Lᶜ = ENNReal.ofReal (1 / 2) := by
    rw [measure_compl hL_meas (measure_ne_top _ _), measure_univ, h_vol_L,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hz₀_L : z₀ ∈ L := by change (0 : ℝ) ≤ 1 / 2; norm_num
  have hz₁_notL : z₁ ∉ L := by change ¬ ((1 : ℝ) ≤ 1 / 2); norm_num
  have hμ_L : μ L = ENNReal.ofReal (1 / 2) + 1 := by
    simp only [μ, add_apply, h_vol_L,
      Measure.dirac_apply' _ hL_meas, Set.indicator_of_mem hz₀_L,
      Set.indicator_of_notMem hz₁_notL, Pi.one_apply, add_zero]
  have hμ_Lc : μ Lᶜ = ENNReal.ofReal (1 / 2) + 1 := by
    have hz₀_notLc : z₀ ∉ Lᶜ := fun h ↦ h hz₀_L
    simp only [μ, add_apply, h_vol_Lc,
      Measure.dirac_apply' _ hL_meas.compl, Set.indicator_of_notMem hz₀_notLc,
      Set.indicator_of_mem (Set.mem_compl hz₁_notL), Pi.one_apply, add_zero]
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 1
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 1 1
  let v₀ : lp (fun _ : ℕ ↦ ℝ) 1 := (1 / 2 : ℝ) • e₀ - (1 / 2 : ℝ) • e₁
  let φ₀ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
    banachEllOneCoordCLM 0 - banachEllOneCoordCLM 1
  have hφ₀_v₀ : φ₀ v₀ = 1 := by
    simp [φ₀, v₀, e₀, e₁, map_sub, map_smul]
    norm_num
  have hφ₀_le : ‖φ₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have h2 := abs_first_two_add_le_norm_l1 x
    change |x 0 - x 1| ≤ 1 * ‖x‖
    linarith [abs_sub (x 0) (x 1)]
  have hv₀_le : ‖v₀‖ ≤ 1 := by
    calc ‖(1 / 2 : ℝ) • e₀ - (1 / 2 : ℝ) • e₁‖
        ≤ ‖(1 / 2 : ℝ) • e₀‖ + ‖(1 / 2 : ℝ) • e₁‖ := norm_sub_le _ _
      _ = 1 := by
          simp [e₀, e₁, norm_smul, lp.norm_single zero_lt_one]
          norm_num
  obtain ⟨hφ₀_norm, hv₀_norm⟩ := norm_eq_one_of_apply_eq_one hφ₀_le hv₀_le hφ₀_v₀
  classical
  let τ : Ω → lp (fun _ : ℕ ↦ ℝ) 1 := fun t ↦ if t ∈ L then v₀ else -v₀
  let f : Ω → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := fun t ↦ if t ∈ L then φ₀ else -φ₀
  have hf_meas : ∀ x : lp (fun _ : ℕ ↦ ℝ) 1, Measurable (fun t : Ω ↦ f t x) := fun x ↦ by
    have h_eq : (fun t : Ω ↦ f t x) = fun t : Ω ↦ if t ∈ L then φ₀ x else -(φ₀ x) := by
      ext t; by_cases ht : t ∈ L <;> simp [f, ht]
    rw [h_eq]
    exact Measurable.ite hL_meas measurable_const measurable_const
  have hτ_sm : StronglyMeasurable τ :=
    StronglyMeasurable.ite hL_meas stronglyMeasurable_const stronglyMeasurable_const
  have h_diag : ∀ t : Ω, f t (τ t) = 1 := fun t ↦ by
    by_cases ht : t ∈ L <;> simp [f, τ, ht, hφ₀_v₀]
  have hf_eq : ∀ t : Ω, ‖f t‖ = 1 := fun t ↦ by
    by_cases ht : t ∈ L <;> simp [f, ht, hφ₀_norm]
  have hτ_eq : ∀ t : Ω, ‖τ t‖ = 1 := fun t ↦ by
    by_cases ht : t ∈ L <;> simp [τ, ht, hv₀_norm]
  have hf_le : ∀ t : Ω, ‖f t‖ ≤ 1 := fun t ↦ (hf_eq t).le
  have hτ_le : ∀ t : Ω, ‖τ t‖ ≤ 1 := fun t ↦ (hτ_eq t).le
  have hb : IsContinuousPBessel p μ f τ :=
    IsContinuousPBessel.of_bounded_aestronglyMeasurable hp hf_meas
      hτ_sm.aestronglyMeasurable ⟨1, hf_le⟩ ⟨1, hτ_le⟩
  have hτ_int : Integrable τ μ := by
    refine (integrable_const (1 : ℝ)).mono' hτ_sm.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ (hτ_eq t).le)
  have h_synth : banachSynthesisCLM p μ f τ (banachConstOneLp p μ) = 0 := by
    obtain ⟨-, -, h_eq⟩ := hasPettisExpectation_and_synthesis_constOneLp hb
    rw [h_eq, pettisExpectation_eq_integral hτ_int, ← integral_add_compl hL_meas hτ_int]
    have h_on_L : (∫ t in L, τ t ∂μ) = μ.real L • v₀ := by
      have hc : EqOn τ (fun _ ↦ v₀) L := fun t ht ↦ by simp [τ, ht]
      rw [setIntegral_congr_fun hL_meas hc, setIntegral_const]
    have h_on_Lc : (∫ t in Lᶜ, τ t ∂μ) = μ.real Lᶜ • (-v₀) := by
      have hc : EqOn τ (fun _ ↦ -v₀) Lᶜ := fun t ht ↦ by
        have ht' : t ∉ L := ht
        simp [τ, ht']
      rw [setIntegral_congr_fun hL_meas.compl hc, setIntegral_const]
    rw [h_on_L, h_on_Lc, measureReal_def, measureReal_def, hμ_L, hμ_Lc, smul_neg, add_neg_cancel]
  have h_nonneg : 0 ≤ banachAnalysisCLM p μ f τ
      (banachSynthesisCLM p μ f τ (banachConstOneLp p μ)) := by
    rw [h_synth, map_zero]
  have hΔ : MeasurableSet (Set.diagonal Ω) := isClosed_diagonal.measurableSet
  have h_diag_pos : 0 < (μ.prod μ) (Set.diagonal Ω) := by
    have h_sub : ({(z₀, z₀)} : Set (Ω × Ω)) ⊆ Set.diagonal Ω := by simp
    refine lt_of_lt_of_le ?_ (measure_mono h_sub)
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    have hz₀_pos : 1 ≤ μ {z₀} := by
      simp only [μ, add_apply]
      have h_d : Measure.dirac z₀ ({z₀} : Set Ω) = 1 :=
        Measure.dirac_apply_of_mem (Set.mem_singleton z₀)
      rw [h_d]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le) zero_le
    exact lt_of_lt_of_le zero_lt_one (one_mul (1 : ℝ≥0∞) ▸ mul_le_mul' hz₀_pos hz₀_pos)
  have h_off_pos : 0 < (μ.prod μ) (banachOffDiagPairs Ω) := by
    have h_sub : L ×ˢ Lᶜ ⊆ banachOffDiagPairs Ω := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      rw [mem_banachOffDiagPairs]
      dsimp only at hs ht ⊢
      intro hst
      subst hst
      exact ht hs
    refine lt_of_lt_of_le ?_ (measure_mono h_sub)
    rw [Measure.prod_prod, hμ_L, hμ_Lc]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) + 1 := le_add_of_nonneg_left zero_le
    calc (0 : ℝ≥0∞) < 1 * 1 := by simp
      _ ≤ (ENNReal.ofReal (1 / 2) + 1) * (ENNReal.ofReal (1 / 2) + 1) := mul_le_mul' h1 h1
  have h_bound := functional_continuous_rankin_bound hb h_diag hf_le hτ_le h_nonneg hΔ h_off_pos
  exact ⟨f, τ, h_fin_μ, hΔ, h_diag_pos, h_off_pos, hb, h_diag, hf_eq, hτ_eq,
    h_synth, h_nonneg, h_bound⟩

end Papers.arxiv_2311_07606
