module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Khan, Martin Saveski, Johan Ugander,
   "Off-policy evaluation beyond overlap: partial identification through smoothness",
   arXiv:2305.11812 (v1), https://arxiv.org/abs/2305.11812. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Off-Policy Evaluation Model, Partial Identification Families, and Assumptions

Core model, functionals, consistency relation, partial identification families, and smoothness,
uniform consistency, and overlap-density assumptions for Khan, Saveski, and Ugander (2023),
"Off-policy evaluation beyond overlap: partial identification through smoothness"
(`arXiv:2305.11812v1`).

## Main declarations

- `Papers.«arxiv-2305.11812».overlapSet`, `noOverlapSet`, `overlapInd`, `noOverlapInd`:
  overlap region $\{x : \pi_b(x) > 0\}$, no-overlap region $\{x : \pi_b(x) = 0\}$, and indicators.
- `Papers.«arxiv-2305.11812».multiActionValue`, `binaryActionOutcome`,
  `multiActionValue_eq_sum_binary`: multi-action off-policy value decomposition and reduction to
  binary actions (`contents/model.tex`, \eqref{eq:ope_val}–\eqref{eq:binary_ope_val}).
- `Papers.«arxiv-2305.11812».psi`, `psi1`, `psi2`, `psi_eq_psi1_add_psi2`: identifiable and
  unidentifiable decomposition $\psi(P) = \psi_1(P) + \psi_2(P)$ (\eqref{eq:no_overlap_split}).
- `Papers.«arxiv-2305.11812».ipwScore`, `ipwEstimator`, `obsLaw`,
  `integral_ipwScore_eq_psi1`, `integral_ipwScore_obsLaw_eq_psi1`: IPW estimator, observed-data
  distribution $(X, A, AY)$, and unbiasedness for $\psi_1(P)$.
- `Papers.«arxiv-2305.11812».IsConsistentWith`, `IsConsistentWith.obsLaw_eq`: consistency of a
  candidate distribution $P$ with $P_0$ and invariance of the observed-data law.
- `Papers.«arxiv-2305.11812».HasCondMean`, `psi2Inf`, `psi2Sup`, `boundedFamily`,
  `lipschitzFamily`, `monoFamily`, `lipBoundedFamily`: conditional mean and partial identification
  classes $\mathcal{P}_{\ell, u}^{\mathrm{bdd}}$, $\mathcal{P}_L^{\mathrm{Lip}}$,
  $\mathcal{P}_{\prec}^{\mathrm{mono}}$, and $\mathcal{P}_L^{\mathrm{Lip}} \cap
  \mathcal{P}_{\ell, u}^{\mathrm{bdd}}$.
- `Papers.«arxiv-2305.11812».SatisfiesOverlapLipschitz`, `SatisfiesOverlapConsistency`,
  `SatisfiesDensityAssumpLiteral`, `SatisfiesOverlapDensity`, `eqOn_overlap_of_isConsistentWith`:
  Assumptions 1–3 (literal and repaired overlap-density form) and overlap uniqueness of continuous
  conditional means.

## Source correspondence

- `contents/model.tex`: Section 2 (`\label{sec:model}`, \eqref{eq:ope_val},
  \eqref{eq:binary_ope_val}).
- `contents/estimator.tex`: Section 3 (`\label{eq:no_overlap_split}`, `\label{eq:psi_1_hat}`,
  `\label{eq:inf_sup}`, `\label{eq:bdd_fam}`, `\label{eq:smooth_fam}`, `\label{ass:lipschitz}`,
  `\label{ass:consistency}`, `\label{ass:density}`, monotonicity family).

## Formalization notes

- Assumption 3(b) (`contents/estimator.tex:162`) literally writes
  $\mathbb{P}(d(X_i, x) \le \epsilon) > \delta$ without restricting the event to $\pi_b(X_i) > 0$.
  We record both `SatisfiesDensityAssumpLiteral` and the sharp repaired condition
  `SatisfiesOverlapDensity` requiring
  $\mathbb{P}(d(X_i, x) \le \epsilon \land \pi_b(X_i) > 0) > \delta$.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2305_11812

public section

/-! ### Overlap and no-overlap sets and indicators -/

section OverlapSets

variable {𝒳 : Type*}

/-- The overlap region $\{x \in \mathcal{X} \mid 0 < \pi_b(x)\}$. -/
def overlapSet (π_b : 𝒳 → ℝ) : Set 𝒳 := {x | 0 < π_b x}

/-- Definitional unfolding of `overlapSet`. -/
theorem overlapSet_def (π_b : 𝒳 → ℝ) : overlapSet π_b = {x | 0 < π_b x} := by rfl

/-- Membership characterization for `overlapSet`. -/
@[simp]
theorem mem_overlapSet_iff {π_b : 𝒳 → ℝ} {x : 𝒳} : x ∈ overlapSet π_b ↔ 0 < π_b x := by rfl

/-- The no-overlap region $\{x \in \mathcal{X} \mid \pi_b(x) = 0\}$. -/
def noOverlapSet (π_b : 𝒳 → ℝ) : Set 𝒳 := {x | π_b x = 0}

/-- Definitional unfolding of `noOverlapSet`. -/
theorem noOverlapSet_def (π_b : 𝒳 → ℝ) : noOverlapSet π_b = {x | π_b x = 0} := by rfl

/-- Membership characterization for `noOverlapSet`. -/
@[simp]
theorem mem_noOverlapSet_iff {π_b : 𝒳 → ℝ} {x : 𝒳} : x ∈ noOverlapSet π_b ↔ π_b x = 0 := by rfl

/-- For a nonnegative policy $\pi_b$, the complement of `overlapSet π_b` equals
`noOverlapSet π_b`. -/
theorem compl_overlapSet_eq_noOverlapSet {π_b : 𝒳 → ℝ} (hπ : ∀ x, 0 ≤ π_b x) :
    (overlapSet π_b)ᶜ = noOverlapSet π_b := by
  ext x
  simp only [mem_compl_iff, mem_overlapSet_iff, mem_noOverlapSet_iff, not_lt]
  exact ⟨fun hx ↦ le_antisymm hx (hπ x), fun hx ↦ hx.le⟩

/-- Measurability of `overlapSet π_b` when `π_b` is measurable. -/
theorem measurableSet_overlapSet [MeasurableSpace 𝒳] {π_b : 𝒳 → ℝ} (hπ : Measurable π_b) :
    MeasurableSet (overlapSet π_b) :=
  measurableSet_lt measurable_const hπ

/-- Measurability of `noOverlapSet π_b` when `π_b` is measurable. -/
theorem measurableSet_noOverlapSet [MeasurableSpace 𝒳] {π_b : 𝒳 → ℝ} (hπ : Measurable π_b) :
    MeasurableSet (noOverlapSet π_b) :=
  measurableSet_eq_fun hπ measurable_const

/-- Indicator $\mathbf{1}\{\pi_b(x) > 0\}$ taking values in $\mathbb{R}$. -/
noncomputable def overlapInd (π_b : 𝒳 → ℝ) : 𝒳 → ℝ :=
  (overlapSet π_b).indicator (fun _ ↦ 1)

/-- Definitional unfolding of `overlapInd`. -/
theorem overlapInd_def (π_b : 𝒳 → ℝ) :
    overlapInd π_b = (overlapSet π_b).indicator (fun _ ↦ (1 : ℝ)) := by rfl

/-- Evaluation of `overlapInd` inside the overlap region. -/
@[simp]
theorem overlapInd_of_pos {π_b : 𝒳 → ℝ} {x : 𝒳} (hx : 0 < π_b x) :
    overlapInd π_b x = 1 :=
  Set.indicator_of_mem hx (fun _ ↦ (1 : ℝ))

/-- Evaluation of `overlapInd` outside the overlap region. -/
@[simp]
theorem overlapInd_of_nonpos {π_b : 𝒳 → ℝ} {x : 𝒳} (hx : π_b x ≤ 0) :
    overlapInd π_b x = 0 :=
  Set.indicator_of_notMem (not_lt.mpr hx) (fun _ ↦ (1 : ℝ))

/-- Nonnegativity of `overlapInd`. -/
theorem overlapInd_nonneg (π_b : 𝒳 → ℝ) (x : 𝒳) : 0 ≤ overlapInd π_b x := by
  classical
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- Upper bound `overlapInd ≤ 1`. -/
theorem overlapInd_le_one (π_b : 𝒳 → ℝ) (x : 𝒳) : overlapInd π_b x ≤ 1 := by
  classical
  by_cases hx : 0 < π_b x
  · simp [hx]
  · simp [overlapInd_of_nonpos (not_lt.mp hx)]

/-- Measurability of `overlapInd π_b` when `π_b` is measurable. -/
theorem measurable_overlapInd [MeasurableSpace 𝒳] {π_b : 𝒳 → ℝ} (hπ : Measurable π_b) :
    Measurable (overlapInd π_b) :=
  measurable_const.indicator (measurableSet_overlapSet hπ)

/-- Indicator $\mathbf{1}\{\pi_b(x) = 0\}$ taking values in $\mathbb{R}$. -/
noncomputable def noOverlapInd (π_b : 𝒳 → ℝ) : 𝒳 → ℝ :=
  (noOverlapSet π_b).indicator (fun _ ↦ 1)

/-- Definitional unfolding of `noOverlapInd`. -/
theorem noOverlapInd_def (π_b : 𝒳 → ℝ) :
    noOverlapInd π_b = (noOverlapSet π_b).indicator (fun _ ↦ (1 : ℝ)) := by rfl

/-- Evaluation of `noOverlapInd` in the no-overlap region. -/
@[simp]
theorem noOverlapInd_of_eq_zero {π_b : 𝒳 → ℝ} {x : 𝒳} (hx : π_b x = 0) :
    noOverlapInd π_b x = 1 :=
  Set.indicator_of_mem hx (fun _ ↦ (1 : ℝ))

/-- Evaluation of `noOverlapInd` outside the no-overlap region. -/
@[simp]
theorem noOverlapInd_of_ne_zero {π_b : 𝒳 → ℝ} {x : 𝒳} (hx : π_b x ≠ 0) :
    noOverlapInd π_b x = 0 :=
  Set.indicator_of_notMem hx (fun _ ↦ (1 : ℝ))

/-- Nonnegativity of `noOverlapInd`. -/
theorem noOverlapInd_nonneg (π_b : 𝒳 → ℝ) (x : 𝒳) : 0 ≤ noOverlapInd π_b x := by
  classical
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- Upper bound `noOverlapInd ≤ 1`. -/
theorem noOverlapInd_le_one (π_b : 𝒳 → ℝ) (x : 𝒳) : noOverlapInd π_b x ≤ 1 := by
  classical
  by_cases hx : π_b x = 0
  · simp [hx]
  · simp [noOverlapInd_of_ne_zero hx]

/-- Measurability of `noOverlapInd π_b` when `π_b` is measurable. -/
theorem measurable_noOverlapInd [MeasurableSpace 𝒳] {π_b : 𝒳 → ℝ} (hπ : Measurable π_b) :
    Measurable (noOverlapInd π_b) :=
  measurable_const.indicator (measurableSet_noOverlapSet hπ)

/-- For nonnegative policies $\pi_b$, `overlapInd π_b x + noOverlapInd π_b x = 1`. -/
theorem overlapInd_add_noOverlapInd {π_b : 𝒳 → ℝ} (hπ : ∀ x, 0 ≤ π_b x) (x : 𝒳) :
    overlapInd π_b x + noOverlapInd π_b x = 1 := by
  rcases lt_or_eq_of_le (hπ x) with hpos | hzero
  · rw [overlapInd_of_pos hpos, noOverlapInd_of_ne_zero hpos.ne', add_zero]
  · rw [overlapInd_of_nonpos hzero.symm.le, noOverlapInd_of_eq_zero hzero.symm, zero_add]

end OverlapSets

/-! ### Multi-action off-policy value and binary reduction (Section 2) -/

section MultiAction

variable {𝒳 𝒜 : Type*} [MeasurableSpace 𝒳]

/-- Single-action binary potential-outcome marginal law of $(X, Y(a))$ induced by a multi-action
potential-outcome distribution `P`. -/
noncomputable def binaryActionOutcome (P : Measure (𝒳 × (𝒜 → ℝ))) (a : 𝒜) :
    Measure (𝒳 × ℝ) :=
  P.map fun z ↦ (z.1, z.2 a)

/-- Definitional unfolding of `binaryActionOutcome`. -/
theorem binaryActionOutcome_def (P : Measure (𝒳 × (𝒜 → ℝ))) (a : 𝒜) :
    binaryActionOutcome P a = P.map (fun z ↦ (z.1, z.2 a)) := by rfl

/-- `binaryActionOutcome` preserves probability measures. -/
instance instIsProbabilityMeasureBinaryActionOutcome (P : Measure (𝒳 × (𝒜 → ℝ)))
    [IsProbabilityMeasure P] (a : 𝒜) :
    IsProbabilityMeasure (binaryActionOutcome P a) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd)).aemeasurable).mpr
    inferInstance

/-- Multi-action off-policy value $\psi(P) = \sum_{a \in \mathcal{A}}
\mathbb{E}_P[Y(a) \pi_e(X, a)]$ (`contents/model.tex`, \eqref{eq:ope_val}). -/
noncomputable def multiActionValue [Fintype 𝒜] (P : Measure (𝒳 × (𝒜 → ℝ)))
    (π_e : 𝒳 → 𝒜 → ℝ) : ℝ :=
  ∑ a : 𝒜, ∫ z, z.2 a * π_e z.1 a ∂P

/-- Definitional unfolding of `multiActionValue`. -/
theorem multiActionValue_def [Fintype 𝒜] (P : Measure (𝒳 × (𝒜 → ℝ))) (π_e : 𝒳 → 𝒜 → ℝ) :
    multiActionValue P π_e = ∑ a : 𝒜, ∫ z, z.2 a * π_e z.1 a ∂P := by rfl

/-- Equivalence between the summed multi-action functional and the expectation of the sum over
actions (\eqref{eq:ope_val}). -/
theorem multiActionValue_eq_integral_sum [Fintype 𝒜] {P : Measure (𝒳 × (𝒜 → ℝ))}
    {π_e : 𝒳 → 𝒜 → ℝ} (hint : ∀ a : 𝒜, Integrable (fun z : 𝒳 × (𝒜 → ℝ) ↦ z.2 a * π_e z.1 a) P) :
    multiActionValue P π_e = ∫ z, ∑ a : 𝒜, z.2 a * π_e z.1 a ∂P := by
  rw [multiActionValue_def, integral_finsetSum _ fun a _ ↦ hint a]

end MultiAction

/-! ### Binary off-policy functionals, IPW estimator, and observed-data law -/

section BinaryFunctionals

variable {𝒳 : Type*}

/-- Covariate sub-$\sigma$-algebra on `𝒳 × ℝ`. -/
@[instance_reducible]
def covarSigma (𝒳 : Type*) [m𝒳 : MeasurableSpace 𝒳] : MeasurableSpace (𝒳 × ℝ) :=
  m𝒳.comap Prod.fst

/-- Definitional unfolding of `covarSigma`. -/
theorem covarSigma_def (𝒳 : Type*) [m𝒳 : MeasurableSpace 𝒳] :
    covarSigma 𝒳 = m𝒳.comap Prod.fst := by rfl

/-- `covarSigma 𝒳` is a sub-$\sigma$-algebra of the product $\sigma$-algebra on `𝒳 × ℝ`. -/
theorem covarSigma_le [MeasurableSpace 𝒳] :
    covarSigma 𝒳 ≤ (inferInstance : MeasurableSpace (𝒳 × ℝ)) :=
  Measurable.comap_le measurable_fst

/-- Covariate sub-$\sigma$-algebra on `𝒳 × Bool × ℝ`. -/
@[instance_reducible]
def covarSigmaFull (𝒳 : Type*) [m𝒳 : MeasurableSpace 𝒳] : MeasurableSpace (𝒳 × Bool × ℝ) :=
  m𝒳.comap Prod.fst

/-- Definitional unfolding of `covarSigmaFull`. -/
theorem covarSigmaFull_def (𝒳 : Type*) [m𝒳 : MeasurableSpace 𝒳] :
    covarSigmaFull 𝒳 = m𝒳.comap Prod.fst := by rfl

/-- `covarSigmaFull 𝒳` is a sub-$\sigma$-algebra of the product $\sigma$-algebra on
`𝒳 × Bool × ℝ`. -/
theorem covarSigmaFull_le [MeasurableSpace 𝒳] :
    covarSigmaFull 𝒳 ≤ (inferInstance : MeasurableSpace (𝒳 × Bool × ℝ)) :=
  Measurable.comap_le measurable_fst

/-- Binary action indicator $A_i \in \{0, 1\}$ on `𝒳 × Bool × ℝ`. -/
def trtInd (z : 𝒳 × Bool × ℝ) : ℝ := if z.2.1 then 1 else 0

/-- Definitional unfolding of `trtInd`. -/
theorem trtInd_def (z : 𝒳 × Bool × ℝ) : trtInd z = if z.2.1 then 1 else 0 := by rfl

/-- Evaluation of `trtInd` at `true`. -/
@[simp]
theorem trtInd_true (x : 𝒳) (y : ℝ) : trtInd (x, true, y) = 1 := by rfl

/-- Evaluation of `trtInd` at `false`. -/
@[simp]
theorem trtInd_false (x : 𝒳) (y : ℝ) : trtInd (x, false, y) = 0 := by rfl

/-- Measurability of `trtInd`. -/
theorem measurable_trtInd [MeasurableSpace 𝒳] : Measurable (trtInd (𝒳 := 𝒳)) :=
  Measurable.ite ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true))
    measurable_const measurable_const

/-- Binary off-policy value $\psi(P) = \mathbb{E}_P[Y \pi_e(X)]$. -/
noncomputable def psi [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) (π_e : 𝒳 → ℝ) : ℝ :=
  ∫ z, z.2 * π_e z.1 ∂P

/-- Definitional unfolding of `psi`. -/
theorem psi_def [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) (π_e : 𝒳 → ℝ) :
    psi P π_e = ∫ z, z.2 * π_e z.1 ∂P := by rfl

/-- Multi-action value equals the sum of single-action binary off-policy values
(\eqref{eq:binary_ope_val}). -/
theorem multiActionValue_eq_sum_binary [MeasurableSpace 𝒳] {𝒜 : Type*} [Fintype 𝒜]
    (P : Measure (𝒳 × (𝒜 → ℝ))) (π_e : 𝒳 → 𝒜 → ℝ)
    (hπ : ∀ a, Measurable fun x ↦ π_e x a) :
    multiActionValue P π_e =
      ∑ a : 𝒜, psi (binaryActionOutcome P a) (fun x ↦ π_e x a) := by
  rw [multiActionValue_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hm : Measurable (fun z : 𝒳 × (𝒜 → ℝ) ↦ (z.1, z.2 a)) :=
    measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd)
  have hf : StronglyMeasurable (fun w : 𝒳 × ℝ ↦ w.2 * π_e w.1 a) :=
    (measurable_snd.mul ((hπ a).comp measurable_fst)).stronglyMeasurable
  rw [psi_def, binaryActionOutcome_def, integral_map hm.aemeasurable hf.aestronglyMeasurable]

/-- Identifiable overlap contribution
$\psi_1(P) = \mathbb{E}_P[Y \pi_e(X) \mathbf{1}\{\pi_b(X) > 0\}]$
(\eqref{eq:no_overlap_split}). -/
noncomputable def psi1 [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) (π_b π_e : 𝒳 → ℝ) : ℝ :=
  ∫ z, z.2 * π_e z.1 * overlapInd π_b z.1 ∂P

/-- Definitional unfolding of `psi1`. -/
theorem psi1_def [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) (π_b π_e : 𝒳 → ℝ) :
    psi1 P π_b π_e = ∫ z, z.2 * π_e z.1 * overlapInd π_b z.1 ∂P := by rfl

/-- Unidentifiable no-overlap contribution
$\psi_2(P) = \mathbb{E}_P[Y \pi_e(X) \mathbf{1}\{\pi_b(X) = 0\}]$
(\eqref{eq:no_overlap_split}). -/
noncomputable def psi2 [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) (π_b π_e : 𝒳 → ℝ) : ℝ :=
  ∫ z, z.2 * π_e z.1 * noOverlapInd π_b z.1 ∂P

/-- Definitional unfolding of `psi2`. -/
theorem psi2_def [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) (π_b π_e : 𝒳 → ℝ) :
    psi2 P π_b π_e = ∫ z, z.2 * π_e z.1 * noOverlapInd π_b z.1 ∂P := by rfl

/-- Decomposition $\psi(P) = \psi_1(P) + \psi_2(P)$ (\eqref{eq:no_overlap_split}). -/
theorem psi_eq_psi1_add_psi2 [MeasurableSpace 𝒳] {P : Measure (𝒳 × ℝ)} {π_b π_e : 𝒳 → ℝ}
    (hπ_meas : Measurable π_b) (hπ_nonneg : ∀ x, 0 ≤ π_b x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1) P) :
    psi P π_e = psi1 P π_b π_e + psi2 P π_b π_e := by
  have h1 : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1 * overlapInd π_b z.1) P := by
    refine (hint.bdd_mul (c := (1 : ℝ))
      ((measurable_overlapInd hπ_meas).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)).congr (Eventually.of_forall fun z ↦ by
        simp [Function.comp_apply, mul_comm])
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (overlapInd_nonneg π_b z.1)]
    exact overlapInd_le_one π_b z.1
  have h2 : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1 * noOverlapInd π_b z.1) P := by
    refine (hint.bdd_mul (c := (1 : ℝ))
      ((measurable_noOverlapInd hπ_meas).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)).congr (Eventually.of_forall fun z ↦ by
        simp [Function.comp_apply, mul_comm])
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (noOverlapInd_nonneg π_b z.1)]
    exact noOverlapInd_le_one π_b z.1
  rw [psi1_def, psi2_def, ← integral_add h1 h2, psi_def]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hsum := overlapInd_add_noOverlapInd hπ_nonneg z.1
  calc z.2 * π_e z.1 = z.2 * π_e z.1 * (overlapInd π_b z.1 + noOverlapInd π_b z.1) := by
        rw [hsum, mul_one]
    _ = z.2 * π_e z.1 * overlapInd π_b z.1 + z.2 * π_e z.1 * noOverlapInd π_b z.1 := by ring

/-- Inverse-probability weighted (IPW) summand
$Y A \frac{\pi_e(X)}{\pi_b(X)} \mathbf{1}\{\pi_b(X) > 0\}$ (\eqref{eq:psi_1_hat}). -/
noncomputable def ipwScore (π_b π_e : 𝒳 → ℝ) (z : 𝒳 × Bool × ℝ) : ℝ :=
  z.2.2 * trtInd z * (π_e z.1 / π_b z.1) * overlapInd π_b z.1

/-- Definitional unfolding of `ipwScore`. -/
theorem ipwScore_def (π_b π_e : 𝒳 → ℝ) :
    ipwScore π_b π_e =
      fun z ↦ z.2.2 * trtInd z * (π_e z.1 / π_b z.1) * overlapInd π_b z.1 := by rfl

/-- Pointwise evaluation of `ipwScore`. -/
@[simp]
theorem ipwScore_apply (π_b π_e : 𝒳 → ℝ) (z : 𝒳 × Bool × ℝ) :
    ipwScore π_b π_e z = z.2.2 * trtInd z * (π_e z.1 / π_b z.1) * overlapInd π_b z.1 := by rfl

/-- Sample IPW estimator $\hat{\psi}_1$ (\eqref{eq:psi_1_hat}). -/
noncomputable def ipwEstimator {n : ℕ} (π_b π_e : 𝒳 → ℝ) (Z : Fin n → 𝒳 × Bool × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ipwScore π_b π_e (Z i)

/-- Definitional unfolding of `ipwEstimator`. -/
theorem ipwEstimator_def {n : ℕ} (π_b π_e : 𝒳 → ℝ) (Z : Fin n → 𝒳 × Bool × ℝ) :
    ipwEstimator π_b π_e Z = (n : ℝ)⁻¹ * ∑ i : Fin n, ipwScore π_b π_e (Z i) := by rfl

/-- Unbiasedness of `ipwScore` for $\psi_1(P)$ under conditional randomization
$\mathbb{E}[A Y \mid X] = \pi_b(X)\mathbb{E}[Y \mid X]$. -/
theorem integral_ipwScore_eq_psi1 [MeasurableSpace 𝒳] {P_full : Measure (𝒳 × Bool × ℝ)}
    [IsProbabilityMeasure P_full] {π_b π_e : 𝒳 → ℝ} (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hY : Integrable (fun z : 𝒳 × Bool × ℝ ↦ z.2.2) P_full)
    (hAY : Integrable (fun z : 𝒳 × Bool × ℝ ↦ trtInd z * z.2.2) P_full)
    (hipw : Integrable (ipwScore π_b π_e) P_full)
    (hpsi1_int : Integrable (fun z : 𝒳 × Bool × ℝ ↦ z.2.2 * π_e z.1 * overlapInd π_b z.1) P_full)
    (hcond : P_full[fun z : 𝒳 × Bool × ℝ ↦ trtInd z * z.2.2 | covarSigmaFull 𝒳] =ᵐ[P_full]
      fun z ↦ π_b z.1 * P_full[fun w : 𝒳 × Bool × ℝ ↦ w.2.2 | covarSigmaFull 𝒳] z) :
    ∫ z, ipwScore π_b π_e z ∂P_full =
      psi1 (P_full.map fun z ↦ (z.1, z.2.2)) π_b π_e := by
  let g : 𝒳 × Bool × ℝ → ℝ := fun z ↦ (π_e z.1 / π_b z.1) * overlapInd π_b z.1
  have hg_sm : StronglyMeasurable[covarSigmaFull 𝒳] g :=
    (((hπe.div hπb).mul (measurable_overlapInd hπb)).comp
      (comap_measurable Prod.fst)).stronglyMeasurable
  have hmul : (ipwScore π_b π_e) = (fun z ↦ trtInd z * z.2.2) * g := by
    ext z; simp only [ipwScore_apply, Pi.mul_apply, g]; ring
  have hce₁ := condExp_mul_of_stronglyMeasurable_right (μ := P_full) hg_sm
    (by simpa [hmul] using hipw) hAY
  let h : 𝒳 × Bool × ℝ → ℝ := fun z ↦ π_e z.1 * overlapInd π_b z.1
  have hh_sm : StronglyMeasurable[covarSigmaFull 𝒳] h :=
    ((hπe.mul (measurable_overlapInd hπb)).comp (comap_measurable Prod.fst)).stronglyMeasurable
  have hmul₂ : (fun z : 𝒳 × Bool × ℝ ↦ z.2.2 * π_e z.1 * overlapInd π_b z.1) =
      (fun z ↦ z.2.2) * h := by
    ext z; simp only [Pi.mul_apply, h]; ring
  have hce₂ := condExp_mul_of_stronglyMeasurable_right (μ := P_full) hh_sm
    (by simpa [hmul₂] using hpsi1_int) hY
  have hce_eq : P_full[ipwScore π_b π_e | covarSigmaFull 𝒳] =ᵐ[P_full]
      P_full[fun z : 𝒳 × Bool × ℝ ↦ z.2.2 * π_e z.1 * overlapInd π_b z.1 |
        covarSigmaFull 𝒳] := by
    filter_upwards [hce₁, hce₂, hcond] with z hz₁ hz₂ hcz
    rw [hmul, hz₁, hmul₂, hz₂]
    simp only [Pi.mul_apply, hcz]
    classical
    by_cases hpos : 0 < π_b z.1
    · simp only [g, h, overlapInd_of_pos hpos, mul_one]
      field_simp [hpos.ne']
    · simp [g, h, overlapInd_of_nonpos (not_lt.mp hpos)]
  have hint_eq : ∫ z, ipwScore π_b π_e z ∂P_full =
      ∫ z, z.2.2 * π_e z.1 * overlapInd π_b z.1 ∂P_full := by
    rw [← integral_condExp covarSigmaFull_le, integral_congr_ae hce_eq,
      integral_condExp covarSigmaFull_le]
  have hm : Measurable (fun z : 𝒳 × Bool × ℝ ↦ (z.1, z.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hf : StronglyMeasurable (fun w : 𝒳 × ℝ ↦ w.2 * π_e w.1 * overlapInd π_b w.1) :=
    ((measurable_snd.mul (hπe.comp measurable_fst)).mul
      ((measurable_overlapInd hπb).comp measurable_fst)).stronglyMeasurable
  rw [hint_eq, psi1_def, integral_map hm.aemeasurable hf.aestronglyMeasurable]

end BinaryFunctionals

/-! ### Consistency relation and observed-data distribution (Section 3) -/

section Consistency

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- A candidate potential-outcome distribution $P$ on $\mathcal{X} \times \mathbb{R}$ is
consistent with $P_0$ under behavior policy $\pi_b$ if (i) the joint distribution of $(X, Y)$
on the overlap region $\{\pi_b > 0\}$ agrees with $P_0$, and (ii) the marginal distribution of $X$
on the no-overlap region $\{\pi_b = 0\}$ agrees with $P_0$ (`contents/estimator.tex:10`). -/
def IsConsistentWith (π_b : 𝒳 → ℝ) (P P₀ : Measure (𝒳 × ℝ)) : Prop :=
  P.restrict (overlapSet π_b ×ˢ Set.univ) = P₀.restrict (overlapSet π_b ×ˢ Set.univ) ∧
    (P.map Prod.fst).restrict (noOverlapSet π_b) = (P₀.map Prod.fst).restrict (noOverlapSet π_b)

/-- Definitional unfolding of `IsConsistentWith`. -/
theorem isConsistentWith_def (π_b : 𝒳 → ℝ) (P P₀ : Measure (𝒳 × ℝ)) :
    IsConsistentWith π_b P P₀ =
      (P.restrict (overlapSet π_b ×ˢ Set.univ) = P₀.restrict (overlapSet π_b ×ˢ Set.univ) ∧
        (P.map Prod.fst).restrict (noOverlapSet π_b) =
          (P₀.map Prod.fst).restrict (noOverlapSet π_b)) := by rfl

/-- Equivalence characterization for `IsConsistentWith`. -/
@[simp]
theorem isConsistentWith_iff {π_b : 𝒳 → ℝ} {P P₀ : Measure (𝒳 × ℝ)} :
    IsConsistentWith π_b P P₀ ↔
      P.restrict (overlapSet π_b ×ˢ Set.univ) = P₀.restrict (overlapSet π_b ×ˢ Set.univ) ∧
        (P.map Prod.fst).restrict (noOverlapSet π_b) =
          (P₀.map Prod.fst).restrict (noOverlapSet π_b) := by rfl

/-- Reflexivity of `IsConsistentWith`. -/
theorem isConsistentWith_refl (π_b : 𝒳 → ℝ) (P₀ : Measure (𝒳 × ℝ)) :
    IsConsistentWith π_b P₀ P₀ := ⟨rfl, rfl⟩

/-- Symmetry of `IsConsistentWith`. -/
theorem isConsistentWith_symm {π_b : 𝒳 → ℝ} {P P₀ : Measure (𝒳 × ℝ)}
    (h : IsConsistentWith π_b P P₀) : IsConsistentWith π_b P₀ P :=
  ⟨h.1.symm, h.2.symm⟩

/-- Consistency preserves the overlap-restricted marginal of $X$. -/
theorem IsConsistentWith.map_fst_restrict_overlap {π_b : 𝒳 → ℝ} {P P₀ : Measure (𝒳 × ℝ)}
    (hπb : Measurable π_b) (h : IsConsistentWith π_b P P₀) :
    (P.map Prod.fst).restrict (overlapSet π_b) = (P₀.map Prod.fst).restrict (overlapSet π_b) := by
  have hs := measurableSet_overlapSet hπb
  rw [Measure.restrict_map measurable_fst hs, Measure.restrict_map measurable_fst hs]
  have hpre : Prod.fst ⁻¹' overlapSet π_b = overlapSet π_b ×ˢ (Set.univ : Set ℝ) := by ext z; simp
  rw [hpre, h.1]

/-- Consistency preserves the full marginal distribution of covariates $X$. -/
theorem IsConsistentWith.map_fst_eq {π_b : 𝒳 → ℝ} {P P₀ : Measure (𝒳 × ℝ)}
    (hπb : Measurable π_b) (hπ_nonneg : ∀ x, 0 ≤ π_b x) (h : IsConsistentWith π_b P P₀) :
    P.map Prod.fst = P₀.map Prod.fst := by
  have hs := measurableSet_overlapSet hπb
  rw [← Measure.restrict_add_restrict_compl (μ := P.map Prod.fst) hs,
    ← Measure.restrict_add_restrict_compl (μ := P₀.map Prod.fst) hs,
    compl_overlapSet_eq_noOverlapSet hπ_nonneg, h.map_fst_restrict_overlap hπb, h.2]

/-- Consistency implies equality of $\psi_1(P)$ and $\psi_1(P_0)$. -/
theorem IsConsistentWith.psi1_eq {π_b π_e : 𝒳 → ℝ} {P P₀ : Measure (𝒳 × ℝ)}
    (hπb : Measurable π_b) (hπe : Measurable π_e) (h : IsConsistentWith π_b P P₀) :
    psi1 P π_b π_e = psi1 P₀ π_b π_e := by
  have hs : MeasurableSet (overlapSet π_b ×ˢ (Set.univ : Set ℝ)) :=
    (measurableSet_overlapSet hπb).prod MeasurableSet.univ
  have hf_meas : Measurable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1) :=
    measurable_snd.mul (hπe.comp measurable_fst)
  have heq_P : psi1 P π_b π_e =
      ∫ z in overlapSet π_b ×ˢ (Set.univ : Set ℝ), z.2 * π_e z.1 ∂P := by
    rw [psi1_def, ← integral_indicator hs]
    congr 1; ext z
    classical
    by_cases hz : 0 < π_b z.1
    · have hmem : z ∈ overlapSet π_b ×ˢ (Set.univ : Set ℝ) := ⟨hz, mem_univ _⟩
      simp [overlapInd_of_pos hz, hmem]
    · have hnmem : z ∉ overlapSet π_b ×ˢ (Set.univ : Set ℝ) := fun hmem ↦ hz hmem.1
      simp [overlapInd_of_nonpos (not_lt.mp hz), hnmem]
  have heq_P₀ : psi1 P₀ π_b π_e =
      ∫ z in overlapSet π_b ×ˢ (Set.univ : Set ℝ), z.2 * π_e z.1 ∂P₀ := by
    rw [psi1_def, ← integral_indicator hs]
    congr 1; ext z
    classical
    by_cases hz : 0 < π_b z.1
    · have hmem : z ∈ overlapSet π_b ×ˢ (Set.univ : Set ℝ) := ⟨hz, mem_univ _⟩
      simp [overlapInd_of_pos hz, hmem]
    · have hnmem : z ∉ overlapSet π_b ×ˢ (Set.univ : Set ℝ) := fun hmem ↦ hz hmem.1
      simp [overlapInd_of_nonpos (not_lt.mp hz), hnmem]
  rw [heq_P, heq_P₀, h.1]

/-- The observed-data law of $(X, A, A Y)$ on `𝒳 × Bool × ℝ` generated by $(X, Y) \sim P$ and
$A \mid X \sim \mathrm{Bernoulli}(\pi_b(X))$. -/
noncomputable def obsLaw (π_b : 𝒳 → ℝ) (P : Measure (𝒳 × ℝ)) : Measure (𝒳 × Bool × ℝ) :=
  (P.map fun z ↦ (z.1, true, z.2)).withDensity (fun w ↦ ENNReal.ofReal (π_b w.1)) +
    (P.map fun z ↦ (z.1, false, (0 : ℝ))).withDensity (fun w ↦ ENNReal.ofReal (1 - π_b w.1))

/-- Definitional unfolding of `obsLaw`. -/
theorem obsLaw_def (π_b : 𝒳 → ℝ) (P : Measure (𝒳 × ℝ)) :
    obsLaw π_b P =
      (P.map fun z ↦ (z.1, true, z.2)).withDensity (fun w ↦ ENNReal.ofReal (π_b w.1)) +
        (P.map fun z ↦ (z.1, false, (0 : ℝ))).withDensity
          (fun w ↦ ENNReal.ofReal (1 - π_b w.1)) := by
  rfl

/-- `obsLaw π_b P` is a probability measure whenever `P` is a probability measure and `π_b` is
measurable taking values in $[0, 1]$. -/
theorem isProbabilityMeasure_obsLaw {π_b : 𝒳 → ℝ} {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] (hπb : Measurable π_b) (hπ_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (obsLaw π_b P) := by
  refine ⟨?_⟩
  have hm₁ : Measurable (fun z : 𝒳 × ℝ ↦ (z.1, true, z.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hm₂ : Measurable (fun z : 𝒳 × ℝ ↦ (z.1, false, (0 : ℝ))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_const)
  have hf₁ : Measurable (fun w : 𝒳 × Bool × ℝ ↦ ENNReal.ofReal (π_b w.1)) :=
    ENNReal.measurable_ofReal.comp (hπb.comp measurable_fst)
  have hf₂ : Measurable (fun w : 𝒳 × Bool × ℝ ↦ ENNReal.ofReal (1 - π_b w.1)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (hπb.comp measurable_fst))
  rw [obsLaw_def, add_apply, withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, setLIntegral_univ,
    lintegral_map hf₁ hm₁, lintegral_map hf₂ hm₂]
  change (∫⁻ z : 𝒳 × ℝ, ENNReal.ofReal (π_b z.1) ∂P) +
      (∫⁻ z : 𝒳 × ℝ, ENNReal.ofReal (1 - π_b z.1) ∂P) = 1
  have hf₁_base : Measurable (fun z : 𝒳 × ℝ ↦ ENNReal.ofReal (π_b z.1)) :=
    ENNReal.measurable_ofReal.comp (hπb.comp measurable_fst)
  rw [← lintegral_add_left hf₁_base]
  have hsum : (fun z : 𝒳 × ℝ ↦ ENNReal.ofReal (π_b z.1) + ENNReal.ofReal (1 - π_b z.1)) =
      fun _ ↦ (1 : ℝ≥0∞) := by
    ext z
    have h0 : 0 ≤ π_b z.1 := (hπ_Icc z.1).1
    have h1 : 0 ≤ 1 - π_b z.1 := sub_nonneg.mpr (hπ_Icc z.1).2
    rw [← ENNReal.ofReal_add h0 h1, add_sub_cancel, ENNReal.ofReal_one]
  rw [hsum, lintegral_one, measure_univ]

/-- Consistency of $P$ with $P_0$ implies exact equality of the induced observed-data laws
`obsLaw π_b P = obsLaw π_b P₀` (`contents/estimator.tex:10`). -/
theorem IsConsistentWith.obsLaw_eq {π_b : 𝒳 → ℝ} {P P₀ : Measure (𝒳 × ℝ)}
    (hπb : Measurable π_b) (hπ_nonneg : ∀ x, 0 ≤ π_b x) (h : IsConsistentWith π_b P P₀) :
    obsLaw π_b P = obsLaw π_b P₀ := by
  have hm₁ : Measurable (fun z : 𝒳 × ℝ ↦ (z.1, true, z.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hm₂ : Measurable (fun z : 𝒳 × ℝ ↦ (z.1, false, (0 : ℝ))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_const)
  have hterm₁ :
      (P.map fun z ↦ (z.1, true, z.2)).withDensity (fun w ↦ ENNReal.ofReal (π_b w.1)) =
        (P₀.map fun z ↦ (z.1, true, z.2)).withDensity (fun w ↦ ENNReal.ofReal (π_b w.1)) := by
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    have hind_m : Measurable (s.indicator fun w : 𝒳 × Bool × ℝ ↦ ENNReal.ofReal (π_b w.1)) :=
      (ENNReal.measurable_ofReal.comp (hπb.comp measurable_fst)).indicator hs
    rw [← lintegral_indicator hs, ← lintegral_indicator hs,
      lintegral_map hind_m hm₁, lintegral_map hind_m hm₁]
    have hov_meas : MeasurableSet (overlapSet π_b ×ˢ (Set.univ : Set ℝ)) :=
      (measurableSet_overlapSet hπb).prod MeasurableSet.univ
    have heq_ind : ∀ Q : Measure (𝒳 × ℝ),
        (∫⁻ z, (s.indicator fun w ↦ ENNReal.ofReal (π_b w.1)) (z.1, true, z.2) ∂Q) =
          ∫⁻ z in overlapSet π_b ×ˢ (Set.univ : Set ℝ),
            (s.indicator fun w ↦ ENNReal.ofReal (π_b w.1)) (z.1, true, z.2) ∂Q := by
      intro Q
      rw [← lintegral_indicator hov_meas]
      congr 1; ext z
      classical
      by_cases hz : 0 < π_b z.1
      · have hmem : z ∈ overlapSet π_b ×ˢ (Set.univ : Set ℝ) := ⟨hz, mem_univ _⟩
        simp [hmem]
      · have hnmem : z ∉ overlapSet π_b ×ˢ (Set.univ : Set ℝ) := fun hm ↦ hz hm.1
        rw [Set.indicator_of_notMem hnmem]
        have hle : π_b z.1 ≤ 0 := not_lt.mp hz
        by_cases hs' : (z.1, true, z.2) ∈ s
        · simp [Set.indicator_of_mem hs', ENNReal.ofReal_eq_zero.mpr hle]
        · simp [Set.indicator_of_notMem hs']
    rw [heq_ind P, heq_ind P₀, h.1]
  have hmap₂ : P.map (fun z : 𝒳 × ℝ ↦ (z.1, false, (0 : ℝ))) =
      P₀.map (fun z : 𝒳 × ℝ ↦ (z.1, false, (0 : ℝ))) := by
    have hcomp : (fun z : 𝒳 × ℝ ↦ (z.1, false, (0 : ℝ))) =
        (fun x : 𝒳 ↦ (x, false, (0 : ℝ))) ∘ Prod.fst := rfl
    have hf₀ : Measurable (fun x : 𝒳 ↦ (x, false, (0 : ℝ))) :=
      measurable_id.prodMk (measurable_const.prodMk measurable_const)
    rw [hcomp, ← Measure.map_map hf₀ measurable_fst, ← Measure.map_map hf₀ measurable_fst,
      h.map_fst_eq hπb hπ_nonneg]
  rw [obsLaw_def, obsLaw_def, hterm₁, hmap₂]

/-- Direct evaluation of the expectation of `ipwScore π_b π_e` under `obsLaw π_b P`, showing it
equals $\psi_1(P)$ without auxiliary unconfoundedness hypotheses. -/
theorem integral_ipwScore_obsLaw_eq_psi1 {π_b π_e : 𝒳 → ℝ} {P : Measure (𝒳 × ℝ)}
    (hπb : Measurable π_b) (hπe : Measurable π_e) (hπ_nonneg : ∀ x, 0 ≤ π_b x)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1 * overlapInd π_b z.1) P) :
    ∫ w, ipwScore π_b π_e w ∂obsLaw π_b P = psi1 P π_b π_e := by
  have hm₁ : Measurable (fun z : 𝒳 × ℝ ↦ (z.1, true, z.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hm₂ : Measurable (fun z : 𝒳 × ℝ ↦ (z.1, false, (0 : ℝ))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_const)
  have hf_ipw : Measurable (ipwScore π_b π_e) := by
    refine (((measurable_snd.comp measurable_snd).mul measurable_trtInd).mul
      ((hπe.div hπb).comp measurable_fst)).mul
      ((measurable_overlapInd hπb).comp measurable_fst)
  have hf₁' : Measurable (fun w : 𝒳 × Bool × ℝ ↦ ENNReal.ofReal (π_b w.1)) :=
    ENNReal.measurable_ofReal.comp (hπb.comp measurable_fst)
  have hμ₁_int : Integrable (ipwScore π_b π_e)
      ((P.map fun z ↦ (z.1, true, z.2)).withDensity fun w ↦ ENNReal.ofReal (π_b w.1)) := by
    rw [integrable_withDensity_iff_integrable_smul' hf₁'
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_map_measure ?_ hm₁.aemeasurable).mpr ?_
    · refine ((ENNReal.measurable_ofReal.comp (hπb.comp measurable_fst)).ennreal_toReal.smul
        hf_ipw).aestronglyMeasurable
    · refine hint.congr (Eventually.of_forall fun z ↦ ?_)
      simp only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal (hπ_nonneg z.1),
        ipwScore_apply, trtInd_true, mul_one]
      classical
      by_cases hpos : 0 < π_b z.1
      · simp only [overlapInd_of_pos hpos, mul_one]
        field_simp [hpos.ne']
      · have hz0 : π_b z.1 = 0 := le_antisymm (not_lt.mp hpos) (hπ_nonneg z.1)
        simp [hz0]
  have hzero_ae : ∀ᵐ w ∂(P.map fun z ↦ (z.1, false, (0 : ℝ))), ipwScore π_b π_e w = 0 := by
    rw [ae_map_iff hm₂.aemeasurable (measurableSet_eq_fun hf_ipw measurable_const)]
    exact Eventually.of_forall fun z ↦ by simp [ipwScore_apply]
  have hzero_wd : ipwScore π_b π_e =ᵐ[(P.map fun z ↦ (z.1, false, (0 : ℝ))).withDensity
      fun w ↦ ENNReal.ofReal (1 - π_b w.1)] 0 :=
    (withDensity_absolutelyContinuous _ _).ae_eq hzero_ae
  have hμ₂_int : Integrable (ipwScore π_b π_e)
      ((P.map fun z ↦ (z.1, false, (0 : ℝ))).withDensity
        fun w ↦ ENNReal.ofReal (1 - π_b w.1)) :=
    (integrable_zero _ _ _).congr hzero_wd.symm
  rw [obsLaw_def, integral_add_measure hμ₁_int hμ₂_int]
  have h2 : ∫ w, ipwScore π_b π_e w ∂((P.map fun z ↦ (z.1, false, (0 : ℝ))).withDensity
      fun w ↦ ENNReal.ofReal (1 - π_b w.1)) = 0 :=
    integral_eq_zero_of_ae hzero_wd
  have hsm_prod : StronglyMeasurable
      (fun x : 𝒳 × Bool × ℝ ↦ (ENNReal.ofReal (π_b x.1)).toReal • ipwScore π_b π_e x) :=
    ((ENNReal.measurable_ofReal.comp (hπb.comp measurable_fst)).ennreal_toReal.smul
      hf_ipw).stronglyMeasurable
  rw [h2, add_zero, integral_withDensity_eq_integral_toReal_smul hf₁'
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_map hm₁.aemeasurable hsm_prod.aestronglyMeasurable, psi1_def]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hπ_nonneg z.1), ipwScore_apply,
    trtInd_true, mul_one]
  classical
  by_cases hpos : 0 < π_b z.1
  · simp only [overlapInd_of_pos hpos, mul_one]
    field_simp [hpos.ne']
  · have hz0 : π_b z.1 = 0 := le_antisymm (not_lt.mp hpos) (hπ_nonneg z.1)
    simp [hz0]

end Consistency

/-! ### Conditional mean, partial identification families, and Assumptions 1–3 -/

section FamiliesAndAssumptions

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `HasCondMean P μ` expresses that $\mu : \mathcal{X} \to \mathbb{R}$ is a measurable version
of the conditional mean $\mathbb{E}_P[Y \mid X = x]$. -/
def HasCondMean (P : Measure (𝒳 × ℝ)) (μ : 𝒳 → ℝ) : Prop :=
  Measurable μ ∧ Integrable Prod.snd P ∧
    P[Prod.snd | covarSigma 𝒳] =ᵐ[P] fun z ↦ μ z.1

/-- Definitional unfolding of `HasCondMean`. -/
theorem hasCondMean_def (P : Measure (𝒳 × ℝ)) (μ : 𝒳 → ℝ) :
    HasCondMean P μ = (Measurable μ ∧ Integrable Prod.snd P ∧
      P[Prod.snd | covarSigma 𝒳] =ᵐ[P] fun z ↦ μ z.1) := by rfl

/-- Tower rule: if `HasCondMean P μ`, then $\mathbb{E}_P[Y g(X)] = \mathbb{E}_P[\mu(X) g(X)]$. -/
theorem HasCondMean.integral_mul_eq {P : Measure (𝒳 × ℝ)} [IsFiniteMeasure P] {μ g : 𝒳 → ℝ}
    (hμ : HasCondMean P μ) (hg : Measurable g)
    (hintY : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * g z.1) P) :
    ∫ z, z.2 * g z.1 ∂P = ∫ z, μ z.1 * g z.1 ∂P := by
  have hg_sm : StronglyMeasurable[covarSigma 𝒳] (fun z : 𝒳 × ℝ ↦ g z.1) :=
    (hg.comp (comap_measurable Prod.fst)).stronglyMeasurable
  have hce := condExp_mul_of_stronglyMeasurable_right (μ := P) hg_sm hintY hμ.2.1
  have hce_eq : P[fun z : 𝒳 × ℝ ↦ z.2 * g z.1 | covarSigma 𝒳] =ᵐ[P]
      fun z : 𝒳 × ℝ ↦ μ z.1 * g z.1 := by
    filter_upwards [hce, hμ.2.2] with z hz₁ hz₂
    change P[fun z : 𝒳 × ℝ ↦ z.2 * g z.1 | covarSigma 𝒳] z =
      (P[Prod.snd | covarSigma 𝒳] z) * g z.1 at hz₁
    rw [hz₁, hz₂]
  rw [← integral_condExp covarSigma_le, integral_congr_ae hce_eq]

/-- Pushing `∫ z, μ z.1 * g z.1 ∂P` down to the covariate marginal `P.map Prod.fst`. -/
theorem integral_comp_fst_eq {P : Measure (𝒳 × ℝ)} {f : 𝒳 → ℝ} (hf : Measurable f) :
    ∫ z, f z.1 ∂P = ∫ x, f x ∂(P.map Prod.fst) :=
  (integral_map measurable_fst.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable).symm

/-- Sharp population lower partial identification bound $\psi_2^- := \inf_{P \in \mathcal{P}}
\psi_2(P)$ (`contents/estimator.tex`, \eqref{eq:inf_sup}). -/
noncomputable def psi2Inf (fam : Set (Measure (𝒳 × ℝ))) (π_b π_e : 𝒳 → ℝ) : ℝ :=
  sInf ((fun P ↦ psi2 P π_b π_e) '' fam)

/-- Definitional unfolding of `psi2Inf`. -/
theorem psi2Inf_def (fam : Set (Measure (𝒳 × ℝ))) (π_b π_e : 𝒳 → ℝ) :
    psi2Inf fam π_b π_e = sInf ((fun P ↦ psi2 P π_b π_e) '' fam) := by rfl

/-- Sharp population upper partial identification bound $\psi_2^+ := \sup_{P \in \mathcal{P}}
\psi_2(P)$ (`contents/estimator.tex`, \eqref{eq:inf_sup}). -/
noncomputable def psi2Sup (fam : Set (Measure (𝒳 × ℝ))) (π_b π_e : 𝒳 → ℝ) : ℝ :=
  sSup ((fun P ↦ psi2 P π_b π_e) '' fam)

/-- Definitional unfolding of `psi2Sup`. -/
theorem psi2Sup_def (fam : Set (Measure (𝒳 × ℝ))) (π_b π_e : 𝒳 → ℝ) :
    psi2Sup fam π_b π_e = sSup ((fun P ↦ psi2 P π_b π_e) '' fam) := by rfl

/-- Bounded-outcome family $\mathcal{P}_{\ell, u}^{\mathrm{bdd}}$ (\eqref{eq:bdd_fam}). -/
def boundedFamily (π_b : 𝒳 → ℝ) (P₀ : Measure (𝒳 × ℝ)) (l u : ℝ) :
    Set (Measure (𝒳 × ℝ)) :=
  {P | IsProbabilityMeasure P ∧ IsConsistentWith π_b P P₀ ∧ ∀ᵐ z ∂P, z.2 ∈ Set.Icc l u}

/-- Membership characterization for `boundedFamily`. -/
@[simp]
theorem mem_boundedFamily_iff {π_b : 𝒳 → ℝ} {P₀ P : Measure (𝒳 × ℝ)} {l u : ℝ} :
    P ∈ boundedFamily π_b P₀ l u ↔
      IsProbabilityMeasure P ∧ IsConsistentWith π_b P P₀ ∧ ∀ᵐ z ∂P, z.2 ∈ Set.Icc l u := by
  rfl

/-- Lipschitz conditional-mean family $\mathcal{P}_L^{\mathrm{Lip}}$ (\eqref{eq:smooth_fam}). -/
def lipschitzFamily [PseudoMetricSpace 𝒳] (π_b : 𝒳 → ℝ) (P₀ : Measure (𝒳 × ℝ)) (L : ℝ) :
    Set (Measure (𝒳 × ℝ)) :=
  {P | IsProbabilityMeasure P ∧ IsConsistentWith π_b P P₀ ∧
    ∃ μ : 𝒳 → ℝ, LipschitzWith L.toNNReal μ ∧ HasCondMean P μ}

/-- Membership characterization for `lipschitzFamily`. -/
@[simp]
theorem mem_lipschitzFamily_iff [PseudoMetricSpace 𝒳] {π_b : 𝒳 → ℝ} {P₀ P : Measure (𝒳 × ℝ)}
    {L : ℝ} :
    P ∈ lipschitzFamily π_b P₀ L ↔
      IsProbabilityMeasure P ∧ IsConsistentWith π_b P P₀ ∧
        ∃ μ : 𝒳 → ℝ, LipschitzWith L.toNNReal μ ∧ HasCondMean P μ := by rfl

/-- Monotone conditional-mean family $\mathcal{P}_{\prec}^{\mathrm{mono}}$
(`contents/estimator.tex:244`). -/
def monoFamily (π_b : 𝒳 → ℝ) (P₀ : Measure (𝒳 × ℝ)) (r : 𝒳 → 𝒳 → Prop) :
    Set (Measure (𝒳 × ℝ)) :=
  {P | IsProbabilityMeasure P ∧ IsConsistentWith π_b P P₀ ∧
    ∃ μ : 𝒳 → ℝ, (∀ x₁ x₂, r x₁ x₂ → μ x₁ ≤ μ x₂) ∧ HasCondMean P μ}

/-- Membership characterization for `monoFamily`. -/
@[simp]
theorem mem_monoFamily_iff {π_b : 𝒳 → ℝ} {P₀ P : Measure (𝒳 × ℝ)} {r : 𝒳 → 𝒳 → Prop} :
    P ∈ monoFamily π_b P₀ r ↔
      IsProbabilityMeasure P ∧ IsConsistentWith π_b P P₀ ∧
        ∃ μ : 𝒳 → ℝ, (∀ x₁ x₂, r x₁ x₂ → μ x₁ ≤ μ x₂) ∧ HasCondMean P μ := by rfl

/-- Combined Lipschitz and bounded-outcome family
$\mathcal{P}_L^{\mathrm{Lip}} \cap \mathcal{P}_{\ell, u}^{\mathrm{bdd}}$. -/
def lipBoundedFamily [PseudoMetricSpace 𝒳] (π_b : 𝒳 → ℝ) (P₀ : Measure (𝒳 × ℝ))
    (L l u : ℝ) : Set (Measure (𝒳 × ℝ)) :=
  lipschitzFamily π_b P₀ L ∩ boundedFamily π_b P₀ l u

/-- Membership characterization for `lipBoundedFamily`. -/
@[simp]
theorem mem_lipBoundedFamily_iff [PseudoMetricSpace 𝒳] {π_b : 𝒳 → ℝ} {P₀ P : Measure (𝒳 × ℝ)}
    {L l u : ℝ} :
    P ∈ lipBoundedFamily π_b P₀ L l u ↔
      P ∈ lipschitzFamily π_b P₀ L ∧ P ∈ boundedFamily π_b P₀ l u := by rfl

end FamiliesAndAssumptions

section SmoothnessAndConsistency

variable {𝒳 : Type*}

/-- Assumption 1 (`ass:lipschitz`): $\hat{\mu}$ is $L$-Lipschitz on observed overlap points
(`contents/estimator.tex:142-148`). -/
def SatisfiesOverlapLipschitz [PseudoMetricSpace 𝒳] (π_b μ_hat : 𝒳 → ℝ) (L : ℝ)
    {n : ℕ} (X : Fin n → 𝒳) : Prop :=
  ∀ i j : Fin n, 0 < π_b (X i) → 0 < π_b (X j) → |μ_hat (X i) - μ_hat (X j)| ≤ L * dist (X i) (X j)

/-- Equivalence characterization for `SatisfiesOverlapLipschitz`. -/
@[simp]
theorem satisfiesOverlapLipschitz_iff [PseudoMetricSpace 𝒳] {π_b μ_hat : 𝒳 → ℝ} {L : ℝ}
    {n : ℕ} {X : Fin n → 𝒳} :
    SatisfiesOverlapLipschitz π_b μ_hat L X ↔
      ∀ i j : Fin n, 0 < π_b (X i) → 0 < π_b (X j) →
        |μ_hat (X i) - μ_hat (X j)| ≤ L * dist (X i) (X j) := by rfl

/-- Assumption 2 (`ass:consistency`): uniform convergence in probability of $\hat{\mu}$ to
$\mu_{P_0}$ on the overlap region $\{x : \pi_b(x) > 0\}$ (`contents/estimator.tex:150-156`),
expressed via the supremum-violation event so totalized `iSup` bounds are unnecessary. -/
def SatisfiesOverlapConsistency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (π_b μ₀ : 𝒳 → ℝ) (μ_hat : ℕ → Ω → 𝒳 → ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ∃ x ∈ overlapSet π_b, ε ≤ |μ_hat n ω x - μ₀ x|})
    atTop (𝓝 0)

/-- Definitional unfolding of `SatisfiesOverlapConsistency`. -/
theorem satisfiesOverlapConsistency_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (π_b μ₀ : 𝒳 → ℝ) (μ_hat : ℕ → Ω → 𝒳 → ℝ) :
    SatisfiesOverlapConsistency P π_b μ₀ μ_hat =
      ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ∃ x ∈ overlapSet π_b, ε ≤ |μ_hat n ω x - μ₀ x|})
        atTop (𝓝 0) := by rfl

end SmoothnessAndConsistency

section DensityAssumption

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Literal statement of Assumption 3 (`ass:density`, `contents/estimator.tex:160-163`),
which in branch (b) omits `0 < π_b y` inside the probability. -/
def SatisfiesDensityAssumpLiteral [PseudoMetricSpace 𝒳] (P_X : Measure 𝒳) (π_b : 𝒳 → ℝ) :
    Prop :=
  ∀ x : 𝒳, 0 < π_b x →
    0 < P_X {x} ∨ ∀ ε > 0, ∃ δ > 0, δ < P_X.real {y | dist y x ≤ ε}

/-- Definitional unfolding of `SatisfiesDensityAssumpLiteral`. -/
theorem satisfiesDensityAssumpLiteral_def [PseudoMetricSpace 𝒳] (P_X : Measure 𝒳)
    (π_b : 𝒳 → ℝ) :
    SatisfiesDensityAssumpLiteral P_X π_b =
      ∀ x : 𝒳, 0 < π_b x →
        0 < P_X {x} ∨ ∀ ε > 0, ∃ δ > 0, δ < P_X.real {y | dist y x ≤ ε} := by rfl

/-- Repaired Assumption 3 (`SatisfiesOverlapDensity`): for every $x$ with $\pi_b(x) > 0$, either
$P_{0,X}$ has an atom at $x$ or every ball $B(x, \epsilon)$ intersects the overlap region in
strictly positive probability (`contents/estimator.tex:160-164`). -/
def SatisfiesOverlapDensity [PseudoMetricSpace 𝒳] (P_X : Measure 𝒳) (π_b : 𝒳 → ℝ) : Prop :=
  ∀ x : 𝒳, 0 < π_b x →
    0 < P_X {x} ∨ ∀ ε > 0, ∃ δ > 0, δ < P_X.real {y | dist y x ≤ ε ∧ 0 < π_b y}

/-- Definitional unfolding of `SatisfiesOverlapDensity`. -/
theorem satisfiesOverlapDensity_def [PseudoMetricSpace 𝒳] (P_X : Measure 𝒳) (π_b : 𝒳 → ℝ) :
    SatisfiesOverlapDensity P_X π_b =
      ∀ x : 𝒳, 0 < π_b x →
        0 < P_X {x} ∨ ∀ ε > 0, ∃ δ > 0, δ < P_X.real {y | dist y x ≤ ε ∧ 0 < π_b y} := by rfl

/-- Repaired overlap density implies the literal Assumption 3 statement. -/
theorem SatisfiesOverlapDensity.to_literal [PseudoMetricSpace 𝒳] {P_X : Measure 𝒳}
    [IsFiniteMeasure P_X] {π_b : 𝒳 → ℝ} (h : SatisfiesOverlapDensity P_X π_b) :
    SatisfiesDensityAssumpLiteral P_X π_b := by
  intro x hx
  rcases h x hx with hatom | hball
  · exact Or.inl hatom
  · right; intro ε hε
    rcases hball ε hε with ⟨δ, hδ_pos, hδ⟩
    refine ⟨δ, hδ_pos, hδ.trans_le (measureReal_mono fun y hy ↦ hy.1)⟩

/-- Under `SatisfiesOverlapDensity`, any two continuous conditional-mean versions $\mu_P$ and
$\mu_{P_0}$ of consistent distributions $P, P_0$ agree identically on every point of
`overlapSet π_b`. -/
theorem eqOn_overlap_of_isConsistentWith [PseudoMetricSpace 𝒳] [BorelSpace 𝒳]
    {π_b : 𝒳 → ℝ} {P P₀ : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    (hπb : Measurable π_b) (hcons : IsConsistentWith π_b P P₀)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    {μ_P μ₀ : 𝒳 → ℝ} (hμP : HasCondMean P μ_P) (hμ₀ : HasCondMean P₀ μ₀)
    (hcontP : ContinuousOn μ_P (overlapSet π_b)) (hcont₀ : ContinuousOn μ₀ (overlapSet π_b)) :
    Set.EqOn μ_P μ₀ (overlapSet π_b) := by
  intro x hx
  by_contra hne
  have hdiff_pos : 0 < |μ_P x - μ₀ x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hcont_diff : ContinuousOn (fun y ↦ |μ_P y - μ₀ y|) (overlapSet π_b) :=
    (hcontP.sub hcont₀).abs
  have hmem : {y ∈ overlapSet π_b | |μ_P x - μ₀ x| / 2 < |μ_P y - μ₀ y|} ∈
      nhdsWithin x (overlapSet π_b) :=
    inter_mem self_mem_nhdsWithin
      ((hcont_diff.continuousWithinAt hx).preimage_mem_nhdsWithin
        (isOpen_Ioi.mem_nhds (half_lt_self hdiff_pos)))
  rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨ε, hε_pos, hsub⟩
  let S : Set 𝒳 := {y ∈ overlapSet π_b | dist y x ≤ ε / 2}
  have hS_meas : MeasurableSet S :=
    (measurableSet_overlapSet hπb).inter
      (measurableSet_le (continuous_id.dist continuous_const).measurable measurable_const)
  have hS_sub : S ⊆ {y ∈ overlapSet π_b | |μ_P x - μ₀ x| / 2 < |μ_P y - μ₀ y|} := by
    intro y hy
    exact hsub ⟨by simpa [Metric.mem_ball] using hy.2.trans_lt (half_lt_self hε_pos), hy.1⟩
  have hS_pos : 0 < (P₀.map Prod.fst) S := by
    rcases hdens x hx with hatom | hball
    · refine hatom.trans_le (measure_mono ?_)
      rintro y rfl
      exact ⟨hx, by simpa using (half_pos hε_pos).le⟩
    · rcases hball (ε / 2) (half_pos hε_pos) with ⟨δ, hδ_pos, hδ⟩
      have hreal : 0 < (P₀.map Prod.fst).real S :=
        hδ_pos.trans (hδ.trans_le (measureReal_mono fun y hy ↦ ⟨hy.2, hy.1⟩))
      exact (ENNReal.toReal_pos_iff.mp hreal).1
  have hS_prod_pos : 0 < P₀ (S ×ˢ Set.univ) := by
    have hpre : Prod.fst ⁻¹' S = S ×ˢ (Set.univ : Set ℝ) := by ext z; simp
    rwa [Measure.map_apply measurable_fst hS_meas, hpre] at hS_pos
  let S_pos := {y ∈ S | μ₀ y < μ_P y}
  let S_neg := {y ∈ S | μ_P y < μ₀ y}
  have hS_union : S ⊆ S_pos ∪ S_neg := by
    intro y hy
    have hgt : 0 < |μ_P y - μ₀ y| := by
      have := (hS_sub hy).2
      linarith
    rcases lt_trichotomy (μ_P y) (μ₀ y) with hlt | heq | hgt'
    · exact Or.inr ⟨hy, hlt⟩
    · exfalso; simp [heq] at hgt
    · exact Or.inl ⟨hy, hgt'⟩
  have hSpos_meas : MeasurableSet S_pos :=
    hS_meas.inter (measurableSet_lt hμ₀.1 hμP.1)
  have hSneg_meas : MeasurableSet S_neg :=
    hS_meas.inter (measurableSet_lt hμP.1 hμ₀.1)
  have hmeas_union :=
    (measure_mono (μ := P₀.map Prod.fst) hS_union).trans (measure_union_le S_pos S_neg)
  have hone_pos : 0 < (P₀.map Prod.fst) S_pos ∨ 0 < (P₀.map Prod.fst) S_neg := by
    by_contra hnone
    push Not at hnone
    have h0 : (P₀.map Prod.fst) S_pos = 0 := nonpos_iff_eq_zero.mp hnone.1
    have h1 : (P₀.map Prod.fst) S_neg = 0 := nonpos_iff_eq_zero.mp hnone.2
    rw [h0, h1, add_zero] at hmeas_union
    exact absurd (hS_pos.trans_le hmeas_union) (lt_irrefl _)
  have hint_eq : ∀ {T : Set 𝒳}, MeasurableSet T → T ⊆ overlapSet π_b →
      ∫ z in T ×ˢ (Set.univ : Set ℝ), μ_P z.1 ∂P₀ =
        ∫ z in T ×ˢ (Set.univ : Set ℝ), μ₀ z.1 ∂P₀ := by
    intro T hT hTsub
    have hT_prod : MeasurableSet (T ×ˢ (Set.univ : Set ℝ)) := hT.prod MeasurableSet.univ
    have hT_cov : MeasurableSet[covarSigma 𝒳] (T ×ˢ (Set.univ : Set ℝ)) :=
      ⟨T, hT, by ext z; simp⟩
    have hT_sub_ov : T ×ˢ (Set.univ : Set ℝ) ⊆ overlapSet π_b ×ˢ (Set.univ : Set ℝ) :=
      prod_mono_left hTsub
    have hP_restrict : P.restrict (T ×ˢ (Set.univ : Set ℝ)) =
        P₀.restrict (T ×ˢ (Set.univ : Set ℝ)) := by
      rw [← Measure.restrict_restrict_of_subset hT_sub_ov, hcons.1,
        Measure.restrict_restrict_of_subset hT_sub_ov]
    have h1 : ∫ z in T ×ˢ (Set.univ : Set ℝ), μ_P z.1 ∂P₀ =
        ∫ z in T ×ˢ (Set.univ : Set ℝ), μ_P z.1 ∂P := by
      rw [hP_restrict]
    have h2 : ∫ z in T ×ˢ (Set.univ : Set ℝ), μ_P z.1 ∂P =
        ∫ z in T ×ˢ (Set.univ : Set ℝ), z.2 ∂P := by
      rw [setIntegral_congr_ae hT_prod (hμP.2.2.mono fun z hz _ ↦ hz.symm),
        setIntegral_condExp covarSigma_le hμP.2.1 hT_cov]
    have h3 : ∫ z in T ×ˢ (Set.univ : Set ℝ), z.2 ∂P =
        ∫ z in T ×ˢ (Set.univ : Set ℝ), z.2 ∂P₀ := by
      rw [hP_restrict]
    have h4 : ∫ z in T ×ˢ (Set.univ : Set ℝ), z.2 ∂P₀ =
        ∫ z in T ×ˢ (Set.univ : Set ℝ), μ₀ z.1 ∂P₀ := by
      rw [← setIntegral_condExp covarSigma_le hμ₀.2.1 hT_cov,
        setIntegral_congr_ae hT_prod (hμ₀.2.2.mono fun z hz _ ↦ hz)]
    exact h1.trans (h2.trans (h3.trans h4))
  rcases hone_pos with hpos_S | hneg_S
  · have hsub_ov : S_pos ⊆ overlapSet π_b := fun y hy ↦ hy.1.1
    have hgt : ∫ z in S_pos ×ˢ (Set.univ : Set ℝ), (μ_P z.1 - μ₀ z.1) ∂P₀ > 0 := by
      have hP₀_prod : 0 < P₀ (S_pos ×ˢ (Set.univ : Set ℝ)) := by
        have hpre : Prod.fst ⁻¹' S_pos = S_pos ×ˢ (Set.univ : Set ℝ) := by ext z; simp
        rwa [Measure.map_apply measurable_fst hSpos_meas, hpre] at hpos_S
      have hint_diff : IntegrableOn (fun z : 𝒳 × ℝ ↦ μ_P z.1 - μ₀ z.1) (S_pos ×ˢ Set.univ) P₀ := by
        have hP₀P : P.restrict (S_pos ×ˢ Set.univ) = P₀.restrict (S_pos ×ˢ Set.univ) := by
          rw [← Measure.restrict_restrict_of_subset (prod_mono_left hsub_ov), hcons.1,
            Measure.restrict_restrict_of_subset (prod_mono_left hsub_ov)]
        have hceP : IntegrableOn (fun z : 𝒳 × ℝ ↦ μ_P z.1) (S_pos ×ˢ Set.univ) P :=
          (integrable_condExp.congr hμP.2.2).integrableOn
        have hceP₀ : IntegrableOn (fun z : 𝒳 × ℝ ↦ μ_P z.1) (S_pos ×ˢ Set.univ) P₀ := by
          change Integrable _ (P₀.restrict _)
          rwa [← hP₀P]
        have hce0 : IntegrableOn (fun z : 𝒳 × ℝ ↦ μ₀ z.1) (S_pos ×ˢ Set.univ) P₀ :=
          (integrable_condExp.congr hμ₀.2.2).integrableOn
        exact hceP₀.sub hce0
      refine setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_diff |>.mpr ?_
      · exact ae_restrict_of_forall_mem (hSpos_meas.prod MeasurableSet.univ)
          fun z hz ↦ sub_nonneg.mpr hz.1.2.le
      · have hsupp : (Function.support fun z : 𝒳 × ℝ ↦ μ_P z.1 - μ₀ z.1) ∩
            (S_pos ×ˢ (Set.univ : Set ℝ)) = S_pos ×ˢ (Set.univ : Set ℝ) := by
          ext z
          simp only [mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero, mem_prod, mem_univ,
            and_true]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.ne', h⟩⟩
        rw [hsupp]
        exact hP₀_prod
    have hP₀P : P.restrict (S_pos ×ˢ Set.univ) = P₀.restrict (S_pos ×ˢ Set.univ) := by
      rw [← Measure.restrict_restrict_of_subset (prod_mono_left hsub_ov), hcons.1,
        Measure.restrict_restrict_of_subset (prod_mono_left hsub_ov)]
    have hceP₀ : IntegrableOn (fun z : 𝒳 × ℝ ↦ μ_P z.1) (S_pos ×ˢ Set.univ) P₀ := by
      change Integrable _ (P₀.restrict _)
      rw [← hP₀P]
      exact (integrable_condExp.congr hμP.2.2).integrableOn
    have hce0 : IntegrableOn (fun z : 𝒳 × ℝ ↦ μ₀ z.1) (S_pos ×ˢ Set.univ) P₀ :=
      (integrable_condExp.congr hμ₀.2.2).integrableOn
    rw [integral_sub hceP₀ hce0, hint_eq hSpos_meas hsub_ov, sub_self] at hgt
    exact lt_irrefl 0 hgt
  · have hsub_ov : S_neg ⊆ overlapSet π_b := fun y hy ↦ hy.1.1
    have hgt : ∫ z in S_neg ×ˢ (Set.univ : Set ℝ), (μ₀ z.1 - μ_P z.1) ∂P₀ > 0 := by
      have hP₀_prod : 0 < P₀ (S_neg ×ˢ (Set.univ : Set ℝ)) := by
        have hpre : Prod.fst ⁻¹' S_neg = S_neg ×ˢ (Set.univ : Set ℝ) := by ext z; simp
        rwa [Measure.map_apply measurable_fst hSneg_meas, hpre] at hneg_S
      have hP₀P : P.restrict (S_neg ×ˢ Set.univ) = P₀.restrict (S_neg ×ˢ Set.univ) := by
        rw [← Measure.restrict_restrict_of_subset (prod_mono_left hsub_ov), hcons.1,
          Measure.restrict_restrict_of_subset (prod_mono_left hsub_ov)]
      have hceP₀ : IntegrableOn (fun z : 𝒳 × ℝ ↦ μ_P z.1) (S_neg ×ˢ Set.univ) P₀ := by
        change Integrable _ (P₀.restrict _)
        rw [← hP₀P]
        exact (integrable_condExp.congr hμP.2.2).integrableOn
      have hce0 : IntegrableOn (fun z : 𝒳 × ℝ ↦ μ₀ z.1) (S_neg ×ˢ Set.univ) P₀ :=
        (integrable_condExp.congr hμ₀.2.2).integrableOn
      have hint_diff : IntegrableOn (fun z : 𝒳 × ℝ ↦ μ₀ z.1 - μ_P z.1) (S_neg ×ˢ Set.univ) P₀ :=
        hce0.sub hceP₀
      refine setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_diff |>.mpr ?_
      · exact ae_restrict_of_forall_mem (hSneg_meas.prod MeasurableSet.univ)
          fun z hz ↦ sub_nonneg.mpr hz.1.2.le
      · have hsupp : (Function.support fun z : 𝒳 × ℝ ↦ μ₀ z.1 - μ_P z.1) ∩
            (S_neg ×ˢ (Set.univ : Set ℝ)) = S_neg ×ˢ (Set.univ : Set ℝ) := by
          ext z
          simp only [mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero, mem_prod, mem_univ,
            and_true]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.ne', h⟩⟩
        rw [hsupp]
        exact hP₀_prod
    have hP₀P : P.restrict (S_neg ×ˢ Set.univ) = P₀.restrict (S_neg ×ˢ Set.univ) := by
      rw [← Measure.restrict_restrict_of_subset (prod_mono_left hsub_ov), hcons.1,
        Measure.restrict_restrict_of_subset (prod_mono_left hsub_ov)]
    have hceP₀ : IntegrableOn (fun z : 𝒳 × ℝ ↦ μ_P z.1) (S_neg ×ˢ Set.univ) P₀ := by
      change Integrable _ (P₀.restrict _)
      rw [← hP₀P]
      exact (integrable_condExp.congr hμP.2.2).integrableOn
    have hce0 : IntegrableOn (fun z : 𝒳 × ℝ ↦ μ₀ z.1) (S_neg ×ˢ Set.univ) P₀ :=
      (integrable_condExp.congr hμ₀.2.2).integrableOn
    rw [integral_sub hce0 hceP₀, hint_eq hSneg_meas hsub_ov, sub_self] at hgt
    exact lt_irrefl 0 hgt

end DensityAssumption

end

end Papers.arxiv_2305_11812
