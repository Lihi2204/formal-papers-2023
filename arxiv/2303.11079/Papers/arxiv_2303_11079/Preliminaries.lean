module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Audun Botterud,
"Differentially Private Algorithms for Synthetic Power System Datasets",
arXiv:2303.11079 (v1), https://arxiv.org/abs/2303.11079.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import PaperLib.InformationTheory.DifferentialPrivacy.ReportNoisyMax

/-!
# Preliminaries on Differential Privacy for $\alpha$-Adjacent Datasets

This module formalizes Section II of Dvorkin and Botterud
(`arXiv:2303.11079v1`), specializing the measure-theoretic and discrete differential privacy
infrastructure of `PaperLib.InformationTheory.DifferentialPrivacy` to real-vector datasets
$y, y' : \iota \to \mathbb{R}$ under single-coordinate $\alpha$-adjacency:

1. **$\alpha$-adjacency on real-vector datasets**: single-coordinate perturbation relation
   $y \sim_\alpha y'$ (`AlphaAdjacent`), symmetry, reflexivity, coordinate-update and
   basis-perturbation constructors, single-coordinate decomposition
   $y - y' = \mathrm{Pi.single}\,i\,d$ with $|d| \le \alpha$, coordinatewise and $\ell_1$-norm
   bounds, and positive/negative witnesses on `Fin 2 → ℝ`.
2. **Domain-restricted and global $\varepsilon$-differential privacy**: measure-theoretic
   $\varepsilon$-differential privacy on a dataset domain $D \subseteq (\iota \to \mathbb{R})$
   (`IsAlphaDPOn`) and globally (`IsAlphaDP`), multiplicative and guarded ratio event bounds
   $\mathbb{P}[\tilde{Q}(y) \in E] / \mathbb{P}[\tilde{Q}(y') \in E] \le e^\varepsilon$
   (under $0 < \mathbb{P}[\tilde{Q}(y') \in E]$), monotonicity, constant-measure privacy, and the
   equivalence bridge to discrete `InformationTheory.IsPureDP`.
3. **Sequential composition and post-processing immunity**: measurable deterministic and
   randomized post-processing (`IsAlphaDPOn.map`, `IsAlphaDPOn.bind_const`, `IsAlphaDP.map`,
   `IsAlphaDP.bind_const`), independent product composition (`IsAlphaDPOn.prod`, `IsAlphaDPOn.pi`,
   `IsAlphaDP.prod`, `IsAlphaDP.pi`), and adaptive sequential composition via `Measure.bind`
   (`IsAlphaDPOn.bind`, `IsAlphaDP.bind`).
4. **Query sensitivity and the Laplace mechanism**: $\ell_1$ vector and scalar sensitivity under
   $\alpha$-adjacency (`HasAlphaL1Sensitivity`, `HasAlphaScalarSensitivity`), the vector,
   additive-noise, scalar, and identity Laplace mechanisms (`isAlphaDP_laplacePiMeasure`,
   `laplaceAddNoiseMeasure`, `isAlphaDP_laplaceAddNoiseMeasure`, `isAlphaDP_laplaceMeasure`,
   `isAlphaDP_laplaceId`, and domain-restricted variants).
5. **The Exponential and Report-Noisy-Max mechanisms**: measure-valued McSherry--Talwar
   exponential mechanism (`expMechanismMeasure`, `isAlphaDP_expMechanismMeasure`,
   `isAlphaDPOn_expMechanismMeasure`) and Laplace Report-Noisy-Max under $\alpha$-adjacency
   (`isAlphaDPOn_reportNoisyMaxMeasure_of_scale`, `isAlphaDPOn_reportNoisyMaxMeasure`,
   `isAlphaDP_reportNoisyMaxMeasure`).

## Source correspondence

From `main.tex`, Section II (`\label{sec:preliminaries}`,
lines 180--224):

- Definition 1 (`\label{def:adjacency}`, line 184): `AlphaAdjacent` and its structural lemmas.
- Definition 2 (lines 189--194, Eq. (1)): `IsAlphaDPOn`, `IsAlphaDP`, `measureReal_le_exp_mul`,
  `div_measureReal_le_exp`, and `isAlphaDP_toMeasure_iff_isPureDP`.
- Theorem 1 (`\label{th:SC}`, line 198): `IsAlphaDPOn.prod`, `IsAlphaDPOn.pi`, `IsAlphaDPOn.bind`,
  `IsAlphaDP.prod`, `IsAlphaDP.pi`, `IsAlphaDP.bind`.
- Theorem 2 (`\label{th:PP}`, line 201): `IsAlphaDPOn.map`, `IsAlphaDPOn.bind_const`,
  `IsAlphaDP.map`, `IsAlphaDP.bind_const`.
- Theorem 3 (`\label{th:LM}`, lines 206--212): `HasAlphaL1Sensitivity`,
  `HasAlphaScalarSensitivity`, `isAlphaDP_laplacePiMeasure`, `laplaceAddNoiseMeasure`,
  `isAlphaDP_laplaceAddNoiseMeasure`, `isAlphaDP_laplaceMeasure`, `isAlphaDP_laplaceId`.
- Theorem 4 (`\label{th:EM}`, lines 218--219) and Report-Noisy-Max (line 221):
  `expMechanismMeasure`, `isAlphaDP_expMechanismMeasure`, `isAlphaDPOn_expMechanismMeasure`,
  `isAlphaDPOn_reportNoisyMaxMeasure`, `isAlphaDPOn_reportNoisyMaxMeasure_of_scale`.
-/

public section

namespace Papers.arxiv_2303_11079

open InformationTheory MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### $\alpha$-Adjacency on real-vector datasets -/

section AlphaAdjacency

variable {ι : Type*}

/-- Two real vectors $y, y' : \iota \to \mathbb{R}$ are $\alpha$-adjacent, written
$y \sim_\alpha y'$, if $\alpha > 0$ and there exists a coordinate $i \in \iota$ such that
$y_j = y'_j$ for all $j \ne i$ and $|y_i - y'_i| \le \alpha$. -/
def AlphaAdjacent (α : ℝ) (y y' : ι → ℝ) : Prop :=
  0 < α ∧ ∃ i : ι, (∀ j : ι, j ≠ i → y j = y' j) ∧ |y i - y' i| ≤ α

/-- Unfolding formula for `AlphaAdjacent`. -/
lemma alphaAdjacent_def (α : ℝ) (y y' : ι → ℝ) :
    AlphaAdjacent α y y' =
      (0 < α ∧ ∃ i : ι, (∀ j : ι, j ≠ i → y j = y' j) ∧ |y i - y' i| ≤ α) := by rfl

/-- Characterization of `AlphaAdjacent`. -/
@[simp, grind =]
lemma alphaAdjacent_iff {α : ℝ} {y y' : ι → ℝ} :
    AlphaAdjacent α y y' ↔
      0 < α ∧ ∃ i : ι, (∀ j : ι, j ≠ i → y j = y' j) ∧ |y i - y' i| ≤ α := Iff.rfl

/-- Positivity projection $\alpha > 0$ from `AlphaAdjacent`. -/
lemma AlphaAdjacent.alpha_pos {α : ℝ} {y y' : ι → ℝ} (h : AlphaAdjacent α y y') : 0 < α := h.1

/-- Symmetry of $\alpha$-adjacency: $y \sim_\alpha y'$ implies $y' \sim_\alpha y$. -/
lemma AlphaAdjacent.symm {α : ℝ} {y y' : ι → ℝ} (h : AlphaAdjacent α y y') :
    AlphaAdjacent α y' y := by
  rcases h with ⟨hα, i, hEq, hBound⟩
  refine ⟨hα, i, fun j hj ↦ (hEq j hj).symm, ?_⟩
  rwa [abs_sub_comm]

/-- Symmetry equivalence for $\alpha$-adjacency:
$y \sim_\alpha y' \leftrightarrow y' \sim_\alpha y$. -/
lemma alphaAdjacent_comm (α : ℝ) (y y' : ι → ℝ) :
    AlphaAdjacent α y y' ↔ AlphaAdjacent α y' y :=
  ⟨AlphaAdjacent.symm, AlphaAdjacent.symm⟩

/-- On a nonempty index type $\iota$ with $\alpha > 0$, every vector $y : \iota \to \mathbb{R}$ is
$\alpha$-adjacent to itself. -/
lemma alphaAdjacent_refl [Nonempty ι] {α : ℝ} (hα : 0 < α) (y : ι → ℝ) :
    AlphaAdjacent α y y := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨hα, i, fun _ _ ↦ rfl, by simp [hα.le]⟩

/-- Updating coordinate $i$ of $y : \iota \to \mathbb{R}$ to $v$ with $|v - y_i| \le \alpha$ and
$\alpha > 0$ yields an $\alpha$-adjacent vector. -/
lemma alphaAdjacent_update [DecidableEq ι] {α : ℝ} (hα : 0 < α) (y : ι → ℝ) (i : ι) {v : ℝ}
    (hv : |v - y i| ≤ α) :
    AlphaAdjacent α y (Function.update y i v) := by
  refine ⟨hα, i, fun j hj ↦ (Function.update_of_ne hj v y).symm, ?_⟩
  rw [Function.update_self, abs_sub_comm]
  exact hv

/-- Subtracting a single-coordinate perturbation $\mathrm{Pi.single}\,i\,\delta$ with
$|\delta| \le \alpha$ and $\alpha > 0$ yields an $\alpha$-adjacent vector. -/
lemma alphaAdjacent_sub_single [DecidableEq ι] {α : ℝ} (hα : 0 < α) (y : ι → ℝ) (i : ι) {δ : ℝ}
    (hδ : |δ| ≤ α) :
    AlphaAdjacent α y (y - Pi.single i δ) := by
  refine ⟨hα, i, fun j hj ↦ ?_, ?_⟩
  · simp [Pi.single_eq_of_ne hj]
  · simpa using hδ

/-- Adding a single-coordinate perturbation $\mathrm{Pi.single}\,i\,\delta$ with
$|\delta| \le \alpha$ and $\alpha > 0$ yields an $\alpha$-adjacent vector. -/
lemma alphaAdjacent_add_single [DecidableEq ι] {α : ℝ} (hα : 0 < α) (y : ι → ℝ) (i : ι) {δ : ℝ}
    (hδ : |δ| ≤ α) :
    AlphaAdjacent α y (y + Pi.single i δ) := by
  refine ⟨hα, i, fun j hj ↦ ?_, ?_⟩
  · simp [Pi.single_eq_of_ne hj]
  · simpa using hδ

/-- If $y \sim_\alpha y'$, then the difference $y - y'$ is supported on a single coordinate $i$
as $\mathrm{Pi.single}\,i\,d$ with $|d| \le \alpha$. -/
lemma AlphaAdjacent.exists_sub_eq_single [DecidableEq ι] {α : ℝ} {y y' : ι → ℝ}
    (h : AlphaAdjacent α y y') :
    ∃ i : ι, ∃ d : ℝ, |d| ≤ α ∧ y - y' = Pi.single i d := by
  rcases h with ⟨_, i, hEq, hBound⟩
  refine ⟨i, y i - y' i, hBound, ?_⟩
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Pi.single_eq_of_ne hj, sub_eq_zero.mpr (hEq j hj)]

/-- If $y \sim_\alpha y'$, then every coordinate difference satisfies $|y_j - y'_j| \le \alpha$. -/
lemma AlphaAdjacent.abs_sub_le {α : ℝ} {y y' : ι → ℝ} (h : AlphaAdjacent α y y') (j : ι) :
    |y j - y' j| ≤ α := by
  rcases h with ⟨hα, i, hEq, hBound⟩
  by_cases hj : j = i
  · subst hj
    exact hBound
  · rw [hEq j hj, sub_self, abs_zero]
    exact hα.le

/-- If $y \sim_\alpha y'$ on a finite index type $\iota$, then the $\ell_1$ distance satisfies
$\sum_{j \in \iota} |y_j - y'_j| \le \alpha$. -/
lemma AlphaAdjacent.sum_abs_sub_le [Fintype ι] {α : ℝ} {y y' : ι → ℝ}
    (h : AlphaAdjacent α y y') :
    ∑ j : ι, |y j - y' j| ≤ α := by
  rcases h with ⟨_, i, hEq, hBound⟩
  rw [Finset.sum_eq_single i]
  · exact hBound
  · intro j _ hj
    rw [hEq j hj, sub_self, abs_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Positive witness: for every $\alpha > 0$, there exist distinct vectors
$y, y' : \mathrm{Fin}\,2 \to \mathbb{R}$ that are $\alpha$-adjacent. -/
lemma exists_alphaAdjacent_fin_two {α : ℝ} (hα : 0 < α) :
    ∃ y y' : Fin 2 → ℝ, y ≠ y' ∧ AlphaAdjacent α y y' := by
  let y : Fin 2 → ℝ := 0
  let y' : Fin 2 → ℝ := Pi.single 0 α
  refine ⟨y, y', ?_, ?_⟩
  · intro hEq
    have h0 : y 0 = y' 0 := congr_fun hEq 0
    simp [y, y', hα.ne] at h0
  · have h := alphaAdjacent_add_single hα y 0 (δ := α) (by rw [abs_of_pos hα])
    rwa [zero_add] at h

/-- Negative witness: two vectors differing in at least two distinct coordinates $i_1 \ne i_2$ are
never $\alpha$-adjacent for any $\alpha \in \mathbb{R}$. -/
lemma not_alphaAdjacent_of_two_coords_ne {α : ℝ} {y y' : ι → ℝ} {i₁ i₂ : ι}
    (hne : i₁ ≠ i₂) (h₁ : y i₁ ≠ y' i₁) (h₂ : y i₂ ≠ y' i₂) :
    ¬ AlphaAdjacent α y y' := by
  rintro ⟨_, i, hEq, _⟩
  by_cases hi₁ : i₁ = i
  · subst hi₁
    exact h₂ (hEq i₂ hne.symm)
  · exact h₁ (hEq i₁ hi₁)

end AlphaAdjacency

/-! ### Domain-restricted and global $\varepsilon$-differential privacy -/

section AlphaDifferentialPrivacy

variable {ι R : Type*} [MeasurableSpace R]

/-- A randomized query $Q : (\iota \to \mathbb{R}) \to \mathrm{Measure}\,R$ is
$\varepsilon$-differentially private on a dataset domain $D \subseteq (\iota \to \mathbb{R})$
under $\alpha$-adjacency if for all $y, y' \in D$ with $y \sim_\alpha y'$, the output laws $Q(y)$
and $Q(y')$ are $(\varepsilon, 0)$-indistinguishable. -/
def IsAlphaDPOn (D : Set (ι → ℝ)) (α ε : ℝ) (Q : (ι → ℝ) → Measure R) : Prop :=
  ∀ ⦃y y' : ι → ℝ⦄, y ∈ D → y' ∈ D → AlphaAdjacent α y y' →
    IsApproxIndistinguishable ε 0 (Q y) (Q y')

/-- Unfolding formula for `IsAlphaDPOn`. -/
lemma isAlphaDPOn_def (D : Set (ι → ℝ)) (α ε : ℝ) (Q : (ι → ℝ) → Measure R) :
    IsAlphaDPOn D α ε Q =
      (∀ ⦃y y' : ι → ℝ⦄, y ∈ D → y' ∈ D → AlphaAdjacent α y y' →
        IsApproxIndistinguishable ε 0 (Q y) (Q y')) := by rfl

/-- Characterization of `IsAlphaDPOn`. -/
@[simp, grind =]
lemma isAlphaDPOn_iff {D : Set (ι → ℝ)} {α ε : ℝ} {Q : (ι → ℝ) → Measure R} :
    IsAlphaDPOn D α ε Q ↔
      ∀ ⦃y y' : ι → ℝ⦄, y ∈ D → y' ∈ D → AlphaAdjacent α y y' →
        IsApproxIndistinguishable ε 0 (Q y) (Q y') := Iff.rfl

/-- Extraction of $(\varepsilon, 0)$-indistinguishability from `IsAlphaDPOn`. -/
lemma IsAlphaDPOn.isApproxIndistinguishable {D : Set (ι → ℝ)} {α ε : ℝ}
    {Q : (ι → ℝ) → Measure R} (hQ : IsAlphaDPOn D α ε Q) {y y' : ι → ℝ}
    (hy : y ∈ D) (hy' : y' ∈ D) (hAdj : AlphaAdjacent α y y') :
    IsApproxIndistinguishable ε 0 (Q y) (Q y') :=
  hQ hy hy' hAdj

/-- Multiplicative event probability bound for `IsAlphaDPOn`. -/
theorem IsAlphaDPOn.measureReal_le_exp_mul {D : Set (ι → ℝ)} {α ε : ℝ}
    {Q : (ι → ℝ) → Measure R} (hQ : IsAlphaDPOn D α ε Q) {y y' : ι → ℝ}
    (hy : y ∈ D) (hy' : y' ∈ D) (hAdj : AlphaAdjacent α y y')
    {E : Set R} (hE : MeasurableSet E) :
    (Q y).real E ≤ Real.exp ε * (Q y').real E := by
  simpa using ((hQ hy hy' hAdj).approxIndistinguishableReal hE).1

/-- Guarded ratio event probability bound for `IsAlphaDPOn`: whenever
$0 < (Q(y')).\mathrm{real}(E)$,
$(Q(y)).\mathrm{real}(E) / (Q(y')).\mathrm{real}(E) \le e^\varepsilon$. -/
theorem IsAlphaDPOn.div_measureReal_le_exp {D : Set (ι → ℝ)} {α ε : ℝ}
    {Q : (ι → ℝ) → Measure R} (hQ : IsAlphaDPOn D α ε Q) {y y' : ι → ℝ}
    (hy : y ∈ D) (hy' : y' ∈ D) (hAdj : AlphaAdjacent α y y')
    {E : Set R} (hE : MeasurableSet E) (hpos : 0 < (Q y').real E) :
    (Q y).real E / (Q y').real E ≤ Real.exp ε :=
  (div_le_iff₀ hpos).mpr (hQ.measureReal_le_exp_mul hy hy' hAdj hE)

/-- Monotonicity of `IsAlphaDPOn` in the privacy loss parameter
$\varepsilon_1 \le \varepsilon_2$. -/
theorem IsAlphaDPOn.mono {D : Set (ι → ℝ)} {α ε₁ ε₂ : ℝ} {Q : (ι → ℝ) → Measure R}
    (hε : ε₁ ≤ ε₂) (hQ : IsAlphaDPOn D α ε₁ Q) :
    IsAlphaDPOn D α ε₂ Q :=
  fun _ _ hy hy' hAdj ↦ (hQ hy hy' hAdj).mono hε le_rfl

/-- Domain restriction of `IsAlphaDPOn` to a subset $D' \subseteq D$. -/
theorem IsAlphaDPOn.mono_domain {D D' : Set (ι → ℝ)} {α ε : ℝ} {Q : (ι → ℝ) → Measure R}
    (hsub : D' ⊆ D) (hQ : IsAlphaDPOn D α ε Q) :
    IsAlphaDPOn D' α ε Q :=
  fun _ _ hy hy' hAdj ↦ hQ (hsub hy) (hsub hy') hAdj

/-- Any constant finite-measure query $y \mapsto \mu$ is $0$-differentially private on $D$. -/
theorem isAlphaDPOn_const (D : Set (ι → ℝ)) (α : ℝ) (μ : Measure R) [IsFiniteMeasure μ] :
    IsAlphaDPOn (ι := ι) D α 0 (fun _ ↦ μ) :=
  fun _ _ _ _ _ ↦ isApproxIndistinguishable_zero_zero_refl μ

/-- A randomized query $Q : (\iota \to \mathbb{R}) \to \mathrm{Measure}\,R$ is globally
$\varepsilon$-differentially private for $\alpha$-adjacent datasets if for every pair of
$\alpha$-adjacent datasets $y \sim_\alpha y'$, the output distributions $Q(y)$ and $Q(y')$ are
$(\varepsilon, 0)$-indistinguishable. -/
def IsAlphaDP (α ε : ℝ) (Q : (ι → ℝ) → Measure R) : Prop :=
  ∀ ⦃y y' : ι → ℝ⦄, AlphaAdjacent α y y' → IsApproxIndistinguishable ε 0 (Q y) (Q y')

/-- Unfolding formula for `IsAlphaDP`. -/
lemma isAlphaDP_def (α ε : ℝ) (Q : (ι → ℝ) → Measure R) :
    IsAlphaDP α ε Q =
      (∀ ⦃y y' : ι → ℝ⦄, AlphaAdjacent α y y' → IsApproxIndistinguishable ε 0 (Q y) (Q y')) := by
  rfl

/-- Characterization of `IsAlphaDP`. -/
@[simp, grind =]
lemma isAlphaDP_iff {α ε : ℝ} {Q : (ι → ℝ) → Measure R} :
    IsAlphaDP α ε Q ↔
      ∀ ⦃y y' : ι → ℝ⦄, AlphaAdjacent α y y' → IsApproxIndistinguishable ε 0 (Q y) (Q y') :=
  Iff.rfl

/-- Equivalence between global `IsAlphaDP` and `IsAlphaDPOn Set.univ`. -/
lemma isAlphaDP_iff_isAlphaDPOn_univ {α ε : ℝ} {Q : (ι → ℝ) → Measure R} :
    IsAlphaDP α ε Q ↔ IsAlphaDPOn Set.univ α ε Q :=
  ⟨fun h _ _ _ _ hAdj ↦ h hAdj, fun h _ _ hAdj ↦ h (Set.mem_univ _) (Set.mem_univ _) hAdj⟩

/-- Restricting global `IsAlphaDP` to any dataset domain $D$. -/
lemma IsAlphaDP.isAlphaDPOn {α ε : ℝ} {Q : (ι → ℝ) → Measure R}
    (hQ : IsAlphaDP α ε Q) (D : Set (ι → ℝ)) :
    IsAlphaDPOn D α ε Q :=
  fun _ _ _ _ hAdj ↦ hQ hAdj

/-- Extraction of $(\varepsilon, 0)$-indistinguishability on $\alpha$-adjacent datasets from
`IsAlphaDP`. -/
lemma IsAlphaDP.isApproxIndistinguishable {α ε : ℝ} {Q : (ι → ℝ) → Measure R}
    (hQ : IsAlphaDP α ε Q) {y y' : ι → ℝ} (hAdj : AlphaAdjacent α y y') :
    IsApproxIndistinguishable ε 0 (Q y) (Q y') :=
  hQ hAdj

/-- Multiplicative event probability bound for an $\varepsilon$-differentially private query on
$\alpha$-adjacent datasets $y \sim_\alpha y'$. -/
theorem IsAlphaDP.measureReal_le_exp_mul {α ε : ℝ} {Q : (ι → ℝ) → Measure R}
    (hQ : IsAlphaDP α ε Q) {y y' : ι → ℝ} (hAdj : AlphaAdjacent α y y')
    {E : Set R} (hE : MeasurableSet E) :
    (Q y).real E ≤ Real.exp ε * (Q y').real E := by
  simpa using ((hQ hAdj).approxIndistinguishableReal hE).1

/-- Guarded ratio event probability bound (Eq. (1)) for an $\varepsilon$-differentially private
query on $\alpha$-adjacent datasets $y \sim_\alpha y'$: whenever $0 < (Q(y')).\mathrm{real}(E)$,
$(Q(y)).\mathrm{real}(E) / (Q(y')).\mathrm{real}(E) \le e^\varepsilon$. -/
theorem IsAlphaDP.div_measureReal_le_exp {α ε : ℝ} {Q : (ι → ℝ) → Measure R}
    (hQ : IsAlphaDP α ε Q) {y y' : ι → ℝ} (hAdj : AlphaAdjacent α y y')
    {E : Set R} (hE : MeasurableSet E) (hpos : 0 < (Q y').real E) :
    (Q y).real E / (Q y').real E ≤ Real.exp ε :=
  (div_le_iff₀ hpos).mpr (hQ.measureReal_le_exp_mul hAdj hE)

/-- Monotonicity of `IsAlphaDP` in the privacy loss parameter $\varepsilon_1 \le \varepsilon_2$. -/
theorem IsAlphaDP.mono {α ε₁ ε₂ : ℝ} {Q : (ι → ℝ) → Measure R}
    (hε : ε₁ ≤ ε₂) (hQ : IsAlphaDP α ε₁ Q) :
    IsAlphaDP α ε₂ Q :=
  fun _ _ hAdj ↦ (hQ hAdj).mono hε le_rfl

/-- Any constant finite-measure query $y \mapsto \mu$ is $0$-differentially private for
$\alpha$-adjacent datasets. -/
theorem isAlphaDP_const (α : ℝ) (μ : Measure R) [IsFiniteMeasure μ] :
    IsAlphaDP (ι := ι) α 0 (fun _ ↦ μ) :=
  fun _ _ _ ↦ isApproxIndistinguishable_zero_zero_refl μ

/-- Equivalence between measure-theoretic `IsAlphaDP` of the induced probability-measure kernel
`IsDiscreteMarkovKernel.toMeasure` and discrete `IsPureDP (AlphaAdjacent α)` of a discrete Markov
kernel $M : (\iota \to \mathbb{R}) \to R \to \mathbb{R}$ on a finite measurable space $R$ with
measurable singletons. -/
theorem isAlphaDP_toMeasure_iff_isPureDP [Fintype R] [MeasurableSingletonClass R]
    {M : (ι → ℝ) → R → ℝ} (hM : IsDiscreteMarkovKernel M) {α ε : ℝ} :
    IsAlphaDP α ε hM.toMeasure ↔ IsPureDP (AlphaAdjacent α) M ε := by
  rw [isAlphaDP_iff, isPureDP_iff, isApproxDP_iff]
  refine ⟨fun h y y' hAdj S ↦ ?_, fun h y y' hAdj ↦ ?_⟩
  · have hS := ((h hAdj).approxIndistinguishableReal S.measurableSet).1
    rwa [hM.measureReal_toMeasure_finset, hM.measureReal_toMeasure_finset] at hS
  · classical
    rw [isApproxIndistinguishable_iff_forall]
    intro E _
    let S : Finset R := Finset.univ.filter (· ∈ E)
    have hE : E = (S : Set R) := by ext r; simp [S]
    rw [hE, hM.measureReal_toMeasure_finset, hM.measureReal_toMeasure_finset,
      approxIndistinguishableReal_iff]
    exact ⟨h hAdj S, h hAdj.symm S⟩

/-- Lifting a discrete $\varepsilon$-pure differentially private Markov kernel $M$ under
`AlphaAdjacent α` via `IsDiscreteMarkovKernel.toMeasure` yields `IsAlphaDP α ε hM.toMeasure`. -/
theorem isAlphaDP_toMeasure_of_isPureDP [Fintype R] [MeasurableSingletonClass R]
    {M : (ι → ℝ) → R → ℝ} (hM : IsDiscreteMarkovKernel M) {α ε : ℝ}
    (hDP : IsPureDP (AlphaAdjacent α) M ε) :
    IsAlphaDP α ε hM.toMeasure :=
  (isAlphaDP_toMeasure_iff_isPureDP hM).mpr hDP

end AlphaDifferentialPrivacy

/-! ### Sequential composition and post-processing immunity -/

section CompositionAndPostProcessing

variable {ι : Type*}

/-- Deterministic measurable post-processing immunity for `IsAlphaDPOn` (Theorem 2). -/
theorem IsAlphaDPOn.map {R R' : Type*} [MeasurableSpace R] [MeasurableSpace R']
    {D : Set (ι → ℝ)} {α ε : ℝ} {Q : (ι → ℝ) → Measure R} (hQ : IsAlphaDPOn D α ε Q)
    {g : R → R'} (hg : Measurable g) :
    IsAlphaDPOn D α ε (fun y ↦ (Q y).map g) :=
  fun _ _ hy hy' hAdj ↦ (hQ hy hy' hAdj).map hg

/-- Randomized Markov-kernel post-processing immunity for `IsAlphaDPOn` (Theorem 2). -/
theorem IsAlphaDPOn.bind_const {R R' : Type*} [MeasurableSpace R] [MeasurableSpace R']
    {D : Set (ι → ℝ)} {α ε : ℝ} {Q : (ι → ℝ) → Measure R} (hQ : IsAlphaDPOn D α ε Q)
    {K : R → Measure R'} (hKm : Measurable K) (hKp : ∀ r, IsProbabilityMeasure (K r)) :
    IsAlphaDPOn D α ε (fun y ↦ (Q y).bind K) := by
  have _ : ∀ r, IsProbabilityMeasure (K r) := hKp
  intro y y' hy hy' hAdj
  simpa using (hQ hy hy' hAdj).bind_kernel hKm hKm hKp hKp
    (fun r ↦ isApproxIndistinguishable_zero_zero_refl (K r))

/-- Independent binary product composition for `IsAlphaDPOn` (Theorem 1). -/
theorem IsAlphaDPOn.prod {R₁ R₂ : Type*} [MeasurableSpace R₁] [MeasurableSpace R₂]
    {D : Set (ι → ℝ)} {α ε₁ ε₂ : ℝ} {Q₁ : (ι → ℝ) → Measure R₁} {Q₂ : (ι → ℝ) → Measure R₂}
    (h₁ : IsAlphaDPOn D α ε₁ Q₁) (h₂ : IsAlphaDPOn D α ε₂ Q₂) :
    IsAlphaDPOn D α (ε₁ + ε₂) (fun y ↦ (Q₁ y).prod (Q₂ y)) :=
  fun _ _ hy hy' hAdj ↦ (h₁ hy hy' hAdj).prod (h₂ hy hy' hAdj)

/-- Finite independent product composition for `IsAlphaDPOn` (Theorem 1). -/
theorem IsAlphaDPOn.pi {κ : Type*} [Fintype κ] {R : κ → Type*} [∀ k, MeasurableSpace (R k)]
    {D : Set (ι → ℝ)} {α : ℝ} {ε : κ → ℝ} {Q : ∀ k, (ι → ℝ) → Measure (R k)}
    (hQ : ∀ k, IsAlphaDPOn D α (ε k) (Q k)) :
    IsAlphaDPOn D α (∑ k, ε k) (fun y ↦ Measure.pi (fun k ↦ Q k y)) :=
  fun _ _ hy hy' hAdj ↦ IsApproxIndistinguishable.pi fun k ↦ hQ k hy hy' hAdj

/-- Adaptive sequential composition via `Measure.bind` for `IsAlphaDPOn` (Theorem 1). -/
theorem IsAlphaDPOn.bind {R₁ R₂ : Type*} [MeasurableSpace R₁] [MeasurableSpace R₂]
    {D : Set (ι → ℝ)} {α ε₁ ε₂ : ℝ} {Q₁ : (ι → ℝ) → Measure R₁}
    {Q₂ : (ι → ℝ) → R₁ → Measure R₂}
    (h₁ : IsAlphaDPOn D α ε₁ Q₁)
    (hKm : ∀ y ∈ D, Measurable (Q₂ y))
    (hKp : ∀ y ∈ D, ∀ r, IsProbabilityMeasure (Q₂ y r))
    (h₂ : ∀ r, IsAlphaDPOn D α ε₂ (fun y ↦ Q₂ y r)) :
    IsAlphaDPOn D α (ε₁ + ε₂) (fun y ↦ (Q₁ y).bind (Q₂ y)) :=
  fun y y' hy hy' hAdj ↦
    (h₁ hy hy' hAdj).bind_kernel (hKm y hy) (hKm y' hy') (hKp y hy) (hKp y' hy')
      (fun r ↦ h₂ r hy hy' hAdj)

/-- Deterministic measurable post-processing immunity for `IsAlphaDP` (Theorem 2). -/
theorem IsAlphaDP.map {R R' : Type*} [MeasurableSpace R] [MeasurableSpace R']
    {α ε : ℝ} {Q : (ι → ℝ) → Measure R} (hQ : IsAlphaDP α ε Q)
    {g : R → R'} (hg : Measurable g) :
    IsAlphaDP α ε (fun y ↦ (Q y).map g) :=
  fun _ _ hAdj ↦ (hQ hAdj).map hg

/-- Randomized Markov-kernel post-processing immunity for `IsAlphaDP` (Theorem 2). -/
theorem IsAlphaDP.bind_const {R R' : Type*} [MeasurableSpace R] [MeasurableSpace R']
    {α ε : ℝ} {Q : (ι → ℝ) → Measure R} (hQ : IsAlphaDP α ε Q)
    {K : R → Measure R'} (hKm : Measurable K) (hKp : ∀ r, IsProbabilityMeasure (K r)) :
    IsAlphaDP α ε (fun y ↦ (Q y).bind K) := by
  have _ : ∀ r, IsProbabilityMeasure (K r) := hKp
  intro y y' hAdj
  simpa using (hQ hAdj).bind_kernel hKm hKm hKp hKp
    (fun r ↦ isApproxIndistinguishable_zero_zero_refl (K r))

/-- Independent binary product composition for `IsAlphaDP` (Theorem 1). -/
theorem IsAlphaDP.prod {R₁ R₂ : Type*} [MeasurableSpace R₁] [MeasurableSpace R₂]
    {α ε₁ ε₂ : ℝ} {Q₁ : (ι → ℝ) → Measure R₁} {Q₂ : (ι → ℝ) → Measure R₂}
    (h₁ : IsAlphaDP α ε₁ Q₁) (h₂ : IsAlphaDP α ε₂ Q₂) :
    IsAlphaDP α (ε₁ + ε₂) (fun y ↦ (Q₁ y).prod (Q₂ y)) :=
  fun _ _ hAdj ↦ (h₁ hAdj).prod (h₂ hAdj)

/-- Sequential composition of a finite family of independent queries for `IsAlphaDP` (Theorem 1). -/
theorem IsAlphaDP.pi {κ : Type*} [Fintype κ] {R : κ → Type*} [∀ k, MeasurableSpace (R k)]
    {α : ℝ} {ε : κ → ℝ} {Q : ∀ k, (ι → ℝ) → Measure (R k)}
    (hQ : ∀ k, IsAlphaDP α (ε k) (Q k)) :
    IsAlphaDP α (∑ k, ε k) (fun y ↦ Measure.pi (fun k ↦ Q k y)) :=
  fun _ _ hAdj ↦ IsApproxIndistinguishable.pi fun k ↦ hQ k hAdj

/-- Adaptive sequential composition via `Measure.bind` for `IsAlphaDP` (Theorem 1). -/
theorem IsAlphaDP.bind {R₁ R₂ : Type*} [MeasurableSpace R₁] [MeasurableSpace R₂]
    {α ε₁ ε₂ : ℝ} {Q₁ : (ι → ℝ) → Measure R₁} {Q₂ : (ι → ℝ) → R₁ → Measure R₂}
    (h₁ : IsAlphaDP α ε₁ Q₁)
    (hKm : ∀ y, Measurable (Q₂ y))
    (hKp : ∀ y r, IsProbabilityMeasure (Q₂ y r))
    (h₂ : ∀ r, IsAlphaDP α ε₂ (fun y ↦ Q₂ y r)) :
    IsAlphaDP α (ε₁ + ε₂) (fun y ↦ (Q₁ y).bind (Q₂ y)) :=
  fun y y' hAdj ↦
    (h₁ hAdj).bind_kernel (hKm y) (hKm y') (hKp y) (hKp y') (fun r ↦ h₂ r hAdj)

end CompositionAndPostProcessing

/-! ### Query sensitivity and the Laplace mechanism -/

section LaplaceMechanism

variable {ι κ : Type*}

/-- A vector-valued query $Q : (\iota \to \mathbb{R}) \to (\kappa \to \mathbb{R})$ has
$\ell_1$-sensitivity $\delta$ under $\alpha$-adjacency if
$\sum_{k \in \kappa} |Q(y)_k - Q(y')_k| \le \delta$ for all $y \sim_\alpha y'$. -/
def HasAlphaL1Sensitivity [Fintype κ] (α : ℝ) (Q : (ι → ℝ) → (κ → ℝ)) (δ : ℝ) : Prop :=
  ∀ ⦃y y' : ι → ℝ⦄, AlphaAdjacent α y y' → ∑ k : κ, |Q y k - Q y' k| ≤ δ

/-- Unfolding formula for `HasAlphaL1Sensitivity`. -/
lemma hasAlphaL1Sensitivity_def [Fintype κ] (α : ℝ) (Q : (ι → ℝ) → (κ → ℝ)) (δ : ℝ) :
    HasAlphaL1Sensitivity α Q δ =
      (∀ ⦃y y' : ι → ℝ⦄, AlphaAdjacent α y y' → ∑ k : κ, |Q y k - Q y' k| ≤ δ) := by rfl

/-- Characterization of `HasAlphaL1Sensitivity`. -/
@[simp, grind =]
lemma hasAlphaL1Sensitivity_iff [Fintype κ] {α : ℝ} {Q : (ι → ℝ) → (κ → ℝ)} {δ : ℝ} :
    HasAlphaL1Sensitivity α Q δ ↔
      ∀ ⦃y y' : ι → ℝ⦄, AlphaAdjacent α y y' → ∑ k : κ, |Q y k - Q y' k| ≤ δ := Iff.rfl

/-- A real-valued scalar query $Q : (\iota \to \mathbb{R}) \to \mathbb{R}$ has scalar sensitivity
$\delta$ under $\alpha$-adjacency if $|Q(y) - Q(y')| \le \delta$ for all $y \sim_\alpha y'$. -/
def HasAlphaScalarSensitivity (α : ℝ) (Q : (ι → ℝ) → ℝ) (δ : ℝ) : Prop :=
  ∀ ⦃y y' : ι → ℝ⦄, AlphaAdjacent α y y' → |Q y - Q y'| ≤ δ

/-- Unfolding formula for `HasAlphaScalarSensitivity`. -/
lemma hasAlphaScalarSensitivity_def (α : ℝ) (Q : (ι → ℝ) → ℝ) (δ : ℝ) :
    HasAlphaScalarSensitivity α Q δ =
      (∀ ⦃y y' : ι → ℝ⦄, AlphaAdjacent α y y' → |Q y - Q y'| ≤ δ) := by rfl

/-- Characterization of `HasAlphaScalarSensitivity`. -/
@[simp, grind =]
lemma hasAlphaScalarSensitivity_iff {α : ℝ} {Q : (ι → ℝ) → ℝ} {δ : ℝ} :
    HasAlphaScalarSensitivity α Q δ ↔
      ∀ ⦃y y' : ι → ℝ⦄, AlphaAdjacent α y y' → |Q y - Q y'| ≤ δ := Iff.rfl

/-- On a finite index type $\iota$, the identity query has $\ell_1$-sensitivity $\alpha$ under
$\alpha$-adjacency. -/
lemma hasAlphaL1Sensitivity_id [Fintype ι] (α : ℝ) :
    HasAlphaL1Sensitivity α (id : (ι → ℝ) → (ι → ℝ)) α :=
  fun _ _ hAdj ↦ hAdj.sum_abs_sub_le

/-- Domain-restricted vector Laplace mechanism on $\kappa \to \mathbb{R}$ (Theorem 3). -/
theorem isAlphaDPOn_laplacePiMeasure [Fintype κ] {D : Set (ι → ℝ)}
    {Q : (ι → ℝ) → (κ → ℝ)} {α δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hQ : ∀ ⦃y y' : ι → ℝ⦄, y ∈ D → y' ∈ D → AlphaAdjacent α y y' →
      ∑ k : κ, |Q y k - Q y' k| ≤ δ) :
    IsAlphaDPOn D α ε (fun y ↦ laplacePiMeasure (Q y) (δ / ε)) := by
  intro y y' hy hy' hAdj
  have hb : 0 < δ / ε := div_pos hδ hε
  have hle : (∑ k : κ, |Q y k - Q y' k|) / (δ / ε) ≤ ε := by
    rw [div_le_iff₀ hb]
    calc
      ∑ k : κ, |Q y k - Q y' k| ≤ δ := hQ hy hy' hAdj
      _ = ε * (δ / ε) := by field_simp [hε.ne']
  exact (isApproxIndistinguishable_laplacePiMeasure hb (Q y) (Q y')).mono hle le_rfl

/-- Global vector Laplace mechanism on $\kappa \to \mathbb{R}$ (Theorem 3). -/
theorem isAlphaDP_laplacePiMeasure [Fintype κ] {Q : (ι → ℝ) → (κ → ℝ)} {α δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hQ : HasAlphaL1Sensitivity α Q δ) :
    IsAlphaDP α ε (fun y ↦ laplacePiMeasure (Q y) (δ / ε)) :=
  isAlphaDP_iff_isAlphaDPOn_univ.mpr
    (isAlphaDPOn_laplacePiMeasure hδ hε fun _ _ _ _ hAdj ↦ hQ hAdj)

/-- Additive-noise representation $Q(y) + \mathrm{Lap}(b)^\kappa$ of the vector Laplace mechanism,
defined as the pushforward of `laplacePiMeasure 0 b` under $z \mapsto Q(y) + z$. -/
noncomputable def laplaceAddNoiseMeasure [Fintype κ] (Q : (ι → ℝ) → (κ → ℝ)) (b : ℝ)
    (y : ι → ℝ) : Measure (κ → ℝ) :=
  (laplacePiMeasure 0 b).map (fun z ↦ Q y + z)

/-- Unfolding formula for `laplaceAddNoiseMeasure`. -/
lemma laplaceAddNoiseMeasure_def [Fintype κ] (Q : (ι → ℝ) → (κ → ℝ)) (b : ℝ) :
    laplaceAddNoiseMeasure Q b = fun y ↦ (laplacePiMeasure 0 b).map (fun z ↦ Q y + z) := by rfl

/-- Pointwise evaluation of `laplaceAddNoiseMeasure`. -/
@[simp, grind =]
lemma laplaceAddNoiseMeasure_apply [Fintype κ] (Q : (ι → ℝ) → (κ → ℝ)) (b : ℝ) (y : ι → ℝ) :
    laplaceAddNoiseMeasure Q b y = (laplacePiMeasure 0 b).map (fun z ↦ Q y + z) := by rfl

/-- Equivalence of the additive-noise vector Laplace mechanism $Q(y) + \mathrm{Lap}(b)^\kappa$ and
the location-shifted product Laplace distribution `laplacePiMeasure (Q y) b`. -/
theorem laplaceAddNoiseMeasure_eq_laplacePiMeasure [Fintype κ] (Q : (ι → ℝ) → (κ → ℝ)) (b : ℝ)
    (y : ι → ℝ) :
    laplaceAddNoiseMeasure Q b y = laplacePiMeasure (Q y) b := by
  rw [laplaceAddNoiseMeasure_apply]
  have hadd : (fun z : κ → ℝ ↦ Q y + z) = (· + Q y) := funext fun z ↦ add_comm (Q y) z
  rw [hadd, laplacePiMeasure_map_add_const, zero_add]

/-- The additive-noise vector Laplace mechanism satisfies `IsAlphaDP α ε` (Theorem 3). -/
theorem isAlphaDP_laplaceAddNoiseMeasure [Fintype κ] {Q : (ι → ℝ) → (κ → ℝ)} {α δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hQ : HasAlphaL1Sensitivity α Q δ) :
    IsAlphaDP α ε (laplaceAddNoiseMeasure Q (δ / ε)) := by
  have hEq : laplaceAddNoiseMeasure Q (δ / ε) = fun y ↦ laplacePiMeasure (Q y) (δ / ε) :=
    funext (laplaceAddNoiseMeasure_eq_laplacePiMeasure Q (δ / ε))
  rw [hEq]
  exact isAlphaDP_laplacePiMeasure hδ hε hQ

/-- Domain-restricted scalar Laplace mechanism (Theorem 3). -/
theorem isAlphaDPOn_laplaceMeasure {D : Set (ι → ℝ)} {Q : (ι → ℝ) → ℝ} {α δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε)
    (hQ : ∀ ⦃y y' : ι → ℝ⦄, y ∈ D → y' ∈ D → AlphaAdjacent α y y' → |Q y - Q y'| ≤ δ) :
    IsAlphaDPOn D α ε (fun y ↦ TauCeti.Probability.laplaceMeasure (Q y) (δ / ε)) := by
  intro y y' hy hy' hAdj
  have hb : 0 < δ / ε := div_pos hδ hε
  have hle : |Q y - Q y'| / (δ / ε) ≤ ε := by
    rw [div_le_iff₀ hb]
    calc
      |Q y - Q y'| ≤ δ := hQ hy hy' hAdj
      _ = ε * (δ / ε) := by field_simp [hε.ne']
  exact (isApproxIndistinguishable_laplaceMeasure hb (Q y) (Q y')).mono hle le_rfl

/-- Global scalar Laplace mechanism (Theorem 3). -/
theorem isAlphaDP_laplaceMeasure {Q : (ι → ℝ) → ℝ} {α δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hQ : HasAlphaScalarSensitivity α Q δ) :
    IsAlphaDP α ε (fun y ↦ TauCeti.Probability.laplaceMeasure (Q y) (δ / ε)) :=
  isAlphaDP_iff_isAlphaDPOn_univ.mpr
    (isAlphaDPOn_laplaceMeasure hδ hε fun _ _ _ _ hAdj ↦ hQ hAdj)

/-- Perturbing the identity query $y \mapsto y$ on $\iota \to \mathbb{R}$ by independent Laplace
noise of scale $\alpha / \varepsilon$ ($\alpha > 0$, $\varepsilon > 0$) satisfies
`IsAlphaDP α ε` (Theorem 3). -/
theorem isAlphaDP_laplaceId [Fintype ι] {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    IsAlphaDP α ε (fun y : ι → ℝ ↦ laplacePiMeasure y (α / ε)) :=
  isAlphaDP_laplacePiMeasure hα hε (hasAlphaL1Sensitivity_id α)

end LaplaceMechanism

/-! ### The Exponential and Report-Noisy-Max mechanisms under $\alpha$-adjacency -/

section ExponentialAndReportNoisyMax

variable {ι Q : Type*}

/-- Measure-valued McSherry--Talwar exponential mechanism kernel on a finite nonempty query
population $Q$ with score function $u : (\iota \to \mathbb{R}) \to Q \to \mathbb{R}$, sensitivity
parameter $\delta$, and privacy parameter $\varepsilon$. -/
noncomputable def expMechanismMeasure [Fintype Q] [Nonempty Q] [MeasurableSpace Q]
    (u : (ι → ℝ) → Q → ℝ) (δ ε : ℝ) (y : ι → ℝ) : Measure Q :=
  (expMechanism_isDiscreteMarkovKernel u δ ε).toMeasure y

/-- Unfolding formula for `expMechanismMeasure`. -/
lemma expMechanismMeasure_def [Fintype Q] [Nonempty Q] [MeasurableSpace Q]
    (u : (ι → ℝ) → Q → ℝ) (δ ε : ℝ) :
    expMechanismMeasure u δ ε = (expMechanism_isDiscreteMarkovKernel u δ ε).toMeasure := by rfl

/-- Pointwise evaluation of `expMechanismMeasure`. -/
@[grind =]
lemma expMechanismMeasure_apply [Fintype Q] [Nonempty Q] [MeasurableSpace Q]
    (u : (ι → ℝ) → Q → ℝ) (δ ε : ℝ) (y : ι → ℝ) :
    expMechanismMeasure u δ ε y =
      ((expMechanism_isDiscreteMarkovKernel u δ ε) y).toPMF.toMeasure :=
  (expMechanism_isDiscreteMarkovKernel u δ ε).toMeasure_apply y

/-- For every dataset $y : \iota \to \mathbb{R}$, `expMechanismMeasure u δ ε y` is a probability
measure on $Q$. -/
instance instIsProbabilityMeasureExpMechanismMeasure [Fintype Q] [Nonempty Q] [MeasurableSpace Q]
    (u : (ι → ℝ) → Q → ℝ) (δ ε : ℝ) (y : ι → ℝ) :
    IsProbabilityMeasure (expMechanismMeasure u δ ε y) := by
  rw [expMechanismMeasure_def]
  infer_instance

/-- The real singleton probability assigned to query $q \in Q$ by `expMechanismMeasure u δ ε y`
equals the exponential mechanism weight `expMechanism u δ ε y q`. -/
@[simp, grind =]
lemma measureReal_expMechanismMeasure_singleton [Fintype Q] [Nonempty Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] (u : (ι → ℝ) → Q → ℝ) (δ ε : ℝ) (y : ι → ℝ) (q : Q) :
    (expMechanismMeasure u δ ε y).real {q} = expMechanism u δ ε y q :=
  (expMechanism_isDiscreteMarkovKernel u δ ε).measureReal_toMeasure_singleton y q

/-- Discrete exponential mechanism privacy under $\alpha$-adjacency (Theorem 4). -/
theorem isPureDP_expMechanism_alphaAdjacent [Fintype Q] {u : (ι → ℝ) → Q → ℝ} {α δ ε : ℝ}
    (hu : HasSensitivity (AlphaAdjacent α) u δ) (hδ : 0 < δ) (hε : 0 ≤ ε) :
    IsPureDP (AlphaAdjacent α) (expMechanism u δ ε) ε :=
  isPureDP_expMechanism hu hδ hε

/-- Global measure-theoretic exponential mechanism privacy under $\alpha$-adjacency (Theorem 4). -/
theorem isAlphaDP_expMechanismMeasure [Fintype Q] [Nonempty Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] {u : (ι → ℝ) → Q → ℝ} {α δ ε : ℝ}
    (hu : HasSensitivity (AlphaAdjacent α) u δ) (hδ : 0 < δ) (hε : 0 ≤ ε) :
    IsAlphaDP α ε (expMechanismMeasure u δ ε) :=
  isAlphaDP_toMeasure_of_isPureDP (expMechanism_isDiscreteMarkovKernel u δ ε)
    (isPureDP_expMechanism_alphaAdjacent hu hδ hε)

/-- Domain-restricted measure-theoretic exponential mechanism privacy under $\alpha$-adjacency
(Theorem 4). -/
theorem isAlphaDPOn_expMechanismMeasure [Fintype Q] [Nonempty Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] {D : Set (ι → ℝ)} {u : (ι → ℝ) → Q → ℝ} {α δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hu : ∀ ⦃y y' : ι → ℝ⦄, y ∈ D → y' ∈ D → AlphaAdjacent α y y' →
      ∀ q : Q, |u y q - u y' q| ≤ δ) :
    IsAlphaDPOn D α ε (expMechanismMeasure u δ ε) := by
  let R : (ι → ℝ) → (ι → ℝ) → Prop := fun y y' ↦ y ∈ D ∧ y' ∈ D ∧ AlphaAdjacent α y y'
  have hSens : HasSensitivity R u δ :=
    hasSensitivity_iff.mpr fun _ _ hR q ↦ hu hR.1 hR.2.1 hR.2.2 q
  have hPure : IsPureDP R (expMechanism u δ ε) ε := isPureDP_expMechanism hSens hδ hε
  have hM := expMechanism_isDiscreteMarkovKernel u δ ε
  intro y y' hy hy' hAdj
  classical
  rw [isApproxIndistinguishable_iff_forall]
  intro E _
  let S : Finset Q := Finset.univ.filter (· ∈ E)
  have hE : E = (S : Set Q) := by ext q; simp [S]
  rw [expMechanismMeasure_def, hE, hM.measureReal_toMeasure_finset,
    hM.measureReal_toMeasure_finset, approxIndistinguishableReal_iff]
  have h1 := (isApproxDP_iff.mp (isPureDP_iff.mp hPure)) ⟨hy, hy', hAdj⟩ S
  have h2 := (isApproxDP_iff.mp (isPureDP_iff.mp hPure)) ⟨hy', hy, hAdj.symm⟩ S
  exact ⟨h1, h2⟩

/-- Domain-restricted privacy for general (possibly non-monotonic) Report-Noisy-Max with Laplace
scale $b > 0$ and coordinatewise sensitivity $\delta \ge 0$: the mechanism satisfies
$(2\delta / b)$-differential privacy on $D$. -/
theorem isAlphaDPOn_reportNoisyMaxMeasure_of_scale {m : ℕ} [NeZero m]
    {D : Set (ι → ℝ)} {u : (ι → ℝ) → Fin m → ℝ} {α δ b : ℝ}
    (hδ : 0 ≤ δ) (hb : 0 < b)
    (hu : ∀ ⦃y y' : ι → ℝ⦄, y ∈ D → y' ∈ D → AlphaAdjacent α y y' →
      ∀ i : Fin m, |u y i - u y' i| ≤ δ) :
    IsAlphaDPOn D α (2 * δ / b) (fun y ↦ reportNoisyMaxMeasure (u y) b) :=
  fun _ _ hy hy' hAdj ↦
    isApproxIndistinguishable_reportNoisyMaxMeasure hb hδ (hu hy hy' hAdj)

/-- Domain-restricted $\varepsilon$-differential privacy for general (possibly non-monotonic)
Report-Noisy-Max with calibrated Laplace scale $2\delta / \varepsilon$. -/
theorem isAlphaDPOn_reportNoisyMaxMeasure {m : ℕ} [NeZero m]
    {D : Set (ι → ℝ)} {u : (ι → ℝ) → Fin m → ℝ} {α δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε)
    (hu : ∀ ⦃y y' : ι → ℝ⦄, y ∈ D → y' ∈ D → AlphaAdjacent α y y' →
      ∀ i : Fin m, |u y i - u y' i| ≤ δ) :
    IsAlphaDPOn D α ε (fun y ↦ reportNoisyMaxMeasure (u y) (2 * δ / ε)) := by
  have hb : 0 < 2 * δ / ε := div_pos (by linarith) hε
  have heq : 2 * δ / (2 * δ / ε) = ε := by field_simp [hδ.ne', hε.ne']
  simpa [heq] using isAlphaDPOn_reportNoisyMaxMeasure_of_scale hδ.le hb hu

/-- Global $\varepsilon$-differential privacy for general (possibly non-monotonic) Report-Noisy-Max
with calibrated Laplace scale $2\delta / \varepsilon$. -/
theorem isAlphaDP_reportNoisyMaxMeasure {m : ℕ} [NeZero m]
    {u : (ι → ℝ) → Fin m → ℝ} {α δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hu : ∀ ⦃y y' : ι → ℝ⦄, AlphaAdjacent α y y' → ∀ i : Fin m, |u y i - u y' i| ≤ δ) :
    IsAlphaDP α ε (fun y ↦ reportNoisyMaxMeasure (u y) (2 * δ / ε)) :=
  isAlphaDP_iff_isAlphaDPOn_univ.mpr
    (isAlphaDPOn_reportNoisyMaxMeasure hδ hε fun _ _ _ _ hAdj ↦ hu hAdj)

end ExponentialAndReportNoisyMax

end Papers.arxiv_2303_11079
