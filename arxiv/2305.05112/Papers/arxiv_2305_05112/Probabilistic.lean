module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Kwan, Lele Wang, "Constructions
   for Nonadaptive Tropical Group Testing", arXiv:2305.05112 (v1),
   https://arxiv.org/abs/2305.05112v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import Papers.arxiv_2305_05112.Defs
public import Papers.arxiv_2305_05112.LinearSystem
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Probabilistic Tropical Codes, Chernoff Bounds, and Disjunct Matrix Concentration

This module formalizes the probabilistic group-testing definitions of Section IV-A, the canonical
i.i.d. row probability space of Section IV-B and IV-C, the multiplicative Chernoff bound (Lemma 3)
and high-probability double-disjunctness concentration proof of Section IV-C, and the Section V
single-disjunct probabilistic concentration bound and test-count comparison from
Nicholas Kwan and Lele Wang, *Constructions for Nonadaptive Tropical Group Testing*
(`arXiv:2305.05112v1`).

All definitions and theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_05112.tropicalErrorEvent`, `Papers.arxiv_2305_05112.errorProb`,
  `Papers.arxiv_2305_05112.IsProbTropicalCode`: error event, error probability $P_e^{n, d}(S)$,
  and $(t, n, d, \varepsilon)$-tropical codes, together with monotonicity and deterministic
  ($\varepsilon = 0$) specialization lemmas.
- `Papers.arxiv_2305_05112.rowMeasure`, `Papers.arxiv_2305_05112.iidMatrixMeasure`,
  `Papers.arxiv_2305_05112.rowIsolationIndicator`: finite row probability measure on
  `Fin n → Fin 2`, $t$-row i.i.d. product measure on `Matrix (Fin t) (Fin n) (Fin 2)`, and row
  isolation indicator variables $X_k$ with mutual independence and expectation $(t : \mathbb{R}) q$.
- `Papers.arxiv_2305_05112.lemma_chernoff_indep_sum`,
  `Papers.arxiv_2305_05112.lemma_chernoff`,
  `Papers.arxiv_2305_05112.measureReal_sum_rowIsolationIndicator_le_exp`: multiplicative
  lower-tail Chernoff bounds for independent `[0, 1]` sums, independent Bernoulli sums (Lemma 3),
  and row isolation counts.
- `Papers.arxiv_2305_05112.isolationIndexPairs`,
  `Papers.arxiv_2305_05112.card_isolationIndexPairs`,
  `Papers.arxiv_2305_05112.measureReal_not_isExactDoublyDisjunctMatrix_le`,
  `Papers.arxiv_2305_05112.measureReal_not_isDoublyDisjunctMatrix_le`: union-bound concentration
  inequalities proving that an i.i.d. binary matrix drawn from a doubly disjunct row distribution
  fails to be $(d - 1)$-doubly disjunct with probability at most $\varepsilon$.
- `Papers.arxiv_2305_05112.measureReal_not_isExactDisjunctMatrix_le`,
  `Papers.arxiv_2305_05112.measureReal_not_isDisjunctMatrix_le`: Section V concentration
  inequalities proving that an i.i.d. binary matrix drawn from a disjunct row distribution fails to
  be $(d - 1)$-disjunct with probability at most $\varepsilon$.
- `Papers.arxiv_2305_05112.directGrossTestThreshold`,
  `Papers.arxiv_2305_05112.directTestThreshold`,
  `Papers.arxiv_2305_05112.disjunctTestThreshold`,
  `Papers.arxiv_2305_05112.doubledDisjunctTestThreshold`,
  `Papers.arxiv_2305_05112.directGrossTestThreshold_le_directTestThreshold`,
  `Papers.arxiv_2305_05112.directTestThreshold_lt_doubledDisjunctTestThreshold`: test-count
  threshold definitions and comparison inequalities between direct probabilistic construction and
  doubled probabilistic disjunct construction.

## Source correspondence

- Section IV-A (lines 304–319, Definition 2): `tropicalErrorEvent`,
  `tropicalErrorEvent_eq_compl_isTropicalCode`, `errorProb`, `IsProbTropicalCode`,
  `isProbTropicalCode_def`, `isProbTropicalCode_iff`, `IsProbTropicalCode.mono_eps`,
  `IsProbTropicalCode.anti_degree`, `errorProb_eq_zero_of_forall_isTropicalCode`,
  `isProbTropicalCode_zero_of_forall_isTropicalCode`, `isProbTropicalCode_dirac_zero_iff`.
- Section IV-B & IV-C (`\label{sec:construction}`, lines 326–352,
  446–450): `rowMeasure`, `rowMeasure_real_singleton`, `rowMeasure_real_apply`,
  `isProbabilityMeasure_rowMeasure`, `iidMatrixMeasure`, `isProbabilityMeasure_iidMatrixMeasure`,
  `rowIsolationIndicator`, `sum_rowIsolationIndicator_eq_card_sdiff`,
  `iIndepFun_rowIsolationIndicator`, `rowIsolationIndicator_mem_Icc`,
  `integral_rowIsolationIndicator`, `sum_integral_rowIsolationIndicator`.
- Section IV-C, Lemma 3 (`\label{lemma:chernoff}`, lines 438–443): `lemma_chernoff_indep_sum`,
  `lemma_chernoff`, `measureReal_sum_rowIsolationIndicator_le_exp`.
- Section IV-C, Proof of Theorem 3 (`\label{thm:performance}`,
  lines 445–484): `measureReal_card_sdiff_lt_two_le_exp`,
  `mul_choose_mul_exp_doublyDisjunct_le`, `isolationIndexPairs`, `card_isolationIndexPairs`,
  `measureReal_not_isExactDoublyDisjunctMatrix_le`, `measureReal_not_isDoublyDisjunctMatrix_le`,
  `exists_iidMatrixMeasure_isDoublyDisjunctMatrix_of_test_bound`.
- Section V (Comparison, line 496): `measureReal_card_sdiff_lt_one_le_exp`,
  `mul_choose_mul_exp_disjunct_le`, `measureReal_not_isExactDisjunctMatrix_le`,
  `measureReal_not_isDisjunctMatrix_le`,
  `exists_iidMatrixMeasure_isDisjunctMatrix_of_test_bound`, `directGrossTestThreshold`,
  `directTestThreshold`, `disjunctTestThreshold`, `doubledDisjunctTestThreshold`,
  `directGrossTestThreshold_le_directTestThreshold`,
  `directTestThreshold_lt_doubledDisjunctTestThreshold`.

## Formalization Notes

The intermediate step $\le \exp(-1 - L)$ in the proof of Theorem 3 (`main.tex:462`) is reversed for
all $L > 0$, while the next line $\le \exp(-L)$ holds directly
(`mul_choose_mul_exp_doublyDisjunct_le`); Equation (5) (`\label{eq:grossbound}`,
`directGrossTestThreshold`) also fails non-asymptotically because of the $\sqrt{(n-d)/n}$ factor.
See `README.md#formalization-notes` and `Papers.arxiv_2305_05112.Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2305_05112

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix

/-! ### Section IV-A: Error Probability and Probabilistic Tropical Codes -/

/-- The error event of a random $t \times n$ schedule matrix
$S : \Omega \to (\mathbb{N} \cup \{0, \infty\})^{t \times n}$ at defect bound $d$: the set of sample
points $\omega \in \Omega$ for which there exist two distinct Ct-value vectors
$x, y \in \mathcal{R}_{n, d}$ (`atMostFinite n d`) producing identical tropical test outcomes
$S(\omega) \odot x = S(\omega) \odot y$. -/
def tropicalErrorEvent {Ω : Type*} {t n : ℕ}
    (S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)) (d : ℕ) : Set Ω :=
  {ω | ∃ x ∈ atMostFinite n d, ∃ y ∈ atMostFinite n d,
    x ≠ y ∧ tropicalMulVec (S ω) x = tropicalMulVec (S ω) y}

/-- Unfolding lemma for `tropicalErrorEvent`. -/
theorem tropicalErrorEvent_def {Ω : Type*} {t n : ℕ}
    (S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)) (d : ℕ) :
    tropicalErrorEvent S d =
      {ω | ∃ x ∈ atMostFinite n d, ∃ y ∈ atMostFinite n d,
        x ≠ y ∧ tropicalMulVec (S ω) x = tropicalMulVec (S ω) y} :=
  rfl

/-- Membership in `tropicalErrorEvent S d`. -/
@[simp, grind =]
theorem mem_tropicalErrorEvent_iff {Ω : Type*} {t n : ℕ}
    {S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)} {d : ℕ} {ω : Ω} :
    ω ∈ tropicalErrorEvent S d ↔
      ∃ x ∈ atMostFinite n d, ∃ y ∈ atMostFinite n d,
        x ≠ y ∧ tropicalMulVec (S ω) x = tropicalMulVec (S ω) y :=
  Iff.rfl

/-- The error event `tropicalErrorEvent S d` is the exact complement of the event that $S(\omega)$
is a combinatorial $(t, n, d)$-tropical code. -/
theorem tropicalErrorEvent_eq_compl_isTropicalCode {Ω : Type*} {t n : ℕ}
    (S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)) (d : ℕ) :
    tropicalErrorEvent S d = {ω | ¬ IsTropicalCode (S ω) d} := by
  ext ω
  simp only [mem_tropicalErrorEvent_iff, Set.mem_ofPred_eq, isTropicalCode_iff]
  push Not
  constructor
  · rintro ⟨x, hx, y, hy, hne, heq⟩
    exact ⟨x, y, hx, hy, hne, heq⟩
  · rintro ⟨x, y, hx, hy, hne, heq⟩
    exact ⟨x, hx, y, hy, hne, heq⟩

/-- Monotonicity of `tropicalErrorEvent` in the defect upper bound $d$. -/
theorem tropicalErrorEvent_mono {Ω : Type*} {t n d₁ d₂ : ℕ}
    (S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)) (hd : d₁ ≤ d₂) :
    tropicalErrorEvent S d₁ ⊆ tropicalErrorEvent S d₂ := by
  intro ω hω
  rcases hω with ⟨x, hx, y, hy, hne, heq⟩
  exact ⟨x, atMostFinite_mono hd hx, y, atMostFinite_mono hd hy, hne, heq⟩

/-- The probability of error $P_e^{n, d}(\bm{S})$ of a random $t \times n$ schedule matrix $S$ on
$(\Omega, P)$, defined as the real measure $P(\mathrm{tropicalErrorEvent}\ S\ d)$. -/
noncomputable def errorProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {t n : ℕ}
    (S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)) (d : ℕ) : ℝ :=
  P.real (tropicalErrorEvent S d)

/-- Unfolding lemma for `errorProb`. -/
theorem errorProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {t n : ℕ}
    (S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)) (d : ℕ) :
    errorProb P S d = P.real (tropicalErrorEvent S d) :=
  rfl

/-- `errorProb P S d` is always nonnegative. -/
theorem errorProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {t n : ℕ}
    (S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)) (d : ℕ) :
    0 ≤ errorProb P S d :=
  measureReal_nonneg

/-- `errorProb P S d` equals the real measure of the set of outcomes $\omega$ where $S(\omega)$ is
not a $(t, n, d)$-tropical code. -/
theorem errorProb_eq_measureReal_not_isTropicalCode {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {t n : ℕ} (S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)) (d : ℕ) :
    errorProb P S d = P.real {ω | ¬ IsTropicalCode (S ω) d} := by
  rw [errorProb_def, tropicalErrorEvent_eq_compl_isTropicalCode]

/-- Monotonicity of `errorProb` in the defect parameter $d$ under a finite measure $P$. -/
theorem errorProb_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {t n d₁ d₂ : ℕ} (S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)) (hd : d₁ ≤ d₂) :
    errorProb P S d₁ ≤ errorProb P S d₂ :=
  measureReal_mono (tropicalErrorEvent_mono S hd)

/-- A random $t \times n$ schedule matrix $S$ on $(\Omega, P)$ is a
$(t, n, d, \varepsilon)$-tropical code if its error probability satisfies
$P_e^{n, d}(S) \le \varepsilon$. -/
def IsProbTropicalCode {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {t n : ℕ}
    (S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)) (d : ℕ) (ε : ℝ) : Prop :=
  errorProb P S d ≤ ε

/-- Unfolding lemma for `IsProbTropicalCode`. -/
theorem isProbTropicalCode_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {t n : ℕ}
    (S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)) (d : ℕ) (ε : ℝ) :
    IsProbTropicalCode P S d ε ↔ errorProb P S d ≤ ε :=
  Iff.rfl

/-- Characterization of `IsProbTropicalCode` in terms of `¬ IsTropicalCode (S ω) d`. -/
theorem isProbTropicalCode_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t n : ℕ}
    {S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)} {d : ℕ} {ε : ℝ} :
    IsProbTropicalCode P S d ε ↔ P.real {ω | ¬ IsTropicalCode (S ω) d} ≤ ε := by
  rw [isProbTropicalCode_def, errorProb_eq_measureReal_not_isTropicalCode]

/-- Monotonicity of `IsProbTropicalCode` in the error tolerance $\varepsilon$. -/
theorem IsProbTropicalCode.mono_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t n d : ℕ}
    {S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)} {ε₁ ε₂ : ℝ}
    (h : IsProbTropicalCode P S d ε₁) (hε : ε₁ ≤ ε₂) :
    IsProbTropicalCode P S d ε₂ :=
  le_trans h hε

/-- Anti-monotonicity of `IsProbTropicalCode` in the defect bound $d$ on a finite measure space. -/
theorem IsProbTropicalCode.anti_degree {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {t n d₁ d₂ : ℕ} {S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)} {ε : ℝ}
    (h : IsProbTropicalCode P S d₂ ε) (hd : d₁ ≤ d₂) :
    IsProbTropicalCode P S d₁ ε :=
  le_trans (errorProb_mono P S hd) h

/-- If every realization $S(\omega)$ is a combinatorial $(t, n, d)$-tropical code, then the error
probability $P_e^{n, d}(S)$ vanishes. -/
theorem errorProb_eq_zero_of_forall_isTropicalCode {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {t n d : ℕ} {S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)}
    (h : ∀ ω : Ω, IsTropicalCode (S ω) d) :
    errorProb P S d = 0 := by
  rw [errorProb_eq_measureReal_not_isTropicalCode]
  have hemp : {ω : Ω | ¬ IsTropicalCode (S ω) d} = ∅ := by
    ext ω
    simp [h ω]
  simp [hemp]

/-- If every realization $S(\omega)$ is a combinatorial $(t, n, d)$-tropical code, then $S$ is a
$(t, n, d, 0)$-tropical code. -/
theorem isProbTropicalCode_zero_of_forall_isTropicalCode {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {t n d : ℕ} {S : Ω → Matrix (Fin t) (Fin n) (WithTop ℕ)}
    (h : ∀ ω : Ω, IsTropicalCode (S ω) d) :
    IsProbTropicalCode P S d 0 := by
  rw [isProbTropicalCode_def, errorProb_eq_zero_of_forall_isTropicalCode P h]

/-- For a deterministic schedule matrix $S_0$ on a Dirac probability space, being a
$(t, n, d, 0)$-tropical code is equivalent to being a combinatorial $(t, n, d)$-tropical code. -/
theorem isProbTropicalCode_dirac_zero_iff {Ω : Type*} [MeasurableSpace Ω] (ω₀ : Ω) {t n d : ℕ}
    (S₀ : Matrix (Fin t) (Fin n) (WithTop ℕ)) :
    IsProbTropicalCode (Measure.dirac ω₀) (fun _ ↦ S₀) d 0 ↔ IsTropicalCode S₀ d := by
  rw [isProbTropicalCode_iff]
  by_cases hS : IsTropicalCode S₀ d <;> simp [hS]

/-! ### Section IV-B & IV-C: Canonical I.I.D. Random Matrix Measure from a Row Distribution -/

/-- The discrete measure on binary rows `Fin n → Fin 2` induced by a weight function
`p : (Fin n → Fin 2) → ℝ`, defined as $\sum_{v \in \{0, 1\}^n} \mathrm{ofReal}(p(v))\, \delta_v$. -/
noncomputable def rowMeasure {n : ℕ} (p : (Fin n → Fin 2) → ℝ) :
    Measure (Fin n → Fin 2) :=
  ∑ v : Fin n → Fin 2, ENNReal.ofReal (p v) • Measure.dirac v

/-- Unfolding lemma for `rowMeasure`. -/
theorem rowMeasure_def {n : ℕ} (p : (Fin n → Fin 2) → ℝ) :
    rowMeasure p = ∑ v : Fin n → Fin 2, ENNReal.ofReal (p v) • Measure.dirac v :=
  rfl

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (t : Finset ι)
    (μ : ι → Measure α) (s : Set α) :
    (∑ i ∈ t, μ i) s = ∑ i ∈ t, μ i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

/-- Evaluation of `rowMeasure p` on any subset `s : Set (Fin n → Fin 2)`. -/
theorem rowMeasure_apply {n : ℕ} (p : (Fin n → Fin 2) → ℝ) (s : Set (Fin n → Fin 2))
    [DecidablePred (· ∈ s)] :
    rowMeasure p s =
      ∑ v ∈ Finset.univ.filter (· ∈ s), ENNReal.ofReal (p v) := by
  rw [rowMeasure_def, finset_sum_measure_apply]
  have hterm :
      ∀ v : Fin n → Fin 2,
        (ENNReal.ofReal (p v) • Measure.dirac v) s =
          if v ∈ s then ENNReal.ofReal (p v) else 0 := by
    intro v
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' v MeasurableSet.of_discrete]
    by_cases hv : v ∈ s <;> simp [hv]
  simp_rw [hterm, ← Finset.sum_filter]

/-- `rowMeasure p` is always a finite measure. -/
instance isFiniteMeasure_rowMeasure {n : ℕ} (p : (Fin n → Fin 2) → ℝ) :
    IsFiniteMeasure (rowMeasure p) := by
  classical
  constructor
  rw [rowMeasure_apply]
  exact ENNReal.sum_lt_top.mpr fun v _ ↦ ENNReal.ofReal_lt_top

/-- Under a nonnegative row distribution `p`, the real measure of any set `s` under `rowMeasure p`
equals $\sum_{v \in s} p(v)$. -/
theorem rowMeasure_real_apply {n : ℕ} {p : (Fin n → Fin 2) → ℝ}
    (hp : ∀ v : Fin n → Fin 2, 0 ≤ p v) (s : Set (Fin n → Fin 2))
    [DecidablePred (· ∈ s)] :
    (rowMeasure p).real s = ∑ v ∈ Finset.univ.filter (· ∈ s), p v := by
  rw [measureReal_def, rowMeasure_apply, ENNReal.toReal_sum (fun v _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun v _ ↦ ENNReal.toReal_ofReal (hp v)

/-- Under a nonnegative row distribution `p`, the real measure of a singleton `{v}` under
`rowMeasure p` is `p v`. -/
@[simp]
theorem rowMeasure_real_singleton {n : ℕ} {p : (Fin n → Fin 2) → ℝ}
    (hp : ∀ v : Fin n → Fin 2, 0 ≤ p v) (v : Fin n → Fin 2) :
    (rowMeasure p).real ({v} : Set (Fin n → Fin 2)) = p v := by
  classical
  rw [rowMeasure_real_apply hp]
  have hfilter :
      Finset.univ.filter (fun w : Fin n → Fin 2 ↦ w ∈ ({v} : Set (Fin n → Fin 2))) = {v} := by
    ext w
    simp
  rw [hfilter, Finset.sum_singleton]

/-- When `p` is elementwise nonnegative and sums to `1`, `rowMeasure p` is a probability
measure. -/
theorem isProbabilityMeasure_rowMeasure {n : ℕ} {p : (Fin n → Fin 2) → ℝ}
    (hp0 : ∀ v : Fin n → Fin 2, 0 ≤ p v) (hpsum : ∑ v : Fin n → Fin 2, p v = 1) :
    IsProbabilityMeasure (rowMeasure p) := by
  classical
  constructor
  rw [rowMeasure_apply]
  have hfilter :
      Finset.univ.filter (fun v : Fin n → Fin 2 ↦ v ∈ (Set.univ : Set (Fin n → Fin 2))) =
        Finset.univ := by
    ext v
    simp
  rw [hfilter, ← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ hp0 v), hpsum, ENNReal.ofReal_one]

/-- Any `IsValidRowDistribution d q p` induces a probability measure `rowMeasure p`. -/
theorem IsValidRowDistribution.isProbabilityMeasure_rowMeasure {n d : ℕ} {q : ℝ}
    {p : (Fin n → Fin 2) → ℝ} (hp : IsValidRowDistribution d q p) :
    IsProbabilityMeasure (rowMeasure p) :=
  Papers.arxiv_2305_05112.isProbabilityMeasure_rowMeasure hp.nonneg hp.sum_eq_one

/-- Under `IsValidRowDistribution d q p`, the row isolation event `isolatesRow i₁ I` has real
measure `q` whenever `i₁ ∉ I` and `I.card = d - 1`. -/
theorem IsValidRowDistribution.rowMeasure_real_isolatesRow {n d : ℕ} {q : ℝ}
    {p : (Fin n → Fin 2) → ℝ} (hp : IsValidRowDistribution d q p)
    {i₁ : Fin n} {I : Finset (Fin n)} (hi₁ : i₁ ∉ I) (hI : I.card = d - 1) :
    (rowMeasure p).real {v : Fin n → Fin 2 | isolatesRow i₁ I v} = q := by
  classical
  rw [rowMeasure_real_apply hp.nonneg]
  simpa [isolatesRow_iff] using hp.marginal_eq i₁ I hi₁ hI

/-- The canonical $t$-row i.i.d. probability measure on $t \times n$ binary incidence matrices
`Matrix (Fin t) (Fin n) (Fin 2)` whose rows are drawn independently from `rowMeasure p`. -/
noncomputable def iidMatrixMeasure {n : ℕ} (t : ℕ) (p : (Fin n → Fin 2) → ℝ) :
    Measure (Matrix (Fin t) (Fin n) (Fin 2)) :=
  (Measure.pi fun _ : Fin t ↦ rowMeasure p : Measure (Fin t → Fin n → Fin 2))

/-- Unfolding lemma for `iidMatrixMeasure`. -/
theorem iidMatrixMeasure_def {n : ℕ} (t : ℕ) (p : (Fin n → Fin 2) → ℝ) :
    iidMatrixMeasure t p =
      (Measure.pi fun _ : Fin t ↦ rowMeasure p : Measure (Fin t → Fin n → Fin 2)) :=
  rfl

/-- `iidMatrixMeasure t p` is a finite measure for every `p`. -/
instance isFiniteMeasure_iidMatrixMeasure {n : ℕ} (t : ℕ) (p : (Fin n → Fin 2) → ℝ) :
    IsFiniteMeasure (iidMatrixMeasure t p) :=
  inferInstanceAs (IsFiniteMeasure (Measure.pi fun _ : Fin t ↦ rowMeasure p))

/-- When `p` is elementwise nonnegative and sums to `1`, `iidMatrixMeasure t p` is a probability
measure on `Matrix (Fin t) (Fin n) (Fin 2)`. -/
theorem isProbabilityMeasure_iidMatrixMeasure {n : ℕ} (t : ℕ) {p : (Fin n → Fin 2) → ℝ}
    (hp0 : ∀ v : Fin n → Fin 2, 0 ≤ p v) (hpsum : ∑ v : Fin n → Fin 2, p v = 1) :
    IsProbabilityMeasure (iidMatrixMeasure t p) := by
  have : IsProbabilityMeasure (rowMeasure p) := isProbabilityMeasure_rowMeasure hp0 hpsum
  change IsProbabilityMeasure (Measure.pi fun _ : Fin t ↦ rowMeasure p)
  infer_instance

/-- Any `IsValidRowDistribution d q p` induces a probability measure `iidMatrixMeasure t p`. -/
theorem IsValidRowDistribution.isProbabilityMeasure_iidMatrixMeasure {n d : ℕ} (t : ℕ) {q : ℝ}
    {p : (Fin n → Fin 2) → ℝ} (hp : IsValidRowDistribution d q p) :
    IsProbabilityMeasure (iidMatrixMeasure t p) :=
  Papers.arxiv_2305_05112.isProbabilityMeasure_iidMatrixMeasure t hp.nonneg hp.sum_eq_one

/-- Under a probability distribution `p`, the $k$-th row projection `M ↦ M k` is measure-preserving
from `iidMatrixMeasure t p` to `rowMeasure p`. -/
theorem measurePreserving_row_eval {t n : ℕ} {p : (Fin n → Fin 2) → ℝ}
    (hp0 : ∀ v : Fin n → Fin 2, 0 ≤ p v) (hpsum : ∑ v : Fin n → Fin 2, p v = 1) (k : Fin t) :
    MeasurePreserving (fun M : Matrix (Fin t) (Fin n) (Fin 2) ↦ M k)
      (iidMatrixMeasure t p) (rowMeasure p) := by
  have : IsProbabilityMeasure (rowMeasure p) := isProbabilityMeasure_rowMeasure hp0 hpsum
  exact measurePreserving_eval (fun _ : Fin t ↦ rowMeasure p) k

/-- The indicator random variable $X_k(M) \in \{0, 1\} \subset \mathbb{R}$ recording whether the
$k$-th row of a $t \times n$ binary incidence matrix $M$ isolates column $i_1$ from all columns in
$I$, i.e., $M_{k, i_1} = 1$ and $M_{k, j} = 0$ for all $j \in I$. -/
def rowIsolationIndicator {t n : ℕ} (i₁ : Fin n) (I : Finset (Fin n)) (k : Fin t)
    (M : Matrix (Fin t) (Fin n) (Fin 2)) : ℝ :=
  if isolatesRow i₁ I (M k) then 1 else 0

/-- Unfolding lemma for `rowIsolationIndicator`. -/
theorem rowIsolationIndicator_def {t n : ℕ} (i₁ : Fin n) (I : Finset (Fin n)) (k : Fin t)
    (M : Matrix (Fin t) (Fin n) (Fin 2)) :
    rowIsolationIndicator i₁ I k M = if isolatesRow i₁ I (M k) then 1 else 0 :=
  rfl

/-- `rowIsolationIndicator i₁ I k M` is nonnegative. -/
theorem rowIsolationIndicator_nonneg {t n : ℕ} (i₁ : Fin n) (I : Finset (Fin n)) (k : Fin t)
    (M : Matrix (Fin t) (Fin n) (Fin 2)) :
    0 ≤ rowIsolationIndicator i₁ I k M := by
  unfold rowIsolationIndicator
  split_ifs <;> norm_num

/-- `rowIsolationIndicator i₁ I k M` is at most `1`. -/
theorem rowIsolationIndicator_le_one {t n : ℕ} (i₁ : Fin n) (I : Finset (Fin n)) (k : Fin t)
    (M : Matrix (Fin t) (Fin n) (Fin 2)) :
    rowIsolationIndicator i₁ I k M ≤ 1 := by
  unfold rowIsolationIndicator
  split_ifs <;> norm_num

/-- `rowIsolationIndicator i₁ I k M` takes values in `[0, 1]`. -/
theorem rowIsolationIndicator_mem_Icc {t n : ℕ} (i₁ : Fin n) (I : Finset (Fin n)) (k : Fin t)
    (M : Matrix (Fin t) (Fin n) (Fin 2)) :
    rowIsolationIndicator i₁ I k M ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨rowIsolationIndicator_nonneg i₁ I k M, rowIsolationIndicator_le_one i₁ I k M⟩

private theorem fin_two_ne_one_iff_eq_zero (x : Fin 2) : x ≠ 1 ↔ x = 0 := by
  fin_cases x <;> decide

/-- A row index $k \in \mathrm{Fin}\ t$ belongs to the relative complement
$B_{i_1} \setminus \bigcup_{j \in I} B_j$ of column blocks of $M$ if and only if the $k$-th row
`M k` satisfies `isolatesRow i₁ I (M k)`. -/
theorem mem_sdiff_biUnion_matrixBlocks_iff {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2))
    (i₁ : Fin n) (I : Finset (Fin n)) (k : Fin t) :
    k ∈ matrixBlocks M i₁ \ I.biUnion (matrixBlocks M) ↔ isolatesRow i₁ I (M k) := by
  rw [Finset.mem_sdiff, Finset.mem_biUnion, mem_matrixBlocks_iff, isolatesRow_iff]
  push Not
  refine and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
  rw [mem_matrixBlocks_iff]
  exact fin_two_ne_one_iff_eq_zero (M k j)

/-- The sum $\sum_{k=1}^t X_k(M)$ of the row isolation indicators equals the cardinality
$|B_{i_1} \setminus \bigcup_{j \in I} B_j|$ of the set of tests isolating column $i_1$ from all
columns in $I$. -/
theorem sum_rowIsolationIndicator_eq_card_sdiff {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2))
    (i₁ : Fin n) (I : Finset (Fin n)) :
    (∑ k : Fin t, rowIsolationIndicator i₁ I k M) =
      ((matrixBlocks M i₁ \ I.biUnion (matrixBlocks M)).card : ℝ) := by
  simp only [rowIsolationIndicator_def]
  have hcongr :
      (∑ k : Fin t, if isolatesRow i₁ I (M k) then (1 : ℝ) else 0) =
        ∑ k : Fin t,
          if k ∈ matrixBlocks M i₁ \ I.biUnion (matrixBlocks M) then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun k _ ↦
      if_congr (mem_sdiff_biUnion_matrixBlocks_iff M i₁ I k).symm rfl rfl
  rw [hcongr, ← Finset.sum_filter]
  simp

/-- Under `iidMatrixMeasure t p` for any probability distribution `p`, the row isolation indicator
random variables `(X_k)_{k \in \mathrm{Fin}\ t}` are mutually independent. -/
theorem iIndepFun_rowIsolationIndicator {t n : ℕ} {p : (Fin n → Fin 2) → ℝ}
    (hp0 : ∀ v : Fin n → Fin 2, 0 ≤ p v) (hpsum : ∑ v : Fin n → Fin 2, p v = 1)
    (i₁ : Fin n) (I : Finset (Fin n)) :
    iIndepFun (fun (k : Fin t) (M : Matrix (Fin t) (Fin n) (Fin 2)) ↦
      rowIsolationIndicator i₁ I k M) (iidMatrixMeasure t p) := by
  have : IsProbabilityMeasure (rowMeasure p) := isProbabilityMeasure_rowMeasure hp0 hpsum
  have hpi :
      iIndepFun (fun (k : Fin t) (M : Fin t → Fin n → Fin 2) ↦ M k)
        (Measure.pi fun _ : Fin t ↦ rowMeasure p) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  change iIndepFun
    (fun (k : Fin t) (M : Fin t → Fin n → Fin 2) ↦
      (fun v : Fin n → Fin 2 ↦ if isolatesRow i₁ I v then (1 : ℝ) else 0) (M k))
    (Measure.pi fun _ : Fin t ↦ rowMeasure p)
  exact hpi.comp
    (fun _ : Fin t ↦ fun v : Fin n → Fin 2 ↦ if isolatesRow i₁ I v then (1 : ℝ) else 0)
    (fun _ ↦ Measurable.of_discrete)

/-- Under `IsValidRowDistribution d q p`, the row isolation indicators
`(X_k)_{k \in \mathrm{Fin}\ t}` are mutually independent on `iidMatrixMeasure t p`. -/
theorem IsValidRowDistribution.iIndepFun_rowIsolationIndicator {t n d : ℕ} {q : ℝ}
    {p : (Fin n → Fin 2) → ℝ} (hp : IsValidRowDistribution d q p)
    (i₁ : Fin n) (I : Finset (Fin n)) :
    iIndepFun (fun (k : Fin t) (M : Matrix (Fin t) (Fin n) (Fin 2)) ↦
      rowIsolationIndicator i₁ I k M) (iidMatrixMeasure t p) :=
  Papers.arxiv_2305_05112.iIndepFun_rowIsolationIndicator hp.nonneg hp.sum_eq_one i₁ I

/-- Under `IsValidRowDistribution d q p`, each row isolation indicator
`rowIsolationIndicator i₁ I k` has expectation `q` whenever `i₁ ∉ I` and `I.card = d - 1`. -/
theorem IsValidRowDistribution.integral_rowIsolationIndicator {t n d : ℕ} {q : ℝ}
    {p : (Fin n → Fin 2) → ℝ} (hp : IsValidRowDistribution d q p)
    {i₁ : Fin n} {I : Finset (Fin n)} (hi₁ : i₁ ∉ I) (hI : I.card = d - 1) (k : Fin t) :
    (∫ M, rowIsolationIndicator i₁ I k M ∂(iidMatrixMeasure t p)) = q := by
  have hmp :
      MeasurePreserving (fun M : Matrix (Fin t) (Fin n) (Fin 2) ↦ M k)
        (iidMatrixMeasure t p) (rowMeasure p) :=
    measurePreserving_row_eval hp.nonneg hp.sum_eq_one k
  let f : (Fin n → Fin 2) → ℝ := Set.indicator {v | isolatesRow i₁ I v} (fun _ ↦ (1 : ℝ))
  have hcomp :
      (fun M : Matrix (Fin t) (Fin n) (Fin 2) ↦ rowIsolationIndicator i₁ I k M) =
        fun M ↦ f (M k) := by
    funext M
    simp [rowIsolationIndicator, f, Set.indicator_apply]
  have hmeas_row : Measurable (fun M : Matrix (Fin t) (Fin n) (Fin 2) ↦ M k) :=
    Measurable.of_eval fun j ↦ Matrix.measurable_apply (i := k) (j := j)
  rw [hcomp,
    ← integral_map hmeas_row.aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable,
    hmp.map_eq]
  dsimp [f]
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]
  exact hp.rowMeasure_real_isolatesRow hi₁ hI

/-- Under `IsValidRowDistribution d q p`, the sum of expectations of the $t$ row isolation
indicators equals $t q$. -/
theorem IsValidRowDistribution.sum_integral_rowIsolationIndicator {t n d : ℕ} {q : ℝ}
    {p : (Fin n → Fin 2) → ℝ} (hp : IsValidRowDistribution d q p)
    {i₁ : Fin n} {I : Finset (Fin n)} (hi₁ : i₁ ∉ I) (hI : I.card = d - 1) :
    (∑ k : Fin t, ∫ M, rowIsolationIndicator i₁ I k M ∂(iidMatrixMeasure t p)) = (t : ℝ) * q := by
  simp [hp.integral_rowIsolationIndicator hi₁ hI]

/-! ### Section IV-C, Lemma 3: Multiplicative Chernoff Bound -/

/-- **Multiplicative Lower-Tail Chernoff Bound for Independent $[0, 1]$ Sums.**
For mutually independent `[0, 1]`-valued random variables $X_1, \dots, X_t$ on a probability space
$(\Omega, P)$ with total expectation $\mu = \sum_{k=1}^t \mathbb{E}[X_k]$ and any $\delta \ge 0$
(in particular $0 < \delta < 1$),
$$P\left(\sum_{k=1}^t X_k \le (1 - \delta) \mu\right)
  \le \exp\left(-\frac{\mu \delta^2}{2}\right).$$ -/
theorem lemma_chernoff_indep_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t : ℕ}
    {X : Fin t → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ k : Fin t, AEMeasurable (X k) P)
    (h01 : ∀ k : Fin t, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | (∑ k : Fin t, X k ω) ≤ (1 - δ) * (∑ k : Fin t, ∫ ω', X k ω' ∂P)} ≤
      Real.exp (-(∑ k : Fin t, ∫ ω', X k ω' ∂P) * δ ^ 2 / 2) :=
  h_indep.measureReal_sum_le_one_sub_mul_le_exp
    (s := Finset.univ) (fun k _ ↦ hX k) (fun k _ ↦ h01 k) hδ

/-- **Lemma 3 (Multiplicative Chernoff Bound for Independent Bernoulli Sums).**
Let $X = \sum_{k=1}^t X_k$ where $X_1, \dots, X_t \sim \mathrm{Bern}(p)$ are mutually independent
on $(\Omega, P)$ with $\mu = \mathbb{E}[X] = t p$. Then for all $\delta \ge 0$ (in particular
$0 < \delta < 1$),
$$P(X \le (1 - \delta) \mu) \le \exp\left(-\frac{\mu \delta^2}{2}\right).$$ -/
theorem lemma_chernoff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t : ℕ}
    {p : unitInterval} {X : Fin t → Ω → ℕ}
    (h_indep : iIndepFun X P)
    (hX : ∀ k : Fin t, HasLaw (X k) Ber((1 : ℕ), 0, p) P)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | ((∑ k : Fin t, X k ω : ℕ) : ℝ) ≤ (1 - δ) * ((t : ℝ) * (p : ℝ))} ≤
      Real.exp (-((t : ℝ) * (p : ℝ)) * δ ^ 2 / 2) := by
  have hbin := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli h_indep hX
  rw [Fintype.card_fin] at hbin
  simpa [mul_comm (t : ℝ) (p : ℝ)] using
    measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hbin hδ

/-- **Multiplicative Chernoff Bound for Row Isolation Counts.**
Under `iidMatrixMeasure t p` for a valid row distribution `IsValidRowDistribution d q p`, for any
column $i_1 \notin I$ with $|I| = d - 1$ and any $\delta \ge 0$, the sum
$X = \sum_{k=1}^t X_k$ of the independent Bernoulli$(q)$ row isolation indicators satisfies
$$P(X \le (1 - \delta) t q) \le \exp\left(-\frac{t q \delta^2}{2}\right).$$ -/
theorem measureReal_sum_rowIsolationIndicator_le_exp {t n d : ℕ} {q : ℝ}
    {p : (Fin n → Fin 2) → ℝ} (hp : IsValidRowDistribution d q p)
    {i₁ : Fin n} {I : Finset (Fin n)} (hi₁ : i₁ ∉ I) (hI : I.card = d - 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (iidMatrixMeasure t p).real
        {M | (∑ k : Fin t, rowIsolationIndicator i₁ I k M) ≤ (1 - δ) * ((t : ℝ) * q)} ≤
      Real.exp (-((t : ℝ) * q) * δ ^ 2 / 2) := by
  have hmeas : ∀ k : Fin t,
      Measurable (fun M : Matrix (Fin t) (Fin n) (Fin 2) ↦ rowIsolationIndicator i₁ I k M) := by
    intro k
    have hrow : Measurable (fun M : Matrix (Fin t) (Fin n) (Fin 2) ↦ M k) :=
      Measurable.of_eval fun j ↦ Matrix.measurable_apply (i := k) (j := j)
    exact (Measurable.of_discrete
      (f := fun v : Fin n → Fin 2 ↦ if isolatesRow i₁ I v then (1 : ℝ) else 0)).comp hrow
  have h :=
    lemma_chernoff_indep_sum (hp.iIndepFun_rowIsolationIndicator (t := t) i₁ I)
      (fun k ↦ (hmeas k).aemeasurable)
      (fun k ↦ Filter.Eventually.of_forall (rowIsolationIndicator_mem_Icc i₁ I k)) hδ
  rwa [hp.sum_integral_rowIsolationIndicator hi₁ hI] at h

/-! ### Section IV-C & Section V: Single-Pair Failure Bounds, Index-Pair Counts, and Union Bounds -/

/-- **Single-pair double-disjunctness failure probability bound.**
If $t > 0$, $\Delta > 0$, and $p$ satisfies `IsDoublyDisjunctRowDistribution n d (t : ℝ) Δ p`
(so each row isolates $i_1$ from $I$ with probability $q = (2 + \Delta)/t$), then for any
$i_1 \notin I$ with $|I| = d - 1$,
$$P\left(|B_{i_1} \setminus \bigcup_{j \in I} B_j| < 2\right)
  \le \exp\left(-\frac{\Delta^2}{2(2 + \Delta)}\right).$$ -/
theorem measureReal_card_sdiff_lt_two_le_exp {t n d : ℕ} (ht : 0 < t) {Δ : ℝ} (hΔ : 0 < Δ)
    {p : (Fin n → Fin 2) → ℝ} (hp : IsDoublyDisjunctRowDistribution n d (t : ℝ) Δ p)
    {i₁ : Fin n} {I : Finset (Fin n)} (hi₁ : i₁ ∉ I) (hI : I.card = d - 1) :
    (iidMatrixMeasure t p).real
        {M | (matrixBlocks M i₁ \ I.biUnion (matrixBlocks M)).card < 2} ≤
      Real.exp (-Δ ^ 2 / (2 * (2 + Δ))) := by
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have h2Δ : 0 < 2 + Δ := by linarith
  let δ : ℝ := Δ / (2 + Δ)
  have hδ0 : 0 ≤ δ := div_nonneg hΔ.le h2Δ.le
  have hμ : (t : ℝ) * ((2 + Δ) / (t : ℝ)) = 2 + Δ := mul_div_cancel₀ (2 + Δ) htR.ne'
  have hthresh : (1 - δ) * ((t : ℝ) * ((2 + Δ) / (t : ℝ))) = 2 := by
    rw [hμ]
    dsimp [δ]
    field_simp [h2Δ.ne']
    ring
  have hrate : -((t : ℝ) * ((2 + Δ) / (t : ℝ))) * δ ^ 2 / 2 = -Δ ^ 2 / (2 * (2 + Δ)) := by
    rw [hμ]
    dsimp [δ]
    field_simp [h2Δ.ne']
  have hsub :
      {M : Matrix (Fin t) (Fin n) (Fin 2) |
          (matrixBlocks M i₁ \ I.biUnion (matrixBlocks M)).card < 2} ⊆
        {M | (∑ k : Fin t, rowIsolationIndicator i₁ I k M) ≤
          (1 - δ) * ((t : ℝ) * ((2 + Δ) / (t : ℝ)))} := by
    intro M hM
    simp only [Set.mem_ofPred_eq] at hM ⊢
    rw [sum_rowIsolationIndicator_eq_card_sdiff, hthresh]
    exact_mod_cast hM.le
  refine (measureReal_mono (μ := iidMatrixMeasure t p) hsub).trans ?_
  have hchernoff := measureReal_sum_rowIsolationIndicator_le_exp (t := t) hp hi₁ hI hδ0
  rwa [hrate] at hchernoff

/-- **Single-pair disjunctness failure probability bound (Section V).**
If $t > 0$, $\Delta > 0$, and $p$ satisfies `IsDisjunctRowDistribution n d (t : ℝ) Δ p`
(so each row isolates $i_1$ from $I$ with probability $q = (1 + \Delta)/t$), then for any
$i_1 \notin I$ with $|I| = d - 1$,
$$P\left(|B_{i_1} \setminus \bigcup_{j \in I} B_j| < 1\right)
  \le \exp\left(-\frac{\Delta^2}{2(1 + \Delta)}\right).$$ -/
theorem measureReal_card_sdiff_lt_one_le_exp {t n d : ℕ} (ht : 0 < t) {Δ : ℝ} (hΔ : 0 < Δ)
    {p : (Fin n → Fin 2) → ℝ} (hp : IsDisjunctRowDistribution n d (t : ℝ) Δ p)
    {i₁ : Fin n} {I : Finset (Fin n)} (hi₁ : i₁ ∉ I) (hI : I.card = d - 1) :
    (iidMatrixMeasure t p).real
        {M | (matrixBlocks M i₁ \ I.biUnion (matrixBlocks M)).card < 1} ≤
      Real.exp (-Δ ^ 2 / (2 * (1 + Δ))) := by
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have h1Δ : 0 < 1 + Δ := by linarith
  let δ : ℝ := Δ / (1 + Δ)
  have hδ0 : 0 ≤ δ := div_nonneg hΔ.le h1Δ.le
  have hμ : (t : ℝ) * ((1 + Δ) / (t : ℝ)) = 1 + Δ := mul_div_cancel₀ (1 + Δ) htR.ne'
  have hthresh : (1 - δ) * ((t : ℝ) * ((1 + Δ) / (t : ℝ))) = 1 := by
    rw [hμ]
    dsimp [δ]
    field_simp [h1Δ.ne']
    ring
  have hrate : -((t : ℝ) * ((1 + Δ) / (t : ℝ))) * δ ^ 2 / 2 = -Δ ^ 2 / (2 * (1 + Δ)) := by
    rw [hμ]
    dsimp [δ]
    field_simp [h1Δ.ne']
  have hsub :
      {M : Matrix (Fin t) (Fin n) (Fin 2) |
          (matrixBlocks M i₁ \ I.biUnion (matrixBlocks M)).card < 1} ⊆
        {M | (∑ k : Fin t, rowIsolationIndicator i₁ I k M) ≤
          (1 - δ) * ((t : ℝ) * ((1 + Δ) / (t : ℝ)))} := by
    intro M hM
    simp only [Set.mem_ofPred_eq] at hM ⊢
    rw [sum_rowIsolationIndicator_eq_card_sdiff, hthresh]
    exact_mod_cast hM.le
  refine (measureReal_mono (μ := iidMatrixMeasure t p) hsub).trans ?_
  have hchernoff := measureReal_sum_rowIsolationIndicator_le_exp (t := t) hp hi₁ hI hδ0
  rwa [hrate] at hchernoff

private theorem log_div_mul_choose_pos {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hchoose_ge1 : (1 : ℝ) ≤ (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hdn
  have hN_ge1 : 1 ≤ (d : ℝ) * (n.choose d : ℝ) :=
    one_le_mul_of_one_le_of_one_le hd_ge1 hchoose_ge1
  have harg_gt1 : 1 < ((d : ℝ) / ε) * (n.choose d : ℝ) := by
    have : ((d : ℝ) / ε) * (n.choose d : ℝ) = ((d : ℝ) * (n.choose d : ℝ)) / ε := by ring
    rw [this, one_lt_div hε0]
    exact lt_of_lt_of_le hε1 hN_ge1
  exact Real.log_pos harg_gt1

/-- For $1 \le d \le n$, $0 < \varepsilon < 1$, and
$\Delta = 2 + 2 \log\left(\frac{d}{\varepsilon} \binom{n}{d}\right)$, the union-bound upper estimate
satisfies
$$d \binom{n}{d} \exp\left(-\frac{\Delta^2}{2(2 + \Delta)}\right) \le \varepsilon.$$ -/
theorem mul_choose_mul_exp_doublyDisjunct_le {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let Δ : ℝ := 2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))
    (d : ℝ) * (n.choose d : ℝ) * Real.exp (-Δ ^ 2 / (2 * (2 + Δ))) ≤ ε := by
  dsimp only
  let N : ℝ := (d : ℝ) * (n.choose d : ℝ)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hchoose_ge1 : (1 : ℝ) ≤ (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hdn
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le hd_ge1 hchoose_ge1)
  have hL_pos : 0 < Real.log (N / ε) := by
    have harg : ((d : ℝ) / ε) * (n.choose d : ℝ) = N / ε := by dsimp [N]; ring
    simpa [harg] using log_div_mul_choose_pos hd1 hdn hε0 hε1
  have harg_eq : ((d : ℝ) / ε) * (n.choose d : ℝ) = N / ε := by dsimp [N]; ring
  rw [harg_eq]
  let L : ℝ := Real.log (N / ε)
  let Δ : ℝ := 2 + 2 * L
  have h2Δ_pos : 0 < 2 * (2 + Δ) := by dsimp [Δ]; linarith
  have hL_le : L ≤ Δ ^ 2 / (2 * (2 + Δ)) := by
    rw [le_div_iff₀ h2Δ_pos]
    dsimp [Δ]
    nlinarith
  have hexp_le : Real.exp (-Δ ^ 2 / (2 * (2 + Δ))) ≤ Real.exp (-L) := by
    refine Real.exp_le_exp.mpr ?_
    have : -Δ ^ 2 / (2 * (2 + Δ)) = -(Δ ^ 2 / (2 * (2 + Δ))) := neg_div _ _
    linarith
  calc
    N * Real.exp (-Δ ^ 2 / (2 * (2 + Δ)))
      ≤ N * Real.exp (-L) := mul_le_mul_of_nonneg_left hexp_le hN_pos.le
    _ = N * (N / ε)⁻¹ := by
      dsimp [L]
      rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ = ε := by
      rw [inv_div, mul_div_cancel₀ _ hN_pos.ne']

/-- For $1 \le d \le n$, $0 < \varepsilon < 1$, and
$\Delta = 1 + 2 \log\left(\frac{d}{\varepsilon} \binom{n}{d}\right)$, the Section V union-bound
upper estimate satisfies
$$d \binom{n}{d} \exp\left(-\frac{\Delta^2}{2(1 + \Delta)}\right) \le \varepsilon.$$ -/
theorem mul_choose_mul_exp_disjunct_le {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let Δ : ℝ := 1 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))
    (d : ℝ) * (n.choose d : ℝ) * Real.exp (-Δ ^ 2 / (2 * (1 + Δ))) ≤ ε := by
  dsimp only
  let N : ℝ := (d : ℝ) * (n.choose d : ℝ)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hchoose_ge1 : (1 : ℝ) ≤ (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hdn
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le hd_ge1 hchoose_ge1)
  have hL_pos : 0 < Real.log (N / ε) := by
    have harg : ((d : ℝ) / ε) * (n.choose d : ℝ) = N / ε := by dsimp [N]; ring
    simpa [harg] using log_div_mul_choose_pos hd1 hdn hε0 hε1
  have harg_eq : ((d : ℝ) / ε) * (n.choose d : ℝ) = N / ε := by dsimp [N]; ring
  rw [harg_eq]
  let L : ℝ := Real.log (N / ε)
  let Δ : ℝ := 1 + 2 * L
  have h1Δ_pos : 0 < 2 * (1 + Δ) := by dsimp [Δ]; linarith
  have hL_le : L ≤ Δ ^ 2 / (2 * (1 + Δ)) := by
    rw [le_div_iff₀ h1Δ_pos]
    dsimp [Δ]
    nlinarith
  have hexp_le : Real.exp (-Δ ^ 2 / (2 * (1 + Δ))) ≤ Real.exp (-L) := by
    refine Real.exp_le_exp.mpr ?_
    have : -Δ ^ 2 / (2 * (1 + Δ)) = -(Δ ^ 2 / (2 * (1 + Δ))) := neg_div _ _
    linarith
  calc
    N * Real.exp (-Δ ^ 2 / (2 * (1 + Δ)))
      ≤ N * Real.exp (-L) := mul_le_mul_of_nonneg_left hexp_le hN_pos.le
    _ = N * (N / ε)⁻¹ := by
      dsimp [L]
      rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ = ε := by
      rw [inv_div, mul_div_cancel₀ _ hN_pos.ne']

/-- The finite set of all column-isolation index pairs $(i_1, I) \in [n] \times 2^{[n]}$ such that
$i_1 \notin I$ and $|I| = d - 1$. -/
def isolationIndexPairs (n d : ℕ) : Finset (Fin n × Finset (Fin n)) :=
  Finset.univ.filter fun pair ↦ pair.1 ∉ pair.2 ∧ pair.2.card = d - 1

/-- Unfolding lemma for `isolationIndexPairs`. -/
theorem isolationIndexPairs_def (n d : ℕ) :
    isolationIndexPairs n d =
      Finset.univ.filter fun pair ↦ pair.1 ∉ pair.2 ∧ pair.2.card = d - 1 :=
  rfl

/-- Membership in `isolationIndexPairs n d`. -/
@[simp, grind =]
theorem mem_isolationIndexPairs_iff {n d : ℕ} {pair : Fin n × Finset (Fin n)} :
    pair ∈ isolationIndexPairs n d ↔ pair.1 ∉ pair.2 ∧ pair.2.card = d - 1 := by
  simp [isolationIndexPairs]

/-- Combinatorial binomial identity $n \binom{n-1}{d-1} = d \binom{n}{d}$ for $1 \le d \le n$. -/
theorem mul_choose_sub_one_eq_mul_choose {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    n * (n - 1).choose (d - 1) = d * n.choose d := by
  have hn1 : 1 ≤ n := le_trans hd1 hdn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd1
  simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq m k

/-- For $1 \le d \le n$, the number of isolation index pairs $(i_1, I)$ with $i_1 \notin I$ and
$|I| = d - 1$ equals $d \binom{n}{d}$. -/
theorem card_isolationIndexPairs {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (isolationIndexPairs n d).card = d * n.choose d := by
  have hbij :
      isolationIndexPairs n d =
        ((Finset.univ : Finset (Fin n)).sigma fun i₁ : Fin n ↦
          Finset.powersetCard (d - 1) (Finset.univ.erase i₁)).map
            (Equiv.sigmaEquivProd (Fin n) (Finset (Fin n))).toEmbedding := by
    ext ⟨i₁, I⟩
    simp [isolationIndexPairs, Finset.mem_powersetCard, Finset.subset_erase]
  rw [hbij, Finset.card_map, Finset.card_sigma]
  have hinner :
      ∀ i₁ : Fin n,
        (Finset.powersetCard (d - 1) (Finset.univ.erase i₁)).card = (n - 1).choose (d - 1) := by
    intro i₁
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin]
  simp_rw [hinner, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  exact mul_choose_sub_one_eq_mul_choose hd1 hdn

/-- The set of $t \times n$ binary matrices failing `IsExactDoublyDisjunctMatrix M (d - 1)` is the
union over `pair ∈ isolationIndexPairs n d` of the single-pair failure events
`|B_{pair.1} \ ⋃_{j ∈ pair.2} B_j| < 2`. -/
theorem setOf_not_isExactDoublyDisjunctMatrix_eq_biUnion (t n d : ℕ) :
    {M : Matrix (Fin t) (Fin n) (Fin 2) | ¬ IsExactDoublyDisjunctMatrix M (d - 1)} =
      ⋃ pair ∈ isolationIndexPairs n d,
        {M : Matrix (Fin t) (Fin n) (Fin 2) |
          (matrixBlocks M pair.1 \ pair.2.biUnion (matrixBlocks M)).card < 2} := by
  ext M
  change ¬ IsExactFoldDisjunctBlocks (matrixBlocks M) (d - 1) 2 ↔ _
  simp only [isExactFoldDisjunctBlocks_def, Set.mem_iUnion, Set.mem_ofPred_eq,
    mem_isolationIndexPairs_iff, Prod.exists]
  push Not
  constructor
  · rintro ⟨i₁, I, hi₁, hI, hlt⟩
    exact ⟨i₁, I, ⟨hi₁, hI⟩, hlt⟩
  · rintro ⟨i₁, I, ⟨hi₁, hI⟩, hlt⟩
    exact ⟨i₁, I, hi₁, hI, hlt⟩

/-- The set of $t \times n$ binary matrices failing `IsExactDisjunctMatrix M (d - 1)` is the
union over `pair ∈ isolationIndexPairs n d` of the single-pair failure events
`|B_{pair.1} \ ⋃_{j ∈ pair.2} B_j| < 1`. -/
theorem setOf_not_isExactDisjunctMatrix_eq_biUnion (t n d : ℕ) :
    {M : Matrix (Fin t) (Fin n) (Fin 2) | ¬ IsExactDisjunctMatrix M (d - 1)} =
      ⋃ pair ∈ isolationIndexPairs n d,
        {M : Matrix (Fin t) (Fin n) (Fin 2) |
          (matrixBlocks M pair.1 \ pair.2.biUnion (matrixBlocks M)).card < 1} := by
  ext M
  change ¬ IsExactFoldDisjunctBlocks (matrixBlocks M) (d - 1) 1 ↔ _
  simp only [isExactFoldDisjunctBlocks_def, Set.mem_iUnion, Set.mem_ofPred_eq,
    mem_isolationIndexPairs_iff, Prod.exists]
  push Not
  constructor
  · rintro ⟨i₁, I, hi₁, hI, hlt⟩
    exact ⟨i₁, I, ⟨hi₁, hI⟩, hlt⟩
  · rintro ⟨i₁, I, ⟨hi₁, hI⟩, hlt⟩
    exact ⟨i₁, I, hi₁, hI, hlt⟩

/-- When $d < n$, exact-$d$ and at-most-$d$ disjunctness of a $t \times n$ binary matrix are
equivalent. -/
theorem isExactDisjunctMatrix_iff_isDisjunctMatrix {t n d : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} (hd : d < n) :
    IsExactDisjunctMatrix M d ↔ IsDisjunctMatrix M d :=
  isExactFoldDisjunctBlocks_iff_isFoldDisjunctBlocks hd

/-- **High-probability exact-$(d - 1)$ double disjunctness of the i.i.d. random matrix.**
For $1 \le d \le n$, $t > 0$, $\varepsilon \in (0, 1)$,
$\Delta = 2 + 2 \log\left(\frac{d}{\varepsilon}\binom{n}{d}\right)$, and any row distribution $p$
satisfying `IsDoublyDisjunctRowDistribution n d (t : ℝ) Δ p`, the i.i.d. random matrix measure
`iidMatrixMeasure t p` fails to produce an exact-$(d - 1)$ doubly disjunct matrix with probability
at most $\varepsilon$. -/
theorem measureReal_not_isExactDoublyDisjunctMatrix_le {t n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (ht : 0 < t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {p : (Fin n → Fin 2) → ℝ}
    (hp : IsDoublyDisjunctRowDistribution n d (t : ℝ)
      (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) p) :
    (iidMatrixMeasure t p).real {M | ¬ IsExactDoublyDisjunctMatrix M (d - 1)} ≤ ε := by
  let Δ : ℝ := 2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))
  have hΔ_pos : 0 < Δ := by
    have := log_div_mul_choose_pos hd1 hdn hε0 hε1
    dsimp [Δ]
    linarith
  rw [setOf_not_isExactDoublyDisjunctMatrix_eq_biUnion]
  refine (measureReal_biUnion_finset_le (isolationIndexPairs n d) _).trans ?_
  calc
    (∑ pair ∈ isolationIndexPairs n d,
        (iidMatrixMeasure t p).real
          {M | (matrixBlocks M pair.1 \ pair.2.biUnion (matrixBlocks M)).card < 2})
      ≤ ∑ _pair ∈ isolationIndexPairs n d, Real.exp (-Δ ^ 2 / (2 * (2 + Δ))) := by
        refine Finset.sum_le_sum fun pair hpair ↦ ?_
        rw [mem_isolationIndexPairs_iff] at hpair
        exact measureReal_card_sdiff_lt_two_le_exp ht hΔ_pos hp hpair.1 hpair.2
    _ = ((isolationIndexPairs n d).card : ℝ) * Real.exp (-Δ ^ 2 / (2 * (2 + Δ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (d : ℝ) * (n.choose d : ℝ) * Real.exp (-Δ ^ 2 / (2 * (2 + Δ))) := by
        rw [card_isolationIndexPairs hd1 hdn, Nat.cast_mul]
    _ ≤ ε := mul_choose_mul_exp_doublyDisjunct_le hd1 hdn hε0 hε1

/-- **High-probability $(d - 1)$-double disjunctness of the i.i.d. random matrix.**
For $1 \le d \le n$, $t > 0$, $\varepsilon \in (0, 1)$,
$\Delta = 2 + 2 \log\left(\frac{d}{\varepsilon}\binom{n}{d}\right)$, and any row distribution $p$
satisfying `IsDoublyDisjunctRowDistribution n d (t : ℝ) Δ p`, the i.i.d. random matrix measure
`iidMatrixMeasure t p` fails to produce a $(d - 1)$-doubly disjunct matrix with probability at most
$\varepsilon$. -/
theorem measureReal_not_isDoublyDisjunctMatrix_le {t n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (ht : 0 < t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {p : (Fin n → Fin 2) → ℝ}
    (hp : IsDoublyDisjunctRowDistribution n d (t : ℝ)
      (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) p) :
    (iidMatrixMeasure t p).real {M | ¬ IsDoublyDisjunctMatrix M (d - 1)} ≤ ε := by
  have hlt : d - 1 < n := by omega
  have hset :
      {M : Matrix (Fin t) (Fin n) (Fin 2) | ¬ IsDoublyDisjunctMatrix M (d - 1)} =
        {M | ¬ IsExactDoublyDisjunctMatrix M (d - 1)} := by
    ext M
    simp [isExactDoublyDisjunctMatrix_iff_isDoublyDisjunctMatrix hlt]
  rw [hset]
  exact measureReal_not_isExactDoublyDisjunctMatrix_le hd1 hdn ht hε0 hε1 hp

/-- **High-probability exact-$(d - 1)$ disjunctness of the i.i.d. random matrix (Section V).**
For $1 \le d \le n$, $t > 0$, $\varepsilon \in (0, 1)$,
$\Delta = 1 + 2 \log\left(\frac{d}{\varepsilon}\binom{n}{d}\right)$, and any row distribution $p$
satisfying `IsDisjunctRowDistribution n d (t : ℝ) Δ p`, the i.i.d. random matrix measure
`iidMatrixMeasure t p` fails to produce an exact-$(d - 1)$ disjunct matrix with probability at most
$\varepsilon$. -/
theorem measureReal_not_isExactDisjunctMatrix_le {t n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (ht : 0 < t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {p : (Fin n → Fin 2) → ℝ}
    (hp : IsDisjunctRowDistribution n d (t : ℝ)
      (1 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) p) :
    (iidMatrixMeasure t p).real {M | ¬ IsExactDisjunctMatrix M (d - 1)} ≤ ε := by
  let Δ : ℝ := 1 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))
  have hΔ_pos : 0 < Δ := by
    have := log_div_mul_choose_pos hd1 hdn hε0 hε1
    dsimp [Δ]
    linarith
  rw [setOf_not_isExactDisjunctMatrix_eq_biUnion]
  refine (measureReal_biUnion_finset_le (isolationIndexPairs n d) _).trans ?_
  calc
    (∑ pair ∈ isolationIndexPairs n d,
        (iidMatrixMeasure t p).real
          {M | (matrixBlocks M pair.1 \ pair.2.biUnion (matrixBlocks M)).card < 1})
      ≤ ∑ _pair ∈ isolationIndexPairs n d, Real.exp (-Δ ^ 2 / (2 * (1 + Δ))) := by
        refine Finset.sum_le_sum fun pair hpair ↦ ?_
        rw [mem_isolationIndexPairs_iff] at hpair
        exact measureReal_card_sdiff_lt_one_le_exp ht hΔ_pos hp hpair.1 hpair.2
    _ = ((isolationIndexPairs n d).card : ℝ) * Real.exp (-Δ ^ 2 / (2 * (1 + Δ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (d : ℝ) * (n.choose d : ℝ) * Real.exp (-Δ ^ 2 / (2 * (1 + Δ))) := by
        rw [card_isolationIndexPairs hd1 hdn, Nat.cast_mul]
    _ ≤ ε := mul_choose_mul_exp_disjunct_le hd1 hdn hε0 hε1

/-- **High-probability $(d - 1)$-disjunctness of the i.i.d. random matrix (Section V).**
For $1 \le d \le n$, $t > 0$, $\varepsilon \in (0, 1)$,
$\Delta = 1 + 2 \log\left(\frac{d}{\varepsilon}\binom{n}{d}\right)$, and any row distribution $p$
satisfying `IsDisjunctRowDistribution n d (t : ℝ) Δ p`, the i.i.d. random matrix measure
`iidMatrixMeasure t p` fails to produce a $(d - 1)$-disjunct matrix with probability at most
$\varepsilon$. -/
theorem measureReal_not_isDisjunctMatrix_le {t n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (ht : 0 < t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {p : (Fin n → Fin 2) → ℝ}
    (hp : IsDisjunctRowDistribution n d (t : ℝ)
      (1 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) p) :
    (iidMatrixMeasure t p).real {M | ¬ IsDisjunctMatrix M (d - 1)} ≤ ε := by
  have hlt : d - 1 < n := by omega
  have hset :
      {M : Matrix (Fin t) (Fin n) (Fin 2) | ¬ IsDisjunctMatrix M (d - 1)} =
        {M | ¬ IsExactDisjunctMatrix M (d - 1)} := by
    ext M
    simp [isExactDisjunctMatrix_iff_isDisjunctMatrix hlt]
  rw [hset]
  exact measureReal_not_isExactDisjunctMatrix_le hd1 hdn ht hε0 hε1 hp

/-! ### Section IV-C & Section V: Test-Count Thresholds and Method Comparison -/

/-- The unrelaxed binomial-logarithm test-count threshold
$$\sqrt{\frac{n - d}{n}}\, e d
  \left(4 + 2 \log\left(\frac{d}{\varepsilon}\binom{n}{d}\right)\right)$$
for the direct probabilistic construction of a $(d - 1)$-doubly disjunct matrix. -/
noncomputable def directGrossTestThreshold (n d : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt (((n - d : ℕ) : ℝ) / (n : ℝ)) * Real.exp 1 * (d : ℝ) *
    (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)))

/-- Unfolding lemma for `directGrossTestThreshold`. -/
theorem directGrossTestThreshold_def (n d : ℕ) (ε : ℝ) :
    directGrossTestThreshold n d ε =
      Real.sqrt (((n - d : ℕ) : ℝ) / (n : ℝ)) * Real.exp 1 * (d : ℝ) *
        (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) :=
  rfl

/-- The explicit test-count threshold
$$2 e \left(d^2 \log\left(\frac{n e}{d}\right)
  + d \log\left(\frac{d}{\varepsilon}\right) + 2 d\right)$$
for the direct probabilistic construction of a $(t, n, d, \varepsilon)$-tropical code. -/
noncomputable def directTestThreshold (n d : ℕ) (ε : ℝ) : ℝ :=
  2 * Real.exp 1 *
    ((d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
      (d : ℝ) * Real.log ((d : ℝ) / ε) + 2 * (d : ℝ))

/-- Unfolding lemma for `directTestThreshold`. -/
theorem directTestThreshold_def (n d : ℕ) (ε : ℝ) :
    directTestThreshold n d ε =
      2 * Real.exp 1 *
        ((d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
          (d : ℝ) * Real.log ((d : ℝ) / ε) + 2 * (d : ℝ)) :=
  rfl

/-- The Section V test-count threshold
$$e \left(2 d^2 \log\left(\frac{n e}{d}\right)
  + 2 d \log\left(\frac{d}{\varepsilon}\right) + 3 d\right)$$
for constructing a $(d - 1)$-disjunct matrix probabilistically with failure probability at most
$\varepsilon$. -/
noncomputable def disjunctTestThreshold (n d : ℕ) (ε : ℝ) : ℝ :=
  Real.exp 1 *
    (2 * (d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
      2 * (d : ℝ) * Real.log ((d : ℝ) / ε) + 3 * (d : ℝ))

/-- Unfolding lemma for `disjunctTestThreshold`. -/
theorem disjunctTestThreshold_def (n d : ℕ) (ε : ℝ) :
    disjunctTestThreshold n d ε =
      Real.exp 1 *
        (2 * (d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
          2 * (d : ℝ) * Real.log ((d : ℝ) / ε) + 3 * (d : ℝ)) :=
  rfl

/-- The Section V test-count threshold
$$2 e \left(2 d^2 \log\left(\frac{n e}{d}\right)
  + 2 d \log\left(\frac{d}{\varepsilon}\right) + 3 d\right)$$
for Method 2 (constructing a $(d - 1)$-disjunct matrix probabilistically and then doubling the
number of tests to obtain a $(d - 1)$-doubly disjunct matrix). -/
noncomputable def doubledDisjunctTestThreshold (n d : ℕ) (ε : ℝ) : ℝ :=
  2 * disjunctTestThreshold n d ε

/-- Unfolding lemma for `doubledDisjunctTestThreshold`. -/
theorem doubledDisjunctTestThreshold_def (n d : ℕ) (ε : ℝ) :
    doubledDisjunctTestThreshold n d ε = 2 * disjunctTestThreshold n d ε :=
  rfl

private theorem log_ne_div_and_log_div_pos {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) ∧ 0 < Real.log ((d : ℝ) / ε) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hdnR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hexp_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  refine ⟨Real.log_pos ((one_lt_div hd_pos).mpr (by nlinarith)),
    Real.log_pos ((one_lt_div hε0).mpr (lt_of_lt_of_le hε1 hd_ge1))⟩

/-- For $1 \le d \le n$ and $\varepsilon \in (0, 1)$, the unrelaxed threshold
`directGrossTestThreshold n d ε` is bounded above by the relaxed closed-form threshold
`directTestThreshold n d ε`. -/
theorem directGrossTestThreshold_le_directTestThreshold {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    directGrossTestThreshold n d ε ≤ directTestThreshold n d ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hlog_pos : 0 < Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)) :=
    log_div_mul_choose_pos hd1 hdn hε0 hε1
  have hsqrt_le : Real.sqrt (((n - d : ℕ) : ℝ) / (n : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have hsub_le : ((n - d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n d
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact (div_le_one hn_pos).mpr hsub_le
  have hlog := log_div_mul_choose_le hd1 hdn hε0
  have hstep1 :
      directGrossTestThreshold n d ε ≤
        Real.exp 1 * (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) := by
    unfold directGrossTestThreshold
    have hfactor_nonneg :
        0 ≤ Real.exp 1 * (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hsqrt_le hfactor_nonneg]
  have hstep2 :
      Real.exp 1 * (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) ≤
        directTestThreshold n d ε := by
    unfold directTestThreshold
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hinner :
        (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) ≤
          2 * ((d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
            (d : ℝ) * Real.log ((d : ℝ) / ε) + 2 * (d : ℝ)) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hinner hexp_pos.le
    linarith
  exact hstep1.trans hstep2

/-- **Section V Test-Count Comparison (Method 3 vs. Method 2).**
For $1 \le d \le n$ and $\varepsilon \in (0, 1)$, the direct probabilistic double-disjunct test
threshold `directTestThreshold n d ε` (Method 3) is strictly smaller than the doubled probabilistic
disjunct test threshold `doubledDisjunctTestThreshold n d ε` (Method 2):
$$2 e \left(d^2 \log\left(\frac{n e}{d}\right)
  + d \log\left(\frac{d}{\varepsilon}\right) + 2 d\right)
  < 2 e \left(2 d^2 \log\left(\frac{n e}{d}\right)
    + 2 d \log\left(\frac{d}{\varepsilon}\right) + 3 d\right).$$ -/
theorem directTestThreshold_lt_doubledDisjunctTestThreshold {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    directTestThreshold n d ε < doubledDisjunctTestThreshold n d ε := by
  unfold directTestThreshold doubledDisjunctTestThreshold disjunctTestThreshold
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  obtain ⟨hlog1_pos, hlog2_pos⟩ := log_ne_div_and_log_div_pos hd1 hdn hε0 hε1
  have hdiff_pos :
      0 < (d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
        (d : ℝ) * Real.log ((d : ℝ) / ε) + (d : ℝ) := by
    positivity
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

/-- **Combined Probabilistic Existence and Concentration for $(d - 1)$-Doubly Disjunct Matrices.**
For $2 \le d \le n$, $\varepsilon \in (0, 1)$, and
$t > \mathrm{directTestThreshold}\ n\ d\ \varepsilon$, there exists a probability distribution $p$
on binary rows of length $n$ such that `iidMatrixMeasure t p` is a probability measure and a random
$t \times n$ matrix $M$ drawn from `iidMatrixMeasure t p` fails to be $(d - 1)$-doubly disjunct
with probability at most $\varepsilon$. -/
theorem exists_iidMatrixMeasure_isDoublyDisjunctMatrix_of_test_bound {t n d : ℕ}
    (hd2 : 2 ≤ d) (hdn : d ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : directTestThreshold n d ε < (t : ℝ)) :
    ∃ p : (Fin n → Fin 2) → ℝ,
      IsDoublyDisjunctRowDistribution n d (t : ℝ)
        (2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) p ∧
      IsProbabilityMeasure (iidMatrixMeasure t p) ∧
      (iidMatrixMeasure t p).real {M | ¬ IsDoublyDisjunctMatrix M (d - 1)} ≤ ε := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨_, _, p, hp⟩ :=
    exists_doublyDisjunctRowDistribution_of_test_bound hd2 hdn hε0 hε1 ht
  have ht_pos : 0 < t := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    obtain ⟨hlog1_pos, hlog2_pos⟩ := log_ne_div_and_log_div_pos hd1 hdn hε0 hε1
    have hthresh_pos : 0 < directTestThreshold n d ε := by
      unfold directTestThreshold
      positivity
    exact Nat.cast_pos.mp (lt_trans hthresh_pos ht)
  exact ⟨p, hp, IsValidRowDistribution.isProbabilityMeasure_iidMatrixMeasure t hp,
    measureReal_not_isDoublyDisjunctMatrix_le hd1 hdn ht_pos hε0 hε1 hp⟩

/-- **Combined Probabilistic Existence and Concentration for $(d - 1)$-Disjunct Matrices.**
For $2 \le d \le n$, $\varepsilon \in (0, 1)$, and
$t > \mathrm{disjunctTestThreshold}\ n\ d\ \varepsilon$, there exists a probability distribution
$p$ on binary rows of length $n$ such that `iidMatrixMeasure t p` is a probability measure and a
random $t \times n$ matrix $M$ drawn from `iidMatrixMeasure t p` fails to be $(d - 1)$-disjunct
with probability at most $\varepsilon$. -/
theorem exists_iidMatrixMeasure_isDisjunctMatrix_of_test_bound {t n d : ℕ}
    (hd2 : 2 ≤ d) (hdn : d ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : disjunctTestThreshold n d ε < (t : ℝ)) :
    ∃ p : (Fin n → Fin 2) → ℝ,
      IsDisjunctRowDistribution n d (t : ℝ)
        (1 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) p ∧
      IsProbabilityMeasure (iidMatrixMeasure t p) ∧
      (iidMatrixMeasure t p).real {M | ¬ IsDisjunctMatrix M (d - 1)} ≤ ε := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨_, _, p, hp⟩ :=
    exists_disjunctRowDistribution_of_test_bound hd2 hdn hε0 hε1 ht
  have ht_pos : 0 < t := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    obtain ⟨hlog1_pos, hlog2_pos⟩ := log_ne_div_and_log_div_pos hd1 hdn hε0 hε1
    have hthresh_pos : 0 < disjunctTestThreshold n d ε := by
      unfold disjunctTestThreshold
      positivity
    exact Nat.cast_pos.mp (lt_trans hthresh_pos ht)
  exact ⟨p, hp, IsValidRowDistribution.isProbabilityMeasure_iidMatrixMeasure t hp,
    measureReal_not_isDisjunctMatrix_le hd1 hdn ht_pos hε0 hε1 hp⟩

end Papers.arxiv_2305_05112
