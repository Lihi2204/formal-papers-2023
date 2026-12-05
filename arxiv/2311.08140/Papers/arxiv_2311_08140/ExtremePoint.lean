module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Adam Osękowski, "On
   the existence of extreme coherent distributions with no atoms", arXiv:2311.08140,
   https://arxiv.org/abs/2311.08140. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08140.Coherent
public import Papers.arxiv_2311_08140.Construction

import Papers.arxiv_2311_08140.Minimality
import Papers.arxiv_2311_08140.Uniqueness

/-!
# Extreme Non-Atomic Coherent Distributions and Finite Cobweb Approximations

Main extremality theorems, resolution of the non-atomic extreme-point problem for bivariate
coherent distributions on $[0, 1]^2$ (`Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1`), finite cobweb
conditional coherence identities, and concrete benchmark and contrast witnesses:

1. **Extremality of $m_r$ (`ProbabilityTheory.coherentTentMeasure`)**: for every $r \in (0, 1)$,
   $m_r = \mu_r + \nu_r$ is an extreme point of $\mathcal{C}$
   (`ProbabilityTheory.coherentDistributions`) over $\mathbb{R}_{\ge 0, \infty}$, over
   $\mathbb{R}_{\ge 0}$, and in `SignedMeasure` over $\mathbb{R}$, together with the bundled
   probability measure `ProbabilityTheory.coherentTentProbMeasure` in
   `ProbabilityTheory.coherentProbMeasures`.
2. **Existence of non-atomic extreme coherent distributions**: there exists an extreme point of
   $\mathcal{C}$ that is a Borel probability measure with no atoms (`NullSingletonClass`),
   uncountable support, and vanishing two-dimensional Lebesgue measure on its support.
3. **Finite $N$-step cobweb measure $\widetilde{m}^N$ and conditional coherence**: irrationality
   and strict interiority $(0, 1)$ of forward orbits of `Dynamics.tentMapIcc` starting at irrational
   points, the unnormalized diagonal (`ProbabilityTheory.cobwebRedPart`) and tent-graph
   (`ProbabilityTheory.cobwebBluePart`) point-mass measures, the normalized cobweb probability
   measure `ProbabilityTheory.cobwebMeasure`, the unit diagonal event `ProbabilityTheory.unitDiag`,
   and exact conditional probability identities given $X = x_i$ and $Y = x_j$ for
   $1 \le i, j < N$.
4. **Concrete $r = 1 / 2$ benchmark and atomic contrast witnesses**: explicit specialization at
   $r = 1 / 2$ with normalization constant $c_{1/2} = \log 2$, atomic extreme points
   $\delta_{(0, 0)}$ and $\delta_{(1, 1)}$ of $\mathcal{C}$, and their equal mixture
   $\frac{1}{2}\delta_{(0, 0)} + \frac{1}{2}\delta_{(1, 1)} \in \mathcal{C} \setminus
   \mathrm{ext}(\mathcal{C})$.

## Main declarations

- `ProbabilityTheory.coherentTentMeasure_mem_extremePoints`,
  `ProbabilityTheory.coherentTentMeasure_mem_extremePoints_nnreal`,
  `ProbabilityTheory.toSignedMeasure_coherentTentMeasure_mem_extremePoints`,
  `ProbabilityTheory.coherentTentProbMeasure`, `ProbabilityTheory.coherentTentProbMeasure_def`,
  `ProbabilityTheory.coe_coherentTentProbMeasure`,
  `ProbabilityTheory.coherentTentProbMeasure_mem_coherentProbMeasures`
- `ProbabilityTheory.exists_extremePoint_coherentDistributions_noAtoms_uncountable_support`
- `ProbabilityTheory.irrational_tentMapIcc_iterate`,
  `ProbabilityTheory.tentMapIcc_iterate_mem_Ioo`,
  `ProbabilityTheory.unitDiag`, `ProbabilityTheory.unitDiag_def`,
  `ProbabilityTheory.mem_unitDiag_iff`, `ProbabilityTheory.isClosed_unitDiag`,
  `ProbabilityTheory.measurableSet_unitDiag`,
  `ProbabilityTheory.tentMapIcc_iterate_pair_notMem_unitDiag`
- `ProbabilityTheory.cobwebRedPart`, `ProbabilityTheory.cobwebRedPart_def`,
  `ProbabilityTheory.cobwebRedPart_apply`, `ProbabilityTheory.instIsFiniteMeasureCobwebRedPart`,
  `ProbabilityTheory.cobwebBluePart`, `ProbabilityTheory.cobwebBluePart_def`,
  `ProbabilityTheory.cobwebBluePart_apply`, `ProbabilityTheory.cobwebBluePart_univ`,
  `ProbabilityTheory.cobwebBluePart_unitDiag`,
  `ProbabilityTheory.instIsFiniteMeasureCobwebBluePart`,
  `ProbabilityTheory.cobwebMeasure`, `ProbabilityTheory.cobwebMeasure_def`,
  `ProbabilityTheory.instIsFiniteMeasureCobwebMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_cobwebMeasure`
- `ProbabilityTheory.cond_cobwebMeasure_unitDiag_fst_ennreal`,
  `ProbabilityTheory.cond_cobwebMeasure_unitDiag_fst_eq_div`,
  `ProbabilityTheory.cond_cobwebMeasure_unitDiag_fst`,
  `ProbabilityTheory.cond_cobwebMeasure_unitDiag_snd_ennreal`,
  `ProbabilityTheory.cond_cobwebMeasure_unitDiag_snd_eq_div`,
  `ProbabilityTheory.cond_cobwebMeasure_unitDiag_snd`,
  `ProbabilityTheory.cond_cobwebMeasure_unitDiag_fst_zero`,
  `ProbabilityTheory.cond_cobwebMeasure_unitDiag_snd_last`
- `ProbabilityTheory.coherentNormConst_half`,
  `ProbabilityTheory.coherentTentMeasure_half_benchmark`,
  `ProbabilityTheory.dirac_zero_mem_extremePoints_coherentDistributions`,
  `ProbabilityTheory.dirac_one_mem_extremePoints_coherentDistributions`,
  `ProbabilityTheory.midpoint_dirac_zero_one_mem_and_not_extremePoint`

## Source correspondence

- `Ergodicity.tex`:
  - Abstract (lines 55–57) and Section 1 (line 98): affirmative resolution of the existence of an
    extreme coherent distribution on $[0, 1]^2$ with uncountable support, no atoms, and Lebesgue
    measure zero support
    (`ProbabilityTheory.exists_extremePoint_coherentDistributions_noAtoms_uncountable_support`,
    `ProbabilityTheory.coherentTentMeasure_half_benchmark`).
  - Section 1, lines 86–87: atomic extreme coherent measures and separation of $\mathcal{C}$ from
    $\mathrm{ext}(\mathcal{C})$
    (`ProbabilityTheory.dirac_zero_mem_extremePoints_coherentDistributions`,
    `ProbabilityTheory.dirac_one_mem_extremePoints_coherentDistributions`,
    `ProbabilityTheory.midpoint_dirac_zero_one_mem_and_not_extremePoint`).
  - Section 1, Theorem 1.1 (`\label{main_theorem}`, line 109): for every $r \in (0, 1)$, $m_r$ is
    an extreme point of $\mathcal{C}$ (`ProbabilityTheory.coherentTentMeasure_mem_extremePoints`,
    `ProbabilityTheory.coherentTentMeasure_mem_extremePoints_nnreal`,
    `ProbabilityTheory.toSignedMeasure_coherentTentMeasure_mem_extremePoints`,
    `ProbabilityTheory.coherentTentProbMeasure`,
    `ProbabilityTheory.coherentTentProbMeasure_mem_coherentProbMeasures`).
  - Section 2.2 (lines 183–215), Eq. (2.2) (`\label{Px-coh}`, line 210), and Eq. (2.3)
    (`\label{Py-coh}`, line 212): irrational tent-map orbits, the finite $N$-step cobweb
    distribution $\widetilde{m}^N$ on $[0, 1]^2$, conditional probabilities
    $\mathbb{P}(E \mid X = x_i) = \frac{x_i / (1 - x_i)}{x_i / (1 - x_i) + 1} = x_i$ and
    $\mathbb{P}(E \mid Y = x_j) = \frac{x_j / (1 - x_j)}{x_j / (1 - x_j) + 1} = x_j$ for
    $1 \le i, j \le N - 1$, and vanishing conditional probability at the unweighted endpoints
    $X = x_0$ and $Y = x_N$ (`ProbabilityTheory.irrational_tentMapIcc_iterate`,
    `ProbabilityTheory.tentMapIcc_iterate_mem_Ioo`, `ProbabilityTheory.cobwebRedPart`,
    `ProbabilityTheory.cobwebBluePart`, `ProbabilityTheory.cobwebMeasure`,
    `ProbabilityTheory.isProbabilityMeasure_cobwebMeasure`,
    `ProbabilityTheory.cond_cobwebMeasure_unitDiag_fst_eq_div`,
    `ProbabilityTheory.cond_cobwebMeasure_unitDiag_fst`,
    `ProbabilityTheory.cond_cobwebMeasure_unitDiag_snd_eq_div`,
    `ProbabilityTheory.cond_cobwebMeasure_unitDiag_snd`,
    `ProbabilityTheory.cond_cobwebMeasure_unitDiag_fst_zero`,
    `ProbabilityTheory.cond_cobwebMeasure_unitDiag_snd_last`).

## Formalization Notes

None.
-/

@[expose] public section

namespace ProbabilityTheory

open Dynamics Function MeasureTheory Set
open scoped ENNReal NNReal

/-! ### Section 1: Extremality of $m_r$ and Existence of Non-Atomic Extreme Points -/

section MainTheorem

/-- For every $r \in (0, 1)$, the non-atomic tent distribution $m_r = \mu_r + \nu_r$
(`ProbabilityTheory.coherentTentMeasure r hr`) is an extreme point of the family $\mathcal{C}$
(`ProbabilityTheory.coherentDistributions`) over $\mathbb{R}_{\ge 0, \infty}$. -/
theorem coherentTentMeasure_mem_extremePoints {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    coherentTentMeasure r hr ∈ coherentDistributions.extremePoints ℝ≥0∞ :=
  (mem_extremePoints_coherentDistributions_iff
    (coherentTentMeasure_mem_coherentDistributions hr)).mpr
    ⟨diagCoherentPart r hr, tentCoherentPart r hr,
      isUniqueCoherentRep_coherentTentMeasure hr,
      isMinimalCoherentRep_coherentTentMeasure hr⟩

/-- For every $r \in (0, 1)$, `ProbabilityTheory.coherentTentMeasure r hr` is an
$\mathbb{R}_{\ge 0}$-extreme point of `ProbabilityTheory.coherentDistributions`. -/
theorem coherentTentMeasure_mem_extremePoints_nnreal {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    coherentTentMeasure r hr ∈ coherentDistributions.extremePoints ℝ≥0 := by
  rw [extremePoints_coherentDistributions_nnreal_eq]
  exact coherentTentMeasure_mem_extremePoints hr

/-- For every $r \in (0, 1)$, the real `SignedMeasure` associated with
`ProbabilityTheory.coherentTentMeasure r hr` is an $\mathbb{R}$-extreme point of the image of
`ProbabilityTheory.coherentProbMeasures` in `SignedMeasure`. -/
theorem toSignedMeasure_coherentTentMeasure_mem_extremePoints {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (coherentTentMeasure r hr).toSignedMeasure ∈
      ((fun P : ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ↦
        P.toMeasure.toSignedMeasure) '' coherentProbMeasures).extremePoints ℝ :=
  toSignedMeasure_mem_extremePoints_iff.mpr (coherentTentMeasure_mem_extremePoints hr)

/-- Bundled `ProbabilityMeasure` on $[0, 1]^2$ corresponding to the extreme non-atomic coherent
tent distribution $m_r$ for $r \in (0, 1)$. -/
noncomputable def coherentTentProbMeasure (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
  ⟨coherentTentMeasure r hr, inferInstance⟩

/-- Definitional unfolding of `ProbabilityTheory.coherentTentProbMeasure`. -/
theorem coherentTentProbMeasure_def (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    coherentTentProbMeasure r hr = ⟨coherentTentMeasure r hr, inferInstance⟩ := rfl

@[simp, grind =]
theorem coe_coherentTentProbMeasure (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (coherentTentProbMeasure r hr :
      Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) = coherentTentMeasure r hr := rfl

/-- For every $r \in (0, 1)$, `ProbabilityTheory.coherentTentProbMeasure r hr` belongs to the
weak*-compact set `ProbabilityTheory.coherentProbMeasures`. -/
theorem coherentTentProbMeasure_mem_coherentProbMeasures {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    coherentTentProbMeasure r hr ∈ coherentProbMeasures :=
  mem_coherentProbMeasures_iff.mpr (coherentTentMeasure_mem_coherentDistributions hr)

/-- Affirmative resolution of the non-atomic extreme coherent distribution problem: there exists an
extreme point $m \in \mathrm{ext}(\mathcal{C})$ on $[0, 1]^2$ that is a Borel probability measure
with no atoms (`NullSingletonClass`), uncountable topological support, and Lebesgue-null support on
$[0, 1]^2$. -/
theorem exists_extremePoint_coherentDistributions_noAtoms_uncountable_support :
    ∃ m ∈ coherentDistributions.extremePoints ℝ≥0∞,
      IsProbabilityMeasure m ∧
      NullSingletonClass m ∧
      ¬ m.support.Countable ∧
      (volume : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) m.support = 0 := by
  have hr : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨coherentTentMeasure (1 / 2) hr, coherentTentMeasure_mem_extremePoints hr,
    inferInstance, inferInstance, not_countable_support_coherentTentMeasure hr,
    volume_support_coherentTentMeasure hr⟩

end MainTheorem

/-! ### Section 2.2: Finite Cobweb Measure $\widetilde{m}^N$ and Conditional Coherence -/

section CobwebApproximation

private lemma coe_tentMapIcc_iterate (x₀ : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ((Dynamics.tentMapIcc^[n] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) =
      Dynamics.tentMap^[n] (x₀ : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Dynamics.coe_tentMapIcc, ih]

private lemma irrational_tentMap_of_irrational {y : ℝ} (hy : Irrational y) :
    Irrational (Dynamics.tentMap y) := by
  rw [Dynamics.tentMap_eq_ite]
  split_ifs with hle
  · rintro ⟨q, hq⟩
    refine hy ⟨q / 2, ?_⟩
    push_cast
    linarith
  · rintro ⟨q, hq⟩
    refine hy ⟨1 - q / 2, ?_⟩
    push_cast
    linarith

private lemma irrational_tentMap_iterate {x₀ : ℝ} (hx₀ : Irrational x₀) (n : ℕ) :
    Irrational (Dynamics.tentMap^[n] x₀) := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact irrational_tentMap_of_irrational ih

/-- Every iterate $x_n = T_2^{[n]}(x_0)$ of `Dynamics.tentMapIcc` starting at a point
$x_0 \in [0, 1]$ with irrational real value has irrational real value. -/
theorem irrational_tentMapIcc_iterate {x₀ : Set.Icc (0 : ℝ) 1} (hx₀ : Irrational (x₀ : ℝ))
    (n : ℕ) :
    Irrational ((Dynamics.tentMapIcc^[n] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) := by
  rw [coe_tentMapIcc_iterate]
  exact irrational_tentMap_iterate hx₀ n

/-- Every iterate $x_n = T_2^{[n]}(x_0)$ of `Dynamics.tentMapIcc` starting at an irrational point
$x_0 \in [0, 1]$ lies strictly inside the open interval $(0, 1)$. -/
theorem tentMapIcc_iterate_mem_Ioo {x₀ : Set.Icc (0 : ℝ) 1} (hx₀ : Irrational (x₀ : ℝ))
    (n : ℕ) :
    ((Dynamics.tentMapIcc^[n] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hirr := irrational_tentMapIcc_iterate hx₀ n
  let y := Dynamics.tentMapIcc^[n] x₀
  exact ⟨lt_of_le_of_ne y.2.1 (fun h0 ↦ hirr ⟨0, by simpa using h0⟩),
    lt_of_le_of_ne y.2.2 (fun h1 ↦ hirr ⟨1, by simpa using h1.symm⟩)⟩

/-- The main diagonal event $E = \{(x, y) \in [0, 1]^2 : x = y\}$ of the unit square. -/
def unitDiag : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
  {p | p.1 = p.2}

/-- Definitional unfolding of `ProbabilityTheory.unitDiag`. -/
theorem unitDiag_def :
    unitDiag = {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | p.1 = p.2} := rfl

@[simp, grind =]
theorem mem_unitDiag_iff {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1} :
    p ∈ unitDiag ↔ p.1 = p.2 := Iff.rfl

/-- `ProbabilityTheory.unitDiag` is a closed subset of $[0, 1]^2$. -/
theorem isClosed_unitDiag : IsClosed unitDiag :=
  isClosed_eq continuous_fst continuous_snd

/-- `ProbabilityTheory.unitDiag` is a Borel measurable subset of $[0, 1]^2$. -/
theorem measurableSet_unitDiag : MeasurableSet unitDiag :=
  isClosed_unitDiag.measurableSet

/-- For an irrational starting point $x_0 \in [0, 1]$ and any step $n \ge 1$, the tent-graph
cobweb point $(x_{n - 1}, x_n)$ does not lie on the main diagonal `ProbabilityTheory.unitDiag`. -/
theorem tentMapIcc_iterate_pair_notMem_unitDiag {x₀ : Set.Icc (0 : ℝ) 1}
    (hx₀ : Irrational (x₀ : ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    (Dynamics.tentMapIcc^[n - 1] x₀, Dynamics.tentMapIcc^[n] x₀) ∉ unitDiag := by
  rw [mem_unitDiag_iff]
  intro heq
  have hinj := Dynamics.injective_iterate_tentMapIcc_of_irrational hx₀ heq
  omega

/-- Unnormalized diagonal (red) cobweb measure on $[0, 1]^2$, placing point mass
$x_n / (1 - x_n)$ at $(x_n, x_n)$ for $n \in \{1, \dots, N - 1\}$, where
$x_n = T_2^{[n]}(x_0)$. -/
noncomputable def cobwebRedPart (x₀ : Set.Icc (0 : ℝ) 1) (N : ℕ) :
    Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
  ∑ n ∈ Finset.Ico 1 N,
    ENNReal.ofReal (((Dynamics.tentMapIcc^[n] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) /
      (1 - ((Dynamics.tentMapIcc^[n] x₀ : Set.Icc (0 : ℝ) 1) : ℝ))) •
      Measure.dirac (Dynamics.tentMapIcc^[n] x₀, Dynamics.tentMapIcc^[n] x₀)

/-- Definitional formula for `ProbabilityTheory.cobwebRedPart`. -/
theorem cobwebRedPart_def (x₀ : Set.Icc (0 : ℝ) 1) (N : ℕ) :
    cobwebRedPart x₀ N =
      ∑ n ∈ Finset.Ico 1 N,
        ENNReal.ofReal (((Dynamics.tentMapIcc^[n] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) /
          (1 - ((Dynamics.tentMapIcc^[n] x₀ : Set.Icc (0 : ℝ) 1) : ℝ))) •
          Measure.dirac (Dynamics.tentMapIcc^[n] x₀, Dynamics.tentMapIcc^[n] x₀) := rfl

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, add_apply, ih]

/-- Evaluation of `ProbabilityTheory.cobwebRedPart` on a Borel measurable subset of $[0, 1]^2$. -/
theorem cobwebRedPart_apply (x₀ : Set.Icc (0 : ℝ) 1) (N : ℕ)
    {S : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hS : MeasurableSet S) :
    cobwebRedPart x₀ N S =
      ∑ n ∈ Finset.Ico 1 N,
        ENNReal.ofReal (((Dynamics.tentMapIcc^[n] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) /
          (1 - ((Dynamics.tentMapIcc^[n] x₀ : Set.Icc (0 : ℝ) 1) : ℝ))) *
          S.indicator 1 (Dynamics.tentMapIcc^[n] x₀, Dynamics.tentMapIcc^[n] x₀) := by
  rw [cobwebRedPart_def, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]

/-- `ProbabilityTheory.cobwebRedPart x₀ N` is a finite Borel measure on $[0, 1]^2$. -/
instance instIsFiniteMeasureCobwebRedPart (x₀ : Set.Icc (0 : ℝ) 1) (N : ℕ) :
    IsFiniteMeasure (cobwebRedPart x₀ N) where
  measure_univ_lt_top := by
    rw [cobwebRedPart_apply x₀ N MeasurableSet.univ]
    exact ENNReal.sum_lt_top.mpr fun n _ ↦ by
      simp only [Set.indicator_univ, Pi.one_apply, mul_one]
      exact ENNReal.ofReal_lt_top

/-- Unnormalized tent-graph (blue) cobweb measure on $[0, 1]^2$, placing unit point mass $1$ at
$(x_{n - 1}, x_n)$ for $n \in \{1, \dots, N\}$, where $x_n = T_2^{[n]}(x_0)$. -/
noncomputable def cobwebBluePart (x₀ : Set.Icc (0 : ℝ) 1) (N : ℕ) :
    Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
  ∑ n ∈ Finset.Icc 1 N,
    Measure.dirac (Dynamics.tentMapIcc^[n - 1] x₀, Dynamics.tentMapIcc^[n] x₀)

/-- Definitional formula for `ProbabilityTheory.cobwebBluePart`. -/
theorem cobwebBluePart_def (x₀ : Set.Icc (0 : ℝ) 1) (N : ℕ) :
    cobwebBluePart x₀ N =
      ∑ n ∈ Finset.Icc 1 N,
        Measure.dirac (Dynamics.tentMapIcc^[n - 1] x₀, Dynamics.tentMapIcc^[n] x₀) := rfl

/-- Evaluation of `ProbabilityTheory.cobwebBluePart` on a Borel measurable subset of $[0, 1]^2$. -/
theorem cobwebBluePart_apply (x₀ : Set.Icc (0 : ℝ) 1) (N : ℕ)
    {S : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hS : MeasurableSet S) :
    cobwebBluePart x₀ N S =
      ∑ n ∈ Finset.Icc 1 N,
        S.indicator 1 (Dynamics.tentMapIcc^[n - 1] x₀, Dynamics.tentMapIcc^[n] x₀) := by
  rw [cobwebBluePart_def, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Measure.dirac_apply' _ hS]

/-- Total mass `(cobwebBluePart x₀ N) Set.univ = N` for every $x_0 \in [0, 1]$ and
$N \in \mathbb{N}$. -/
@[simp]
theorem cobwebBluePart_univ (x₀ : Set.Icc (0 : ℝ) 1) (N : ℕ) :
    cobwebBluePart x₀ N Set.univ = N := by
  rw [cobwebBluePart_apply x₀ N MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

/-- `ProbabilityTheory.cobwebBluePart x₀ N` is a finite Borel measure on $[0, 1]^2$. -/
instance instIsFiniteMeasureCobwebBluePart (x₀ : Set.Icc (0 : ℝ) 1) (N : ℕ) :
    IsFiniteMeasure (cobwebBluePart x₀ N) where
  measure_univ_lt_top := by
    rw [cobwebBluePart_univ]
    exact ENNReal.natCast_lt_top N

/-- For an irrational starting point $x_0 \in [0, 1]$, `ProbabilityTheory.cobwebBluePart x₀ N`
assigns mass zero to `ProbabilityTheory.unitDiag`. -/
theorem cobwebBluePart_unitDiag {x₀ : Set.Icc (0 : ℝ) 1} (hx₀ : Irrational (x₀ : ℝ)) (N : ℕ) :
    cobwebBluePart x₀ N unitDiag = 0 := by
  rw [cobwebBluePart_apply x₀ N measurableSet_unitDiag]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  exact Set.indicator_of_notMem
    (tentMapIcc_iterate_pair_notMem_unitDiag hx₀ (Finset.mem_Icc.mp hn).1) 1

/-- Normalized $N$-step cobweb Borel measure $\widetilde{m}^N$ on $[0, 1]^2$, obtained by
normalizing `cobwebRedPart x₀ N + cobwebBluePart x₀ N` by its total mass. -/
noncomputable def cobwebMeasure (x₀ : Set.Icc (0 : ℝ) 1) (N : ℕ) :
    Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
  ((cobwebRedPart x₀ N + cobwebBluePart x₀ N) Set.univ)⁻¹ •
    (cobwebRedPart x₀ N + cobwebBluePart x₀ N)

/-- Definitional formula for `ProbabilityTheory.cobwebMeasure`. -/
theorem cobwebMeasure_def (x₀ : Set.Icc (0 : ℝ) 1) (N : ℕ) :
    cobwebMeasure x₀ N =
      ((cobwebRedPart x₀ N + cobwebBluePart x₀ N) Set.univ)⁻¹ •
        (cobwebRedPart x₀ N + cobwebBluePart x₀ N) := rfl

private lemma cobwebUnnorm_univ_ne_zero (x₀ : Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    (cobwebRedPart x₀ N + cobwebBluePart x₀ N) Set.univ ≠ 0 := by
  rw [add_apply, cobwebBluePart_univ]
  have hpos : (0 : ℝ≥0∞) < (N : ℝ≥0∞) := Nat.cast_pos.mpr hN
  exact ne_of_gt (lt_of_lt_of_le hpos le_add_self)

private lemma cobwebUnnorm_univ_ne_top (x₀ : Set.Icc (0 : ℝ) 1) (N : ℕ) :
    (cobwebRedPart x₀ N + cobwebBluePart x₀ N) Set.univ ≠ ⊤ :=
  measure_ne_top (cobwebRedPart x₀ N + cobwebBluePart x₀ N) Set.univ

/-- Whenever $1 \le N$, the normalized cobweb measure `ProbabilityTheory.cobwebMeasure x₀ N` is a
Borel probability measure on $[0, 1]^2$. -/
theorem isProbabilityMeasure_cobwebMeasure (x₀ : Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (cobwebMeasure x₀ N) where
  measure_univ := by
    rw [cobwebMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (cobwebUnnorm_univ_ne_zero x₀ hN) (cobwebUnnorm_univ_ne_top x₀ N)

/-- `ProbabilityTheory.cobwebMeasure x₀ N` is a finite Borel measure on $[0, 1]^2$ for every
$x_0 \in [0, 1]$ and $N \in \mathbb{N}$. -/
instance instIsFiniteMeasureCobwebMeasure (x₀ : Set.Icc (0 : ℝ) 1) (N : ℕ) :
    IsFiniteMeasure (cobwebMeasure x₀ N) where
  measure_univ_lt_top := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hred0 : cobwebRedPart x₀ 0 = 0 := by
        rw [cobwebRedPart_def]
        simp
      have hblue0 : cobwebBluePart x₀ 0 = 0 := by
        rw [cobwebBluePart_def]
        simp
      rw [cobwebMeasure_def, hred0, hblue0, add_zero, smul_zero, zero_apply]
      exact ENNReal.zero_lt_top
    · have _ := isProbabilityMeasure_cobwebMeasure x₀ hN
      rw [measure_univ]
      exact ENNReal.one_lt_top

private lemma cond_cobwebMeasure_eq_cond_unnorm (x₀ : Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {s : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hs : MeasurableSet s)
    (t : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) :
    (cobwebMeasure x₀ N)[t | s] = (cobwebRedPart x₀ N + cobwebBluePart x₀ N)[t | s] := by
  let μ := cobwebRedPart x₀ N + cobwebBluePart x₀ N
  let c := (μ Set.univ)⁻¹
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr (cobwebUnnorm_univ_ne_top x₀ N)
  have hctop : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (cobwebUnnorm_univ_ne_zero x₀ hN)
  rw [cobwebMeasure_def, cond_apply hs, cond_apply hs]
  change (c * μ s)⁻¹ * (c * μ (s ∩ t)) = (μ s)⁻¹ * μ (s ∩ t)
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop), mul_assoc, ← mul_assoc (μ s)⁻¹,
    mul_comm (μ s)⁻¹ c, mul_assoc c, ← mul_assoc c⁻¹, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

private lemma cobwebRedPart_inter_unitDiag (x₀ : Set.Icc (0 : ℝ) 1) (N : ℕ)
    {s : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hs : MeasurableSet s) :
    cobwebRedPart x₀ N (s ∩ unitDiag) = cobwebRedPart x₀ N s := by
  rw [cobwebRedPart_apply x₀ N (hs.inter measurableSet_unitDiag), cobwebRedPart_apply x₀ N hs]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  by_cases hmem : (Dynamics.tentMapIcc^[n] x₀, Dynamics.tentMapIcc^[n] x₀) ∈ s
  · have hmem_inter : (Dynamics.tentMapIcc^[n] x₀, Dynamics.tentMapIcc^[n] x₀) ∈ s ∩ unitDiag :=
      ⟨hmem, rfl⟩
    rw [Set.indicator_of_mem hmem_inter, Set.indicator_of_mem hmem]
  · have hnot_inter : (Dynamics.tentMapIcc^[n] x₀, Dynamics.tentMapIcc^[n] x₀) ∉ s ∩ unitDiag :=
      fun h ↦ hmem h.1
    rw [Set.indicator_of_notMem hnot_inter, Set.indicator_of_notMem hmem]

private lemma cobwebBluePart_inter_unitDiag {x₀ : Set.Icc (0 : ℝ) 1} (hx₀ : Irrational (x₀ : ℝ))
    (N : ℕ) (s : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) :
    cobwebBluePart x₀ N (s ∩ unitDiag) = 0 :=
  measure_mono_null Set.inter_subset_right (cobwebBluePart_unitDiag hx₀ N)

private lemma measurableSet_preimage_fst_singleton (y : Set.Icc (0 : ℝ) 1) :
    MeasurableSet
      ((Prod.fst : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) ⁻¹' {y}) :=
  (measurableSet_singleton y).preimage measurable_fst

private lemma measurableSet_preimage_snd_singleton (y : Set.Icc (0 : ℝ) 1) :
    MeasurableSet
      ((Prod.snd : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) ⁻¹' {y}) :=
  (measurableSet_singleton y).preimage measurable_snd

private lemma cobwebRedPart_preimage_fst_singleton {x₀ : Set.Icc (0 : ℝ) 1}
    (hx₀ : Irrational (x₀ : ℝ)) {N i : ℕ} (hi₁ : 1 ≤ i) (hiN : i < N) :
    cobwebRedPart x₀ N (Prod.fst ⁻¹' {Dynamics.tentMapIcc^[i] x₀}) =
      ENNReal.ofReal (((Dynamics.tentMapIcc^[i] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) /
        (1 - ((Dynamics.tentMapIcc^[i] x₀ : Set.Icc (0 : ℝ) 1) : ℝ))) := by
  rw [cobwebRedPart_apply x₀ N (measurableSet_preimage_fst_singleton _)]
  have hinj := Dynamics.injective_iterate_tentMapIcc_of_irrational hx₀
  rw [Finset.sum_eq_single i]
  · simp
  · intro n _ hni
    rw [Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact fun heq ↦ hni (hinj heq)
  · intro hi_mem
    exact (hi_mem (Finset.mem_Ico.mpr ⟨hi₁, hiN⟩)).elim

private lemma cobwebRedPart_preimage_snd_singleton {x₀ : Set.Icc (0 : ℝ) 1}
    (hx₀ : Irrational (x₀ : ℝ)) {N j : ℕ} (hj₁ : 1 ≤ j) (hjN : j < N) :
    cobwebRedPart x₀ N (Prod.snd ⁻¹' {Dynamics.tentMapIcc^[j] x₀}) =
      ENNReal.ofReal (((Dynamics.tentMapIcc^[j] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) /
        (1 - ((Dynamics.tentMapIcc^[j] x₀ : Set.Icc (0 : ℝ) 1) : ℝ))) := by
  rw [cobwebRedPart_apply x₀ N (measurableSet_preimage_snd_singleton _)]
  have hinj := Dynamics.injective_iterate_tentMapIcc_of_irrational hx₀
  rw [Finset.sum_eq_single j]
  · simp
  · intro n _ hnj
    rw [Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact fun heq ↦ hnj (hinj heq)
  · intro hj_mem
    exact (hj_mem (Finset.mem_Ico.mpr ⟨hj₁, hjN⟩)).elim

private lemma cobwebBluePart_preimage_fst_singleton {x₀ : Set.Icc (0 : ℝ) 1}
    (hx₀ : Irrational (x₀ : ℝ)) {N i : ℕ} (hiN : i < N) :
    cobwebBluePart x₀ N (Prod.fst ⁻¹' {Dynamics.tentMapIcc^[i] x₀}) = 1 := by
  rw [cobwebBluePart_apply x₀ N (measurableSet_preimage_fst_singleton _)]
  have hinj := Dynamics.injective_iterate_tentMapIcc_of_irrational hx₀
  rw [Finset.sum_eq_single (i + 1)]
  · simp
  · intro n hn hne
    rw [Set.indicator_of_notMem]
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    intro heq
    have hsub : n - 1 = i := hinj heq
    have hn1 := (Finset.mem_Icc.mp hn).1
    omega
  · intro hmem
    exact (hmem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim

private lemma cobwebBluePart_preimage_snd_singleton {x₀ : Set.Icc (0 : ℝ) 1}
    (hx₀ : Irrational (x₀ : ℝ)) {N j : ℕ} (hj₁ : 1 ≤ j) (hjN : j ≤ N) :
    cobwebBluePart x₀ N (Prod.snd ⁻¹' {Dynamics.tentMapIcc^[j] x₀}) = 1 := by
  rw [cobwebBluePart_apply x₀ N (measurableSet_preimage_snd_singleton _)]
  have hinj := Dynamics.injective_iterate_tentMapIcc_of_irrational hx₀
  rw [Finset.sum_eq_single j]
  · simp
  · intro n _ hnj
    rw [Set.indicator_of_notMem]
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact fun heq ↦ hnj (hinj heq)
  · intro hmem
    exact (hmem (Finset.mem_Icc.mpr ⟨hj₁, hjN⟩)).elim

private lemma ennreal_odds_ratio_eq {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    let w := y / (1 - y)
    (ENNReal.ofReal w + 1)⁻¹ * ENNReal.ofReal w = ENNReal.ofReal (w / (w + 1)) ∧
      w / (w + 1) = y := by
  intro w
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have hw_pos : 0 < w := div_pos hy.1 h1y
  have hw1_pos : 0 < w + 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hw_pos.le zero_le_one,
      ← ENNReal.ofReal_inv_of_pos hw1_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hw1_pos.le), inv_mul_eq_div]
  · dsimp [w]
    field_simp [h1y.ne']
    ring

/-- Conditional probability in $\mathbb{R}_{\ge 0, \infty}$ that a random point distributed
according to `ProbabilityTheory.cobwebMeasure x₀ N` lies on `ProbabilityTheory.unitDiag` given
$X = x_i$ ($1 \le i < N$, $x_0$ irrational). -/
theorem cond_cobwebMeasure_unitDiag_fst_ennreal {x₀ : Set.Icc (0 : ℝ) 1}
    (hx₀ : Irrational (x₀ : ℝ)) {N i : ℕ} (hi₁ : 1 ≤ i) (hiN : i < N) :
    (cobwebMeasure x₀ N)[unitDiag | Prod.fst ⁻¹' {Dynamics.tentMapIcc^[i] x₀}] =
      ENNReal.ofReal ((Dynamics.tentMapIcc^[i] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) := by
  have hN : 1 ≤ N := by omega
  have hmeas := measurableSet_preimage_fst_singleton (Dynamics.tentMapIcc^[i] x₀)
  obtain ⟨hodds, hval⟩ := ennreal_odds_ratio_eq (tentMapIcc_iterate_mem_Ioo hx₀ i)
  rw [cond_cobwebMeasure_eq_cond_unnorm x₀ hN hmeas, cond_apply hmeas,
    add_apply, add_apply,
    cobwebRedPart_inter_unitDiag x₀ N hmeas,
    cobwebBluePart_inter_unitDiag hx₀ N _, add_zero,
    cobwebRedPart_preimage_fst_singleton hx₀ hi₁ hiN,
    cobwebBluePart_preimage_fst_singleton hx₀ hiN, hodds, hval]

/-- Conditional probability ratio formula given $X = x_i$ ($1 \le i < N$, $x_0$ irrational):
$\mathbb{P}(E \mid X = x_i) = \frac{x_i / (1 - x_i)}{x_i / (1 - x_i) + 1}$. -/
theorem cond_cobwebMeasure_unitDiag_fst_eq_div {x₀ : Set.Icc (0 : ℝ) 1}
    (hx₀ : Irrational (x₀ : ℝ)) {N i : ℕ} (hi₁ : 1 ≤ i) (hiN : i < N) :
    ((cobwebMeasure x₀ N)[unitDiag | Prod.fst ⁻¹' {Dynamics.tentMapIcc^[i] x₀}]).toReal =
      (((Dynamics.tentMapIcc^[i] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) /
        (1 - ((Dynamics.tentMapIcc^[i] x₀ : Set.Icc (0 : ℝ) 1) : ℝ))) /
      (((Dynamics.tentMapIcc^[i] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) /
        (1 - ((Dynamics.tentMapIcc^[i] x₀ : Set.Icc (0 : ℝ) 1) : ℝ)) + 1) := by
  have hy := tentMapIcc_iterate_mem_Ioo hx₀ i
  obtain ⟨_, hval⟩ := ennreal_odds_ratio_eq hy
  rw [cond_cobwebMeasure_unitDiag_fst_ennreal hx₀ hi₁ hiN,
    ENNReal.toReal_ofReal hy.1.le, hval]

/-- Conditional coherence identity given $X = x_i$ ($1 \le i < N$, $x_0$ irrational): under the
normalized $N$-step cobweb measure $\widetilde{m}^N$, the conditional probability of
`ProbabilityTheory.unitDiag` given $X = x_i$ equals $x_i$. -/
theorem cond_cobwebMeasure_unitDiag_fst {x₀ : Set.Icc (0 : ℝ) 1}
    (hx₀ : Irrational (x₀ : ℝ)) {N i : ℕ} (hi₁ : 1 ≤ i) (hiN : i < N) :
    ((cobwebMeasure x₀ N)[unitDiag | Prod.fst ⁻¹' {Dynamics.tentMapIcc^[i] x₀}]).toReal =
      ((Dynamics.tentMapIcc^[i] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) := by
  rw [cond_cobwebMeasure_unitDiag_fst_ennreal hx₀ hi₁ hiN,
    ENNReal.toReal_ofReal (Dynamics.tentMapIcc^[i] x₀).2.1]

/-- Conditional probability in $\mathbb{R}_{\ge 0, \infty}$ that a random point distributed
according to `ProbabilityTheory.cobwebMeasure x₀ N` lies on `ProbabilityTheory.unitDiag` given
$Y = x_j$ ($1 \le j < N$, $x_0$ irrational). -/
theorem cond_cobwebMeasure_unitDiag_snd_ennreal {x₀ : Set.Icc (0 : ℝ) 1}
    (hx₀ : Irrational (x₀ : ℝ)) {N j : ℕ} (hj₁ : 1 ≤ j) (hjN : j < N) :
    (cobwebMeasure x₀ N)[unitDiag | Prod.snd ⁻¹' {Dynamics.tentMapIcc^[j] x₀}] =
      ENNReal.ofReal ((Dynamics.tentMapIcc^[j] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) := by
  have hN : 1 ≤ N := by omega
  have hmeas := measurableSet_preimage_snd_singleton (Dynamics.tentMapIcc^[j] x₀)
  obtain ⟨hodds, hval⟩ := ennreal_odds_ratio_eq (tentMapIcc_iterate_mem_Ioo hx₀ j)
  rw [cond_cobwebMeasure_eq_cond_unnorm x₀ hN hmeas, cond_apply hmeas,
    add_apply, add_apply,
    cobwebRedPart_inter_unitDiag x₀ N hmeas,
    cobwebBluePart_inter_unitDiag hx₀ N _, add_zero,
    cobwebRedPart_preimage_snd_singleton hx₀ hj₁ hjN,
    cobwebBluePart_preimage_snd_singleton hx₀ hj₁ hjN.le, hodds, hval]

/-- Conditional probability ratio formula given $Y = x_j$ ($1 \le j < N$, $x_0$ irrational):
$\mathbb{P}(E \mid Y = x_j) = \frac{x_j / (1 - x_j)}{x_j / (1 - x_j) + 1}$. -/
theorem cond_cobwebMeasure_unitDiag_snd_eq_div {x₀ : Set.Icc (0 : ℝ) 1}
    (hx₀ : Irrational (x₀ : ℝ)) {N j : ℕ} (hj₁ : 1 ≤ j) (hjN : j < N) :
    ((cobwebMeasure x₀ N)[unitDiag | Prod.snd ⁻¹' {Dynamics.tentMapIcc^[j] x₀}]).toReal =
      (((Dynamics.tentMapIcc^[j] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) /
        (1 - ((Dynamics.tentMapIcc^[j] x₀ : Set.Icc (0 : ℝ) 1) : ℝ))) /
      (((Dynamics.tentMapIcc^[j] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) /
        (1 - ((Dynamics.tentMapIcc^[j] x₀ : Set.Icc (0 : ℝ) 1) : ℝ)) + 1) := by
  have hy := tentMapIcc_iterate_mem_Ioo hx₀ j
  obtain ⟨_, hval⟩ := ennreal_odds_ratio_eq hy
  rw [cond_cobwebMeasure_unitDiag_snd_ennreal hx₀ hj₁ hjN,
    ENNReal.toReal_ofReal hy.1.le, hval]

/-- Conditional coherence identity given $Y = x_j$ ($1 \le j < N$, $x_0$ irrational): under the
normalized $N$-step cobweb measure $\widetilde{m}^N$, the conditional probability of
`ProbabilityTheory.unitDiag` given $Y = x_j$ equals $x_j$. -/
theorem cond_cobwebMeasure_unitDiag_snd {x₀ : Set.Icc (0 : ℝ) 1}
    (hx₀ : Irrational (x₀ : ℝ)) {N j : ℕ} (hj₁ : 1 ≤ j) (hjN : j < N) :
    ((cobwebMeasure x₀ N)[unitDiag | Prod.snd ⁻¹' {Dynamics.tentMapIcc^[j] x₀}]).toReal =
      ((Dynamics.tentMapIcc^[j] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) := by
  rw [cond_cobwebMeasure_unitDiag_snd_ennreal hx₀ hj₁ hjN,
    ENNReal.toReal_ofReal (Dynamics.tentMapIcc^[j] x₀).2.1]

/-- Initial-endpoint defect (`i = 0`): because $(x_0, x_0)$ carries zero diagonal weight while
$(x_0, x_1)$ carries unit tent-graph weight, conditioning on $X = x_0$ gives conditional
probability $0 \ne x_0$ whenever $1 \le N$ and $x_0$ is irrational. -/
theorem cond_cobwebMeasure_unitDiag_fst_zero {x₀ : Set.Icc (0 : ℝ) 1}
    (hx₀ : Irrational (x₀ : ℝ)) {N : ℕ} (hN : 1 ≤ N) :
    ((cobwebMeasure x₀ N)[unitDiag | Prod.fst ⁻¹' {x₀}]).toReal = 0 ∧
      ((cobwebMeasure x₀ N)[unitDiag | Prod.fst ⁻¹' {x₀}]).toReal ≠ (x₀ : ℝ) := by
  have hmeas := measurableSet_preimage_fst_singleton x₀
  have hinj := Dynamics.injective_iterate_tentMapIcc_of_irrational hx₀
  have hred0 : cobwebRedPart x₀ N (Prod.fst ⁻¹' {x₀}) = 0 := by
    rw [cobwebRedPart_apply x₀ N hmeas]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    intro heq
    have hn0 : n = 0 := hinj (by simpa using heq)
    exact absurd hn0 (by have := (Finset.mem_Ico.mp hn).1; omega)
  have hval : ((cobwebMeasure x₀ N)[unitDiag | Prod.fst ⁻¹' {x₀}]).toReal = 0 := by
    rw [cond_cobwebMeasure_eq_cond_unnorm x₀ hN hmeas, cond_apply hmeas,
      add_apply, add_apply, cobwebRedPart_inter_unitDiag x₀ N hmeas, hred0,
      cobwebBluePart_inter_unitDiag hx₀ N _, add_zero, mul_zero, ENNReal.toReal_zero]
  refine ⟨hval, ?_⟩
  rw [hval]
  exact (tentMapIcc_iterate_mem_Ioo hx₀ 0).1.ne

/-- Terminal-endpoint defect (`j = N`): because $(x_N, x_N)$ carries zero diagonal weight while
$(x_{N - 1}, x_N)$ carries unit tent-graph weight, conditioning on $Y = x_N$ gives conditional
probability $0 \ne x_N$ whenever $1 \le N$ and $x_0$ is irrational. -/
theorem cond_cobwebMeasure_unitDiag_snd_last {x₀ : Set.Icc (0 : ℝ) 1}
    (hx₀ : Irrational (x₀ : ℝ)) {N : ℕ} (hN : 1 ≤ N) :
    ((cobwebMeasure x₀ N)[unitDiag | Prod.snd ⁻¹' {Dynamics.tentMapIcc^[N] x₀}]).toReal = 0 ∧
      ((cobwebMeasure x₀ N)[unitDiag | Prod.snd ⁻¹' {Dynamics.tentMapIcc^[N] x₀}]).toReal ≠
        ((Dynamics.tentMapIcc^[N] x₀ : Set.Icc (0 : ℝ) 1) : ℝ) := by
  have hmeas := measurableSet_preimage_snd_singleton (Dynamics.tentMapIcc^[N] x₀)
  have hinj := Dynamics.injective_iterate_tentMapIcc_of_irrational hx₀
  have hred0 : cobwebRedPart x₀ N (Prod.snd ⁻¹' {Dynamics.tentMapIcc^[N] x₀}) = 0 := by
    rw [cobwebRedPart_apply x₀ N hmeas]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    intro heq
    have hnN : n = N := hinj heq
    exact absurd hnN (Finset.mem_Ico.mp hn).2.ne
  have hval :
      ((cobwebMeasure x₀ N)[unitDiag | Prod.snd ⁻¹' {Dynamics.tentMapIcc^[N] x₀}]).toReal = 0 := by
    rw [cond_cobwebMeasure_eq_cond_unnorm x₀ hN hmeas, cond_apply hmeas,
      add_apply, add_apply, cobwebRedPart_inter_unitDiag x₀ N hmeas, hred0,
      cobwebBluePart_inter_unitDiag hx₀ N _, add_zero, mul_zero, ENNReal.toReal_zero]
  refine ⟨hval, ?_⟩
  rw [hval]
  exact (tentMapIcc_iterate_mem_Ioo hx₀ N).1.ne

end CobwebApproximation

/-! ### Concrete $r = 1 / 2$ Benchmark and Atomic Contrast Witnesses -/

section BenchmarkAndContrasts

/-- At the midpoint scale $r = 1 / 2$, the normalization constant $c_{1 / 2}$ equals $\log 2$. -/
theorem coherentNormConst_half : coherentNormConst (1 / 2) = Real.log 2 := by
  rw [coherentNormConst_def, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]

/-- Joint intended-domain benchmark at $r = 1 / 2$: $c_{1 / 2} = \log 2$, and $m_{1 / 2}$ is
simultaneously a Borel probability measure, an extreme point of `coherentDistributions` over
$\mathbb{R}_{\ge 0, \infty}$, $\mathbb{R}_{\ge 0}$, and in `SignedMeasure` over $\mathbb{R}$,
atomless (`NullSingletonClass`), supported on $\Delta_{1 / 2} \cup \Gamma_{1 / 2}$, of uncountable
support, and of zero two-dimensional Lebesgue support measure. -/
theorem coherentTentMeasure_half_benchmark :
    let hr : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let m := coherentTentMeasure (1 / 2) hr
    coherentNormConst (1 / 2) = Real.log 2 ∧
      IsProbabilityMeasure m ∧
      m ∈ coherentDistributions.extremePoints ℝ≥0∞ ∧
      m ∈ coherentDistributions.extremePoints ℝ≥0 ∧
      m.toSignedMeasure ∈
        ((fun P : ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ↦
          P.toMeasure.toSignedMeasure) '' coherentProbMeasures).extremePoints ℝ ∧
      NullSingletonClass m ∧
      m.support = diagSet (1 / 2) ∪ tentGraphSet (1 / 2) ∧
      ¬ m.support.Countable ∧
      (volume : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) m.support = 0 := by
  intro hr m
  exact ⟨coherentNormConst_half, inferInstance, coherentTentMeasure_mem_extremePoints hr,
    coherentTentMeasure_mem_extremePoints_nnreal hr,
    toSignedMeasure_coherentTentMeasure_mem_extremePoints hr, inferInstance,
    support_coherentTentMeasure hr, not_countable_support_coherentTentMeasure hr,
    volume_support_coherentTentMeasure hr⟩

private lemma dirac_mem_extremePoints_of_mem_coherentDistributions
    {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1} (hp : Measure.dirac p ∈ coherentDistributions) :
    Measure.dirac p ∈ coherentDistributions.extremePoints ℝ≥0∞ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hp, fun m₁ hm₁ m₂ hm₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hm₁_prob : IsProbabilityMeasure m₁ := isProbabilityMeasure_of_mem_coherentDistributions hm₁
  have hm₂_prob : IsProbabilityMeasure m₂ := isProbabilityMeasure_of_mem_coherentDistributions hm₂
  have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb_top : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  have heval := congrArg (fun ρ : Measure _ ↦ ρ {p}) hcomb
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' p (measurableSet_singleton p),
    Set.indicator_of_mem (Set.mem_singleton p), Pi.one_apply] at heval
  have hm₁_p : m₁ {p} = 1 := by
    by_contra hne1
    have hlt1 : m₁ {p} < 1 := lt_of_le_of_ne prob_le_one hne1
    have hlt_sum : a * m₁ {p} + b * m₂ {p} < 1 := calc
      a * m₁ {p} + b * m₂ {p}
        ≤ a * m₁ {p} + b * 1 := by gcongr; exact prob_le_one
      _ < a * 1 + b * 1 :=
        ENNReal.add_lt_add_right (ENNReal.mul_ne_top hb_top ENNReal.one_ne_top)
          (ENNReal.mul_lt_mul_right ha.ne' ha_top hlt1)
      _ = 1 := by rw [mul_one, mul_one, hab]
    exact hlt_sum.ne heval
  have hm₁_compl : m₁ {p}ᶜ = 0 := (prob_compl_eq_zero_iff (measurableSet_singleton p)).mpr hm₁_p
  ext S hS
  rw [Measure.dirac_apply' p hS, ← measure_inter_add_sdiff S (measurableSet_singleton p),
    measure_mono_null (Set.sdiff_subset_compl _ _) hm₁_compl, add_zero]
  by_cases hpS : p ∈ S
  · have hinter : S ∩ {p} = {p} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hpS)
    rw [hinter, hm₁_p, Set.indicator_of_mem hpS, Pi.one_apply]
  · have hinter : S ∩ {p} = ∅ := Set.inter_singleton_eq_empty.mpr hpS
    rw [hinter, measure_empty, Set.indicator_of_notMem hpS]

private lemma dirac_zero_mem_coherentDistributions :
    Measure.dirac
      ((⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) :
        Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ∈ coherentDistributions := by
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let p₀ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 := (z₀, z₀)
  rw [mem_coherentDistributions_iff_exists_rep]
  refine ⟨0, Measure.dirac p₀, ?_, (zero_add _).symm⟩
  rw [mem_coherentRepSet_iff]
  have hfst : (Measure.dirac p₀).fst = Measure.dirac z₀ :=
    Measure.map_dirac' measurable_fst p₀
  have hsnd : (Measure.dirac p₀).snd = Measure.dirac z₀ :=
    Measure.map_dirac' measurable_snd p₀
  have hlin (A : Set (Set.Icc (0 : ℝ) 1)) (hA : MeasurableSet A) :
      ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂Measure.dirac z₀ = 0 := by
    classical
    rw [setLIntegral_dirac' (by fun_prop) hA]
    simp [z₀]
  refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_⟩
  · rw [Measure.fst_zero, Measure.restrict_zero, lintegral_zero_measure, hfst, hlin A hA]
  · rw [Measure.snd_zero, Measure.restrict_zero, lintegral_zero_measure, hsnd, hlin B hB]

private lemma dirac_one_mem_coherentDistributions :
    Measure.dirac
      ((⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) :
        Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ∈ coherentDistributions := by
  let z₁ : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let p₁ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 := (z₁, z₁)
  rw [mem_coherentDistributions_iff_exists_rep]
  refine ⟨Measure.dirac p₁, 0, ?_, (add_zero _).symm⟩
  rw [mem_coherentRepSet_iff]
  have hfst : (Measure.dirac p₁).fst = Measure.dirac z₁ :=
    Measure.map_dirac' measurable_fst p₁
  have hsnd : (Measure.dirac p₁).snd = Measure.dirac z₁ :=
    Measure.map_dirac' measurable_snd p₁
  have hlin (A : Set (Set.Icc (0 : ℝ) 1)) (hA : MeasurableSet A) :
      ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂Measure.dirac z₁ = 0 := by
    classical
    rw [setLIntegral_dirac' (by fun_prop) hA]
    simp [z₁]
  refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_⟩
  · rw [Measure.fst_zero, Measure.restrict_zero, lintegral_zero_measure, hfst, hlin A hA]
  · rw [Measure.snd_zero, Measure.restrict_zero, lintegral_zero_measure, hsnd, hlin B hB]

/-- Atomic contrast witness at $(0, 0)$: the point mass $\delta_{(0, 0)}$ on $[0, 1]^2$ is an
extreme point of `ProbabilityTheory.coherentDistributions` and fails `NullSingletonClass`
(demonstrating that $\mathrm{ext}(\mathcal{C})$ contains atomic distributions alongside the
non-atomic family $m_r$). -/
theorem dirac_zero_mem_extremePoints_coherentDistributions :
    Measure.dirac
      ((⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) :
        Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ∈
      coherentDistributions.extremePoints ℝ≥0∞ ∧
    ¬ NullSingletonClass
      (Measure.dirac
        ((⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) :
          Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) := by
  let p₀ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
    (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩)
  refine ⟨dirac_mem_extremePoints_of_mem_coherentDistributions dirac_zero_mem_coherentDistributions,
    fun hnull ↦ ?_⟩
  have h0 : Measure.dirac p₀ {p₀} = 0 := @measure_singleton _ _ _ hnull p₀
  rw [Measure.dirac_apply' p₀ (measurableSet_singleton p₀), Set.indicator_of_mem rfl,
    Pi.one_apply] at h0
  exact one_ne_zero h0

/-- Atomic extreme coherent distribution at $(1, 1)$: the point mass $\delta_{(1, 1)}$ on
$[0, 1]^2$ belongs to `coherentDistributions.extremePoints ℝ≥0∞`. -/
theorem dirac_one_mem_extremePoints_coherentDistributions :
    Measure.dirac
      ((⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) :
        Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ∈
      coherentDistributions.extremePoints ℝ≥0∞ :=
  dirac_mem_extremePoints_of_mem_coherentDistributions dirac_one_mem_coherentDistributions

/-- Convex-mixture contrast witness separating `ProbabilityTheory.coherentDistributions` from
`coherentDistributions.extremePoints ℝ≥0∞`: the equal mixture
$\frac{1}{2}\delta_{(0, 0)} + \frac{1}{2}\delta_{(1, 1)}$ is coherent yet not extremal. -/
theorem midpoint_dirac_zero_one_mem_and_not_extremePoint :
    let p₀ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
      (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    let p₁ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
      (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩)
    (1 / 2 : ℝ≥0∞) • Measure.dirac p₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₁ ∈
      coherentDistributions ∧
    (1 / 2 : ℝ≥0∞) • Measure.dirac p₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₁ ∉
      coherentDistributions.extremePoints ℝ≥0∞ := by
  intro p₀ p₁
  have hhalf_sum : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
    rw [one_div, ENNReal.inv_two_add_inv_two]
  have hmem :
      (1 / 2 : ℝ≥0∞) • Measure.dirac p₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₁ ∈
        coherentDistributions :=
    convex_coherentDistributions_ennreal
      dirac_zero_mem_coherentDistributions dirac_one_mem_coherentDistributions
      zero_le zero_le hhalf_sum
  refine ⟨hmem, fun hext ↦ ?_⟩
  have hhalf_pos : (0 : ℝ≥0∞) < 1 / 2 := by
    rw [one_div]
    exact ENNReal.inv_pos.mpr (by simp)
  have hseg :
      (1 / 2 : ℝ≥0∞) • Measure.dirac p₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₁ ∈
        openSegment ℝ≥0∞ (Measure.dirac p₀) (Measure.dirac p₁) :=
    ⟨1 / 2, 1 / 2, hhalf_pos, hhalf_pos, hhalf_sum, rfl⟩
  have heq := (mem_extremePoints_iff_left.mp hext).2
    _ dirac_zero_mem_coherentDistributions _ dirac_one_mem_coherentDistributions hseg
  have heval := congrArg (fun ρ : Measure _ ↦ ρ {p₀}) heq
  have hp_ne : p₀ ≠ p₁ := by
    intro h
    have hcoe : (p₀.1 : ℝ) = (p₁.1 : ℝ) := congrArg (fun q ↦ (q.1 : ℝ)) h
    norm_num [p₀, p₁] at hcoe
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' p₀ (measurableSet_singleton p₀),
    Measure.dirac_apply' p₁ (measurableSet_singleton p₀),
    Set.indicator_of_mem (Set.mem_singleton p₀),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hp_ne.symm),
    Pi.one_apply, mul_one, mul_zero, add_zero] at heval
  have hne : (1 : ℝ≥0∞) ≠ 1 / 2 := by
    rw [one_div]
    exact (ENNReal.inv_lt_one.mpr (by norm_num)).ne'
  exact hne heval

end BenchmarkAndContrasts

end ProbabilityTheory
