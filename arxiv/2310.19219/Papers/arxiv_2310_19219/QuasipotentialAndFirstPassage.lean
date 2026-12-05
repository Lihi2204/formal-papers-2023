module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Khodabandehlou, Christian Maes,
   Karel Netočný, "On the Poisson equation for nonreversible Markov jump processes",
   arXiv:2310.19219 (v1), https://arxiv.org/abs/2310.19219, DOI:
   https://doi.org/10.1063/5.0184909. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19219.AppendixMatrixForest
public import Papers.arxiv_2310_19219.GraphicalBounds
public import Papers.arxiv_2310_19219.JumpProcessAndStopping

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Global Poisson Equation, Quasipotential, First-Passage Times, and Headline Unification

This module formalizes the global Poisson equation, semigroup relaxation quasipotential, mean
escape times, mean first-passage times, and Green-function representations for finite irreducible
Markov jump processes, unifying them with spanning two-tree forest formulas, Drazin/group-inverse
representations, and uniform quasipotential bounds, proved under standard Lean axioms.

## Main declarations

1. **Global Poisson equation and semigroup quasipotential**: `IsPoissonSolution`, `quasipotential`,
   `integrableOn_generatorSemigroup_mulVec`, `isPoissonSolution_quasipotential`,
   `isCentered_quasipotential`, `eq_quasipotential_iff`,
   `quasipotential_sub_stationaryMean_eq_excess_integral`, `quasipotential_neg_applyGenerator`,
   `quasipotential_applyGenerator`, `counterexample_potential_sign_fin2`.
2. **Mean escape times, first-passage times, and Green's identity**: `meanEscapeTime`,
   `sum_rule_meanEscapeTime`, `meanFirstPassageTime`, `eq_meanFirstPassageTime_iff`,
   `stationaryDist_mul_sum_rate_meanFirstPassageTime`, `greenDirac`,
   `applyGenerator_meanFirstPassageTime_eq_greenDirac_sub`,
   `exists_const_poisson_eq_neg_sum_meanFirstPassageTime`,
   `quasipotential_eq_neg_sum_meanFirstPassageTime_add_const`,
   `IsPoissonSolution.sub_eq_sum_meanFirstPassageTime`,
   `quasipotential_sub_eq_sum_meanFirstPassageTime`.
3. **Unification with graphical two-tree formulas, Drazin/group inverses, and supremum bounds**:
   `quasipotential_eq_graphicalQuasipotential`, `meanFirstPassageTime_eq_graphicalFirstPassageTime`,
   `meanFirstPassageTime_pos_of_ne`, `sum_stationaryDist_mul_meanFirstPassageTime`,
   `quasipotential_eq_neg_drazinInverse_mulVec`,
   `meanFirstPassageTime_eq_groupInverseFirstPassageMatrix`,
   `abs_quasipotential_le_twoTreeForestCount_mul_pow_div`,
   `abs_quasipotential_le_cayley_mul_pow_div`, `counterexample_quasipotential_th5_fin4`.

## Source correspondence

`version1.tex` (`arXiv:2310.19219v1`):
- Section III.A (`lines 390–405`, `\eqref{prop}`, `\eqref{exc}`, `\eqref{vint}`):
  `IsPoissonSolution`, `quasipotential`, `isPoissonSolution_quasipotential`,
  `isCentered_quasipotential`, `eq_quasipotential_iff`,
  `quasipotential_sub_stationaryMean_eq_excess_integral`, `quasipotential_neg_applyGenerator`,
  `quasipotential_applyGenerator`, `counterexample_potential_sign_fin2`.
- Section III.C (`lines 465–529`, `\eqref{taupH}`, `\eqref{sum-rule}`, `\eqref{taup}`,
  Proposition III.1 `\label{pro1}`, `\eqref{gr}`, `\eqref{difv}`, `\eqref{hit-sum}`):
  `meanEscapeTime`, `sum_rule_meanEscapeTime`, `meanFirstPassageTime`, `greenDirac`,
  `applyGenerator_meanFirstPassageTime_eq_greenDirac_sub`,
  `exists_const_poisson_eq_neg_sum_meanFirstPassageTime`,
  `quasipotential_eq_neg_sum_meanFirstPassageTime_add_const`,
  `IsPoissonSolution.sub_eq_sum_meanFirstPassageTime`.
- Section IV.B (Theorems IV.2–IV.3, Corollary IV.4), Section V.B (Theorem V.3), and Appendix B.3
  (Theorem B.3) unified on `quasipotential` and `meanFirstPassageTime`:
  `quasipotential_eq_graphicalQuasipotential`, `meanFirstPassageTime_eq_graphicalFirstPassageTime`,
  `sum_stationaryDist_mul_meanFirstPassageTime`, `quasipotential_eq_neg_drazinInverse_mulVec`,
  `meanFirstPassageTime_eq_groupInverseFirstPassageMatrix`,
  `abs_quasipotential_le_cayley_mul_pow_div`, `counterexample_quasipotential_th5_fin4`.

## Formalization notes

Under `LV + f = 0` (`\eqref{prop}`, line 393), the Section III.A remark at line 404 (`f = LE`
gives `V = E - ⟨E⟩^s`) has a sign flip: `f = LE` yields `V = -(E - ⟨E⟩^s)`
(`quasipotential_applyGenerator`, refuted for `+(E - ⟨E⟩^s)` on `Fin 2` by
`counterexample_potential_sign_fin2`), whereas `f = -LE` yields `V = E - ⟨E⟩^s`
(`quasipotential_neg_applyGenerator`). See `README.md#formalization-notes` for this note and
the Theorem V.3 forest-multiplicity repair.
-/

public section

open Filter MeasureTheory
open scoped Matrix Topology

namespace Papers.arxiv_2310_19219

/-! ### 1. Global Poisson equation and semigroup quasipotential (Section III.A) -/

section Quasipotential

variable {K : Type*} [Fintype K]

/-- Global discrete Poisson equation `applyGenerator k V x + f x = 0` across all states `x : K`
with source observable `f : K → ℝ` and potential `V : K → ℝ`. -/
def IsPoissonSolution (k : K → K → ℝ) (f V : K → ℝ) : Prop :=
  ∀ x : K, applyGenerator k V x + f x = 0

/-- Definitional expansion of `IsPoissonSolution`. -/
theorem isPoissonSolution_def (k : K → K → ℝ) (f V : K → ℝ) :
    IsPoissonSolution k f V = (∀ x : K, applyGenerator k V x + f x = 0) := by rfl

/-- Pointwise equivalence for `IsPoissonSolution`. -/
@[simp, grind =] theorem isPoissonSolution_iff {k : K → K → ℝ} {f V : K → ℝ} :
    IsPoissonSolution k f V ↔ ∀ x : K, applyGenerator k V x + f x = 0 := by rfl

/-- Vector-equality characterization `applyGenerator k V + f = 0` of `IsPoissonSolution`. -/
theorem isPoissonSolution_iff_applyGenerator_add_eq_zero {k : K → K → ℝ} {f V : K → ℝ} :
    IsPoissonSolution k f V ↔ applyGenerator k V + f = 0 :=
  ⟨fun h ↦ funext h, fun h x ↦ congr_fun h x⟩

/-- Pointwise generator identity `applyGenerator k V x = -f x` for a Poisson solution. -/
theorem IsPoissonSolution.applyGenerator_eq_neg {k : K → K → ℝ} {f V : K → ℝ}
    (hV : IsPoissonSolution k f V) (x : K) : applyGenerator k V x = -f x := by
  linarith [isPoissonSolution_iff.mp hV x]

/-- Adding an additive constant preserves `IsPoissonSolution`. -/
theorem IsPoissonSolution.add_const {k : K → K → ℝ} {f V : K → ℝ}
    (hV : IsPoissonSolution k f V) (c : ℝ) : IsPoissonSolution k f (fun x ↦ V x + c) := fun x ↦ by
  rw [applyGenerator_add_const]; exact isPoissonSolution_iff.mp hV x

/-- Subtracting an additive constant preserves `IsPoissonSolution`. -/
theorem IsPoissonSolution.sub_const {k : K → K → ℝ} {f V : K → ℝ}
    (hV : IsPoissonSolution k f V) (c : ℝ) : IsPoissonSolution k f (fun x ↦ V x - c) := fun x ↦ by
  rw [applyGenerator_sub_const]; exact isPoissonSolution_iff.mp hV x

/-- Necessary centering condition: if `IsPoissonSolution k f V` holds, then `IsCentered k f`. -/
theorem IsPoissonSolution.isCentered [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f V : K → ℝ} (hV : IsPoissonSolution k f V) :
    IsCentered k f :=
  isCentered_of_applyGenerator_add_eq_zero hk (isPoissonSolution_iff.mp hV)

/-- Uniqueness up to an additive constant: any two solutions `V₁, V₂` of the global Poisson
equation with the same source `f` under irreducible jump rates differ by a constant across `K`. -/
theorem IsPoissonSolution.sub_eq_const {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {f V₁ V₂ : K → ℝ} (hV₁ : IsPoissonSolution k f V₁) (hV₂ : IsPoissonSolution k f V₂) :
    ∃ c : ℝ, ∀ x : K, V₁ x - V₂ x = c := by
  by_cases hK : Nonempty K
  · obtain ⟨x₀⟩ := hK
    have hharm : applyGenerator k (V₁ - V₂) = 0 := by
      ext x; rw [applyGenerator_sub, Pi.sub_apply, Pi.zero_apply,
        hV₁.applyGenerator_eq_neg x, hV₂.applyGenerator_eq_neg x, sub_self]
    exact ⟨V₁ x₀ - V₂ x₀, fun x ↦ by
      simpa [Pi.sub_apply] using eq_const_of_applyGenerator_eq_zero hk hharm x x₀⟩
  · have : IsEmpty K := not_nonempty_iff.mp hK; exact ⟨0, fun x ↦ isEmptyElim x⟩

/-- Semigroup integral definition of the centered quasipotential
`V(x) = ∫_{0}^{∞} (e^{t L} f)(x) dt` associated with jump rates `k` and source `f`. -/
noncomputable def quasipotential (k : K → K → ℝ) (f : K → ℝ) (x : K) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (generatorSemigroup k t *ᵥ f) x

/-- Unapplied definitional expansion of `quasipotential`. -/
theorem quasipotential_def (k : K → K → ℝ) (f : K → ℝ) :
    quasipotential k f =
      fun x : K ↦ ∫ t in Set.Ioi (0 : ℝ), (generatorSemigroup k t *ᵥ f) x := by rfl

/-- Pointwise evaluation formula for `quasipotential`. -/
@[simp, grind =] theorem quasipotential_apply (k : K → K → ℝ) (f : K → ℝ) (x : K) :
    quasipotential k f x = ∫ t in Set.Ioi (0 : ℝ), (generatorSemigroup k t *ᵥ f) x := by rfl

/-- The quasipotential of the zero source observable vanishes identically. -/
@[simp] theorem quasipotential_zero (k : K → K → ℝ) : quasipotential k 0 = 0 := by
  ext x; simp [quasipotential_apply]

/-- Scalar homogeneity of `quasipotential` in the source observable. -/
theorem quasipotential_smul (k : K → K → ℝ) (c : ℝ) (f : K → ℝ) :
    quasipotential k (c • f) = c • quasipotential k f := by
  ext x; simp [quasipotential_apply, Matrix.mulVec_smul, integral_const_mul]

/-- Negation linearity of `quasipotential` in the source observable. -/
theorem quasipotential_neg (k : K → K → ℝ) (f : K → ℝ) :
    quasipotential k (-f) = -quasipotential k f := by
  simpa using quasipotential_smul k (-1 : ℝ) f

/-- Exponential mixing implies integrability of `t ↦ (generatorSemigroup k t *ᵥ f) x` on `(0, ∞)`
for every centered observable `f` under irreducible jump rates. -/
theorem integrableOn_generatorSemigroup_mulVec [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) (x : K) :
    IntegrableOn (fun t : ℝ ↦ (generatorSemigroup k t *ᵥ f) x) (Set.Ioi 0) := by
  obtain ⟨C, _, c, hc, hdecay⟩ := exists_exp_decay_generatorSemigroup_of_isCentered hk
  let B : ℝ := C * ∑ y : K, |f y|
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul B).mono'
    (continuous_generatorSemigroup_mulVec_apply k f x).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun t ht ↦ by
    rw [Real.norm_eq_abs]; exact hdecay f hf t (le_of_lt ht) x

/-- Additivity of `quasipotential` on centered source observables. -/
theorem quasipotential_add [Nonempty K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {f₁ f₂ : K → ℝ} (hf₁ : IsCentered k f₁) (hf₂ : IsCentered k f₂) :
    quasipotential k (f₁ + f₂) = quasipotential k f₁ + quasipotential k f₂ := by
  ext x
  simp only [quasipotential_apply, Pi.add_apply]
  rw [← integral_add (integrableOn_generatorSemigroup_mulVec hk hf₁ x)
    (integrableOn_generatorSemigroup_mulVec hk hf₂ x)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Matrix.mulVec_add, Pi.add_apply]

/-- Subtraction linearity of `quasipotential` on centered source observables. -/
theorem quasipotential_sub [Nonempty K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {f₁ f₂ : K → ℝ} (hf₁ : IsCentered k f₁) (hf₂ : IsCentered k f₂) :
    quasipotential k (f₁ - f₂) = quasipotential k f₁ - quasipotential k f₂ := by
  rw [sub_eq_add_neg, quasipotential_add hk hf₁ hf₂.neg, quasipotential_neg, ← sub_eq_add_neg]

/-- For every centered source `f`, `quasipotential k f` solves the global Poisson equation
`applyGenerator k (quasipotential k f) x + f x = 0`. -/
theorem isPoissonSolution_quasipotential [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) :
    IsPoissonSolution k f (quasipotential k f) := by
  rw [isPoissonSolution_iff]
  intro x
  have hlhs : applyGenerator k (quasipotential k f) x =
      ∫ t in Set.Ioi (0 : ℝ), applyGenerator k (generatorSemigroup k t *ᵥ f) x := by
    rw [← backwardGenerator_mulVec_apply, Matrix.mulVec, dotProduct]
    have hterm : ∀ y ∈ (Finset.univ : Finset K),
        backwardGenerator k x y * quasipotential k f y =
          ∫ t in Set.Ioi (0 : ℝ),
            backwardGenerator k x y * (generatorSemigroup k t *ᵥ f) y := fun y _ ↦ by
      rw [quasipotential_apply, integral_const_mul]
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ fun y _ ↦
      (integrableOn_generatorSemigroup_mulVec hk hf y).const_mul _]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [← backwardGenerator_mulVec_apply, Matrix.mulVec, dotProduct]
  have hg'_int : IntegrableOn
      (fun t : ℝ ↦ applyGenerator k (generatorSemigroup k t *ᵥ f) x) (Set.Ioi 0) := by
    have heq : (fun t : ℝ ↦ applyGenerator k (generatorSemigroup k t *ᵥ f) x) =
        fun t : ℝ ↦ ∑ y : K, backwardGenerator k x y * (generatorSemigroup k t *ᵥ f) y := by
      ext t; rw [← backwardGenerator_mulVec_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact integrable_finsetSum _ fun y _ ↦
      (integrableOn_generatorSemigroup_mulVec hk hf y).const_mul _
  have htend : Tendsto (fun t : ℝ ↦ (generatorSemigroup k t *ᵥ f) x) atTop (nhds 0) := by
    rw [← hf.stationaryMean_eq_zero]; exact tendsto_generatorSemigroup_stationaryMean hk f x
  rw [hlhs, integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_generatorSemigroup_mulVec_apply k f x t) hg'_int htend,
    generatorSemigroup_zero_mulVec]
  ring

/-- Pointwise generator action on `quasipotential k f` for centered `f`. -/
theorem applyGenerator_quasipotential [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) (x : K) :
    applyGenerator k (quasipotential k f) x = -f x :=
  (isPoissonSolution_quasipotential hk hf).applyGenerator_eq_neg x

/-- For every centered source `f`, `quasipotential k f` is itself centered under `stationaryDist k`
(`stationaryMean k (quasipotential k f) = 0`). -/
theorem isCentered_quasipotential [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) :
    IsCentered k (quasipotential k f) := by
  rw [isCentered_iff, stationaryMean_apply]
  have hterm : ∀ x ∈ (Finset.univ : Finset K),
      quasipotential k f x * stationaryDist k x =
        ∫ t in Set.Ioi (0 : ℝ),
          (generatorSemigroup k t *ᵥ f) x * stationaryDist k x := fun x _ ↦ by
    rw [quasipotential_apply, integral_mul_const]
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ fun x _ ↦
    (integrableOn_generatorSemigroup_mulVec hk hf x).mul_const _]
  have hzero : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∑ x : K, (generatorSemigroup k t *ᵥ f) x * stationaryDist k x) = 0 := fun t _ ↦ by
    rw [← stationaryMean_apply, stationaryMean_generatorSemigroup_mulVec hk t f,
      hf.stationaryMean_eq_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]

/-- Fredholm solvability criterion for the global Poisson equation: a solution `V` exists if and
only if the source observable `f` is centered. -/
theorem exists_isPoissonSolution_iff_isCentered [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (f : K → ℝ) :
    (∃ V : K → ℝ, IsPoissonSolution k f V) ↔ IsCentered k f :=
  ⟨fun ⟨_, hV⟩ ↦ hV.isCentered hk,
    fun hf ↦ ⟨quasipotential k f, isPoissonSolution_quasipotential hk hf⟩⟩

/-- Existence and uniqueness of the centered solution to the global Poisson equation for any
centered source `f`. -/
theorem existsUnique_centered_isPoissonSolution [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) :
    ∃! V : K → ℝ, IsPoissonSolution k f V ∧ IsCentered k V := by
  refine ⟨quasipotential k f,
    ⟨isPoissonSolution_quasipotential hk hf, isCentered_quasipotential hk hf⟩, ?_⟩
  rintro V ⟨hV_pois, hV_cent⟩
  obtain ⟨c, hc⟩ := hV_pois.sub_eq_const hk (isPoissonSolution_quasipotential hk hf)
  have hdiff_eq : V - quasipotential k f = fun _ ↦ c := funext hc
  have hc0 : c = 0 := by
    have hmean := congr_arg (stationaryMean k) hdiff_eq
    rw [stationaryMean_sub, hV_cent.stationaryMean_eq_zero,
      (isCentered_quasipotential hk hf).stationaryMean_eq_zero, sub_zero,
      stationaryMean_const hk c] at hmean
    exact hmean.symm
  ext x; linarith [hc x, hc0]

/-- Unique characterization of `quasipotential k f` as the centered solution of the global Poisson
equation when `f` is centered. -/
theorem eq_quasipotential_iff [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) {V : K → ℝ} :
    V = quasipotential k f ↔ IsPoissonSolution k f V ∧ IsCentered k V :=
  ⟨by rintro rfl; exact ⟨isPoissonSolution_quasipotential hk hf, isCentered_quasipotential hk hf⟩,
    fun hV ↦ (existsUnique_centered_isPoissonSolution hk hf).unique hV
      ⟨isPoissonSolution_quasipotential hk hf, isCentered_quasipotential hk hf⟩⟩

/-- Path-law excess-expectation integral representation of the quasipotential for a centered
observable `f(y) = h(y) - stationaryMean k h`. -/
theorem quasipotential_sub_stationaryMean_eq_excess_integral [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (h : K → ℝ) (x : K) :
    quasipotential k (fun y ↦ h y - stationaryMean k h) x =
      ∫ t in Set.Ioi (0 : ℝ),
        ((∫ ω, h (jumpProcess k t ω) ∂(jumpProcessLaw k x)) - stationaryMean k h) := by
  rw [quasipotential_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  change (generatorSemigroup k t *ᵥ (h - fun _ ↦ stationaryMean k h)) x = _
  rw [Matrix.mulVec_sub, Pi.sub_apply, generatorSemigroup_mulVec_const,
    integral_jumpProcess_eq_generatorSemigroup hk (le_of_lt ht) h x]

/-- Exact potential recovery with negative generator sign: for `f = -applyGenerator k E`, the
centered quasipotential equals `E - stationaryMean k E`. -/
theorem quasipotential_neg_applyGenerator [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (E : K → ℝ) (x : K) :
    quasipotential k (-applyGenerator k E) x = E x - stationaryMean k E := by
  have hf : IsCentered k (-applyGenerator k E) := (isCentered_applyGenerator hk E).neg
  have hpois : IsPoissonSolution k (-applyGenerator k E) (fun y ↦ E y - stationaryMean k E) := by
    rw [isPoissonSolution_iff]; intro y; rw [applyGenerator_sub_const, Pi.neg_apply, add_neg_cancel]
  have heq : (fun y ↦ E y - stationaryMean k E) = quasipotential k (-applyGenerator k E) :=
    (eq_quasipotential_iff hk hf).mpr ⟨hpois, isCentered_sub_stationaryMean hk E⟩
  exact (congr_fun heq x).symm

/-- Exact potential formula for `f = applyGenerator k E`: under the Poisson sign convention
`applyGenerator k V + f = 0`, `quasipotential k (applyGenerator k E) x` equals
`-(E x - stationaryMean k E)`. -/
theorem quasipotential_applyGenerator [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (E : K → ℝ) (x : K) :
    quasipotential k (applyGenerator k E) x = -(E x - stationaryMean k E) := by
  have h := quasipotential_neg_applyGenerator hk (-E) x
  rw [applyGenerator_neg, neg_neg, stationaryMean_neg, Pi.neg_apply] at h
  linarith

/-- Two-state complete-graph witness with `E = ![1, -1]` demonstrating the sign difference between
`quasipotential k (applyGenerator k E)` (`-1` at state `0`) and `E - stationaryMean k E` (`+1` at
state `0`). -/
theorem counterexample_potential_sign_fin2 :
    IsIrreducibleJumpRates (unitCompleteRates (Fin 2)) ∧
      IsCentered (unitCompleteRates (Fin 2))
        (applyGenerator (unitCompleteRates (Fin 2)) ![1, -1]) ∧
      quasipotential (unitCompleteRates (Fin 2))
        (applyGenerator (unitCompleteRates (Fin 2)) ![1, -1]) 0 = -1 ∧
      (![1, -1] : Fin 2 → ℝ) 0 -
        stationaryMean (unitCompleteRates (Fin 2)) ![1, -1] = 1 ∧
      quasipotential (unitCompleteRates (Fin 2))
        (applyGenerator (unitCompleteRates (Fin 2)) ![1, -1]) 0 ≠
        (![1, -1] : Fin 2 → ℝ) 0 -
          stationaryMean (unitCompleteRates (Fin 2)) ![1, -1] := by
  have hk : IsIrreducibleJumpRates (unitCompleteRates (Fin 2)) :=
    isIrreducibleJumpRates_unitCompleteRates
  have hmean : stationaryMean (unitCompleteRates (Fin 2)) ![1, -1] = 0 := by
    rw [stationaryMean_apply, stationaryDist_unitCompleteRates, Fin.sum_univ_two]; norm_num
  have hE0 : (![1, -1] : Fin 2 → ℝ) 0 -
      stationaryMean (unitCompleteRates (Fin 2)) ![1, -1] = 1 := by rw [hmean]; norm_num
  have hV0 : quasipotential (unitCompleteRates (Fin 2))
      (applyGenerator (unitCompleteRates (Fin 2)) ![1, -1]) 0 = -1 := by
    rw [quasipotential_applyGenerator hk ![1, -1] 0, hE0]
  exact ⟨hk, isCentered_applyGenerator hk ![1, -1], hV0, hE0, by linarith⟩

end Quasipotential

/-! ### 2. Mean escape times, first-passage times, and Green's identity (Section III.C) -/

section FirstPassageAndGreen

variable {K : Type*} [Fintype K]

/-- Mean escape time `∫ ω, escapeTimeReal k H ω ∂(jumpProcessLaw k x)` from subset `H ⊆ K` when the
jump process starts at state `x`. -/
noncomputable def meanEscapeTime (k : K → K → ℝ) (H : Set K) (x : K) : ℝ :=
  ∫ ω, escapeTimeReal k H ω ∂(jumpProcessLaw k x)

/-- Unapplied definitional expansion of `meanEscapeTime`. -/
theorem meanEscapeTime_def (k : K → K → ℝ) (H : Set K) :
    meanEscapeTime k H = fun x : K ↦ ∫ ω, escapeTimeReal k H ω ∂(jumpProcessLaw k x) := by rfl

/-- Pointwise evaluation formula for `meanEscapeTime`. -/
@[simp, grind =] theorem meanEscapeTime_apply (k : K → K → ℝ) (H : Set K) (x : K) :
    meanEscapeTime k H x = ∫ ω, escapeTimeReal k H ω ∂(jumpProcessLaw k x) := by rfl

/-- Nonnegativity of the mean escape time from any subset `H ⊆ K`. -/
theorem meanEscapeTime_nonneg (k : K → K → ℝ) (H : Set K) (x : K) :
    0 ≤ meanEscapeTime k H x :=
  integral_nonneg (escapeTimeReal_nonneg k H)

/-- The mean escape time from `H` equals `stoppedAccumulation k H (fun _ ↦ 1)`. -/
theorem meanEscapeTime_eq_stoppedAccumulation_one (k : K → K → ℝ) (H : Set K) (x : K) :
    meanEscapeTime k H x = stoppedAccumulation k H (fun _ ↦ 1) x := by
  simp [meanEscapeTime_apply, stoppedAccumulation_apply, pathAccumulation_const]

/-- Unapplied identity between `meanEscapeTime k H` and `stoppedAccumulation k H (fun _ ↦ 1)`. -/
theorem meanEscapeTime_eq_fun_stoppedAccumulation_one (k : K → K → ℝ) (H : Set K) :
    meanEscapeTime k H = stoppedAccumulation k H (fun _ ↦ 1) :=
  funext (meanEscapeTime_eq_stoppedAccumulation_one k H)

/-- Integrability of `escapeTimeReal k H` under `jumpProcessLaw k x` when `Hᶜ` is nonempty. -/
theorem integrable_escapeTimeReal {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {H : Set K} (hHc : Hᶜ.Nonempty) (x : K) :
    Integrable (escapeTimeReal k H) (jumpProcessLaw k x) := by
  have heq : pathAccumulation k H (fun _ ↦ (1 : ℝ)) = escapeTimeReal k H := by
    ext ω; simpa using pathAccumulation_const k H 1 ω
  rw [← heq]; exact integrable_pathAccumulation hk hHc (fun _ ↦ (1 : ℝ)) x

/-- Outside `H`, the mean escape time vanishes: `meanEscapeTime k H x = 0` for `x ∉ H`. -/
theorem meanEscapeTime_of_notMem (k : K → K → ℝ) {H : Set K} {x : K} (hx : x ∉ H) :
    meanEscapeTime k H x = 0 :=
  meanEscapeTime_eq_stoppedAccumulation_one k H x ▸ stoppedAccumulation_of_notMem k (fun _ ↦ 1) hx

/-- Inside `H`, `applyGenerator k (meanEscapeTime k H) x + 1 = 0` whenever `Hᶜ` is nonempty. -/
theorem applyGenerator_meanEscapeTime_add_one_of_mem {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {H : Set K} (hHc : Hᶜ.Nonempty) {x : K} (hx : x ∈ H) :
    applyGenerator k (meanEscapeTime k H) x + 1 = 0 :=
  meanEscapeTime_eq_fun_stoppedAccumulation_one k H ▸
    applyGenerator_stoppedAccumulation_add_eq_zero hk hHc (fun _ ↦ 1) hx

/-- Uniqueness of the stopped Poisson equation for the mean escape time when `Hᶜ` is nonempty. -/
theorem eq_meanEscapeTime_of_poisson {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {H : Set K} (hHc : Hᶜ.Nonempty) {U : K → ℝ}
    (hH : ∀ x ∈ H, applyGenerator k U x + 1 = 0) (hHc_zero : ∀ x ∉ H, U x = 0) :
    U = meanEscapeTime k H :=
  meanEscapeTime_eq_fun_stoppedAccumulation_one k H ▸
    eq_stoppedAccumulation_of_poisson hk hHc hH hHc_zero

/-- Equivalence characterizing `meanEscapeTime k H` by its interior Poisson equation and exterior
vanishing boundary condition when `Hᶜ` is nonempty. -/
theorem eq_meanEscapeTime_iff {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {H : Set K} (hHc : Hᶜ.Nonempty) (U : K → ℝ) :
    ((∀ x ∈ H, applyGenerator k U x + 1 = 0) ∧ (∀ x ∉ H, U x = 0)) ↔
      U = meanEscapeTime k H :=
  ⟨fun ⟨hH, hHc_zero⟩ ↦ eq_meanEscapeTime_of_poisson hk hHc hH hHc_zero,
    by rintro rfl; exact ⟨fun _ hx ↦ applyGenerator_meanEscapeTime_add_one_of_mem hk hHc hx,
      fun _ hx ↦ meanEscapeTime_of_notMem k hx⟩⟩

/-- Exterior generator formula for `applyGenerator k (meanEscapeTime k H) x` when `x ∉ H`. -/
theorem applyGenerator_meanEscapeTime_of_notMem (k : K → K → ℝ) (H : Set K)
    [DecidablePred (· ∈ H)] {x : K} (hx : x ∉ H) :
    applyGenerator k (meanEscapeTime k H) x =
      ∑ y ∈ Finset.univ.filter (· ∈ H), k x y * meanEscapeTime k H y := by
  rw [applyGenerator_apply, meanEscapeTime_of_notMem k hx]; simp only [sub_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H)
    (fun y ↦ k x y * meanEscapeTime k H y)]
  have hcomp : ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ y ∈ H), k x y * meanEscapeTime k H y = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      rw [meanEscapeTime_of_notMem k (Finset.mem_filter.mp hy).2, mul_zero]
  rw [hcomp, add_zero]

/-- Stationary boundary-flux sum rule relating mean escape times from `H` to the stationary
probability mass of `H` when `Hᶜ` is nonempty. -/
theorem sum_rule_meanEscapeTime [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {H : Set K} [DecidablePred (· ∈ H)] (hHc : Hᶜ.Nonempty) :
    ∑ x ∈ Finset.univ.filter (· ∉ H),
      ∑ y ∈ Finset.univ.filter (· ∈ H), stationaryDist k x * k x y * meanEscapeTime k H y =
    ∑ x ∈ Finset.univ.filter (· ∈ H), stationaryDist k x := by
  have hstat : stationaryMean k (applyGenerator k (meanEscapeTime k H)) = 0 :=
    stationaryMean_applyGenerator_eq_zero hk (meanEscapeTime k H)
  rw [stationaryMean_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H)] at hstat
  have hin : ∑ x ∈ Finset.univ.filter (· ∈ H),
      applyGenerator k (meanEscapeTime k H) x * stationaryDist k x =
        -∑ x ∈ Finset.univ.filter (· ∈ H), stationaryDist k x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have h1 := applyGenerator_meanEscapeTime_add_one_of_mem hk hHc (Finset.mem_filter.mp hx).2
    have hneg : applyGenerator k (meanEscapeTime k H) x = -1 := by linarith
    rw [hneg, neg_one_mul]
  have hout : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ x ∈ H),
      applyGenerator k (meanEscapeTime k H) x * stationaryDist k x =
        ∑ x ∈ Finset.univ.filter (· ∉ H),
          ∑ y ∈ Finset.univ.filter (· ∈ H),
            stationaryDist k x * k x y * meanEscapeTime k H y := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [applyGenerator_meanEscapeTime_of_notMem k H (Finset.mem_filter.mp hx).2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  linarith

/-- Mean first-passage time `meanEscapeTime k ({z}ᶜ) x` to hit state `z` starting from `x`. -/
noncomputable def meanFirstPassageTime (k : K → K → ℝ) (x z : K) : ℝ := meanEscapeTime k ({z}ᶜ) x

/-- Unapplied definitional expansion of `meanFirstPassageTime`. -/
theorem meanFirstPassageTime_def (k : K → K → ℝ) :
    meanFirstPassageTime k = fun x z : K ↦ meanEscapeTime k ({z}ᶜ) x := by rfl

/-- Pointwise evaluation formula for `meanFirstPassageTime`. -/
@[grind =] theorem meanFirstPassageTime_apply (k : K → K → ℝ) (x z : K) :
    meanFirstPassageTime k x z = meanEscapeTime k ({z}ᶜ) x := by rfl

/-- Nonnegativity of mean first-passage times. -/
theorem meanFirstPassageTime_nonneg (k : K → K → ℝ) (x z : K) :
    0 ≤ meanFirstPassageTime k x z :=
  meanEscapeTime_nonneg k ({z}ᶜ) x

/-- Identity `meanFirstPassageTime k x z = stoppedAccumulation k ({z}ᶜ) (fun _ ↦ 1) x`. -/
theorem meanFirstPassageTime_eq_stoppedAccumulation_one (k : K → K → ℝ) (x z : K) :
    meanFirstPassageTime k x z = stoppedAccumulation k ({z}ᶜ) (fun _ ↦ 1) x :=
  meanEscapeTime_eq_stoppedAccumulation_one k ({z}ᶜ) x

/-- Zero diagonal property of mean first-passage times: `meanFirstPassageTime k z z = 0`. -/
@[simp, grind =] theorem meanFirstPassageTime_self (k : K → K → ℝ) (z : K) :
    meanFirstPassageTime k z z = 0 := meanEscapeTime_of_notMem k (by simp)

/-- Off-diagonal Poisson equation `applyGenerator k (fun u ↦ meanFirstPassageTime k u z) x + 1 = 0`
for `x ≠ z` under irreducible jump rates. -/
theorem applyGenerator_meanFirstPassageTime_add_one_of_ne {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {x z : K} (hxz : x ≠ z) :
    applyGenerator k (fun u ↦ meanFirstPassageTime k u z) x + 1 = 0 :=
  applyGenerator_meanEscapeTime_add_one_of_mem hk ⟨z, by simp⟩ (by simpa using hxz)

/-- Explicit transition-rate sum form of the off-diagonal first-passage Poisson equation. -/
theorem sum_rate_meanFirstPassageTime_sub_add_one_of_ne {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {x z : K} (hxz : x ≠ z) :
    (∑ y : K, k x y * (meanFirstPassageTime k y z - meanFirstPassageTime k x z)) + 1 = 0 := by
  simpa [applyGenerator_apply] using applyGenerator_meanFirstPassageTime_add_one_of_ne hk hxz

/-- Unique characterization of `x ↦ meanFirstPassageTime k x z` by `u z = 0` and
`applyGenerator k u x + 1 = 0` for all `x ≠ z`. -/
theorem eq_meanFirstPassageTime_iff {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (z : K) (u : K → ℝ) :
    (u z = 0 ∧ ∀ x : K, x ≠ z → applyGenerator k u x + 1 = 0) ↔
      u = fun x ↦ meanFirstPassageTime k x z := by
  have hdef : (fun x ↦ meanFirstPassageTime k x z) = meanEscapeTime k ({z}ᶜ) := by ext x; rfl
  rw [hdef, ← eq_meanEscapeTime_iff hk (H := ({z}ᶜ : Set K)) ⟨z, by simp⟩ u]
  refine ⟨fun ⟨huz, hne⟩ ↦ ⟨fun x hx ↦ hne x (by simpa using hx), fun x hx ↦ ?_⟩,
    fun ⟨hmem, hnot⟩ ↦ ⟨hnot z (by simp), fun x hxz ↦ hmem x (by simpa using hxz)⟩⟩
  have hxz : x = z := by simpa using hx
  rw [hxz, huz]

/-- Return-rate identity `stationaryDist k z * ∑ x, k z x * meanFirstPassageTime k x z =
1 - stationaryDist k z` obtained by specializing the escape-time sum rule to `H = {z}ᶜ`. -/
theorem stationaryDist_mul_sum_rate_meanFirstPassageTime [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (z : K) :
    stationaryDist k z * ∑ x : K, k z x * meanFirstPassageTime k x z =
      1 - stationaryDist k z := by
  classical
  have hrule := sum_rule_meanEscapeTime hk (H := ({z}ᶜ : Set K)) ⟨z, by simp⟩
  have hout_set : Finset.univ.filter (fun x : K ↦ x ∉ ({z}ᶜ : Set K)) = {z} := by ext x; simp
  have hin_set : Finset.univ.filter (fun x : K ↦ x ∈ ({z}ᶜ : Set K)) = Finset.univ.erase z := by
    ext x; simp
  rw [hout_set, hin_set, Finset.sum_singleton] at hrule
  have hlhs : ∑ y ∈ Finset.univ.erase z, stationaryDist k z * k z y * meanEscapeTime k ({z}ᶜ) y =
      stationaryDist k z * ∑ x : K, k z x * meanFirstPassageTime k x z := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ z),
      meanFirstPassageTime_self, mul_zero, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [meanFirstPassageTime_apply, mul_assoc]
  have hrhs : ∑ x ∈ Finset.univ.erase z, stationaryDist k x = 1 - stationaryDist k z := by
    have htot := sum_stationaryDist_eq_one hk
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at htot; linarith
  linarith

/-- Normalized Dirac observable `greenDirac k z x = δ_{x, z} / stationaryDist k z`. -/
noncomputable def greenDirac [Nonempty K] [DecidableEq K] (k : K → K → ℝ) (z x : K) : ℝ :=
  if x = z then 1 / stationaryDist k z else 0

/-- Unapplied definitional expansion of `greenDirac`. -/
theorem greenDirac_def [Nonempty K] [DecidableEq K] (k : K → K → ℝ) (z : K) :
    greenDirac k z = fun x : K ↦ if x = z then 1 / stationaryDist k z else 0 := by rfl

/-- Pointwise evaluation formula for `greenDirac`. -/
@[simp, grind =] theorem greenDirac_apply [Nonempty K] [DecidableEq K] (k : K → K → ℝ) (z x : K) :
    greenDirac k z x = if x = z then 1 / stationaryDist k z else 0 := by rfl

/-- Diagonal evaluation `greenDirac k z z = 1 / stationaryDist k z`. -/
theorem greenDirac_self [Nonempty K] [DecidableEq K] (k : K → K → ℝ) (z : K) :
    greenDirac k z z = 1 / stationaryDist k z := by simp

/-- Off-diagonal vanishing `greenDirac k z x = 0` for `x ≠ z`. -/
theorem greenDirac_of_ne [Nonempty K] [DecidableEq K] (k : K → K → ℝ) {z x : K} (hxz : x ≠ z) :
    greenDirac k z x = 0 := by simp [hxz]

/-- Unit stationary expectation `stationaryMean k (greenDirac k z) = 1` for irreducible jump
rates. -/
theorem stationaryMean_greenDirac [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (z : K) :
    stationaryMean k (greenDirac k z) = 1 := by
  rw [stationaryMean_apply]
  have hsum : ∑ x : K, greenDirac k z x * stationaryDist k x =
      ∑ x : K, if x = z then (1 / stationaryDist k z) * stationaryDist k x else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by by_cases hxz : x = z <;> simp [hxz]
  rw [hsum, Finset.sum_ite_eq' Finset.univ z]
  have hne : stationaryDist k z ≠ 0 := stationaryDist_ne_zero hk z
  simp only [Finset.mem_univ, ↓reduceIte]; field_simp [hne]

/-- Reproducing-kernel expansion `∑ z, stationaryDist k z * f z * greenDirac k z x = f x` of any
observable `f` in the `greenDirac` basis. -/
theorem sum_stationaryDist_mul_greenDirac [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (f : K → ℝ) (x : K) :
    ∑ z : K, stationaryDist k z * f z * greenDirac k z x = f x := by
  have hsum : ∑ z : K, stationaryDist k z * f z * greenDirac k z x =
      ∑ z : K, if z = x then stationaryDist k z * f z * (1 / stationaryDist k z) else 0 :=
    Finset.sum_congr rfl fun z _ ↦ by
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [Ne.symm hzx, hzx]
  rw [hsum, Finset.sum_ite_eq' Finset.univ x]
  have hne : stationaryDist k x ≠ 0 := stationaryDist_ne_zero hk x
  simp only [Finset.mem_univ, ↓reduceIte]; field_simp [hne]

/-- Green's function identity for mean first-passage times: for all `x, z : K`,
`applyGenerator k (fun u ↦ meanFirstPassageTime k u z) x =
greenDirac k z x - stationaryMean k (greenDirac k z)`. -/
theorem applyGenerator_meanFirstPassageTime_eq_greenDirac_sub [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (z x : K) :
    applyGenerator k (fun u ↦ meanFirstPassageTime k u z) x =
      greenDirac k z x - stationaryMean k (greenDirac k z) := by
  rw [stationaryMean_greenDirac hk z]
  by_cases hxz : x = z
  · subst hxz
    rw [applyGenerator_apply, greenDirac_self]
    have hdiag : ∑ y : K, k x y * (meanFirstPassageTime k y x - meanFirstPassageTime k x x) =
        ∑ y : K, k x y * meanFirstPassageTime k y x :=
      Finset.sum_congr rfl fun y _ ↦ by rw [meanFirstPassageTime_self, sub_zero]
    rw [hdiag]
    have hret := stationaryDist_mul_sum_rate_meanFirstPassageTime hk x
    have hpos : stationaryDist k x ≠ 0 := stationaryDist_ne_zero hk x
    apply mul_left_cancel₀ hpos
    rw [hret]; field_simp [hpos]
  · rw [greenDirac_of_ne k hxz]
    linarith [applyGenerator_meanFirstPassageTime_add_one_of_ne hk hxz]

/-- Action of `applyGenerator k` on the negative stationary-weighted first-passage superposition
`u ↦ -∑ z, stationaryDist k z * f z * meanFirstPassageTime k u z`, yielding
`stationaryMean k f - f x` for every `f : K → ℝ`. -/
theorem applyGenerator_neg_sum_stationaryDist_mul_meanFirstPassageTime [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (f : K → ℝ) (x : K) :
    applyGenerator k (fun u ↦ -∑ z : K, stationaryDist k z * f z * meanFirstPassageTime k u z) x =
      stationaryMean k f - f x := by
  classical
  have hlin : applyGenerator k
      (fun u ↦ -∑ z : K, stationaryDist k z * f z * meanFirstPassageTime k u z) x =
        -∑ z : K, stationaryDist k z * f z *
          applyGenerator k (fun u ↦ meanFirstPassageTime k u z) x := by
    rw [applyGenerator_apply]
    have hswap : ∑ y : K, k x y *
        ((-∑ z : K, stationaryDist k z * f z * meanFirstPassageTime k y z) -
          (-∑ z : K, stationaryDist k z * f z * meanFirstPassageTime k x z)) =
        ∑ y : K, ∑ z : K, -(stationaryDist k z * f z *
          (k x y * (meanFirstPassageTime k y z - meanFirstPassageTime k x z))) :=
      Finset.sum_congr rfl fun y _ ↦ by
        rw [neg_sub_neg, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hswap, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_neg_distrib, applyGenerator_apply, Finset.mul_sum]
  rw [hlin]
  have hgreen : -∑ z : K, stationaryDist k z * f z *
        applyGenerator k (fun u ↦ meanFirstPassageTime k u z) x =
      (∑ z : K, f z * stationaryDist k z) -
        ∑ z : K, stationaryDist k z * f z * greenDirac k z x := by
    have hstep : ∑ z : K, stationaryDist k z * f z *
          applyGenerator k (fun u ↦ meanFirstPassageTime k u z) x =
        (∑ z : K, stationaryDist k z * f z * greenDirac k z x) -
          ∑ z : K, f z * stationaryDist k z := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [applyGenerator_meanFirstPassageTime_eq_greenDirac_sub hk z x,
        stationaryMean_greenDirac hk z]
      ring
    linarith
  rw [hgreen, ← stationaryMean_apply, sum_stationaryDist_mul_greenDirac hk f x]

/-- Green-function representation of any global Poisson solution up to an additive constant:
`V x = -∑ z, stationaryDist k z * f z * meanFirstPassageTime k x z + c`. -/
theorem exists_const_poisson_eq_neg_sum_meanFirstPassageTime [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f V : K → ℝ}
    (hV : IsPoissonSolution k f V) :
    ∃ c : ℝ, ∀ x : K,
      V x = -∑ z : K, stationaryDist k z * f z * meanFirstPassageTime k x z + c := by
  have hf : IsCentered k f := hV.isCentered hk
  let W : K → ℝ := fun u ↦ -∑ z : K, stationaryDist k z * f z * meanFirstPassageTime k u z
  have hW : IsPoissonSolution k f W := fun x ↦ by
    rw [applyGenerator_neg_sum_stationaryDist_mul_meanFirstPassageTime hk f x,
      hf.stationaryMean_eq_zero]
    ring
  obtain ⟨c, hc⟩ := hV.sub_eq_const hk hW
  exact ⟨c, fun x ↦ by linarith [hc x]⟩

/-- Centered Green-function formula for `quasipotential k f` with explicit additive constant fixing
zero stationary mean. -/
theorem quasipotential_eq_neg_sum_meanFirstPassageTime_add_const [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) (x : K) :
    quasipotential k f x =
      -∑ z : K, stationaryDist k z * f z * meanFirstPassageTime k x z +
        ∑ z : K, stationaryDist k z * f z *
          stationaryMean k (fun u ↦ meanFirstPassageTime k u z) := by
  let W : K → ℝ := fun u ↦ -∑ z : K, stationaryDist k z * f z * meanFirstPassageTime k u z
  let C₀ : ℝ := ∑ z : K, stationaryDist k z * f z *
    stationaryMean k (fun u ↦ meanFirstPassageTime k u z)
  have hW_pois : IsPoissonSolution k f (fun u ↦ W u + C₀) :=
    IsPoissonSolution.add_const (fun u ↦ by
      rw [applyGenerator_neg_sum_stationaryDist_mul_meanFirstPassageTime hk f u,
        hf.stationaryMean_eq_zero]; ring) C₀
  have hW_mean : stationaryMean k W = -C₀ := by
    rw [stationaryMean_apply]
    have hswap : ∑ u : K, W u * stationaryDist k u =
        -∑ z : K, stationaryDist k z * f z *
          (∑ u : K, meanFirstPassageTime k u z * stationaryDist k u) := by
      simp only [W, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    simpa [C₀, stationaryMean_apply] using hswap
  have hWC_cent : IsCentered k (fun u ↦ W u + C₀) := by
    change IsCentered k (W + fun _ ↦ C₀)
    rw [isCentered_iff, stationaryMean_add, hW_mean, stationaryMean_const hk C₀, neg_add_cancel]
  exact (congr_fun ((eq_quasipotential_iff hk hf).mpr ⟨hW_pois, hWC_cent⟩) x).symm

/-- Pairwise potential-difference identity in terms of mean first-passage times for any solution
`V` of `IsPoissonSolution k f V`. -/
theorem IsPoissonSolution.sub_eq_sum_meanFirstPassageTime [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f V : K → ℝ}
    (hV : IsPoissonSolution k f V) (x y : K) :
    V x - V y =
      ∑ z : K, stationaryDist k z * f z *
        (meanFirstPassageTime k y z - meanFirstPassageTime k x z) := by
  obtain ⟨c, hc⟩ := exists_const_poisson_eq_neg_sum_meanFirstPassageTime hk hV
  rw [hc x, hc y]
  have hsub : (-∑ z : K, stationaryDist k z * f z * meanFirstPassageTime k x z + c) -
      (-∑ z : K, stationaryDist k z * f z * meanFirstPassageTime k y z + c) =
      (∑ z : K, stationaryDist k z * f z * meanFirstPassageTime k y z) -
        ∑ z : K, stationaryDist k z * f z * meanFirstPassageTime k x z := by ring
  rw [hsub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ by ring

/-- Pairwise difference identity for `quasipotential k f` in terms of mean first-passage times. -/
theorem quasipotential_sub_eq_sum_meanFirstPassageTime [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f)
    (x y : K) :
    quasipotential k f x - quasipotential k f y =
      ∑ z : K, stationaryDist k z * f z *
        (meanFirstPassageTime k y z - meanFirstPassageTime k x z) :=
  (isPoissonSolution_quasipotential hk hf).sub_eq_sum_meanFirstPassageTime hk x y

end FirstPassageAndGreen

/-! ### 3. Unification with graphical two-tree formulas, Drazin inverse, and bounds -/

section HeadlineUnification

variable {K : Type*} [Fintype K]

/-- Spanning two-tree forest unification for the centered quasipotential: for irreducible jump
rates and centered `f`, `quasipotential k f` equals `graphicalQuasipotential k f`. -/
theorem quasipotential_eq_graphicalQuasipotential [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) :
    quasipotential k f = graphicalQuasipotential k f :=
  (eq_graphicalQuasipotential_iff hk hf (quasipotential k f)).mp
    ⟨isPoissonSolution_iff_applyGenerator_add_eq_zero.mp (isPoissonSolution_quasipotential hk hf),
      isCentered_quasipotential hk hf⟩

/-- Explicit spanning two-tree forest ratio formula for `quasipotential k f x` when `f` is
centered. -/
theorem quasipotential_eq_sum_twoTreeRootedWeight_div [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) (x : K) :
    quasipotential k f x =
      ∑ y : K, (twoTreeRootedWeight k x y / totalTreeWeight k) * f y := by
  rw [quasipotential_eq_graphicalQuasipotential hk hf, graphicalQuasipotential_apply]

/-- Spanning two-tree forest unification for mean first-passage times: for irreducible jump rates,
`meanFirstPassageTime k x z` equals `graphicalFirstPassageTime k x z`. -/
theorem meanFirstPassageTime_eq_graphicalFirstPassageTime {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (x z : K) :
    meanFirstPassageTime k x z = graphicalFirstPassageTime k x z :=
  congr_fun ((eq_graphicalFirstPassageTime_iff hk z (fun u ↦ meanFirstPassageTime k u z)).mp
    ⟨meanFirstPassageTime_self k z,
      fun _ huz ↦ applyGenerator_meanFirstPassageTime_add_one_of_ne hk huz⟩) x

/-- Unapplied identity `meanFirstPassageTime k = graphicalFirstPassageTime k`. -/
theorem meanFirstPassageTime_eq_fun_graphicalFirstPassageTime {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    meanFirstPassageTime k = graphicalFirstPassageTime k := by
  ext x z; exact meanFirstPassageTime_eq_graphicalFirstPassageTime hk x z

/-- Explicit spanning two-tree ratio formula for `meanFirstPassageTime k x z` when `x ≠ z`. -/
theorem meanFirstPassageTime_eq_twoTreeSeparatedWeight_div_of_ne {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {x z : K} (hxz : x ≠ z) :
    meanFirstPassageTime k x z = twoTreeSeparatedWeight k x z / vertexTreeWeight k z := by
  rw [meanFirstPassageTime_eq_graphicalFirstPassageTime hk, graphicalFirstPassageTime_of_ne k hxz]

/-- All-pair spanning two-tree ratio formula for `meanFirstPassageTime k x z`. -/
theorem meanFirstPassageTime_eq_twoTreeSeparatedWeight_div {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (x z : K) :
    meanFirstPassageTime k x z = twoTreeSeparatedWeight k x z / vertexTreeWeight k z := by
  rw [meanFirstPassageTime_eq_graphicalFirstPassageTime hk, graphicalFirstPassageTime_eq_div]

/-- Strict positivity of `meanFirstPassageTime k x z` for distinct states `x ≠ z`. -/
theorem meanFirstPassageTime_pos_of_ne {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {x z : K} (hxz : x ≠ z) :
    0 < meanFirstPassageTime k x z := by
  rw [meanFirstPassageTime_eq_graphicalFirstPassageTime hk]
  exact graphicalFirstPassageTime_pos_of_ne hk hxz

/-- Kemeny constant identity on `meanFirstPassageTime`: the stationary-weighted sum
`∑ y, stationaryDist k y * meanFirstPassageTime k x y` equals
`totalTwoTreeWeight k / totalTreeWeight k`, independent of the initial state `x`. -/
theorem sum_stationaryDist_mul_meanFirstPassageTime [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (x : K) :
    ∑ y : K, stationaryDist k y * meanFirstPassageTime k x y =
      totalTwoTreeWeight k / totalTreeWeight k := by
  simp_rw [meanFirstPassageTime_eq_graphicalFirstPassageTime hk]
  exact sum_stationaryDist_mul_graphicalFirstPassageTime hk x

/-- Initial-state invariance of the stationary-averaged mean first-passage time. -/
theorem sum_stationaryDist_mul_meanFirstPassageTime_eq [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (x y : K) :
    ∑ z : K, stationaryDist k z * meanFirstPassageTime k x z =
      ∑ z : K, stationaryDist k z * meanFirstPassageTime k y z := by
  rw [sum_stationaryDist_mul_meanFirstPassageTime hk x,
    sum_stationaryDist_mul_meanFirstPassageTime hk y]

/-- Drazin/group-inverse representation of the centered quasipotential:
`quasipotential k f = -(drazinInverse (backwardGenerator k) *ᵥ f)`. -/
theorem quasipotential_eq_neg_drazinInverse_mulVec [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) :
    quasipotential k f = -(drazinInverse (backwardGenerator k) *ᵥ f) := by
  rw [quasipotential_eq_graphicalQuasipotential hk hf,
    neg_drazinInverse_backwardGenerator_mulVec_eq_graphicalQuasipotential hk hf]

/-- Group-inverse matrix formula `Matrix.of (meanFirstPassageTime k) =
groupInverseFirstPassageMatrix k`. -/
theorem meanFirstPassageTime_eq_groupInverseFirstPassageMatrix [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) :
    Matrix.of (meanFirstPassageTime k) = groupInverseFirstPassageMatrix k := by
  ext x z
  rw [Matrix.of_apply, meanFirstPassageTime_eq_graphicalFirstPassageTime hk,
    groupInverseFirstPassageMatrix_apply_eq_graphicalFirstPassageTime hk]

/-- Entrywise group-inverse formula for `meanFirstPassageTime k x z`. -/
theorem meanFirstPassageTime_eq_groupInverseFirstPassageMatrix_apply [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (x z : K) :
    meanFirstPassageTime k x z =
      (drazinInverse (backwardGenerator k) x z - drazinInverse (backwardGenerator k) z z) /
        stationaryDist k z := by
  rw [← Matrix.of_apply (meanFirstPassageTime k) x z,
    meanFirstPassageTime_eq_groupInverseFirstPassageMatrix hk,
    groupInverseFirstPassageMatrix_apply]

/-- Sharp total two-tree weight supremum bound directly on `quasipotential k f`. -/
theorem abs_quasipotential_le_totalTwoTreeWeight_div [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) (x : K) :
    |quasipotential k f x| ≤ (totalTwoTreeWeight k / totalTreeWeight k) * supNorm f :=
  quasipotential_eq_graphicalQuasipotential hk hf ▸
    abs_graphicalQuasipotential_le_totalTwoTreeWeight_div k f x

/-- Sharp two-tree forest count supremum bound directly on `quasipotential k f`. -/
theorem abs_quasipotential_le_twoTreeForestCount_mul_pow_div [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) (x : K) :
    |quasipotential k f x| ≤
      ((twoTreeForestCount k : ℝ) * maxRateNorm k ^ (Fintype.card K - 2) /
        totalTreeWeight k) * supNorm f :=
  quasipotential_eq_graphicalQuasipotential hk hf ▸
    abs_graphicalQuasipotential_le_twoTreeForestCount_mul_pow_div k f x

/-- Sharp Cayley two-tree prefactor supremum bound directly on `quasipotential k f`. -/
theorem abs_quasipotential_le_cayley_mul_pow_div [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) (x : K) :
    |quasipotential k f x| ≤
      (((Fintype.card K - 1 : ℕ) * Fintype.card K ^ (Fintype.card K - 2) : ℝ) *
        maxRateNorm k ^ (Fintype.card K - 2) / totalTreeWeight k) * supNorm f :=
  quasipotential_eq_graphicalQuasipotential hk hf ▸
    abs_graphicalQuasipotential_le_cayley_mul_pow_div k f x

/-- Literal vertex-count supremum bound on `quasipotential k f` when `Fintype.card K ≤ 2`. -/
theorem abs_quasipotential_le_literal_of_card_le_two [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (hK : Fintype.card K ≤ 2) {f : K → ℝ}
    (hf : IsCentered k f) (x : K) :
    |quasipotential k f x| ≤
      ((Fintype.card K : ℝ) * maxRateNorm k ^ (Fintype.card K - 2) /
        totalTreeWeight k) * supNorm f :=
  quasipotential_eq_graphicalQuasipotential hk hf ▸
    abs_graphicalQuasipotential_le_literal_of_card_le_two k hK f x

/-- Four-state complete-graph counterexample directly on `quasipotential`, showing that the literal
`|K|` prefactor bound `(3 / 16)` is strictly smaller than
`|quasipotential (unitCompleteRates (Fin 4)) counterexampleSourceFin4 0|` (`3 / 4`). -/
theorem counterexample_quasipotential_th5_fin4 :
    ((Fintype.card (Fin 4) : ℝ) *
      maxRateNorm (unitCompleteRates (Fin 4)) ^ (Fintype.card (Fin 4) - 2) /
      totalTreeWeight (unitCompleteRates (Fin 4))) *
        supNorm counterexampleSourceFin4 <
      |quasipotential (unitCompleteRates (Fin 4)) counterexampleSourceFin4 0| := by
  rw [quasipotential_eq_graphicalQuasipotential isIrreducibleJumpRates_unitCompleteRates
    isCentered_counterexampleSourceFin4, graphicalQuasipotential_counterexampleFin4]
  exact counterexample_literal_th5_fin4

/-- Intended-domain witness on the non-reversible 3-state biased cycle jump rates verifying joint
satisfiability of irreducibility, non-reversibility, centered quasipotential solvability, positive
off-diagonal mean first-passage time, graphical unification, and Drazin-inverse representation. -/
theorem quasipotentialAndFirstPassage_witness_biasedCycleRatesFin3 :
    IsIrreducibleJumpRates biasedCycleRatesFin3 ∧
      ¬ ProbabilityTheory.IsReversibleMeasure (backwardGenerator biasedCycleRatesFin3)
          (stationaryDist biasedCycleRatesFin3) ∧
      IsCentered biasedCycleRatesFin3 (![1, -1, 0] : Fin 3 → ℝ) ∧
      IsPoissonSolution biasedCycleRatesFin3 (![1, -1, 0] : Fin 3 → ℝ)
        (quasipotential biasedCycleRatesFin3 (![1, -1, 0] : Fin 3 → ℝ)) ∧
      0 < meanFirstPassageTime biasedCycleRatesFin3 0 1 ∧
      quasipotential biasedCycleRatesFin3 (![1, -1, 0] : Fin 3 → ℝ) =
        graphicalQuasipotential biasedCycleRatesFin3 (![1, -1, 0] : Fin 3 → ℝ) ∧
      Matrix.of (meanFirstPassageTime biasedCycleRatesFin3) =
        groupInverseFirstPassageMatrix biasedCycleRatesFin3 := by
  have hk := isIrreducibleJumpRates_biasedCycleRatesFin3
  have hf : IsCentered biasedCycleRatesFin3 (![1, -1, 0] : Fin 3 → ℝ) := by
    rw [isCentered_iff, stationaryMean_apply, stationaryDist_biasedCycleRatesFin3,
      Fin.sum_univ_three]
    norm_num
  exact ⟨hk, not_isReversibleMeasure_biasedCycleRatesFin3, hf,
    isPoissonSolution_quasipotential hk hf, meanFirstPassageTime_pos_of_ne hk (by decide),
    quasipotential_eq_graphicalQuasipotential hk hf,
    meanFirstPassageTime_eq_groupInverseFirstPassageMatrix hk⟩

end HeadlineUnification

end Papers.arxiv_2310_19219
