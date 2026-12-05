module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alves, Jean Lelis, Diego Marques,
   Pavel Trojovský, "On the Exceptional Set of Transcendental Entire Functions in Several
   Variables", arXiv:2306.03281 (v1), https://arxiv.org/abs/2306.03281v1, DOI:
   https://doi.org/10.1017/S0004972723001041. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Algebraic.Defs

import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Polydiscs, Power Series over Subsets of $\mathbb{C}$, and Exceptional Sets (`arXiv:2306.03281v1`)

Shared definitions and domain infrastructure for the multivariate exceptional-set problem of
Alves--Lelis--Marques--Trojovský (`main.tex`): open polydiscs in
$\mathbb{C}^m$ with extended-real polyradii, algebraic and transcendental holomorphic/entire
functions of several complex variables, multivariate power series $\mathbb{K}[[z_1,\dots,z_m]]$
with coefficients in $K \subseteq \mathbb{C}$, exceptional sets $S_f$, and countability,
conjugation, uncountability, and density utilities.

## Main declarations

* `Papers.arxiv_2306_03281.polydisc`, `Papers.arxiv_2306_03281.polydisc_def`,
  `Papers.arxiv_2306_03281.mem_polydisc_iff`, `Papers.arxiv_2306_03281.polydisc_top`,
  `Papers.arxiv_2306_03281.isOpen_polydisc`,
  `Papers.arxiv_2306_03281.isCompleteReinhardt_polydisc`,
  `Papers.arxiv_2306_03281.zero_mem_polydisc_iff`: open polydiscs with extended-real polyradii.
* `Papers.arxiv_2306_03281.SatisfiesAlgebraicRelationOn`,
  `Papers.arxiv_2306_03281.satisfiesAlgebraicRelationOn_def`,
  `Papers.arxiv_2306_03281.satisfiesAlgebraicRelationOn_iff`,
  `Papers.arxiv_2306_03281.SatisfiesAlgebraicRelationOn.mono`,
  `Papers.arxiv_2306_03281.IsAlgebraicOn`, `Papers.arxiv_2306_03281.isAlgebraicOn_def`,
  `Papers.arxiv_2306_03281.isAlgebraicOn_iff`,
  `Papers.arxiv_2306_03281.IsAlgebraicOn.differentiableOn`,
  `Papers.arxiv_2306_03281.IsAlgebraicEntire`,
  `Papers.arxiv_2306_03281.isAlgebraicEntire_def`,
  `Papers.arxiv_2306_03281.isAlgebraicEntire_iff`,
  `Papers.arxiv_2306_03281.IsAlgebraicEntire.differentiable`,
  `Papers.arxiv_2306_03281.IsTranscendentalOn`,
  `Papers.arxiv_2306_03281.isTranscendentalOn_def`,
  `Papers.arxiv_2306_03281.isTranscendentalOn_iff`,
  `Papers.arxiv_2306_03281.IsTranscendentalOn.differentiableOn`,
  `Papers.arxiv_2306_03281.IsTranscendentalEntire`,
  `Papers.arxiv_2306_03281.isTranscendentalEntire_def`,
  `Papers.arxiv_2306_03281.isTranscendentalEntire_iff`,
  `Papers.arxiv_2306_03281.IsTranscendentalEntire.differentiable`,
  `Papers.arxiv_2306_03281.isAlgebraicOn_univ_iff`,
  `Papers.arxiv_2306_03281.isTranscendentalOn_univ_iff`,
  `Papers.arxiv_2306_03281.IsTranscendentalEntire.exists_ne_mvPolynomial_eval`,
  `Papers.arxiv_2306_03281.IsTranscendentalEntire.ne_mvPolynomial_eval`: algebraic and
  transcendental functions on subsets of $\mathbb{C}^m$ and on $\mathbb{C}^m$.
* `Papers.arxiv_2306_03281.HasPowerSeriesOnPolydiscIn`,
  `Papers.arxiv_2306_03281.hasPowerSeriesOnPolydiscIn_def`,
  `Papers.arxiv_2306_03281.hasPowerSeriesOnPolydiscIn_iff`,
  `Papers.arxiv_2306_03281.HasPowerSeriesCoeffIn`,
  `Papers.arxiv_2306_03281.hasPowerSeriesCoeffIn_def`,
  `Papers.arxiv_2306_03281.hasPowerSeriesCoeffIn_iff`,
  `Papers.arxiv_2306_03281.hasPowerSeriesOnPolydiscIn_top_iff`,
  `Papers.arxiv_2306_03281.HasPowerSeriesOnPolydiscIn.differentiableOn`,
  `Papers.arxiv_2306_03281.HasPowerSeriesCoeffIn.mono`,
  `Papers.arxiv_2306_03281.HasPowerSeriesCoeffIn.differentiable`,
  `Papers.arxiv_2306_03281.HasPowerSeriesCoeffIn.coeff_eq_holomorphicTaylorCoeff`,
  `Papers.arxiv_2306_03281.hasPowerSeriesCoeffIn_iff_differentiable_holomorphicTaylorCoeff`,
  `Papers.arxiv_2306_03281.HasPowerSeriesCoeffIn.apply_zero_mem`,
  `Papers.arxiv_2306_03281.hasPowerSeriesCoeffIn_one_comp_iff`,
  `Papers.arxiv_2306_03281.hasPowerSeriesCoeffIn_one_iff`,
  `Papers.arxiv_2306_03281.hasPowerSeriesCoeffIn_rat_iff`: multivariate power series
  $\mathbb{K}[[z_1,\dots,z_m]]$, polydisc and entire convergence, Taylor-coefficient uniqueness,
  1D bridge, and rational coefficient equivalence.
* `Papers.arxiv_2306_03281.exceptionalSetOn`,
  `Papers.arxiv_2306_03281.exceptionalSetOn_def`,
  `Papers.arxiv_2306_03281.mem_exceptionalSetOn_iff`,
  `Papers.arxiv_2306_03281.exceptionalSet`, `Papers.arxiv_2306_03281.exceptionalSet_def`,
  `Papers.arxiv_2306_03281.mem_exceptionalSet_iff`,
  `Papers.arxiv_2306_03281.exceptionalSetOn_univ`,
  `Papers.arxiv_2306_03281.exceptionalSetOn_eq_inter`: exceptional sets $S_f$.
* `Papers.arxiv_2306_03281.uncountable_of_injective_boolSeq`,
  `Papers.arxiv_2306_03281.isAlgebraic_starRingEnd_iff`,
  `Papers.arxiv_2306_03281.isAlgebraic_star_iff`,
  `Papers.arxiv_2306_03281.isAlgebraic_star_fun_iff`,
  `Papers.arxiv_2306_03281.countable_isAlgebraic_complex`,
  `Papers.arxiv_2306_03281.countable_isAlgebraic_fin_complex`,
  `Papers.arxiv_2306_03281.dense_ratMul_add_I_mul_rat`,
  `Papers.arxiv_2306_03281.dense_rat_complex`,
  `Papers.arxiv_2306_03281.isAlgebraic_rat_add_I_mul_rat`,
  `Papers.arxiv_2306_03281.dense_isAlgebraic_complex`: uncountability, conjugation invariance,
  countability of $\overline{\mathbb{Q}}$ and $\overline{\mathbb{Q}}^m$, and density of
  $\mathbb{Q}^* + i\mathbb{Q}$, $\mathbb{Q} + i\mathbb{Q}$, and $\overline{\mathbb{Q}}$ in
  $\mathbb{C}$.

## Source correspondence

In `main.tex`:

* Lines 139--141, 171--174: `Papers.arxiv_2306_03281.exceptionalSetOn`,
  `Papers.arxiv_2306_03281.exceptionalSet`.
* Lines 161--170: `Papers.arxiv_2306_03281.polydisc`,
  `Papers.arxiv_2306_03281.SatisfiesAlgebraicRelationOn`,
  `Papers.arxiv_2306_03281.IsAlgebraicOn`, `Papers.arxiv_2306_03281.IsAlgebraicEntire`,
  `Papers.arxiv_2306_03281.IsTranscendentalOn`,
  `Papers.arxiv_2306_03281.IsTranscendentalEntire`,
  `Papers.arxiv_2306_03281.HasPowerSeriesOnPolydiscIn`,
  `Papers.arxiv_2306_03281.HasPowerSeriesCoeffIn`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_03281

open Filter Metric Set Topology

/-! ### Open Polydiscs with Extended-Real Polyradii -/

/-- The open polydisc $\{z \in \mathbb{C}^m \mid \forall i,\, \|z_i\| < \rho_i\}$ centered at the
origin with extended-real polyradius `ρ : Fin m → ENNReal`. -/
def polydisc {m : ℕ} (ρ : Fin m → ENNReal) : Set (Fin m → ℂ) :=
  {z | ∀ i, (‖z i‖₊ : ENNReal) < ρ i}

/-- Definitional unfolding of `Papers.arxiv_2306_03281.polydisc`. -/
theorem polydisc_def {m : ℕ} (ρ : Fin m → ENNReal) :
    polydisc ρ = {z | ∀ i, (‖z i‖₊ : ENNReal) < ρ i} := by
  rw [polydisc]

/-- Membership characterization of `Papers.arxiv_2306_03281.polydisc`. -/
@[simp, grind =]
theorem mem_polydisc_iff {m : ℕ} {ρ : Fin m → ENNReal} {z : Fin m → ℂ} :
    z ∈ polydisc ρ ↔ ∀ i, (‖z i‖₊ : ENNReal) < ρ i := by
  rw [polydisc]
  rfl

/-- The open polydisc of all-infinite polyradius `(⊤ : Fin m → ENNReal)` is `Set.univ`. -/
@[simp, grind =]
theorem polydisc_top {m : ℕ} : polydisc (⊤ : Fin m → ENNReal) = Set.univ := by
  ext z
  simp [ENNReal.coe_lt_top]

/-- Every open polydisc `polydisc ρ` is open in `Fin m → ℂ`. -/
theorem isOpen_polydisc {m : ℕ} (ρ : Fin m → ENNReal) : IsOpen (polydisc ρ) := by
  have heq : polydisc ρ = ⋂ i : Fin m, {z : Fin m → ℂ | (‖z i‖₊ : ENNReal) < ρ i} := by
    ext z
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (ENNReal.isOpenEmbedding_coe.continuous.comp (continuous_apply i).nnNorm)
      continuous_const

/-- Every open polydisc `polydisc ρ` is a complete Reinhardt set. -/
theorem isCompleteReinhardt_polydisc {m : ℕ} (ρ : Fin m → ENNReal) :
    Complex.IsCompleteReinhardt (polydisc ρ) := by
  rw [Complex.isCompleteReinhardt_iff]
  intro z w hz hw
  rw [mem_polydisc_iff] at hz ⊢
  intro i
  have hnn : (‖w i‖₊ : ENNReal) ≤ (‖z i‖₊ : ENNReal) :=
    ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (hw i))
  exact hnn.trans_lt (hz i)

/-- The origin `0 : Fin m → ℂ` belongs to `polydisc ρ` if and only if every radius `ρ i` is
strictly positive. -/
theorem zero_mem_polydisc_iff {m : ℕ} {ρ : Fin m → ENNReal} :
    (0 : Fin m → ℂ) ∈ polydisc ρ ↔ ∀ i, 0 < ρ i := by
  simp

/-! ### Algebraic and Transcendental Functions of Several Complex Variables -/

/-- A function `f : (Fin m → ℂ) → ℂ` satisfies a nontrivial algebraic relation on `Ω` over `ℂ`
if there exists a nonzero polynomial `P : MvPolynomial (Fin (m + 1)) ℂ` vanishing on
`(z_1, ..., z_m, f z)` for all `z ∈ Ω`. -/
def SatisfiesAlgebraicRelationOn {m : ℕ} (Ω : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin (m + 1)) ℂ,
    P ≠ 0 ∧ ∀ z ∈ Ω, MvPolynomial.eval (Fin.snoc z (f z)) P = 0

/-- Definitional unfolding of `Papers.arxiv_2306_03281.SatisfiesAlgebraicRelationOn`. -/
theorem satisfiesAlgebraicRelationOn_def {m : ℕ} (Ω : Set (Fin m → ℂ))
    (f : (Fin m → ℂ) → ℂ) :
    SatisfiesAlgebraicRelationOn Ω f =
      ∃ P : MvPolynomial (Fin (m + 1)) ℂ,
        P ≠ 0 ∧ ∀ z ∈ Ω, MvPolynomial.eval (Fin.snoc z (f z)) P = 0 := by
  rw [SatisfiesAlgebraicRelationOn]

/-- Equivalence characterization of `Papers.arxiv_2306_03281.SatisfiesAlgebraicRelationOn`. -/
@[simp, grind =]
theorem satisfiesAlgebraicRelationOn_iff {m : ℕ} {Ω : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℂ} :
    SatisfiesAlgebraicRelationOn Ω f ↔
      ∃ P : MvPolynomial (Fin (m + 1)) ℂ,
        P ≠ 0 ∧ ∀ z ∈ Ω, MvPolynomial.eval (Fin.snoc z (f z)) P = 0 := by
  rw [SatisfiesAlgebraicRelationOn]

/-- Algebraic relations restrict to subsets. -/
theorem SatisfiesAlgebraicRelationOn.mono {m : ℕ} {Ω₁ Ω₂ : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℂ} (h : SatisfiesAlgebraicRelationOn Ω₂ f) (hΩ : Ω₁ ⊆ Ω₂) :
    SatisfiesAlgebraicRelationOn Ω₁ f := by
  obtain ⟨P, hP, hvan⟩ := h
  exact ⟨P, hP, fun z hz ↦ hvan z (hΩ hz)⟩

/-- A function `f : (Fin m → ℂ) → ℂ` is *algebraic on `Ω`* if it is complex differentiable on `Ω`
and satisfies a nontrivial polynomial relation on `Ω`. -/
def IsAlgebraicOn {m : ℕ} (Ω : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ SatisfiesAlgebraicRelationOn Ω f

/-- Definitional unfolding of `Papers.arxiv_2306_03281.IsAlgebraicOn`. -/
theorem isAlgebraicOn_def {m : ℕ} (Ω : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ) :
    IsAlgebraicOn Ω f = (DifferentiableOn ℂ f Ω ∧ SatisfiesAlgebraicRelationOn Ω f) := by
  rw [IsAlgebraicOn]

/-- Equivalence characterization of `Papers.arxiv_2306_03281.IsAlgebraicOn`. -/
@[simp, grind =]
theorem isAlgebraicOn_iff {m : ℕ} {Ω : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ} :
    IsAlgebraicOn Ω f ↔ DifferentiableOn ℂ f Ω ∧ SatisfiesAlgebraicRelationOn Ω f := by
  rw [IsAlgebraicOn]

/-- An algebraic function on `Ω` is complex differentiable on `Ω`. -/
theorem IsAlgebraicOn.differentiableOn {m : ℕ} {Ω : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ}
    (hf : IsAlgebraicOn Ω f) : DifferentiableOn ℂ f Ω :=
  hf.1

/-- A function `f : (Fin m → ℂ) → ℂ` is *algebraic entire* if it is entire (`Differentiable ℂ f`)
and satisfies a nontrivial polynomial relation on `Set.univ`. -/
def IsAlgebraicEntire {m : ℕ} (f : (Fin m → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ SatisfiesAlgebraicRelationOn Set.univ f

/-- Definitional unfolding of `Papers.arxiv_2306_03281.IsAlgebraicEntire`. -/
theorem isAlgebraicEntire_def {m : ℕ} (f : (Fin m → ℂ) → ℂ) :
    IsAlgebraicEntire f = (Differentiable ℂ f ∧ SatisfiesAlgebraicRelationOn Set.univ f) := by
  rw [IsAlgebraicEntire]

/-- Equivalence characterization of `Papers.arxiv_2306_03281.IsAlgebraicEntire`. -/
@[simp, grind =]
theorem isAlgebraicEntire_iff {m : ℕ} {f : (Fin m → ℂ) → ℂ} :
    IsAlgebraicEntire f ↔ Differentiable ℂ f ∧ SatisfiesAlgebraicRelationOn Set.univ f := by
  rw [IsAlgebraicEntire]

/-- An algebraic entire function is entire (`Differentiable ℂ f`). -/
theorem IsAlgebraicEntire.differentiable {m : ℕ} {f : (Fin m → ℂ) → ℂ}
    (hf : IsAlgebraicEntire f) : Differentiable ℂ f :=
  hf.1

/-- A function `f : (Fin m → ℂ) → ℂ` is *transcendental on `Ω`* if it is complex differentiable on
`Ω` and satisfies no nontrivial polynomial relation on `Ω`. -/
def IsTranscendentalOn {m : ℕ} (Ω : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ ¬ SatisfiesAlgebraicRelationOn Ω f

/-- Definitional unfolding of `Papers.arxiv_2306_03281.IsTranscendentalOn`. -/
theorem isTranscendentalOn_def {m : ℕ} (Ω : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ) :
    IsTranscendentalOn Ω f = (DifferentiableOn ℂ f Ω ∧ ¬ SatisfiesAlgebraicRelationOn Ω f) := by
  rw [IsTranscendentalOn]

/-- Equivalence characterization of `Papers.arxiv_2306_03281.IsTranscendentalOn`. -/
@[simp, grind =]
theorem isTranscendentalOn_iff {m : ℕ} {Ω : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ} :
    IsTranscendentalOn Ω f ↔ DifferentiableOn ℂ f Ω ∧ ¬ SatisfiesAlgebraicRelationOn Ω f := by
  rw [IsTranscendentalOn]

/-- A transcendental function on `Ω` is complex differentiable on `Ω`. -/
theorem IsTranscendentalOn.differentiableOn {m : ℕ} {Ω : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℂ} (hf : IsTranscendentalOn Ω f) : DifferentiableOn ℂ f Ω :=
  hf.1

/-- A function `f : (Fin m → ℂ) → ℂ` is *transcendental entire* if it is entire
(`Differentiable ℂ f`) and satisfies no nontrivial polynomial relation on `Set.univ`. -/
def IsTranscendentalEntire {m : ℕ} (f : (Fin m → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ ¬ SatisfiesAlgebraicRelationOn Set.univ f

/-- Definitional unfolding of `Papers.arxiv_2306_03281.IsTranscendentalEntire`. -/
theorem isTranscendentalEntire_def {m : ℕ} (f : (Fin m → ℂ) → ℂ) :
    IsTranscendentalEntire f =
      (Differentiable ℂ f ∧ ¬ SatisfiesAlgebraicRelationOn Set.univ f) := by
  rw [IsTranscendentalEntire]

/-- Equivalence characterization of `Papers.arxiv_2306_03281.IsTranscendentalEntire`. -/
@[simp, grind =]
theorem isTranscendentalEntire_iff {m : ℕ} {f : (Fin m → ℂ) → ℂ} :
    IsTranscendentalEntire f ↔ Differentiable ℂ f ∧ ¬ SatisfiesAlgebraicRelationOn Set.univ f := by
  rw [IsTranscendentalEntire]

/-- A transcendental entire function is entire (`Differentiable ℂ f`). -/
theorem IsTranscendentalEntire.differentiable {m : ℕ} {f : (Fin m → ℂ) → ℂ}
    (hf : IsTranscendentalEntire f) : Differentiable ℂ f :=
  hf.1

/-- Algebraic functions on `Set.univ` coincide with algebraic entire functions. -/
theorem isAlgebraicOn_univ_iff {m : ℕ} {f : (Fin m → ℂ) → ℂ} :
    IsAlgebraicOn Set.univ f ↔ IsAlgebraicEntire f := by
  simp [differentiableOn_univ]

/-- Transcendental functions on `Set.univ` coincide with transcendental entire functions. -/
theorem isTranscendentalOn_univ_iff {m : ℕ} {f : (Fin m → ℂ) → ℂ} :
    IsTranscendentalOn Set.univ f ↔ IsTranscendentalEntire f := by
  simp [differentiableOn_univ]

/-- No transcendental entire function agrees at every point with the evaluation of a multivariate
polynomial `q : MvPolynomial (Fin m) ℂ`. -/
theorem IsTranscendentalEntire.exists_ne_mvPolynomial_eval {m : ℕ} {f : (Fin m → ℂ) → ℂ}
    (hf : IsTranscendentalEntire f) (q : MvPolynomial (Fin m) ℂ) :
    ∃ z : Fin m → ℂ, f z ≠ MvPolynomial.eval z q := by
  by_contra hpoly
  push Not at hpoly
  let P : MvPolynomial (Fin (m + 1)) ℂ :=
    MvPolynomial.X (Fin.last m) - MvPolynomial.rename Fin.castSucc q
  have hP0 : P ≠ 0 := by
    intro h0
    have hev0 : MvPolynomial.eval (Fin.snoc 0 0) P = 0 := by rw [h0, map_zero]
    have hev1 : MvPolynomial.eval (Fin.snoc 0 1) P = 0 := by rw [h0, map_zero]
    have hcomp0 (y : ℂ) : Fin.snoc (0 : Fin m → ℂ) y ∘ Fin.castSucc = 0 := by
      ext i
      simp [Fin.snoc_castSucc]
    have hcalc0 : MvPolynomial.eval (Fin.snoc 0 0) P = -MvPolynomial.eval 0 q := by
      simp [P, MvPolynomial.eval_rename, hcomp0, Fin.snoc_last]
    have hcalc1 : MvPolynomial.eval (Fin.snoc 0 1) P = 1 - MvPolynomial.eval 0 q := by
      simp [P, MvPolynomial.eval_rename, hcomp0, Fin.snoc_last]
    rw [hcalc0, neg_eq_zero] at hev0
    rw [hcalc1, hev0, sub_zero] at hev1
    exact one_ne_zero hev1
  refine hf.2 ⟨P, hP0, fun z _ ↦ ?_⟩
  have hcomp : Fin.snoc z (f z) ∘ Fin.castSucc = z := by
    ext i
    simp [Fin.snoc_castSucc]
  simp only [P, map_sub, MvPolynomial.eval_X, Fin.snoc_last, MvPolynomial.eval_rename]
  rw [hcomp, hpoly z, sub_self]

/-- A transcendental entire function is not equal to the evaluation of any multivariate polynomial
`q : MvPolynomial (Fin m) ℂ`. -/
theorem IsTranscendentalEntire.ne_mvPolynomial_eval {m : ℕ} {f : (Fin m → ℂ) → ℂ}
    (hf : IsTranscendentalEntire f) (q : MvPolynomial (Fin m) ℂ) :
    f ≠ fun z ↦ MvPolynomial.eval z q := by
  intro hfeq
  obtain ⟨z, hz⟩ := hf.exists_ne_mvPolynomial_eval q
  exact hz (congrFun hfeq z)

/-! ### Multivariate Power Series with Coefficients in a Subset of $\mathbb{C}$ -/

/-- A function `f : (Fin m → ℂ) → ℂ` admits a power series expansion on `polydisc ρ` (with all
`ρ i > 0`) with coefficients in `K ⊆ ℂ` if `f z = ∑' k, c k * ∏ i, z i ^ k i` unconditionally on
`polydisc ρ` for some coefficient family `c : (Fin m → ℕ) → ℂ` taking values in `K`. -/
def HasPowerSeriesOnPolydiscIn {m : ℕ} (K : Set ℂ) (ρ : Fin m → ENNReal)
    (f : (Fin m → ℂ) → ℂ) : Prop :=
  (∀ i, 0 < ρ i) ∧ ∃ c : (Fin m → ℕ) → ℂ, (∀ k, c k ∈ K) ∧
    ∀ z ∈ polydisc ρ, HasSum (fun k ↦ c k * ∏ i, z i ^ k i) (f z)

/-- Definitional unfolding of `Papers.arxiv_2306_03281.HasPowerSeriesOnPolydiscIn`. -/
theorem hasPowerSeriesOnPolydiscIn_def {m : ℕ} (K : Set ℂ) (ρ : Fin m → ENNReal)
    (f : (Fin m → ℂ) → ℂ) :
    HasPowerSeriesOnPolydiscIn K ρ f =
      ((∀ i, 0 < ρ i) ∧ ∃ c : (Fin m → ℕ) → ℂ, (∀ k, c k ∈ K) ∧
        ∀ z ∈ polydisc ρ, HasSum (fun k ↦ c k * ∏ i, z i ^ k i) (f z)) := by
  rw [HasPowerSeriesOnPolydiscIn]

/-- Equivalence characterization of `Papers.arxiv_2306_03281.HasPowerSeriesOnPolydiscIn`. -/
@[simp, grind =]
theorem hasPowerSeriesOnPolydiscIn_iff {m : ℕ} {K : Set ℂ} {ρ : Fin m → ENNReal}
    {f : (Fin m → ℂ) → ℂ} :
    HasPowerSeriesOnPolydiscIn K ρ f ↔
      (∀ i, 0 < ρ i) ∧ ∃ c : (Fin m → ℕ) → ℂ, (∀ k, c k ∈ K) ∧
        ∀ z ∈ polydisc ρ, HasSum (fun k ↦ c k * ∏ i, z i ^ k i) (f z) := by
  rw [HasPowerSeriesOnPolydiscIn]

/-- A function `f : (Fin m → ℂ) → ℂ` belongs to `K[[z_1, ..., z_m]]` as an entire power series if
`f z = ∑' k, c k * ∏ i, z i ^ k i` unconditionally for all `z : Fin m → ℂ` for some coefficient
family `c : (Fin m → ℕ) → ℂ` taking values in `K`. -/
def HasPowerSeriesCoeffIn {m : ℕ} (K : Set ℂ) (f : (Fin m → ℂ) → ℂ) : Prop :=
  ∃ c : (Fin m → ℕ) → ℂ, (∀ k, c k ∈ K) ∧
    ∀ z : Fin m → ℂ, HasSum (fun k ↦ c k * ∏ i, z i ^ k i) (f z)

/-- Definitional unfolding of `Papers.arxiv_2306_03281.HasPowerSeriesCoeffIn`. -/
theorem hasPowerSeriesCoeffIn_def {m : ℕ} (K : Set ℂ) (f : (Fin m → ℂ) → ℂ) :
    HasPowerSeriesCoeffIn K f =
      (∃ c : (Fin m → ℕ) → ℂ, (∀ k, c k ∈ K) ∧
        ∀ z : Fin m → ℂ, HasSum (fun k ↦ c k * ∏ i, z i ^ k i) (f z)) := by
  rw [HasPowerSeriesCoeffIn]

/-- Equivalence characterization of `Papers.arxiv_2306_03281.HasPowerSeriesCoeffIn`. -/
@[simp, grind =]
theorem hasPowerSeriesCoeffIn_iff {m : ℕ} {K : Set ℂ} {f : (Fin m → ℂ) → ℂ} :
    HasPowerSeriesCoeffIn K f ↔
      ∃ c : (Fin m → ℕ) → ℂ, (∀ k, c k ∈ K) ∧
        ∀ z : Fin m → ℂ, HasSum (fun k ↦ c k * ∏ i, z i ^ k i) (f z) := by
  rw [HasPowerSeriesCoeffIn]

/-- Convergence on the all-infinite polydisc `polydisc (⊤ : Fin m → ENNReal)` coincides with
entire power-series convergence `HasPowerSeriesCoeffIn`. -/
theorem hasPowerSeriesOnPolydiscIn_top_iff {m : ℕ} {K : Set ℂ} {f : (Fin m → ℂ) → ℂ} :
    HasPowerSeriesOnPolydiscIn K (⊤ : Fin m → ENNReal) f ↔ HasPowerSeriesCoeffIn K f := by
  simp

/-- Every function `f : (Fin m → ℂ) → ℂ` admitting a power series expansion on `polydisc ρ`
with coefficients in `K` is complex differentiable on `polydisc ρ`. -/
theorem HasPowerSeriesOnPolydiscIn.differentiableOn {m : ℕ} {K : Set ℂ} {ρ : Fin m → ENNReal}
    {f : (Fin m → ℂ) → ℂ} (hf : HasPowerSeriesOnPolydiscIn K ρ f) :
    DifferentiableOn ℂ f (polydisc ρ) := by
  obtain ⟨-, c, -, hc⟩ := hf
  intro z hz
  rw [mem_polydisc_iff] at hz
  choose r hzr hrρ using fun i ↦ exists_between (hz i)
  have hr_top : ∀ i, r i ≠ ⊤ := fun i ↦ (hrρ i).lt_top.ne
  have hr_pos : ∀ i, 0 < (r i).toReal := fun i ↦
    ENNReal.toReal_pos (zero_le.trans_lt (hzr i)).ne' (hr_top i)
  let w : Fin m → ℂ := fun i ↦ ((r i).toReal : ℂ)
  have hwnorm : ∀ i, ‖w i‖ = (r i).toReal := fun i ↦ by
    dsimp [w]
    rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hw_mem : w ∈ polydisc ρ := by
    rw [mem_polydisc_iff]
    intro i
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm, hwnorm i, ENNReal.ofReal_toReal (hr_top i)]
    exact hrρ i
  have hs : Summable (fun k : Fin m → ℕ ↦ (∏ i, w i ^ k i) • c k) := by
    simpa only [smul_eq_mul, mul_comm] using (hc w hw_mem).summable
  obtain ⟨M, hM⟩ :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hs.tendsto_cofinite_zero).bddAbove_range_of_cofinite
  have hw_bdd : w ∈ Complex.monomialBoundedSet c :=
    Complex.mem_monomialBoundedSet_iff.mpr ⟨M, fun k ↦ hM ⟨k, rfl⟩⟩
  let B : Set (Fin m → ℂ) := Set.univ.pi fun i ↦ Metric.ball (0 : ℂ) ‖w i‖
  have hball_conv : B ⊆ Complex.monomialConvDomain c :=
    Complex.pi_ball_subset_monomialConvDomain_of_mem_monomialBoundedSet hw_bdd
  have hball_poly : B ⊆ polydisc ρ := by
    intro x hx
    rw [mem_polydisc_iff]
    intro i
    have hxi : ‖x i‖ < (r i).toReal := by
      simpa [B, hwnorm i] using hx i (Set.mem_univ i)
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
    exact ((ENNReal.ofReal_le_ofReal hxi.le).trans_eq (ENNReal.ofReal_toReal (hr_top i))).trans_lt
      (hrρ i)
  have hzB : z ∈ B := fun i _ ↦ by
    rw [mem_ball_zero_iff, hwnorm i, ← ENNReal.ofReal_lt_ofReal_iff (hr_pos i),
      ENNReal.ofReal_toReal (hr_top i), ← coe_nnNorm, ← ENNReal.coe_nnreal_eq]
    exact hzr i
  have hBopen : IsOpen B := isOpen_set_pi Set.finite_univ fun i _ ↦ Metric.isOpen_ball
  have hg_diff :
      DifferentiableAt ℂ (fun x : Fin m → ℂ ↦ ∑' k : Fin m → ℕ, (∏ i, x i ^ k i) • c k) z :=
    (Complex.differentiableOn_tsum_monomialConvDomain c).differentiableAt
      ((Complex.isOpen_monomialConvDomain c).mem_nhds (hball_conv hzB))
  have hev : f =ᶠ[𝓝 z] fun x : Fin m → ℂ ↦ ∑' k : Fin m → ℕ, (∏ i, x i ^ k i) • c k := by
    refine Filter.eventually_of_mem (hBopen.mem_nhds hzB) fun x hx ↦ ?_
    have hsmul : HasSum (fun k : Fin m → ℕ ↦ (∏ i, x i ^ k i) • c k) (f x) := by
      simpa only [smul_eq_mul, mul_comm] using hc x (hball_poly hx)
    exact hsmul.tsum_eq.symm
  exact (hg_diff.congr_of_eventuallyEq hev).differentiableWithinAt

/-- Monotonicity of `HasPowerSeriesCoeffIn` with respect to the coefficient set `K`. -/
theorem HasPowerSeriesCoeffIn.mono {m : ℕ} {K₁ K₂ : Set ℂ} {f : (Fin m → ℂ) → ℂ}
    (hf : HasPowerSeriesCoeffIn K₁ f) (hK : K₁ ⊆ K₂) : HasPowerSeriesCoeffIn K₂ f := by
  obtain ⟨c, hcK, hc⟩ := hf
  exact ⟨c, fun k ↦ hK (hcK k), hc⟩

/-- Every function `f : (Fin m → ℂ) → ℂ` satisfying `HasPowerSeriesCoeffIn K f` is entire
(`Differentiable ℂ f`). -/
theorem HasPowerSeriesCoeffIn.differentiable {m : ℕ} {K : Set ℂ} {f : (Fin m → ℂ) → ℂ}
    (hf : HasPowerSeriesCoeffIn K f) : Differentiable ℂ f := by
  obtain ⟨c, -, hc⟩ := hf
  have hsum_eq : (fun z : Fin m → ℂ ↦ ∑' k : Fin m → ℕ, (∏ i, z i ^ k i) • c k) = f := by
    ext z
    have hsmul : HasSum (fun k : Fin m → ℕ ↦ (∏ i, z i ^ k i) • c k) (f z) := by
      simpa only [smul_eq_mul, mul_comm] using hc z
    exact hsmul.tsum_eq
  rw [← hsum_eq]
  intro z
  let w : Fin m → ℂ := fun i ↦ ((‖z i‖ + 1 : ℝ) : ℂ)
  have hs : Summable (fun k : Fin m → ℕ ↦ (∏ i, w i ^ k i) • c k) := by
    simpa only [smul_eq_mul, mul_comm] using (hc w).summable
  obtain ⟨M, hM⟩ :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hs.tendsto_cofinite_zero).bddAbove_range_of_cofinite
  have hw_bdd : w ∈ Complex.monomialBoundedSet c :=
    Complex.mem_monomialBoundedSet_iff.mpr ⟨M, fun k ↦ hM ⟨k, rfl⟩⟩
  have hball_sub :
      (Set.univ.pi fun i ↦ Metric.ball (0 : ℂ) ‖w i‖) ⊆ Complex.monomialConvDomain c :=
    Complex.pi_ball_subset_monomialConvDomain_of_mem_monomialBoundedSet hw_bdd
  have hz_conv : z ∈ Complex.monomialConvDomain c := by
    refine hball_sub fun i _ ↦ ?_
    rw [mem_ball_zero_iff]
    have hwnorm : ‖w i‖ = ‖z i‖ + 1 := by
      dsimp [w]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  exact (Complex.differentiableOn_tsum_monomialConvDomain c).differentiableAt
    ((Complex.isOpen_monomialConvDomain c).mem_nhds hz_conv)

/-- Uniqueness of entire power-series coefficients: any coefficient family representing `f` via
`HasSum` everywhere on `Fin m → ℂ` equals `Complex.holomorphicTaylorCoeff f 0`. -/
theorem HasPowerSeriesCoeffIn.coeff_eq_holomorphicTaylorCoeff {m : ℕ} {K : Set ℂ}
    {f : (Fin m → ℂ) → ℂ} (hf : HasPowerSeriesCoeffIn K f) {c : (Fin m → ℕ) → ℂ}
    (hc : ∀ z : Fin m → ℂ, HasSum (fun k ↦ c k * ∏ i, z i ^ k i) (f z)) :
    c = Complex.holomorphicTaylorCoeff f 0 := by
  have hdiff : Differentiable ℂ f := hf.differentiable
  have huniq := Complex.existsUnique_hasSum_monomial_of_isCompleteReinhardt Set.univ_nonempty
    isOpen_univ Complex.isCompleteReinhardt_univ hdiff.differentiableOn
  refine huniq.unique (fun z _ ↦ ?_) (fun z _ ↦ ?_)
  · simpa only [smul_eq_mul, mul_comm] using hc z
  · exact Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_univ
      Complex.isCompleteReinhardt_univ hdiff.differentiableOn (Set.mem_univ z)

/-- Characterization of `HasPowerSeriesCoeffIn K f`: `f` belongs to `K[[z_1, ..., z_m]]` as an
entire power series if and only if `f` is entire and all of its Taylor coefficients at `0` lie in
`K`. -/
theorem hasPowerSeriesCoeffIn_iff_differentiable_holomorphicTaylorCoeff
    {m : ℕ} {K : Set ℂ} {f : (Fin m → ℂ) → ℂ} :
    HasPowerSeriesCoeffIn K f ↔
      Differentiable ℂ f ∧ ∀ k : Fin m → ℕ, Complex.holomorphicTaylorCoeff f 0 k ∈ K := by
  constructor
  · intro hf
    refine ⟨hf.differentiable, ?_⟩
    have ⟨c, hcK, hc⟩ := hf
    rw [← hf.coeff_eq_holomorphicTaylorCoeff hc]
    exact hcK
  · rintro ⟨hdiff, hK⟩
    refine ⟨Complex.holomorphicTaylorCoeff f 0, hK, fun z ↦ ?_⟩
    simpa only [smul_eq_mul, mul_comm] using
      Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_univ
        Complex.isCompleteReinhardt_univ hdiff.differentiableOn (Set.mem_univ z)

/-- For any `f` satisfying `HasPowerSeriesCoeffIn K f`, the value `f 0` belongs to `K`. -/
theorem HasPowerSeriesCoeffIn.apply_zero_mem {m : ℕ} {K : Set ℂ} {f : (Fin m → ℂ) → ℂ}
    (hf : HasPowerSeriesCoeffIn K f) : f 0 ∈ K := by
  obtain ⟨c, hcK, hc⟩ := hf
  have hzero : ∀ k : Fin m → ℕ, k ≠ 0 → c k * ∏ i, (0 : Fin m → ℂ) i ^ k i = 0 := by
    intro k hk
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    have hprod : (∏ j : Fin m, (0 : Fin m → ℂ) j ^ k j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    rw [hprod, mul_zero]
  have hsingle : HasSum (fun k : Fin m → ℕ ↦ c k * ∏ i, (0 : Fin m → ℂ) i ^ k i) (c 0) := by
    simpa using hasSum_single (0 : Fin m → ℕ) hzero
  have heq : f 0 = c 0 := (hc 0).unique hsingle
  rw [heq]
  exact hcK 0

private lemma hasSum_finOne_iff {c : ℕ → ℂ} {z : Fin 1 → ℂ} {s : ℂ} :
    HasSum (fun k : Fin 1 → ℕ ↦ c (k 0) * ∏ i : Fin 1, z i ^ k i) s ↔
      HasSum (fun n : ℕ ↦ c n * z 0 ^ n) s := by
  have hfun : (fun k : Fin 1 → ℕ ↦ c (k 0) * ∏ i : Fin 1, z i ^ k i) =
      (fun n : ℕ ↦ c n * z 0 ^ n) ∘ Equiv.funUnique (Fin 1) ℕ := by
    ext k
    simp
  rw [hfun]
  exact (Equiv.funUnique (Fin 1) ℕ).hasSum_iff

/-- A univariate function `g : ℂ → ℂ` lifted to `Fin 1 → ℂ` via `z ↦ g (z 0)` satisfies
`HasPowerSeriesCoeffIn K` if and only if `g` admits a univariate entire power series
`∑' n, c n * z ^ n` with all `c n ∈ K`. -/
theorem hasPowerSeriesCoeffIn_one_comp_iff {K : Set ℂ} {g : ℂ → ℂ} :
    HasPowerSeriesCoeffIn (m := 1) K (fun z ↦ g (z 0)) ↔
      ∃ c : ℕ → ℂ, (∀ n, c n ∈ K) ∧ ∀ z : ℂ, HasSum (fun n : ℕ ↦ c n * z ^ n) (g z) := by
  constructor
  · rintro ⟨c, hcK, hc⟩
    refine ⟨fun n ↦ c (fun _ ↦ n), fun n ↦ hcK _, fun z ↦ ?_⟩
    have hcz : HasSum
        (fun k : Fin 1 → ℕ ↦ c (fun _ ↦ k 0) * ∏ i : Fin 1, (fun _ : Fin 1 ↦ z) i ^ k i)
        (g z) := by
      simpa only [show ∀ k : Fin 1 → ℕ, (fun _ : Fin 1 ↦ k 0) = k from
        fun k ↦ funext fun i ↦ congrArg k (Fin.fin_one_eq_zero i).symm] using hc (fun _ ↦ z)
    exact (hasSum_finOne_iff (c := fun n ↦ c (fun _ ↦ n)) (z := fun _ ↦ z) (s := g z)).mp hcz
  · rintro ⟨c, hcK, hc⟩
    refine ⟨fun k ↦ c (k 0), fun k ↦ hcK (k 0), fun z ↦ ?_⟩
    exact hasSum_finOne_iff.mpr (hc (z 0))

/-- A function `f : (Fin 1 → ℂ) → ℂ` satisfies `HasPowerSeriesCoeffIn K f` if and only if the
univariate map `z ↦ f (fun _ ↦ z)` admits an entire power series `∑' n, c n * z ^ n` with all
`c n ∈ K`. -/
theorem hasPowerSeriesCoeffIn_one_iff {K : Set ℂ} {f : (Fin 1 → ℂ) → ℂ} :
    HasPowerSeriesCoeffIn (m := 1) K f ↔
      ∃ c : ℕ → ℂ, (∀ n, c n ∈ K) ∧
        ∀ z : ℂ, HasSum (fun n : ℕ ↦ c n * z ^ n) (f fun _ ↦ z) := by
  have hf : f = fun z : Fin 1 → ℂ ↦ f (fun _ ↦ z 0) :=
    funext fun z ↦ congrArg f (funext fun i ↦ congrArg z (Fin.fin_one_eq_zero i))
  conv_lhs => rw [hf]
  exact hasPowerSeriesCoeffIn_one_comp_iff (g := fun t ↦ f fun _ ↦ t)

/-- A function `f : (Fin m → ℂ) → ℂ` satisfies `HasPowerSeriesCoeffIn (Set.range ((↑) : ℚ → ℂ)) f`
if and only if it admits a multivariate entire power series with rational coefficients. -/
theorem hasPowerSeriesCoeffIn_rat_iff {m : ℕ} {f : (Fin m → ℂ) → ℂ} :
    HasPowerSeriesCoeffIn (Set.range ((↑) : ℚ → ℂ)) f ↔
      ∃ c : (Fin m → ℕ) → ℚ,
        ∀ z : Fin m → ℂ, HasSum (fun k ↦ (c k : ℂ) * ∏ i, z i ^ k i) (f z) := by
  constructor
  · rintro ⟨c, hcK, hc⟩
    choose q hq using hcK
    refine ⟨q, fun z ↦ ?_⟩
    simpa only [hq] using hc z
  · rintro ⟨c, hc⟩
    exact ⟨fun k ↦ (c k : ℂ), fun k ↦ ⟨c k, rfl⟩, hc⟩

/-! ### Exceptional Sets $S_f$ -/

/-- The *exceptional set* of `f : (Fin m → ℂ) → ℂ` on `Ω ⊆ Fin m → ℂ`:
`{u ∈ Ω | (∀ i, IsAlgebraic ℚ (u i)) ∧ IsAlgebraic ℚ (f u)}`. -/
def exceptionalSetOn {m : ℕ} (Ω : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ) : Set (Fin m → ℂ) :=
  {u ∈ Ω | (∀ i, IsAlgebraic ℚ (u i)) ∧ IsAlgebraic ℚ (f u)}

/-- Definitional unfolding of `Papers.arxiv_2306_03281.exceptionalSetOn`. -/
theorem exceptionalSetOn_def {m : ℕ} (Ω : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ) :
    exceptionalSetOn Ω f = {u ∈ Ω | (∀ i, IsAlgebraic ℚ (u i)) ∧ IsAlgebraic ℚ (f u)} := by
  rw [exceptionalSetOn]

/-- Membership characterization of `Papers.arxiv_2306_03281.exceptionalSetOn`. -/
@[simp, grind =]
theorem mem_exceptionalSetOn_iff {m : ℕ} {Ω : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ}
    {u : Fin m → ℂ} :
    u ∈ exceptionalSetOn Ω f ↔ u ∈ Ω ∧ (∀ i, IsAlgebraic ℚ (u i)) ∧ IsAlgebraic ℚ (f u) := by
  rw [exceptionalSetOn]
  rfl

/-- The global *exceptional set* of `f : (Fin m → ℂ) → ℂ`: `exceptionalSetOn Set.univ f`. -/
def exceptionalSet {m : ℕ} (f : (Fin m → ℂ) → ℂ) : Set (Fin m → ℂ) :=
  exceptionalSetOn Set.univ f

/-- Definitional unfolding of `Papers.arxiv_2306_03281.exceptionalSet`. -/
theorem exceptionalSet_def {m : ℕ} (f : (Fin m → ℂ) → ℂ) :
    exceptionalSet f = exceptionalSetOn Set.univ f := by
  rw [exceptionalSet]

/-- Membership characterization of `Papers.arxiv_2306_03281.exceptionalSet`. -/
@[simp, grind =]
theorem mem_exceptionalSet_iff {m : ℕ} {f : (Fin m → ℂ) → ℂ} {u : Fin m → ℂ} :
    u ∈ exceptionalSet f ↔ (∀ i, IsAlgebraic ℚ (u i)) ∧ IsAlgebraic ℚ (f u) := by
  rw [exceptionalSet, mem_exceptionalSetOn_iff]
  simp

/-- `exceptionalSetOn Set.univ f` equals `exceptionalSet f`. -/
@[simp, grind =]
theorem exceptionalSetOn_univ {m : ℕ} (f : (Fin m → ℂ) → ℂ) :
    exceptionalSetOn Set.univ f = exceptionalSet f := by
  rw [exceptionalSet]

/-- The exceptional set of `f` on `Ω` is the intersection `Ω ∩ exceptionalSet f`. -/
theorem exceptionalSetOn_eq_inter {m : ℕ} (Ω : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ) :
    exceptionalSetOn Ω f = Ω ∩ exceptionalSet f := by
  ext u
  simp

/-! ### Shared Domain Utilities -/

/-- Any subset `F ⊆ T` receiving an injection from `ℕ → Bool` is uncountable. -/
theorem uncountable_of_injective_boolSeq {T : Type*} {F : Set T}
    {ι : (ℕ → Bool) → T} (hι : Function.Injective ι) (hsub : Set.range ι ⊆ F) :
    ¬ F.Countable := by
  classical
  intro hF
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.mp hF
  have hinj : Function.Injective (g ∘ ι) := fun a b hab ↦
    hι (hg (hsub ⟨a, rfl⟩) (hsub ⟨b, rfl⟩) hab)
  let d : ℕ → Bool := fun n ↦
    if hn : ∃ a : ℕ → Bool, (g ∘ ι) a = n then !(Classical.choose hn n) else false
  have hd : d ((g ∘ ι) d) = !(d ((g ∘ ι) d)) := by
    change (if hn' : ∃ a : ℕ → Bool, (g ∘ ι) a = (g ∘ ι) d then
      !(Classical.choose hn' ((g ∘ ι) d)) else false) = !(d ((g ∘ ι) d))
    split_ifs with hn'
    · rw [hinj (Classical.choose_spec hn')]
    · exact absurd ⟨d, rfl⟩ hn'
  cases hval : d ((g ∘ ι) d) <;> simp_all

/-- Complex conjugation `(starRingEnd ℂ) z` preserves algebraicity over `ℚ`. -/
theorem isAlgebraic_starRingEnd_iff {z : ℂ} :
    IsAlgebraic ℚ (starRingEnd ℂ z) ↔ IsAlgebraic ℚ z := by
  have hconj : ∀ w : ℂ, IsAlgebraic ℚ w → IsAlgebraic ℚ (starRingEnd ℂ w) := by
    rintro w ⟨p, hp, hpw⟩
    refine ⟨p, hp, ?_⟩
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) =
        (algebraMap ℚ ℂ).comp (RingHom.id ℚ) := by
      ext q
      simp
    have hmap := Polynomial.map_aeval_eq_aeval_map hcomp.symm p w
    rw [Polynomial.map_id, hpw, map_zero] at hmap
    exact hmap.symm
  exact ⟨fun hz ↦ starRingEnd_self_apply z ▸ hconj (starRingEnd ℂ z) hz, hconj z⟩

/-- Complex conjugation preserves algebraicity over `ℚ`. -/
theorem isAlgebraic_star_iff {z : ℂ} : IsAlgebraic ℚ (star z) ↔ IsAlgebraic ℚ z := by
  rw [Complex.star_def]
  exact isAlgebraic_starRingEnd_iff

/-- Coordinatewise complex conjugation preserves `∀ i, IsAlgebraic ℚ (u i)` on `Fin m → ℂ`. -/
theorem isAlgebraic_star_fun_iff {m : ℕ} {u : Fin m → ℂ} :
    (∀ i, IsAlgebraic ℚ (star u i)) ↔ ∀ i, IsAlgebraic ℚ (u i) :=
  forall_congr' fun _ ↦ isAlgebraic_star_iff

/-- The set `{z : ℂ | IsAlgebraic ℚ z}` of algebraic complex numbers is countable. -/
theorem countable_isAlgebraic_complex : ({z : ℂ | IsAlgebraic ℚ z}).Countable := by
  have hpoly : Countable (Polynomial ℚ) :=
    Function.Injective.countable (f := fun p : Polynomial ℚ ↦ AddMonoidAlgebra.coeff p)
      fun _ _ h ↦ AddMonoidAlgebra.ext h
  have hsub : {z : ℂ | IsAlgebraic ℚ z} ⊆
      ⋃ p ∈ {p : Polynomial ℚ | p ≠ 0}, ((p.map (algebraMap ℚ ℂ)).roots.toFinset : Set ℂ) := by
    rintro z ⟨p, hp, hzp⟩
    refine Set.mem_iUnion₂.mpr ⟨p, hp, ?_⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots
        ((Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℚ ℂ)).mpr hp),
      Polynomial.IsRoot, Polynomial.eval_map]
    exact hzp
  refine Set.Countable.mono hsub ?_
  exact (Set.to_countable _).biUnion fun p _ ↦ Finset.countable_toSet _

/-- For every `m : ℕ`, the set `{u : Fin m → ℂ | ∀ i, IsAlgebraic ℚ (u i)}` of tuples of
algebraic complex numbers is countable. -/
theorem countable_isAlgebraic_fin_complex (m : ℕ) :
    ({u : Fin m → ℂ | ∀ i, IsAlgebraic ℚ (u i)}).Countable := by
  have hmem : {u : Fin m → ℂ | ∀ i, IsAlgebraic ℚ (u i)} =
      {u : Fin m → ℂ | ∀ i, u i ∈ {z : ℂ | IsAlgebraic ℚ z}} := rfl
  rw [hmem]
  exact Set.countable_pi fun _ ↦ countable_isAlgebraic_complex

/-- The set `ℚ* + i * ℚ` of complex numbers with nonzero rational real part and rational imaginary
part is dense in `ℂ`. -/
theorem dense_ratMul_add_I_mul_rat :
    Dense {z : ℂ | (∃ q : ℚ, q ≠ 0 ∧ (q : ℝ) = z.re) ∧ ∃ r : ℚ, (r : ℝ) = z.im} := by
  rw [Metric.dense_iff]
  intro z ε hε
  obtain ⟨r, hr_lt, hlt_r⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
  have hq : ∃ q : ℚ, q ≠ 0 ∧ z.re - ε / 2 < (q : ℝ) ∧ (q : ℝ) < z.re + ε / 2 := by
    rcases le_or_gt z.re 0 with hz | hz
    · obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn
        (show z.re - ε / 2 < min 0 (z.re + ε / 2) by exact lt_min (by linarith) (by linarith))
      have hq_neg : (q : ℝ) < 0 := hqb.trans_le (min_le_left _ _)
      exact ⟨q, Rat.cast_ne_zero.mp hq_neg.ne, hqa, hqb.trans_le (min_le_right _ _)⟩
    · obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn
        (show max 0 (z.re - ε / 2) < z.re + ε / 2 by exact max_lt (by linarith) (by linarith))
      have hq_pos : 0 < (q : ℝ) := (le_max_left _ _).trans_lt hqa
      exact ⟨q, Rat.cast_ne_zero.mp hq_pos.ne', (le_max_right _ _).trans_lt hqa, hqb⟩
  obtain ⟨q, hq0, hqa, hqb⟩ := hq
  refine ⟨⟨(q : ℝ), (r : ℝ)⟩, ?_, ⟨⟨q, hq0, rfl⟩, ⟨r, rfl⟩⟩⟩
  rw [Metric.mem_ball, Complex.dist_eq]
  have hre : |(q : ℝ) - z.re| < ε / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have him : |(r : ℝ) - z.im| < ε / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  calc
    ‖(⟨(q : ℝ), (r : ℝ)⟩ : ℂ) - z‖
        ≤ |((⟨(q : ℝ), (r : ℝ)⟩ : ℂ) - z).re| + |((⟨(q : ℝ), (r : ℝ)⟩ : ℂ) - z).im| :=
          Complex.norm_le_abs_re_add_abs_im _
    _ = |(q : ℝ) - z.re| + |(r : ℝ) - z.im| := rfl
    _ < ε / 2 + ε / 2 := add_lt_add hre him
    _ = ε := add_halves ε

/-- The set `ℚ + i * ℚ` of Gaussian rationals in `ℂ` is dense in `ℂ`. -/
theorem dense_rat_complex :
    Dense {z : ℂ | (∃ q : ℚ, (q : ℝ) = z.re) ∧ ∃ r : ℚ, (r : ℝ) = z.im} := by
  refine dense_ratMul_add_I_mul_rat.mono ?_
  rintro _ ⟨⟨q, _, hq⟩, r, hr⟩
  exact ⟨⟨q, hq⟩, ⟨r, hr⟩⟩

/-- Every Gaussian rational `(q : ℂ) + (r : ℂ) * Complex.I` (`q r : ℚ`) is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_add_I_mul_rat (q r : ℚ) :
    IsAlgebraic ℚ ((q : ℂ) + (r : ℂ) * Complex.I) := by
  have hq : IsAlgebraic ℚ (q : ℂ) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ) q]
    exact isAlgebraic_algebraMap q
  have hr : IsAlgebraic ℚ (r : ℂ) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ) r]
    exact isAlgebraic_algebraMap r
  exact IsAlgebraic.add hq (IsAlgebraic.mul hr (Complex.isIntegral_I ℚ).isAlgebraic)

/-- The set `{z : ℂ | IsAlgebraic ℚ z}` of algebraic complex numbers is dense in `ℂ`. -/
theorem dense_isAlgebraic_complex : Dense {z : ℂ | IsAlgebraic ℚ z} := by
  refine dense_rat_complex.mono ?_
  rintro z ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
  have hz : z = (q : ℂ) + (r : ℂ) * Complex.I := by
    rw [← Complex.re_add_im z, ← hq, ← hr, Complex.ofReal_ratCast, Complex.ofReal_ratCast]
  rw [hz]
  exact isAlgebraic_rat_add_I_mul_rat q r

end Papers.arxiv_2306_03281

