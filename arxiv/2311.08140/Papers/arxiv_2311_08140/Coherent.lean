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

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.VectorMeasure.Operations

import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Coherent Random Vectors, Coherent Distributions, and Extremal Representations

Probabilistic, measure-theoretic, convex-analytic, and weak* topological foundations for
multivariate and bivariate coherent distributions on the unit cube and unit square:

1. Multivariate coherent random vectors (`ProbabilityTheory.IsCoherentRandomVec`) and coherent
   distributions $\mathcal{C}_n$ on $[0, 1]^n$ (`ProbabilityTheory.coherentDistributionsN`),
   together with bivariate coherent random pairs (`ProbabilityTheory.IsCoherentRandomPair`),
   bivariate coherent distributions $\mathcal{C} = \mathcal{C}_2$ on $[0, 1]^2$
   (`ProbabilityTheory.coherentDistributions`), universe-polymorphic pushforward bridges, and
   measurable-equivalence identification via `MeasurableEquiv.finTwoArrow`.
2. Coordinate marginal evaluations on $[0, 1]^2$, the representation cone $\mathcal{R}$
   (`ProbabilityTheory.coherentRepSet`) defined via Lebesgue set integrals of $(1 - x)$ and $x$ on
   marginals, equivalence with Bochner set integrals on finite measures, cone closure properties
   (zero, addition, scalar multiplication, coordinate swap, and dominated measure subtraction),
   marginal determination from $m = \mu + \nu$, and the characterization (under standard Lean
   axioms) of bivariate
   coherent probability measures as sums $m = \mu + \nu$ with $(\mu, \nu) \in \mathcal{R}$
   (`ProbabilityTheory.mem_coherentDistributions_iff_exists_rep`).
3. Coherent representations (`ProbabilityTheory.IsCoherentRep`), unique representations
   (`ProbabilityTheory.IsUniqueCoherentRep`), minimal representations
   (`ProbabilityTheory.IsMinimalCoherentRep`), and the characterization (under standard Lean axioms)
   of extreme points
   $\mathrm{ext}(\mathcal{C})$ in terms of unique and minimal representations
   (`ProbabilityTheory.mem_extremePoints_coherentDistributions_iff`), together with equivalence of
   $\mathbb{R}_{\ge 0}$-, $\mathbb{R}_{\ge 0, \infty}$-, and real `SignedMeasure`-extreme points.
4. Convexity of $\mathcal{C}$ over $\mathbb{R}_{\ge 0}$, $\mathbb{R}_{\ge 0, \infty}$, and in
   `SignedMeasure` over $\mathbb{R}$, together with weak* compactness and closedness of the bundled
   probability-measure set `ProbabilityTheory.coherentProbMeasures`.

## Main declarations

- `ProbabilityTheory.IsCoherentRandomVec`, `ProbabilityTheory.isCoherentRandomVec_def`,
  `ProbabilityTheory.isCoherentRandomVec_iff`
- `ProbabilityTheory.IsCoherentRandomPair`, `ProbabilityTheory.isCoherentRandomPair_def`,
  `ProbabilityTheory.isCoherentRandomPair_iff`,
  `ProbabilityTheory.isCoherentRandomPair_iff_isCoherentRandomVec`
- `ProbabilityTheory.coherentDistributionsN`, `ProbabilityTheory.coherentDistributionsN_def`,
  `ProbabilityTheory.mem_coherentDistributionsN_iff`,
  `ProbabilityTheory.isProbabilityMeasure_of_mem_coherentDistributionsN`,
  `ProbabilityTheory.mem_coherentDistributionsN_of_isCoherentRandomVec`
- `ProbabilityTheory.coherentDistributions`, `ProbabilityTheory.coherentDistributions_def`,
  `ProbabilityTheory.mem_coherentDistributions_iff`,
  `ProbabilityTheory.isProbabilityMeasure_of_mem_coherentDistributions`,
  `ProbabilityTheory.mem_coherentDistributions_of_isCoherentRandomPair`,
  `ProbabilityTheory.coherentDistributions_eq_image_finTwoArrow`,
  `ProbabilityTheory.mem_coherentDistributions_iff_map_finTwoArrow_symm_mem`
- `ProbabilityTheory.fst_apply_eq_prod_univ`, `ProbabilityTheory.snd_apply_eq_univ_prod`
- `ProbabilityTheory.coherentRepSet`, `ProbabilityTheory.coherentRepSet_def`,
  `ProbabilityTheory.mem_coherentRepSet_iff`,
  `ProbabilityTheory.mem_coherentRepSet_iff_setIntegral`
- `ProbabilityTheory.zero_mem_coherentRepSet`, `ProbabilityTheory.add_mem_coherentRepSet`,
  `ProbabilityTheory.smul_mem_coherentRepSet`,
  `ProbabilityTheory.nnreal_smul_mem_coherentRepSet`,
  `ProbabilityTheory.map_swap_mem_coherentRepSet`, `ProbabilityTheory.sub_mem_coherentRepSet`
- `ProbabilityTheory.fst_apply_of_mem_coherentRepSet`,
  `ProbabilityTheory.snd_apply_of_mem_coherentRepSet`,
  `ProbabilityTheory.fst_apply_right_of_mem_coherentRepSet`,
  `ProbabilityTheory.snd_apply_right_of_mem_coherentRepSet`,
  `ProbabilityTheory.fst_real_apply_of_mem_coherentRepSet`,
  `ProbabilityTheory.snd_real_apply_of_mem_coherentRepSet`,
  `ProbabilityTheory.fst_eq_of_mem_coherentRepSet_add_eq`,
  `ProbabilityTheory.snd_eq_of_mem_coherentRepSet_add_eq`,
  `ProbabilityTheory.marginals_eq_of_mem_coherentRepSet_add_eq`
- `ProbabilityTheory.mem_coherentDistributions_iff_exists_rep`
- `ProbabilityTheory.IsCoherentRep`, `ProbabilityTheory.isCoherentRep_def`,
  `ProbabilityTheory.isCoherentRep_iff`,
  `ProbabilityTheory.IsUniqueCoherentRep`, `ProbabilityTheory.isUniqueCoherentRep_def`,
  `ProbabilityTheory.isUniqueCoherentRep_iff`,
  `ProbabilityTheory.IsMinimalCoherentRep`, `ProbabilityTheory.isMinimalCoherentRep_def`,
  `ProbabilityTheory.isMinimalCoherentRep_iff`
- `ProbabilityTheory.coherentProbMeasures`, `ProbabilityTheory.coherentProbMeasures_def`,
  `ProbabilityTheory.mem_coherentProbMeasures_iff`
- `ProbabilityTheory.mem_extremePoints_coherentDistributions_iff`,
  `ProbabilityTheory.mem_extremePoints_coherentDistributions_iff_forall`,
  `ProbabilityTheory.extremePoints_coherentDistributions_nnreal_eq`,
  `ProbabilityTheory.toSignedMeasure_mem_extremePoints_iff`
- `ProbabilityTheory.convex_coherentDistributions_ennreal`,
  `ProbabilityTheory.convex_coherentDistributions_nnreal`,
  `ProbabilityTheory.convex_image_toSignedMeasure_coherentDistributions`,
  `ProbabilityTheory.isCompact_coherentProbMeasures`,
  `ProbabilityTheory.isClosed_coherentProbMeasures`

## Source correspondence

- `Ergodicity.tex`:
  - Abstract (lines 55–56) and Section 1 (lines 83–85): identification $\mathcal{C} = \mathcal{C}_2$
    (`ProbabilityTheory.coherentDistributions_eq_image_finTwoArrow`,
    `ProbabilityTheory.mem_coherentDistributions_iff_map_finTwoArrow_symm_mem`), convexity of
    $\mathcal{C}$ (`ProbabilityTheory.convex_coherentDistributions_ennreal`,
    `ProbabilityTheory.convex_coherentDistributions_nnreal`,
    `ProbabilityTheory.convex_image_toSignedMeasure_coherentDistributions`), and weak* compactness
    of $\mathcal{C}$ (`ProbabilityTheory.coherentProbMeasures`,
    `ProbabilityTheory.isCompact_coherentProbMeasures`,
    `ProbabilityTheory.isClosed_coherentProbMeasures`).
  - Section 1, Eq. (1.1) (`\label{experts}`, lines 63–69): coherent random vectors and coherent
    distributions $\mathcal{C}_n$ (`ProbabilityTheory.IsCoherentRandomVec`,
    `ProbabilityTheory.coherentDistributionsN`,
    `ProbabilityTheory.mem_coherentDistributionsN_of_isCoherentRandomVec`,
    `ProbabilityTheory.IsCoherentRandomPair`, `ProbabilityTheory.coherentDistributions`,
    `ProbabilityTheory.mem_coherentDistributions_of_isCoherentRandomPair`).
  - Section 2.1 (lines 118–121): coordinate marginals $\pi^x(A) = \pi(A \times [0, 1])$ and
    $\pi^y(B) = \pi([0, 1] \times B)$ (`ProbabilityTheory.fst_apply_eq_prod_univ`,
    `ProbabilityTheory.snd_apply_eq_univ_prod`).
  - Section 2.1, Definition 2.1 (`\label{R-set}`, lines 123–129): the representation cone
    $\mathcal{R}$ (`ProbabilityTheory.coherentRepSet`,
    `ProbabilityTheory.mem_coherentRepSet_iff`,
    `ProbabilityTheory.mem_coherentRepSet_iff_setIntegral`).
  - Section 2.1, Proposition 2.1 (`\label{m=mu+nu}`, lines 133–136): representation characterization
    $m \in \mathcal{C} \iff \exists (\mu, \nu) \in \mathcal{R},\, m = \mu + \nu$
    (`ProbabilityTheory.mem_coherentDistributions_iff_exists_rep`,
    `ProbabilityTheory.IsCoherentRep`).
  - Section 2.1, Definition 2.2 (`\label{Un-Mi}`, lines 156–163): unique and minimal coherent
    representations (`ProbabilityTheory.IsUniqueCoherentRep`,
    `ProbabilityTheory.IsMinimalCoherentRep`).
  - Section 2.1, Theorem 2.1 (`\label{ext(C)-char}`, lines 167–169): characterization of
    $\mathrm{ext}(\mathcal{C})$ by unique and minimal representations
    (`ProbabilityTheory.mem_extremePoints_coherentDistributions_iff`,
    `ProbabilityTheory.mem_extremePoints_coherentDistributions_iff_forall`,
    `ProbabilityTheory.extremePoints_coherentDistributions_nnreal_eq`,
    `ProbabilityTheory.toSignedMeasure_mem_extremePoints_iff`).
  - Section 3, Eq. (3.1) (`\label{nu-x,y-marg}`, lines 276–285): marginal determination from
    $(\mu, \nu) \in \mathcal{R}$ and $m = \mu + \nu$
    (`ProbabilityTheory.fst_apply_of_mem_coherentRepSet`,
    `ProbabilityTheory.snd_apply_of_mem_coherentRepSet`,
    `ProbabilityTheory.fst_real_apply_of_mem_coherentRepSet`,
    `ProbabilityTheory.snd_real_apply_of_mem_coherentRepSet`,
    `ProbabilityTheory.fst_eq_of_mem_coherentRepSet_add_eq`,
    `ProbabilityTheory.snd_eq_of_mem_coherentRepSet_add_eq`,
    `ProbabilityTheory.marginals_eq_of_mem_coherentRepSet_add_eq`).

## Formalization Notes

None.
-/

@[expose] public section

namespace ProbabilityTheory

open BoundedContinuousFunction Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

private def clampUnitIcc (t : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma measurable_clampUnitIcc : Measurable clampUnitIcc :=
  (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _).measurable

private lemma clampUnitIcc_coe (x : Icc (0 : ℝ) 1) : clampUnitIcc (x : ℝ) = x := by
  ext; change max 0 (min 1 (x : ℝ)) = (x : ℝ); rw [min_eq_right x.2.2, max_eq_right x.2.1]

private lemma measurable_decide_mem {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : Set Ω}
    (hE : MeasurableSet[mΩ] E) (dec : DecidablePred (· ∈ E)) :
    Measurable[mΩ] (fun ω ↦ @decide (ω ∈ E) (dec ω)) := by
  intro s _
  have hs : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = univ := by
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · right; right; right; ext b; cases b <;> simp [ht, hf]
    · right; left; ext b; cases b <;> simp [ht, hf]
    · right; right; left; ext b; cases b <;> simp [ht, hf]
    · left; ext b; cases b <;> simp [ht, hf]
  rcases hs with rfl | rfl | rfl | rfl
  · exact MeasurableSet.empty
  · convert hE using 1; ext ω; simp
  · convert hE.compl using 1; ext ω; simp
  · exact preimage_univ.symm ▸ MeasurableSet.univ

/-! ### Section 1: Multivariate and Bivariate Coherent Random Vectors and Distributions -/

section CoherentRandomVectors

/-- An $n$-variate random vector $X : \mathrm{Fin}\, n \to \Omega \to [0, 1]$ on a measurable
space $(\Omega, \mathcal{F})$ equipped with a measure $\mathbb{P}$ is coherent if $\mathbb{P}$ is a
probability measure, each coordinate is measurable, and there exist an event $E \in \mathcal{F}$
and sub-$\sigma$-algebras $\mathcal{G}_1, \dots, \mathcal{G}_n \le \mathcal{F}$ such that
$X_i = \mathbb{P}(E \mid \mathcal{G}_i)$ almost surely for every $i$. -/
def IsCoherentRandomVec.{u} {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω)
    {n : ℕ} (X : Fin n → Ω → Set.Icc (0 : ℝ) 1) : Prop :=
  IsProbabilityMeasure ℙ ∧ (∀ i, Measurable[mΩ] (X i)) ∧
    ∃ (E : Set Ω) (𝒢 : Fin n → MeasurableSpace Ω),
      MeasurableSet[mΩ] E ∧ (∀ i, 𝒢 i ≤ mΩ) ∧
      ∀ i, (fun ω ↦ (X i ω : ℝ)) =ᵐ[ℙ] ℙ[E.indicator (1 : Ω → ℝ) | 𝒢 i]

/-- Definitional unfolding of `ProbabilityTheory.IsCoherentRandomVec`. -/
theorem isCoherentRandomVec_def.{u} {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω)
    {n : ℕ} (X : Fin n → Ω → Set.Icc (0 : ℝ) 1) :
    IsCoherentRandomVec ℙ X =
      (IsProbabilityMeasure ℙ ∧ (∀ i, Measurable[mΩ] (X i)) ∧
        ∃ (E : Set Ω) (𝒢 : Fin n → MeasurableSpace Ω),
          MeasurableSet[mΩ] E ∧ (∀ i, 𝒢 i ≤ mΩ) ∧
          ∀ i, (fun ω ↦ (X i ω : ℝ)) =ᵐ[ℙ] ℙ[E.indicator (1 : Ω → ℝ) | 𝒢 i]) := rfl

@[simp, grind =]
theorem isCoherentRandomVec_iff.{u} {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → Set.Icc (0 : ℝ) 1} :
    IsCoherentRandomVec ℙ X ↔
      IsProbabilityMeasure ℙ ∧ (∀ i, Measurable[mΩ] (X i)) ∧
        ∃ (E : Set Ω) (𝒢 : Fin n → MeasurableSpace Ω),
          MeasurableSet[mΩ] E ∧ (∀ i, 𝒢 i ≤ mΩ) ∧
          ∀ i, (fun ω ↦ (X i ω : ℝ)) =ᵐ[ℙ] ℙ[E.indicator (1 : Ω → ℝ) | 𝒢 i] := Iff.rfl

/-- A pair of $[0, 1]$-valued random variables $(X, Y)$ on a measurable space
$(\Omega, \mathcal{F})$ equipped with a measure $\mathbb{P}$ is coherent if $\mathbb{P}$ is a
probability measure, both $X$ and $Y$ are measurable, and there exist an event $E \in \mathcal{F}$
and sub-$\sigma$-algebras $\mathcal{G}_1, \mathcal{G}_2 \le \mathcal{F}$ such that
$X = \mathbb{P}(E \mid \mathcal{G}_1)$ and $Y = \mathbb{P}(E \mid \mathcal{G}_2)$ almost surely. -/
def IsCoherentRandomPair.{u} {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω)
    (X Y : Ω → Set.Icc (0 : ℝ) 1) : Prop :=
  IsProbabilityMeasure ℙ ∧ (Measurable[mΩ] X ∧ Measurable[mΩ] Y) ∧
    ∃ (E : Set Ω) (𝒢₁ 𝒢₂ : MeasurableSpace Ω),
      MeasurableSet[mΩ] E ∧ 𝒢₁ ≤ mΩ ∧ 𝒢₂ ≤ mΩ ∧
      (fun ω ↦ (X ω : ℝ)) =ᵐ[ℙ] ℙ[E.indicator (1 : Ω → ℝ) | 𝒢₁] ∧
      (fun ω ↦ (Y ω : ℝ)) =ᵐ[ℙ] ℙ[E.indicator (1 : Ω → ℝ) | 𝒢₂]

/-- Definitional unfolding of `ProbabilityTheory.IsCoherentRandomPair`. -/
theorem isCoherentRandomPair_def.{u} {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω)
    (X Y : Ω → Set.Icc (0 : ℝ) 1) :
    IsCoherentRandomPair ℙ X Y =
      (IsProbabilityMeasure ℙ ∧ (Measurable[mΩ] X ∧ Measurable[mΩ] Y) ∧
        ∃ (E : Set Ω) (𝒢₁ 𝒢₂ : MeasurableSpace Ω),
          MeasurableSet[mΩ] E ∧ 𝒢₁ ≤ mΩ ∧ 𝒢₂ ≤ mΩ ∧
          (fun ω ↦ (X ω : ℝ)) =ᵐ[ℙ] ℙ[E.indicator (1 : Ω → ℝ) | 𝒢₁] ∧
          (fun ω ↦ (Y ω : ℝ)) =ᵐ[ℙ] ℙ[E.indicator (1 : Ω → ℝ) | 𝒢₂]) := rfl

@[simp, grind =]
theorem isCoherentRandomPair_iff.{u} {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω}
    {X Y : Ω → Set.Icc (0 : ℝ) 1} :
    IsCoherentRandomPair ℙ X Y ↔
      IsProbabilityMeasure ℙ ∧ (Measurable[mΩ] X ∧ Measurable[mΩ] Y) ∧
        ∃ (E : Set Ω) (𝒢₁ 𝒢₂ : MeasurableSpace Ω),
          MeasurableSet[mΩ] E ∧ 𝒢₁ ≤ mΩ ∧ 𝒢₂ ≤ mΩ ∧
          (fun ω ↦ (X ω : ℝ)) =ᵐ[ℙ] ℙ[E.indicator (1 : Ω → ℝ) | 𝒢₁] ∧
          (fun ω ↦ (Y ω : ℝ)) =ᵐ[ℙ] ℙ[E.indicator (1 : Ω → ℝ) | 𝒢₂] := Iff.rfl

/-- A pair $(X, Y)$ is coherent in the bivariate sense if and only if the two-component vector
`Fin.cons X (Fin.cons Y Fin.elim0)` is coherent in the multivariate sense. -/
theorem isCoherentRandomPair_iff_isCoherentRandomVec.{u} {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {ℙ : Measure Ω} {X Y : Ω → Set.Icc (0 : ℝ) 1} :
    IsCoherentRandomPair ℙ X Y ↔ IsCoherentRandomVec ℙ (Fin.cons X (Fin.cons Y Fin.elim0)) := by
  rw [isCoherentRandomPair_iff, isCoherentRandomVec_iff, Fin.forall_fin_two]
  simp only [Fin.cons_zero, Fin.cons_one]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨E, 𝒢₁, 𝒢₂, hE, h𝒢₁, h𝒢₂, hX, hY⟩
    refine ⟨E, Fin.cons 𝒢₁ (Fin.cons 𝒢₂ Fin.elim0), hE, ?_, ?_⟩ <;> rw [Fin.forall_fin_two]
    exacts [⟨h𝒢₁, h𝒢₂⟩, ⟨hX, hY⟩]
  · rintro ⟨E, 𝒢, hE, h𝒢, hXY⟩
    rw [Fin.forall_fin_two] at h𝒢 hXY
    exact ⟨E, 𝒢 0, 𝒢 1, hE, h𝒢.1, h𝒢.2, hXY.1, hXY.2⟩

/-- The family $\mathcal{C}_n$ of all $n$-variate coherent distributions on $[0, 1]^n$, defined as
joint laws of $n$-variate coherent random vectors on probability spaces. -/
def coherentDistributionsN (n : ℕ) : Set (Measure (Fin n → Set.Icc (0 : ℝ) 1)) :=
  {m | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℙ : Measure Ω)
    (X : Fin n → Ω → Set.Icc (0 : ℝ) 1),
    @IsCoherentRandomVec Ω mΩ ℙ n X ∧
      m = @Measure.map Ω (Fin n → Set.Icc (0 : ℝ) 1) mΩ _ (fun ω i ↦ X i ω) ℙ}

/-- Definitional unfolding of `ProbabilityTheory.coherentDistributionsN`. -/
theorem coherentDistributionsN_def (n : ℕ) :
    coherentDistributionsN n =
      {m | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℙ : Measure Ω)
        (X : Fin n → Ω → Set.Icc (0 : ℝ) 1),
        @IsCoherentRandomVec Ω mΩ ℙ n X ∧
          m = @Measure.map Ω (Fin n → Set.Icc (0 : ℝ) 1) mΩ _ (fun ω i ↦ X i ω) ℙ} := rfl

@[simp, grind =]
theorem mem_coherentDistributionsN_iff {n : ℕ} {m : Measure (Fin n → Set.Icc (0 : ℝ) 1)} :
    m ∈ coherentDistributionsN n ↔
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℙ : Measure Ω)
        (X : Fin n → Ω → Set.Icc (0 : ℝ) 1),
        @IsCoherentRandomVec Ω mΩ ℙ n X ∧
          m = @Measure.map Ω (Fin n → Set.Icc (0 : ℝ) 1) mΩ _ (fun ω i ↦ X i ω) ℙ := Iff.rfl

/-- Every $n$-variate coherent distribution $m \in \mathcal{C}_n$ is a probability measure on
$[0, 1]^n$. -/
theorem isProbabilityMeasure_of_mem_coherentDistributionsN {n : ℕ}
    {m : Measure (Fin n → Set.Icc (0 : ℝ) 1)} (hm : m ∈ coherentDistributionsN n) :
    IsProbabilityMeasure m := by
  rcases hm with ⟨Ω, mΩ, ℙ, _, ⟨hℙ, _, _⟩, rfl⟩
  let _ := mΩ
  have _ : IsProbabilityMeasure ℙ := hℙ
  exact inferInstance

/-- Universe-polymorphic pushforward bridge: the joint distribution of any $n$-variate coherent
random vector on a probability space in an arbitrary universe belongs to
`ProbabilityTheory.coherentDistributionsN n`. -/
theorem mem_coherentDistributionsN_of_isCoherentRandomVec.{u} {Ω : Type u}
    [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → Set.Icc (0 : ℝ) 1} (hX : IsCoherentRandomVec ℙ X) :
    ℙ.map (fun ω i ↦ X i ω) ∈ coherentDistributionsN n := by
  classical
  rcases hX with ⟨hℙ, _, E, 𝒢, hE, h𝒢, hae⟩
  have _ : IsProbabilityMeasure ℙ := hℙ
  let Y : Fin n → Ω → Icc (0 : ℝ) 1 :=
    fun i ω ↦ clampUnitIcc (ℙ[E.indicator (1 : Ω → ℝ) | 𝒢 i] ω)
  have hY_meas_𝒢 (i : Fin n) : Measurable[𝒢 i] (Y i) :=
    measurable_clampUnitIcc.comp stronglyMeasurable_condExp.measurable
  have hY_meas (i : Fin n) : Measurable[mΩ] (Y i) := (hY_meas_𝒢 i).mono (h𝒢 i) le_rfl
  have hXY_ae (i : Fin n) : X i =ᵐ[ℙ] Y i := by
    filter_upwards [hae i] with ω hω
    simpa [Y, ← hω] using (clampUnitIcc_coe (X i ω)).symm
  have hY_cond (i : Fin n) : (fun ω ↦ (Y i ω : ℝ)) =ᵐ[ℙ] ℙ[E.indicator (1 : Ω → ℝ) | 𝒢 i] :=
    ((hXY_ae i).symm.fun_comp Subtype.val).trans (hae i)
  let Ω₀ : Type := (Fin n → Icc (0 : ℝ) 1) × Bool
  let Φ : Ω → Ω₀ := fun ω ↦ (fun i ↦ Y i ω, decide (ω ∈ E))
  have hΦ : Measurable Φ := (Measurable.of_eval hY_meas).prodMk (measurable_decide_mem hE _)
  let ℙ₀ : Measure Ω₀ := ℙ.map Φ
  have hℙ₀ : IsProbabilityMeasure ℙ₀ := inferInstance
  let X₀ : Fin n → Ω₀ → Icc (0 : ℝ) 1 := fun i p ↦ p.1 i
  have hX₀_meas (i : Fin n) : Measurable (X₀ i) := (measurable_pi_apply i).comp measurable_fst
  let E₀ : Set Ω₀ := univ ×ˢ {true}
  have hE₀ : MeasurableSet E₀ := MeasurableSet.univ.prod (measurableSet_singleton true)
  let 𝒢₀ : Fin n → MeasurableSpace Ω₀ := fun i ↦ MeasurableSpace.comap (X₀ i) inferInstance
  have h𝒢₀ (i : Fin n) : 𝒢₀ i ≤ (inferInstance : MeasurableSpace Ω₀) := (hX₀_meas i).comap_le
  refine ⟨Ω₀, inferInstance, ℙ₀, X₀,
    ⟨hℙ₀, hX₀_meas, E₀, 𝒢₀, hE₀, h𝒢₀, fun i ↦ ?_⟩, ?_⟩
  · have h_ind_int : Integrable (E₀.indicator (1 : Ω₀ → ℝ)) ℙ₀ :=
      (integrable_const (1 : ℝ)).indicator hE₀
    have hX₀_int : Integrable (fun p : Ω₀ ↦ (X₀ i p : ℝ)) ℙ₀ := by
      refine (integrable_const (1 : ℝ)).mono'
        (measurable_subtype_coe.comp (hX₀_meas i)).aestronglyMeasurable ?_
      filter_upwards with p; rw [Real.norm_of_nonneg (X₀ i p).2.1]; exact (X₀ i p).2.2
    have hX₀_sm : StronglyMeasurable[𝒢₀ i] (fun p : Ω₀ ↦ (X₀ i p : ℝ)) :=
      (measurable_subtype_coe.comp
        (@comap_measurable _ _ inferInstance (X₀ i))).stronglyMeasurable
    refine ae_eq_condExp_of_forall_setIntegral_eq (h𝒢₀ i) h_ind_int
      (fun _ _ _ ↦ hX₀_int.integrableOn) (fun s hs _ ↦ ?_) hX₀_sm.aestronglyMeasurable
    rcases hs with ⟨A, hA, rfl⟩
    have hs_amb : MeasurableSet (X₀ i ⁻¹' A) := (hX₀_meas i) hA
    dsimp only [ℙ₀]
    rw [setIntegral_map hs_amb (f := fun p ↦ (X₀ i p : ℝ))
        (measurable_subtype_coe.comp (hX₀_meas i)).aestronglyMeasurable hΦ.aemeasurable,
      setIntegral_map hs_amb h_ind_int.aestronglyMeasurable hΦ.aemeasurable]
    have hpre_𝒢 : MeasurableSet[𝒢 i] (Y i ⁻¹' A) := (hY_meas_𝒢 i) hA
    have hind_comp (ω : Ω) : E₀.indicator (1 : Ω₀ → ℝ) (Φ ω) = E.indicator (1 : Ω → ℝ) ω := by
      by_cases hω : ω ∈ E
      · rw [indicator_of_mem hω, show Φ ω = (fun i ↦ Y i ω, true) by simp [Φ, hω]]
        exact indicator_of_mem (s := E₀) ⟨trivial, mem_singleton true⟩ _
      · rw [indicator_of_notMem hω, show Φ ω = (fun i ↦ Y i ω, false) by simp [Φ, hω]]
        exact indicator_of_notMem (s := E₀)
          (fun h ↦ Bool.false_ne_true (mem_singleton_iff.mp h.2)) _
    have h1_int : Integrable (E.indicator (1 : Ω → ℝ)) ℙ :=
      (integrable_const (1 : ℝ)).indicator hE
    change ∫ ω in Y i ⁻¹' A, (Y i ω : ℝ) ∂ℙ = ∫ ω in Y i ⁻¹' A, E₀.indicator (1 : Ω₀ → ℝ) (Φ ω) ∂ℙ
    simp_rw [hind_comp]
    rw [setIntegral_congr_ae (h𝒢 i _ hpre_𝒢) ((hY_cond i).mono fun ω hω _ ↦ hω),
      setIntegral_condExp (h𝒢 i) h1_int hpre_𝒢]
  · have hmap_eq : ℙ₀.map (fun p i ↦ X₀ i p) = ℙ.map (fun ω i ↦ Y i ω) := by
      change (ℙ.map Φ).map Prod.fst = _; rw [Measure.map_map measurable_fst hΦ]; rfl
    rw [hmap_eq]; refine Measure.map_congr ?_
    change ∀ᵐ ω ∂ℙ, (fun i ↦ X i ω) = (fun i ↦ Y i ω)
    simp_rw [funext_iff, ae_all_iff]; exact hXY_ae

/-- The family $\mathcal{C}$ of all bivariate coherent distributions on $[0, 1]^2$, defined as
joint laws of coherent random pairs $(X, Y)$ on probability spaces. -/
def coherentDistributions : Set (Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) :=
  {m | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℙ : Measure Ω)
    (X Y : Ω → Set.Icc (0 : ℝ) 1),
    @IsCoherentRandomPair Ω mΩ ℙ X Y ∧
      m = @Measure.map Ω (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) mΩ _ (fun ω ↦ (X ω, Y ω)) ℙ}

/-- Definitional unfolding of `ProbabilityTheory.coherentDistributions`. -/
theorem coherentDistributions_def :
    coherentDistributions =
      {m | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℙ : Measure Ω)
        (X Y : Ω → Set.Icc (0 : ℝ) 1),
        @IsCoherentRandomPair Ω mΩ ℙ X Y ∧
          m = @Measure.map Ω (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) mΩ _ (fun ω ↦ (X ω, Y ω)) ℙ} :=
  rfl

@[simp, grind =]
theorem mem_coherentDistributions_iff
    {m : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} :
    m ∈ coherentDistributions ↔
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℙ : Measure Ω)
        (X Y : Ω → Set.Icc (0 : ℝ) 1),
        @IsCoherentRandomPair Ω mΩ ℙ X Y ∧
          m = @Measure.map Ω (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) mΩ _
            (fun ω ↦ (X ω, Y ω)) ℙ := Iff.rfl

/-- Every bivariate coherent distribution $m \in \mathcal{C}$ is a probability measure on
$[0, 1]^2$. -/
theorem isProbabilityMeasure_of_mem_coherentDistributions
    {m : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hm : m ∈ coherentDistributions) :
    IsProbabilityMeasure m := by
  rcases hm with ⟨Ω, mΩ, ℙ, _, _, ⟨hℙ, _, _⟩, rfl⟩
  let _ := mΩ
  have _ : IsProbabilityMeasure ℙ := hℙ
  exact inferInstance

/-- Equivalence between bivariate coherent distributions $\mathcal{C}$ on $[0, 1] \times [0, 1]$
and two-coordinate coherent distributions $\mathcal{C}_2$ on $\mathrm{Fin}\, 2 \to [0, 1]$ via
`MeasurableEquiv.finTwoArrow`. -/
theorem mem_coherentDistributions_iff_map_finTwoArrow_symm_mem
    {m : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} :
    m ∈ coherentDistributions ↔
      m.map (MeasurableEquiv.finTwoArrow (α := Set.Icc (0 : ℝ) 1)).symm ∈
        coherentDistributionsN 2 := by
  constructor
  · rintro ⟨Ω, mΩ, ℙ, X, Y, hXY, rfl⟩
    let _ := mΩ
    refine ⟨Ω, mΩ, ℙ, Fin.cons X (Fin.cons Y Fin.elim0),
      isCoherentRandomPair_iff_isCoherentRandomVec.mp hXY, ?_⟩
    rw [Measure.map_map (MeasurableEquiv.measurable _) (hXY.2.1.1.prodMk hXY.2.1.2)]
    congr 1; ext ω i; fin_cases i <;> rfl
  · rintro ⟨Ω, mΩ, ℙ, X, hX, hm_eq⟩
    let _ := mΩ
    refine ⟨Ω, mΩ, ℙ, X 0, X 1, ?_, ?_⟩
    · rw [isCoherentRandomPair_iff_isCoherentRandomVec]
      convert hX using 1; ext i ω; fin_cases i <;> rfl
    · have hpush := congrArg (Measure.map (MeasurableEquiv.finTwoArrow (α := Icc (0 : ℝ) 1))) hm_eq
      rw [Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
        MeasurableEquiv.self_comp_symm, Measure.map_id,
        Measure.map_map (MeasurableEquiv.measurable _) (Measurable.of_eval hX.2.1)] at hpush
      exact hpush

/-- The bivariate coherent family $\mathcal{C}$ is the pushforward image of $\mathcal{C}_2$ under
`MeasurableEquiv.finTwoArrow`. -/
theorem coherentDistributions_eq_image_finTwoArrow :
    coherentDistributions =
      Measure.map (MeasurableEquiv.finTwoArrow (α := Set.Icc (0 : ℝ) 1)) ''
        coherentDistributionsN 2 := by
  ext m; rw [mem_coherentDistributions_iff_map_finTwoArrow_symm_mem, mem_image]
  refine ⟨fun hm ↦ ⟨m.map (MeasurableEquiv.finTwoArrow (α := Icc (0 : ℝ) 1)).symm, hm, ?_⟩, ?_⟩
  · rw [Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
      MeasurableEquiv.self_comp_symm, Measure.map_id]
  · rintro ⟨m', hm', rfl⟩
    rwa [Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
      MeasurableEquiv.symm_comp_self, Measure.map_id]

/-- Universe-polymorphic pushforward bridge: the joint distribution of any coherent random pair
$(X, Y)$ on a probability space in an arbitrary universe belongs to
`ProbabilityTheory.coherentDistributions`. -/
theorem mem_coherentDistributions_of_isCoherentRandomPair.{u} {Ω : Type u}
    [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω}
    {X Y : Ω → Set.Icc (0 : ℝ) 1} (hXY : IsCoherentRandomPair ℙ X Y) :
    ℙ.map (fun ω ↦ (X ω, Y ω)) ∈ coherentDistributions := by
  rw [mem_coherentDistributions_iff_map_finTwoArrow_symm_mem]
  convert mem_coherentDistributionsN_of_isCoherentRandomVec
    (isCoherentRandomPair_iff_isCoherentRandomVec.mp hXY) using 1
  rw [Measure.map_map (MeasurableEquiv.measurable _) (hXY.2.1.1.prodMk hXY.2.1.2)]
  congr 1; ext ω i; fin_cases i <;> rfl

end CoherentRandomVectors

/-! ### Section 2.1 & Section 3: Marginals and the Representation Cone $\mathcal{R}$ -/

section RepresentationCone

/-- Evaluation of the first marginal $\pi^x = \pi.\mathrm{fst}$ of a Borel measure $\pi$ on
$[0, 1]^2$ as $\pi(A \times [0, 1])$. -/
theorem fst_apply_eq_prod_univ (π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1))
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    π.fst A = π (A ×ˢ Set.univ) := by rw [Measure.fst_apply hA, ← prod_univ]

/-- Evaluation of the second marginal $\pi^y = \pi.\mathrm{snd}$ of a Borel measure $\pi$ on
$[0, 1]^2$ as $\pi([0, 1] \times B)$. -/
theorem snd_apply_eq_univ_prod (π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1))
    {B : Set (Set.Icc (0 : ℝ) 1)} (hB : MeasurableSet B) :
    π.snd B = π (Set.univ ×ˢ B) := by rw [Measure.snd_apply hB, ← univ_prod]

/-- The representation cone $\mathcal{R}$ of ordered pairs $(\mu, \nu)$ of Borel measures on
$[0, 1]^2$ satisfying $\int_A (1 - x)\,\mathrm{d}\mu^x = \int_A x\,\mathrm{d}\nu^x$ and
$\int_B (1 - y)\,\mathrm{d}\mu^y = \int_B y\,\mathrm{d}\nu^y$ for all Borel subsets
$A, B \subseteq [0, 1]$. -/
def coherentRepSet :
    Set (Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ×
      Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) :=
  {p |
    (∀ A : Set (Set.Icc (0 : ℝ) 1), MeasurableSet A →
      ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂p.1.fst =
        ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂p.2.fst) ∧
    (∀ B : Set (Set.Icc (0 : ℝ) 1), MeasurableSet B →
      ∫⁻ y in B, ENNReal.ofReal (1 - (y : ℝ)) ∂p.1.snd =
        ∫⁻ y in B, ENNReal.ofReal (y : ℝ) ∂p.2.snd)}

/-- Definitional unfolding of `ProbabilityTheory.coherentRepSet`. -/
theorem coherentRepSet_def :
    coherentRepSet =
      {p |
        (∀ A : Set (Set.Icc (0 : ℝ) 1), MeasurableSet A →
          ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂p.1.fst =
            ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂p.2.fst) ∧
        (∀ B : Set (Set.Icc (0 : ℝ) 1), MeasurableSet B →
          ∫⁻ y in B, ENNReal.ofReal (1 - (y : ℝ)) ∂p.1.snd =
            ∫⁻ y in B, ENNReal.ofReal (y : ℝ) ∂p.2.snd)} := rfl

@[simp, grind =]
theorem mem_coherentRepSet_iff {μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} :
    (μ, ν) ∈ coherentRepSet ↔
      (∀ A : Set (Set.Icc (0 : ℝ) 1), MeasurableSet A →
        ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂μ.fst =
          ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂ν.fst) ∧
      (∀ B : Set (Set.Icc (0 : ℝ) 1), MeasurableSet B →
        ∫⁻ y in B, ENNReal.ofReal (1 - (y : ℝ)) ∂μ.snd =
          ∫⁻ y in B, ENNReal.ofReal (y : ℝ) ∂ν.snd) := Iff.rfl

private lemma integrable_unit_sub (ρ : Measure (Icc (0 : ℝ) 1)) [IsFiniteMeasure ρ] :
    Integrable (fun x : Icc (0 : ℝ) 1 ↦ 1 - (x : ℝ)) ρ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards with x; rw [Real.norm_of_nonneg (sub_nonneg.mpr x.2.2)]; linarith [x.2.1]

private lemma integrable_unit_coe (ρ : Measure (Icc (0 : ℝ) 1)) [IsFiniteMeasure ρ] :
    Integrable (fun x : Icc (0 : ℝ) 1 ↦ (x : ℝ)) ρ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards with x; rw [Real.norm_of_nonneg x.2.1]; exact x.2.2

private lemma setLIntegral_eq_iff_setIntegral_eq {ρ₁ ρ₂ : Measure (Icc (0 : ℝ) 1)}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] {A : Set (Icc (0 : ℝ) 1)} :
    ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂ρ₁ = ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂ρ₂ ↔
      ∫ x in A, (1 - (x : ℝ)) ∂ρ₁ = ∫ x in A, (x : ℝ) ∂ρ₂ := by
  have h1 := ofReal_integral_eq_lintegral_ofReal ((integrable_unit_sub ρ₁).integrableOn (s := A))
    (Eventually.of_forall fun x ↦ sub_nonneg.mpr x.2.2)
  have h2 := ofReal_integral_eq_lintegral_ofReal ((integrable_unit_coe ρ₂).integrableOn (s := A))
    (Eventually.of_forall fun x ↦ x.2.1)
  have hnn1 : 0 ≤ ∫ x in A, (1 - (x : ℝ)) ∂ρ₁ := integral_nonneg fun x ↦ sub_nonneg.mpr x.2.2
  have hnn2 : 0 ≤ ∫ x in A, (x : ℝ) ∂ρ₂ := integral_nonneg fun x ↦ x.2.1
  rw [← h1, ← h2]
  exact ⟨fun h ↦ by simpa [Real.toNNReal_of_nonneg, hnn1, hnn2] using congrArg ENNReal.toReal h,
    congrArg ENNReal.ofReal⟩

/-- For finite Borel measures $\mu$ and $\nu$ on $[0, 1]^2$, membership $(\mu, \nu) \in \mathcal{R}$
is equivalent to equality of the corresponding Bochner set integrals over all Borel subsets of
$[0, 1]$. -/
theorem mem_coherentRepSet_iff_setIntegral
    {μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ, ν) ∈ coherentRepSet ↔
      (∀ A : Set (Set.Icc (0 : ℝ) 1), MeasurableSet A →
        ∫ x in A, (1 - (x : ℝ)) ∂μ.fst = ∫ x in A, (x : ℝ) ∂ν.fst) ∧
      (∀ B : Set (Set.Icc (0 : ℝ) 1), MeasurableSet B →
        ∫ y in B, (1 - (y : ℝ)) ∂μ.snd = ∫ y in B, (y : ℝ) ∂ν.snd) :=
  and_congr (forall₂_congr fun _ _ ↦ setLIntegral_eq_iff_setIntegral_eq)
    (forall₂_congr fun _ _ ↦ setLIntegral_eq_iff_setIntegral_eq)

/-- The zero pair $(0, 0)$ belongs to the representation cone $\mathcal{R}$. -/
theorem zero_mem_coherentRepSet :
    ((0 : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)), 0) ∈ coherentRepSet := by simp

/-- The representation cone $\mathcal{R}$ is closed under componentwise measure addition. -/
theorem add_mem_coherentRepSet
    {μ₁ ν₁ μ₂ ν₂ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (h₁ : (μ₁, ν₁) ∈ coherentRepSet) (h₂ : (μ₂, ν₂) ∈ coherentRepSet) :
    (μ₁ + μ₂, ν₁ + ν₂) ∈ coherentRepSet :=
  ⟨fun A hA ↦ by simp [Measure.restrict_add, lintegral_add_measure, h₁.1 A hA, h₂.1 A hA],
   fun B hB ↦ by simp [Measure.restrict_add, lintegral_add_measure, h₁.2 B hB, h₂.2 B hB]⟩

/-- The representation cone $\mathcal{R}$ is closed under $\mathbb{R}_{\ge 0, \infty}$-scalar
multiplication. -/
theorem smul_mem_coherentRepSet {μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (h : (μ, ν) ∈ coherentRepSet) (c : ℝ≥0∞) : (c • μ, c • ν) ∈ coherentRepSet := by
  have hfst (ρ : Measure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) : (c • ρ).fst = c • ρ.fst :=
    Measure.map_smul c measurable_fst.aemeasurable
  have hsnd (ρ : Measure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) : (c • ρ).snd = c • ρ.snd :=
    Measure.map_smul c measurable_snd.aemeasurable
  exact ⟨fun A hA ↦ by simp [hfst, Measure.restrict_smul, lintegral_smul_measure, h.1 A hA],
    fun B hB ↦ by simp [hsnd, Measure.restrict_smul, lintegral_smul_measure, h.2 B hB]⟩

/-- The representation cone $\mathcal{R}$ is closed under $\mathbb{R}_{\ge 0}$-scalar
multiplication. -/
theorem nnreal_smul_mem_coherentRepSet {μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (h : (μ, ν) ∈ coherentRepSet) (c : ℝ≥0) : (c • μ, c • ν) ∈ coherentRepSet :=
  smul_mem_coherentRepSet h (c : ℝ≥0∞)

/-- Coordinate swap symmetry of $\mathcal{R}$: pushing both components forward under `Prod.swap`
preserves membership in `ProbabilityTheory.coherentRepSet`. -/
theorem map_swap_mem_coherentRepSet {μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (h : (μ, ν) ∈ coherentRepSet) : (μ.map Prod.swap, ν.map Prod.swap) ∈ coherentRepSet := by
  simpa only [mem_coherentRepSet_iff, Measure.fst_map_swap, Measure.snd_map_swap] using h.symm

private lemma setLIntegral_unit_sub_ne_top (ρ : Measure (Icc (0 : ℝ) 1)) [IsFiniteMeasure ρ]
    (A : Set (Icc (0 : ℝ) 1)) : ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂ρ ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_ne_top (ρ.restrict A) univ) ?_
  calc
    ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂ρ
      ≤ ∫⁻ _ in A, (1 : ℝ≥0∞) ∂ρ :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (by linarith [x.2.1])
    _ = (ρ.restrict A) univ := by simp

/-- Dominated subtraction in $\mathcal{R}$: if $(\mu_1, \nu_1), (\mu_2, \nu_2) \in \mathcal{R}$ with
$\mu_2, \nu_2$ finite and $\mu_1 \le \mu_2$, $\nu_1 \le \nu_2$, then
$(\mu_2 - \mu_1, \nu_2 - \nu_1) \in \mathcal{R}$. -/
theorem sub_mem_coherentRepSet {μ₁ ν₁ μ₂ ν₂ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂]
    (h₁ : (μ₁, ν₁) ∈ coherentRepSet) (h₂ : (μ₂, ν₂) ∈ coherentRepSet)
    (hμ : μ₁ ≤ μ₂) (hν : ν₁ ≤ ν₂) : (μ₂ - μ₁, ν₂ - ν₁) ∈ coherentRepSet := by
  have hfin_μ₁ : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ₂ hμ
  have hfin_ν₁ : IsFiniteMeasure ν₁ := isFiniteMeasure_of_le ν₂ hν
  have hadd_μ : μ₂ - μ₁ + μ₁ = μ₂ := Measure.sub_add_cancel_of_le hμ
  have hadd_ν : ν₂ - ν₁ + ν₁ = ν₂ := Measure.sub_add_cancel_of_le hν
  refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_⟩
  · refine (ENNReal.add_left_inj (setLIntegral_unit_sub_ne_top μ₁.fst A)).mp ?_
    have hL : ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂(μ₂ - μ₁).fst +
        ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂μ₁.fst =
        ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂μ₂.fst := by
      rw [← lintegral_add_measure, ← Measure.restrict_add, ← Measure.fst_add, hadd_μ]
    have hR : ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂(ν₂ - ν₁).fst +
        ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂μ₁.fst =
        ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂ν₂.fst := by
      rw [h₁.1 A hA, ← lintegral_add_measure, ← Measure.restrict_add, ← Measure.fst_add, hadd_ν]
    rw [hL, hR, h₂.1 A hA]
  · refine (ENNReal.add_left_inj (setLIntegral_unit_sub_ne_top μ₁.snd B)).mp ?_
    have hL : ∫⁻ y in B, ENNReal.ofReal (1 - (y : ℝ)) ∂(μ₂ - μ₁).snd +
        ∫⁻ y in B, ENNReal.ofReal (1 - (y : ℝ)) ∂μ₁.snd =
        ∫⁻ y in B, ENNReal.ofReal (1 - (y : ℝ)) ∂μ₂.snd := by
      rw [← lintegral_add_measure, ← Measure.restrict_add, ← Measure.snd_add, hadd_μ]
    have hR : ∫⁻ y in B, ENNReal.ofReal (y : ℝ) ∂(ν₂ - ν₁).snd +
        ∫⁻ y in B, ENNReal.ofReal (1 - (y : ℝ)) ∂μ₁.snd =
        ∫⁻ y in B, ENNReal.ofReal (y : ℝ) ∂ν₂.snd := by
      rw [h₁.2 B hB, ← lintegral_add_measure, ← Measure.restrict_add, ← Measure.snd_add, hadd_ν]
    rw [hL, hR, h₂.2 B hB]

private lemma ofReal_one_sub_add_ofReal (x : Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - (x : ℝ)) + ENNReal.ofReal (x : ℝ) = 1 := by
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr x.2.2) x.2.1, sub_add_cancel, ENNReal.ofReal_one]

private lemma marginal_apply_of_lintegral_eq {ρ₁ ρ₂ : Measure (Icc (0 : ℝ) 1)}
    {A : Set (Icc (0 : ℝ) 1)}
    (heq : ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂ρ₁ = ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂ρ₂) :
    ρ₁ A = ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂(ρ₁ + ρ₂) ∧
      ρ₂ A = ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂(ρ₁ + ρ₂) := by
  constructor
  · calc
      ρ₁ A = ∫⁻ x in A, (ENNReal.ofReal (1 - (x : ℝ)) + ENNReal.ofReal (x : ℝ)) ∂ρ₁ := by
        simp_rw [ofReal_one_sub_add_ofReal]; simp
      _ = (∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂ρ₂) + ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂ρ₁ := by
        rw [lintegral_add_left (by fun_prop), heq]
      _ = ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂(ρ₁ + ρ₂) := by
        rw [add_comm, ← lintegral_add_measure, ← Measure.restrict_add]
  · calc
      ρ₂ A = ∫⁻ x in A, (ENNReal.ofReal (1 - (x : ℝ)) + ENNReal.ofReal (x : ℝ)) ∂ρ₂ := by
        simp_rw [ofReal_one_sub_add_ofReal]; simp
      _ = (∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂ρ₂) +
            ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂ρ₁ := by
        rw [lintegral_add_left (by fun_prop), ← heq]
      _ = ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂(ρ₁ + ρ₂) := by
        rw [add_comm, ← lintegral_add_measure, ← Measure.restrict_add]

/-- First-marginal determination for the first component: if $(\mu, \nu) \in \mathcal{R}$ and
$m = \mu + \nu$, then $\mu^x(A) = \int_A x\,\mathrm{d}m^x$ for every Borel subset
$A \subseteq [0, 1]$. -/
theorem fst_apply_of_mem_coherentRepSet
    {m μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep : (μ, ν) ∈ coherentRepSet) (hm : m = μ + ν)
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    μ.fst A = ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂m.fst := by
  subst hm; simpa only [Measure.fst_add] using (marginal_apply_of_lintegral_eq (hrep.1 A hA)).1

/-- Second-marginal determination for the first component: if $(\mu, \nu) \in \mathcal{R}$ and
$m = \mu + \nu$, then $\mu^y(B) = \int_B y\,\mathrm{d}m^y$ for every Borel subset
$B \subseteq [0, 1]$. -/
theorem snd_apply_of_mem_coherentRepSet
    {m μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep : (μ, ν) ∈ coherentRepSet) (hm : m = μ + ν)
    {B : Set (Set.Icc (0 : ℝ) 1)} (hB : MeasurableSet B) :
    μ.snd B = ∫⁻ y in B, ENNReal.ofReal (y : ℝ) ∂m.snd := by
  subst hm; simpa only [Measure.snd_add] using (marginal_apply_of_lintegral_eq (hrep.2 B hB)).1

/-- First-marginal determination for the second component: if $(\mu, \nu) \in \mathcal{R}$ and
$m = \mu + \nu$, then $\nu^x(A) = \int_A (1 - x)\,\mathrm{d}m^x$ for every Borel subset
$A \subseteq [0, 1]$. -/
theorem fst_apply_right_of_mem_coherentRepSet
    {m μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep : (μ, ν) ∈ coherentRepSet) (hm : m = μ + ν)
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    ν.fst A = ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂m.fst := by
  subst hm; simpa only [Measure.fst_add] using (marginal_apply_of_lintegral_eq (hrep.1 A hA)).2

/-- Second-marginal determination for the second component: if $(\mu, \nu) \in \mathcal{R}$ and
$m = \mu + \nu$, then $\nu^y(B) = \int_B (1 - y)\,\mathrm{d}m^y$ for every Borel subset
$B \subseteq [0, 1]$. -/
theorem snd_apply_right_of_mem_coherentRepSet
    {m μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep : (μ, ν) ∈ coherentRepSet) (hm : m = μ + ν)
    {B : Set (Set.Icc (0 : ℝ) 1)} (hB : MeasurableSet B) :
    ν.snd B = ∫⁻ y in B, ENNReal.ofReal (1 - (y : ℝ)) ∂m.snd := by
  subst hm; simpa only [Measure.snd_add] using (marginal_apply_of_lintegral_eq (hrep.2 B hB)).2

/-- Bochner set-integral form of first-marginal determination for finite $m = \mu + \nu$ with
$(\mu, \nu) \in \mathcal{R}$: $\mu^x(A) = \int_A x\,\mathrm{d}m^x$. -/
theorem fst_real_apply_of_mem_coherentRepSet
    {m μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure m]
    (hrep : (μ, ν) ∈ coherentRepSet) (hm : m = μ + ν)
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    μ.fst.real A = ∫ x in A, (x : ℝ) ∂m.fst := by
  rw [measureReal_def, fst_apply_of_mem_coherentRepSet hrep hm hA,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_unit_coe m.fst).integrableOn
      (Eventually.of_forall fun x ↦ x.2.1),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ x.2.1)]

/-- Bochner set-integral form of second-marginal determination for finite $m = \mu + \nu$ with
$(\mu, \nu) \in \mathcal{R}$: $\mu^y(B) = \int_B y\,\mathrm{d}m^y$. -/
theorem snd_real_apply_of_mem_coherentRepSet
    {m μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure m]
    (hrep : (μ, ν) ∈ coherentRepSet) (hm : m = μ + ν)
    {B : Set (Set.Icc (0 : ℝ) 1)} (hB : MeasurableSet B) :
    μ.snd.real B = ∫ y in B, (y : ℝ) ∂m.snd := by
  rw [measureReal_def, snd_apply_of_mem_coherentRepSet hrep hm hB,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_unit_coe m.snd).integrableOn
      (Eventually.of_forall fun y ↦ y.2.1),
    ENNReal.toReal_ofReal (integral_nonneg fun y ↦ y.2.1)]

/-- Two pairs in $\mathcal{R}$ with the same sum $\mu + \nu = \mu' + \nu'$ have identical first
marginals $\mu^x = \mu'^x$. -/
theorem fst_eq_of_mem_coherentRepSet_add_eq
    {μ ν μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep : (μ, ν) ∈ coherentRepSet) (hrep' : (μ', ν') ∈ coherentRepSet)
    (hadd : μ + ν = μ' + ν') : μ.fst = μ'.fst := by
  ext A hA
  rw [fst_apply_of_mem_coherentRepSet hrep rfl hA, fst_apply_of_mem_coherentRepSet hrep' hadd hA]

/-- Two pairs in $\mathcal{R}$ with the same sum $\mu + \nu = \mu' + \nu'$ have identical second
marginals $\mu^y = \mu'^y$. -/
theorem snd_eq_of_mem_coherentRepSet_add_eq
    {μ ν μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep : (μ, ν) ∈ coherentRepSet) (hrep' : (μ', ν') ∈ coherentRepSet)
    (hadd : μ + ν = μ' + ν') : μ.snd = μ'.snd := by
  ext B hB
  rw [snd_apply_of_mem_coherentRepSet hrep rfl hB, snd_apply_of_mem_coherentRepSet hrep' hadd hB]

/-- Any two pairs $(\mu, \nu), (\mu', \nu') \in \mathcal{R}$ satisfying $\mu + \nu = \mu' + \nu'$
have identical coordinate marginals: $\mu^x = \mu'^x$, $\mu^y = \mu'^y$, $\nu^x = \nu'^x$, and
$\nu^y = \nu'^y$. -/
theorem marginals_eq_of_mem_coherentRepSet_add_eq
    {μ ν μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep : (μ, ν) ∈ coherentRepSet) (hrep' : (μ', ν') ∈ coherentRepSet)
    (hadd : μ + ν = μ' + ν') :
    μ.fst = μ'.fst ∧ μ.snd = μ'.snd ∧ ν.fst = ν'.fst ∧ ν.snd = ν'.snd := by
  refine ⟨fst_eq_of_mem_coherentRepSet_add_eq hrep hrep' hadd,
    snd_eq_of_mem_coherentRepSet_add_eq hrep hrep' hadd, ?_, ?_⟩
  · ext A hA; rw [fst_apply_right_of_mem_coherentRepSet hrep rfl hA,
      fst_apply_right_of_mem_coherentRepSet hrep' hadd hA]
  · ext B hB; rw [snd_apply_right_of_mem_coherentRepSet hrep rfl hB,
      snd_apply_right_of_mem_coherentRepSet hrep' hadd hB]

private lemma setIntegral_map_restrict_eq {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {E : Set Ω}
    (hE : MeasurableSet[mΩ] E) (h𝒢 : 𝒢 ≤ mΩ) {Y : Ω → Icc (0 : ℝ) 1}
    (hY_𝒢 : Measurable[𝒢] Y)
    (hY_cond : (fun ω ↦ (Y ω : ℝ)) =ᵐ[ℙ] ℙ[E.indicator (1 : Ω → ℝ) | 𝒢])
    {A : Set (Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    ∫ x in A, (1 - (x : ℝ)) ∂(ℙ.restrict E).map Y =
      ∫ x in A, (x : ℝ) ∂(ℙ.restrict Eᶜ).map Y := by
  have hY_m : Measurable[mΩ] Y := hY_𝒢.mono h𝒢 le_rfl
  let S : Set Ω := Y ⁻¹' A
  have hS_𝒢 : MeasurableSet[𝒢] S := hY_𝒢 hA
  have hS_m : MeasurableSet[mΩ] S := h𝒢 _ hS_𝒢
  rw [setIntegral_map hA (integrable_unit_sub _).aestronglyMeasurable hY_m.aemeasurable,
    setIntegral_map hA (integrable_unit_coe _).aestronglyMeasurable hY_m.aemeasurable,
    Measure.restrict_comm hS_m, Measure.restrict_comm (t := Eᶜ) hS_m,
    ← integral_indicator hE, ← integral_indicator hE.compl]
  have hY_int : Integrable (fun ω ↦ (Y ω : ℝ)) (ℙ.restrict S) := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_subtype_coe.comp hY_m).aestronglyMeasurable ?_
    filter_upwards with ω; rw [Real.norm_of_nonneg (Y ω).2.1]; exact (Y ω).2.2
  have hL_pt (ω : Ω) : E.indicator (fun ω ↦ 1 - (Y ω : ℝ)) ω =
      E.indicator (1 : Ω → ℝ) ω - E.indicator (fun ω ↦ (Y ω : ℝ)) ω := by
    by_cases hω : ω ∈ E <;> simp [hω]
  have hR_pt (ω : Ω) : Eᶜ.indicator (fun ω ↦ (Y ω : ℝ)) ω =
      (Y ω : ℝ) - E.indicator (fun ω ↦ (Y ω : ℝ)) ω := by
    by_cases hω : ω ∈ E <;> simp [hω]
  have h1_int : Integrable (E.indicator (1 : Ω → ℝ)) (ℙ.restrict S) :=
    (integrable_const (1 : ℝ)).indicator hE
  simp_rw [hL_pt, hR_pt]
  rw [integral_sub h1_int (hY_int.indicator hE), integral_sub hY_int (hY_int.indicator hE)]
  congr 1
  calc
    ∫ ω in S, E.indicator (1 : Ω → ℝ) ω ∂ℙ
      = ∫ ω in S, ℙ[E.indicator (1 : Ω → ℝ) | 𝒢] ω ∂ℙ :=
        (setIntegral_condExp h𝒢 ((integrable_const (1 : ℝ)).indicator hE) hS_𝒢).symm
    _ = ∫ ω in S, (Y ω : ℝ) ∂ℙ :=
        setIntegral_congr_ae hS_m (hY_cond.symm.mono fun ω hω _ ↦ hω)

private lemma condExp_boolLift_ae_eq
    {μ ν : Measure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {π : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hπ : Measurable π)
    (hrep : ∀ A : Set (Icc (0 : ℝ) 1), MeasurableSet A →
      ∫ x in A, (1 - (x : ℝ)) ∂μ.map π = ∫ x in A, (x : ℝ) ∂ν.map π) :
    let Ω := (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × Bool
    let ℙ : Measure Ω := μ.map (fun z ↦ (z, true)) + ν.map (fun z ↦ (z, false))
    let Z : Ω → Icc (0 : ℝ) 1 := fun ω ↦ π ω.1
    let E : Set Ω := univ ×ˢ {true}
    (fun ω ↦ (Z ω : ℝ)) =ᵐ[ℙ]
      ℙ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Z inferInstance] := by
  intro Ω ℙ Z E
  have hι₁ : Measurable (fun z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦ (z, true)) :=
    measurable_id.prodMk measurable_const
  have hι₀ : Measurable (fun z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦ (z, false)) :=
    measurable_id.prodMk measurable_const
  have hZ : Measurable Z := hπ.comp measurable_fst
  have hE : MeasurableSet E := MeasurableSet.univ.prod (measurableSet_singleton true)
  have hℙ_fin : IsFiniteMeasure ℙ := by dsimp [ℙ]; infer_instance
  have h𝒢 : MeasurableSpace.comap Z inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hZ.comap_le
  have h_ind_sm : StronglyMeasurable (E.indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_const.indicator hE
  have h_ind_int : Integrable (E.indicator (1 : Ω → ℝ)) ℙ :=
    (integrable_const (1 : ℝ)).indicator hE
  have hZ_int : Integrable (fun ω : Ω ↦ (Z ω : ℝ)) ℙ := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_subtype_coe.comp hZ).aestronglyMeasurable ?_
    filter_upwards with ω; rw [Real.norm_of_nonneg (Z ω).2.1]; exact (Z ω).2.2
  have hZ_sm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] (fun ω : Ω ↦ (Z ω : ℝ)) :=
    (measurable_subtype_coe.comp (@comap_measurable _ _ inferInstance Z)).stronglyMeasurable
  refine ae_eq_condExp_of_forall_setIntegral_eq h𝒢 h_ind_int
    (fun _ _ _ ↦ hZ_int.integrableOn) (fun s hs _ ↦ ?_) hZ_sm.aestronglyMeasurable
  rcases hs with ⟨A, hA, rfl⟩
  have hs_amb : MeasurableSet (Z ⁻¹' A) := hZ hA
  have hZ_int_μ : IntegrableOn (fun ω : Ω ↦ (Z ω : ℝ)) (Z ⁻¹' A) (μ.map fun z ↦ (z, true)) :=
    (hZ_int.mono_measure (Measure.le_add_right le_rfl)).integrableOn
  have hZ_int_ν : IntegrableOn (fun ω : Ω ↦ (Z ω : ℝ)) (Z ⁻¹' A) (ν.map fun z ↦ (z, false)) :=
    (hZ_int.mono_measure (Measure.le_add_left le_rfl)).integrableOn
  have hind_int_μ : IntegrableOn (E.indicator (1 : Ω → ℝ)) (Z ⁻¹' A) (μ.map fun z ↦ (z, true)) :=
    (h_ind_int.mono_measure (Measure.le_add_right le_rfl)).integrableOn
  have hind_int_ν : IntegrableOn (E.indicator (1 : Ω → ℝ)) (Z ⁻¹' A) (ν.map fun z ↦ (z, false)) :=
    (h_ind_int.mono_measure (Measure.le_add_left le_rfl)).integrableOn
  change ∫ ω in Z ⁻¹' A, (Z ω : ℝ) ∂(μ.map (fun z ↦ (z, true)) + ν.map (fun z ↦ (z, false))) =
    ∫ ω in Z ⁻¹' A, E.indicator (1 : Ω → ℝ) ω
      ∂(μ.map (fun z ↦ (z, true)) + ν.map (fun z ↦ (z, false)))
  rw [Measure.restrict_add, integral_add_measure hZ_int_μ hZ_int_ν,
    integral_add_measure hind_int_μ hind_int_ν]
  have hmap_μ : (μ.map (fun z ↦ (z, true))).map Z = μ.map π := by rw [Measure.map_map hZ hι₁]; rfl
  have hmap_ν : (ν.map (fun z ↦ (z, false))).map Z = ν.map π := by rw [Measure.map_map hZ hι₀]; rfl
  have hL₁ : ∫ ω in Z ⁻¹' A, (Z ω : ℝ) ∂μ.map (fun z ↦ (z, true)) =
      ∫ x in A, (x : ℝ) ∂μ.map π := by
    rw [← hmap_μ, setIntegral_map hA (integrable_unit_coe _).aestronglyMeasurable hZ.aemeasurable]
  have hL₂ : ∫ ω in Z ⁻¹' A, (Z ω : ℝ) ∂ν.map (fun z ↦ (z, false)) =
      ∫ x in A, (x : ℝ) ∂ν.map π := by
    rw [← hmap_ν, setIntegral_map hA (integrable_unit_coe _).aestronglyMeasurable hZ.aemeasurable]
  have hR₁ : ∫ ω in Z ⁻¹' A, E.indicator (1 : Ω → ℝ) ω ∂μ.map (fun z ↦ (z, true)) =
      (μ.map π).real A := by
    rw [setIntegral_map hs_amb h_ind_sm.aestronglyMeasurable hι₁.aemeasurable]
    have htrue (z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : E.indicator (1 : Ω → ℝ) (z, true) = 1 :=
      indicator_of_mem (s := E) ⟨trivial, mem_singleton true⟩ _
    have hpre : (fun z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦ (z, true)) ⁻¹' (Z ⁻¹' A) = π ⁻¹' A := rfl
    simp_rw [htrue]
    rw [hpre, setIntegral_const, smul_eq_mul, mul_one]
    simp only [measureReal_def, Measure.map_apply hπ hA]
  have hR₂ : ∫ ω in Z ⁻¹' A, E.indicator (1 : Ω → ℝ) ω ∂ν.map (fun z ↦ (z, false)) = 0 := by
    rw [setIntegral_map hs_amb h_ind_sm.aestronglyMeasurable hι₀.aemeasurable]
    have hfalse (z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : E.indicator (1 : Ω → ℝ) (z, false) = 0 :=
      indicator_of_notMem (s := E) (fun h ↦ Bool.false_ne_true (mem_singleton_iff.mp h.2)) _
    simp_rw [hfalse]
    exact integral_zero _ ℝ
  rw [hL₁, hL₂, hR₁, hR₂, add_zero, ← hrep A hA,
    ← integral_add (integrable_unit_coe _).integrableOn (integrable_unit_sub _).integrableOn]
  simp [add_sub_cancel]

/-- Representation characterization of bivariate coherent distributions: a probability measure $m$
on $[0, 1]^2$ belongs to $\mathcal{C}$ if and only if there exists $(\mu, \nu) \in \mathcal{R}$ such
that $m = \mu + \nu$. -/
theorem mem_coherentDistributions_iff_exists_rep
    {m : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsProbabilityMeasure m] :
    m ∈ coherentDistributions ↔ ∃ μ ν, (μ, ν) ∈ coherentRepSet ∧ m = μ + ν := by
  constructor
  · rintro ⟨Ω, mΩ, ℙ, X, Y, ⟨hℙ, _, E, 𝒢₁, 𝒢₂, hE, h𝒢₁, h𝒢₂, hX_ae, hY_ae⟩, hm_eq⟩
    let mΩ' : MeasurableSpace Ω := mΩ
    have hℙ' : @IsProbabilityMeasure Ω mΩ' ℙ := hℙ
    let Y₁ : Ω → Icc (0 : ℝ) 1 := fun ω ↦ clampUnitIcc (ℙ[E.indicator (1 : Ω → ℝ) | 𝒢₁] ω)
    let Y₂ : Ω → Icc (0 : ℝ) 1 := fun ω ↦ clampUnitIcc (ℙ[E.indicator (1 : Ω → ℝ) | 𝒢₂] ω)
    have hY₁_𝒢 : Measurable[𝒢₁] Y₁ :=
      measurable_clampUnitIcc.comp stronglyMeasurable_condExp.measurable
    have hY₂_𝒢 : Measurable[𝒢₂] Y₂ :=
      measurable_clampUnitIcc.comp stronglyMeasurable_condExp.measurable
    have hY₁_m : Measurable[mΩ'] Y₁ := hY₁_𝒢.mono h𝒢₁ le_rfl
    have hY₂_m : Measurable[mΩ'] Y₂ := hY₂_𝒢.mono h𝒢₂ le_rfl
    have hX_Y₁ : X =ᵐ[ℙ] Y₁ := by
      filter_upwards [hX_ae] with ω hω; simpa [Y₁, ← hω] using (clampUnitIcc_coe (X ω)).symm
    have hY_Y₂ : Y =ᵐ[ℙ] Y₂ := by
      filter_upwards [hY_ae] with ω hω; simpa [Y₂, ← hω] using (clampUnitIcc_coe (Y ω)).symm
    have hY₁_cond : (fun ω ↦ (Y₁ ω : ℝ)) =ᵐ[ℙ] ℙ[E.indicator (1 : Ω → ℝ) | 𝒢₁] :=
      (hX_Y₁.symm.fun_comp Subtype.val).trans hX_ae
    have hY₂_cond : (fun ω ↦ (Y₂ ω : ℝ)) =ᵐ[ℙ] ℙ[E.indicator (1 : Ω → ℝ) | 𝒢₂] :=
      (hY_Y₂.symm.fun_comp Subtype.val).trans hY_ae
    let μ := (ℙ.restrict E).map (fun ω ↦ (Y₁ ω, Y₂ ω))
    let ν := (ℙ.restrict Eᶜ).map (fun ω ↦ (Y₁ ω, Y₂ ω))
    have hfin_μ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    have hfin_ν : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
    refine ⟨μ, ν, ?_, ?_⟩
    · rw [mem_coherentRepSet_iff_setIntegral]
      refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_⟩
      · dsimp [μ, ν]
        rw [Measure.fst_map_prodMk hY₁_m hY₂_m, Measure.fst_map_prodMk hY₁_m hY₂_m]
        exact setIntegral_map_restrict_eq hE h𝒢₁ hY₁_𝒢 hY₁_cond hA
      · dsimp [μ, ν]
        rw [Measure.snd_map_prodMk hY₁_m hY₂_m, Measure.snd_map_prodMk hY₁_m hY₂_m]
        exact setIntegral_map_restrict_eq hE h𝒢₂ hY₂_𝒢 hY₂_cond hB
    · dsimp [μ, ν]
      rw [← Measure.map_add _ _ (hY₁_m.prodMk hY₂_m), Measure.restrict_add_restrict_compl hE, hm_eq]
      exact Measure.map_congr (hX_Y₁.prodMk hY_Y₂)
  · rintro ⟨μ, ν, hrep, hm_eq⟩
    have hfin_μ : IsFiniteMeasure μ :=
      isFiniteMeasure_of_le m (hm_eq ▸ Measure.le_add_right le_rfl)
    have hfin_ν : IsFiniteMeasure ν :=
      isFiniteMeasure_of_le m (hm_eq ▸ Measure.le_add_left le_rfl)
    rw [mem_coherentRepSet_iff_setIntegral] at hrep
    let Ω : Type := (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × Bool
    let ι₁ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Ω := fun z ↦ (z, true)
    let ι₀ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Ω := fun z ↦ (z, false)
    have hι₁ : Measurable ι₁ := measurable_id.prodMk measurable_const
    have hι₀ : Measurable ι₀ := measurable_id.prodMk measurable_const
    let ℙ : Measure Ω := μ.map ι₁ + ν.map ι₀
    have hℙ : IsProbabilityMeasure ℙ := by
      constructor
      change (μ.map ι₁ + ν.map ι₀) univ = 1
      rw [add_apply, Measure.map_apply hι₁ .univ, Measure.map_apply hι₀ .univ,
        preimage_univ, preimage_univ, ← add_apply, ← hm_eq, measure_univ]
    let X : Ω → Icc (0 : ℝ) 1 := fun ω ↦ ω.1.1
    let Y : Ω → Icc (0 : ℝ) 1 := fun ω ↦ ω.1.2
    have hX : Measurable X := measurable_fst.comp measurable_fst
    have hY : Measurable Y := measurable_snd.comp measurable_fst
    let E : Set Ω := univ ×ˢ {true}
    have hE : MeasurableSet E := MeasurableSet.univ.prod (measurableSet_singleton true)
    refine ⟨Ω, inferInstance, ℙ, X, Y,
      ⟨hℙ, ⟨hX, hY⟩, E, MeasurableSpace.comap X inferInstance,
        MeasurableSpace.comap Y inferInstance,
        hE, hX.comap_le, hY.comap_le,
        condExp_boolLift_ae_eq measurable_fst hrep.1,
        condExp_boolLift_ae_eq measurable_snd hrep.2⟩, ?_⟩
    change m = (μ.map ι₁ + ν.map ι₀).map Prod.fst
    rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hι₁,
      Measure.map_map measurable_fst hι₀]
    have hc₁ : Prod.fst ∘ ι₁ = id := rfl
    have hc₀ : Prod.fst ∘ ι₀ = id := rfl
    rw [hc₁, hc₀, Measure.map_id, Measure.map_id, hm_eq]

end RepresentationCone

/-! ### Section 2.1: Unique & Minimal Coherent Representations and Extreme Points -/

section ExtremePoints

/-- The pair $(\mu, \nu)$ is a coherent representation of a Borel measure $m$ on $[0, 1]^2$ if
$(\mu, \nu) \in \mathcal{R}$ and $m = \mu + \nu$. -/
def IsCoherentRep (m μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) : Prop :=
  (μ, ν) ∈ coherentRepSet ∧ m = μ + ν

/-- Definitional unfolding of `ProbabilityTheory.IsCoherentRep`. -/
theorem isCoherentRep_def (m μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) :
    IsCoherentRep m μ ν = ((μ, ν) ∈ coherentRepSet ∧ m = μ + ν) := rfl

@[simp, grind =]
theorem isCoherentRep_iff {m μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} :
    IsCoherentRep m μ ν ↔ (μ, ν) ∈ coherentRepSet ∧ m = μ + ν := Iff.rfl

/-- A coherent representation $(\mu, \nu)$ of $m$ is unique if every $(\mu', \nu') \in \mathcal{R}$
satisfying $m = \mu' + \nu'$ coincides with $(\mu, \nu)$. -/
def IsUniqueCoherentRep (m μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) : Prop :=
  IsCoherentRep m μ ν ∧ ∀ μ' ν', (μ', ν') ∈ coherentRepSet → m = μ' + ν' → μ' = μ ∧ ν' = ν

/-- Definitional unfolding of `ProbabilityTheory.IsUniqueCoherentRep`. -/
theorem isUniqueCoherentRep_def (m μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) :
    IsUniqueCoherentRep m μ ν =
      (IsCoherentRep m μ ν ∧
        ∀ μ' ν', (μ', ν') ∈ coherentRepSet → m = μ' + ν' → μ' = μ ∧ ν' = ν) := rfl

@[simp, grind =]
theorem isUniqueCoherentRep_iff {m μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} :
    IsUniqueCoherentRep m μ ν ↔
      IsCoherentRep m μ ν ∧
        ∀ μ' ν', (μ', ν') ∈ coherentRepSet → m = μ' + ν' → μ' = μ ∧ ν' = ν := Iff.rfl

/-- A pair $(\mu, \nu) \in \mathcal{R}$ is minimal if every $(\mu', \nu') \in \mathcal{R}$
dominated by $(\mu, \nu)$ ($\mu' \le \mu$ and $\nu' \le \nu$) is a scalar multiple
$\alpha \cdot (\mu, \nu)$ for some $\alpha \in [0, 1]$. -/
def IsMinimalCoherentRep (μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) : Prop :=
  (μ, ν) ∈ coherentRepSet ∧
    ∀ μ' ν', (μ', ν') ∈ coherentRepSet → μ' ≤ μ → ν' ≤ ν →
      ∃ α ∈ Set.Icc (0 : ℝ) 1, μ' = ENNReal.ofReal α • μ ∧ ν' = ENNReal.ofReal α • ν

/-- Definitional unfolding of `ProbabilityTheory.IsMinimalCoherentRep`. -/
theorem isMinimalCoherentRep_def (μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) :
    IsMinimalCoherentRep μ ν =
      ((μ, ν) ∈ coherentRepSet ∧
        ∀ μ' ν', (μ', ν') ∈ coherentRepSet → μ' ≤ μ → ν' ≤ ν →
          ∃ α ∈ Set.Icc (0 : ℝ) 1, μ' = ENNReal.ofReal α • μ ∧ ν' = ENNReal.ofReal α • ν) := rfl

@[simp, grind =]
theorem isMinimalCoherentRep_iff {μ ν : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} :
    IsMinimalCoherentRep μ ν ↔
      (μ, ν) ∈ coherentRepSet ∧
        ∀ μ' ν', (μ', ν') ∈ coherentRepSet → μ' ≤ μ → ν' ≤ ν →
          ∃ α ∈ Set.Icc (0 : ℝ) 1, μ' = ENNReal.ofReal α • μ ∧ ν' = ENNReal.ofReal α • ν := Iff.rfl

/-- The subset of bundled `ProbabilityMeasure`s on $[0, 1]^2$ whose underlying Borel measure is a
bivariate coherent distribution. -/
def coherentProbMeasures : Set (ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) :=
  {P | (P : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) ∈ coherentDistributions}

/-- Definitional unfolding of `ProbabilityTheory.coherentProbMeasures`. -/
theorem coherentProbMeasures_def :
    coherentProbMeasures =
      {P : ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) |
        (P : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) ∈ coherentDistributions} := rfl

@[simp, grind =]
theorem mem_coherentProbMeasures_iff
    {P : ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} :
    P ∈ coherentProbMeasures ↔
      (P : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) ∈ coherentDistributions := Iff.rfl

private lemma isUniqueCoherentRep_of_mem_extremePoints
    {m μ ν : Measure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)}
    (hext : m ∈ coherentDistributions.extremePoints ℝ≥0∞) (hrep : IsCoherentRep m μ ν) :
    IsUniqueCoherentRep m μ ν := by
  have hm_prob : IsProbabilityMeasure m := isProbabilityMeasure_of_mem_coherentDistributions hext.1
  have hfin_μ : IsFiniteMeasure μ :=
    isFiniteMeasure_of_le m (hrep.2 ▸ Measure.le_add_right le_rfl)
  have hfin_ν : IsFiniteMeasure ν :=
    isFiniteMeasure_of_le m (hrep.2 ▸ Measure.le_add_left le_rfl)
  refine ⟨hrep, fun μ' ν' hrep' hm' ↦ ?_⟩
  obtain ⟨hfst_μ, hsnd_μ, hfst_ν, hsnd_ν⟩ :=
    marginals_eq_of_mem_coherentRepSet_add_eq hrep.1 hrep' (hrep.2.symm.trans hm')
  have hcross₁ : (μ, ν') ∈ coherentRepSet :=
    ⟨fun A hA ↦ hfst_ν ▸ hrep.1.1 A hA, fun B hB ↦ hsnd_ν ▸ hrep.1.2 B hB⟩
  have hcross₂ : (μ', ν) ∈ coherentRepSet :=
    ⟨fun A hA ↦ hfst_μ ▸ hrep.1.1 A hA, fun B hB ↦ hsnd_μ ▸ hrep.1.2 B hB⟩
  have hν_univ : ν' univ = ν univ := by rw [← Measure.fst_univ, ← Measure.fst_univ (ρ := ν), hfst_ν]
  have hμ_univ : μ' univ = μ univ := by rw [← Measure.fst_univ, ← Measure.fst_univ (ρ := μ), hfst_μ]
  have hm₁_prob : IsProbabilityMeasure (μ + ν') :=
    ⟨by rw [add_apply, hν_univ, ← add_apply, ← hrep.2, measure_univ]⟩
  have hm₂_prob : IsProbabilityMeasure (μ' + ν) :=
    ⟨by rw [add_apply, hμ_univ, ← add_apply, ← hrep.2, measure_univ]⟩
  have hm₁_coh : μ + ν' ∈ coherentDistributions :=
    mem_coherentDistributions_iff_exists_rep.mpr ⟨μ, ν', hcross₁, rfl⟩
  have hm₂_coh : μ' + ν ∈ coherentDistributions :=
    mem_coherentDistributions_iff_exists_rep.mpr ⟨μ', ν, hcross₂, rfl⟩
  have hseg : m ∈ openSegment ℝ≥0∞ (μ + ν') (μ' + ν) := by
    refine ⟨(2 : ℝ≥0∞)⁻¹, (2 : ℝ≥0∞)⁻¹, ENNReal.inv_pos.mpr (by simp),
      ENNReal.inv_pos.mpr (by simp), ENNReal.inv_two_add_inv_two, ?_⟩
    have hsum2 : (μ + ν') + (μ' + ν) = m + m := by
      calc (μ + ν') + (μ' + ν) = (μ + ν) + (μ' + ν') := by abel
        _ = m + m := by rw [← hrep.2, ← hm']
    rw [← smul_add, hsum2, ← two_smul ℝ≥0∞ m, smul_smul,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_smul]
  have heq₁ : μ + ν' = m := hext.2 hm₁_coh hm₂_coh hseg
  have hν_eq : ν' = ν := by
    ext S _; refine (ENNReal.add_right_inj (measure_ne_top μ S)).mp ?_
    simpa only [add_apply] using congrArg (fun ρ : Measure _ ↦ ρ S) (heq₁.trans hrep.2)
  refine ⟨?_, hν_eq⟩
  ext S _; refine (ENNReal.add_left_inj (measure_ne_top ν S)).mp ?_
  have hsum : μ' + ν = μ + ν := by
    calc μ' + ν = μ' + ν' := by rw [hν_eq]
      _ = μ + ν := hm'.symm.trans hrep.2
  simpa only [add_apply] using congrArg (fun ρ : Measure _ ↦ ρ S) hsum

private lemma isMinimalCoherentRep_of_mem_extremePoints
    {m μ ν : Measure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)}
    (hext : m ∈ coherentDistributions.extremePoints ℝ≥0∞)
    (huniq : IsUniqueCoherentRep m μ ν) : IsMinimalCoherentRep μ ν := by
  have hm_prob : IsProbabilityMeasure m := isProbabilityMeasure_of_mem_coherentDistributions hext.1
  have hfin_μ : IsFiniteMeasure μ :=
    isFiniteMeasure_of_le m (huniq.1.2 ▸ Measure.le_add_right le_rfl)
  have hfin_ν : IsFiniteMeasure ν :=
    isFiniteMeasure_of_le m (huniq.1.2 ▸ Measure.le_add_left le_rfl)
  refine ⟨huniq.1.1, fun μ' ν' hrep' hμ' hν' ↦ ?_⟩
  have hfin_μ' : IsFiniteMeasure μ' := isFiniteMeasure_of_le μ hμ'
  have hfin_ν' : IsFiniteMeasure ν' := isFiniteMeasure_of_le ν hν'
  let a : ℝ≥0∞ := (μ' + ν') univ
  have ha_le : a ≤ 1 := (add_le_add (hμ' univ) (hν' univ)).trans (by rw [← add_apply, ← huniq.1.2,
    measure_univ])
  have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha_le
  rcases eq_or_ne a 0 with ha0 | ha0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · simp only [ENNReal.ofReal_zero, zero_smul]
      exact Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp (ha0 ▸ le_self_add))
    · simp only [ENNReal.ofReal_zero, zero_smul]
      exact Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp (ha0 ▸ le_add_self))
  rcases eq_or_lt_of_le ha_le with ha1 | ha1
  · have htot : (μ - μ') univ + (ν - ν') univ = 0 := by
      refine (ENNReal.add_left_inj ha_top).mp ?_
      calc
        (μ - μ') univ + (ν - ν') univ + a
          = ((μ - μ' + μ') + (ν - ν' + ν')) univ := by simp only [a, add_apply]; abel
        _ = m univ := by
            rw [Measure.sub_add_cancel_of_le hμ', Measure.sub_add_cancel_of_le hν', huniq.1.2]
        _ = 0 + a := by rw [measure_univ, zero_add, ha1]
    have hμ_sub : μ - μ' = 0 :=
      Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp (htot ▸ le_self_add))
    have hν_sub : ν - ν' = 0 :=
      Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp (htot ▸ le_add_self))
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · rw [ENNReal.ofReal_one, one_smul, ← Measure.sub_add_cancel_of_le hμ', hμ_sub, zero_add]
    · rw [ENNReal.ofReal_one, one_smul, ← Measure.sub_add_cancel_of_le hν', hν_sub, zero_add]
  · let b : ℝ≥0∞ := 1 - a
    have ha_pos : 0 < a := pos_iff_ne_zero.mpr ha0
    have hb_pos : 0 < b := tsub_pos_of_lt ha1
    have hab : a + b = 1 := add_tsub_cancel_of_le ha_le
    have hb_top : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have hcomp_rep : (μ - μ', ν - ν') ∈ coherentRepSet :=
      sub_mem_coherentRepSet hrep' huniq.1.1 hμ' hν'
    have hcomp_sum : (μ - μ' + (ν - ν')) + (μ' + ν') = m := by
      calc
        (μ - μ' + (ν - ν')) + (μ' + ν')
          = (μ - μ' + μ') + (ν - ν' + ν') := add_add_add_comm _ _ _ _
        _ = μ + ν := by rw [Measure.sub_add_cancel_of_le hμ', Measure.sub_add_cancel_of_le hν']
        _ = m := huniq.1.2.symm
    have hcomp_univ : (μ - μ' + (ν - ν')) univ = b := by
      refine (ENNReal.add_left_inj ha_top).mp ?_
      calc (μ - μ' + (ν - ν')) univ + a = ((μ - μ' + (ν - ν')) + (μ' + ν')) univ := rfl
        _ = 1 := by rw [hcomp_sum, measure_univ]
        _ = b + a := (tsub_add_cancel_of_le ha_le).symm
    let m₁ := a⁻¹ • μ' + a⁻¹ • ν'
    let m₂ := b⁻¹ • (μ - μ') + b⁻¹ • (ν - ν')
    have hm₁_prob : IsProbabilityMeasure m₁ := ⟨by
      dsimp [m₁]; rw [← smul_add, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel ha0 ha_top]⟩
    have hm₂_prob : IsProbabilityMeasure m₂ := ⟨by
      dsimp [m₂]; rw [← smul_add, smul_apply, smul_eq_mul, hcomp_univ,
        ENNReal.inv_mul_cancel hb_pos.ne' hb_top]⟩
    have hm₁_coh : m₁ ∈ coherentDistributions :=
      mem_coherentDistributions_iff_exists_rep.mpr
        ⟨a⁻¹ • μ', a⁻¹ • ν', smul_mem_coherentRepSet hrep' a⁻¹, rfl⟩
    have hm₂_coh : m₂ ∈ coherentDistributions :=
      mem_coherentDistributions_iff_exists_rep.mpr
        ⟨b⁻¹ • (μ - μ'), b⁻¹ • (ν - ν'), smul_mem_coherentRepSet hcomp_rep b⁻¹, rfl⟩
    have hseg : m ∈ openSegment ℝ≥0∞ m₁ m₂ := by
      refine ⟨a, b, ha_pos, hb_pos, hab, ?_⟩
      dsimp [m₁, m₂]
      rw [← smul_add a⁻¹, ← smul_add b⁻¹, smul_smul, ENNReal.mul_inv_cancel ha0 ha_top, one_smul,
        smul_smul, ENNReal.mul_inv_cancel hb_pos.ne' hb_top, one_smul, add_comm, hcomp_sum]
    obtain ⟨hμ₁_eq, hν₁_eq⟩ := huniq.2 (a⁻¹ • μ') (a⁻¹ • ν') (smul_mem_coherentRepSet hrep' a⁻¹)
      (hext.2 hm₁_coh hm₂_coh hseg).symm
    refine ⟨a.toReal, ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using ha_le)⟩, ?_, ?_⟩
    · rw [ENNReal.ofReal_toReal ha_top, ← hμ₁_eq, smul_smul,
        ENNReal.mul_inv_cancel ha0 ha_top, one_smul]
    · rw [ENNReal.ofReal_toReal ha_top, ← hν₁_eq, smul_smul,
        ENNReal.mul_inv_cancel ha0 ha_top, one_smul]

/-- Extremality criterion for bivariate coherent distributions: a coherent distribution
$m \in \mathcal{C}$ is an extreme point of $\mathcal{C}$ if and only if $m$ admits a unique and
minimal coherent representation $(\mu, \nu) \in \mathcal{R}$. -/
theorem mem_extremePoints_coherentDistributions_iff
    {m : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hm : m ∈ coherentDistributions) :
    m ∈ coherentDistributions.extremePoints ℝ≥0∞ ↔
      ∃ μ ν, IsUniqueCoherentRep m μ ν ∧ IsMinimalCoherentRep μ ν := by
  have hm_prob : IsProbabilityMeasure m := isProbabilityMeasure_of_mem_coherentDistributions hm
  constructor
  · intro hext
    obtain ⟨μ, ν, hrep, hm_eq⟩ := mem_coherentDistributions_iff_exists_rep.mp hm
    have huniq := isUniqueCoherentRep_of_mem_extremePoints hext ⟨hrep, hm_eq⟩
    exact ⟨μ, ν, huniq, isMinimalCoherentRep_of_mem_extremePoints hext huniq⟩
  · rintro ⟨μ, ν, huniq, hmin⟩
    rw [mem_extremePoints_iff_left]
    refine ⟨hm, fun m₁ hm₁ m₂ hm₂ ⟨a, b, ha, _, hab, hcomb⟩ ↦ ?_⟩
    have hm₁_prob : IsProbabilityMeasure m₁ := isProbabilityMeasure_of_mem_coherentDistributions hm₁
    have hm₂_prob : IsProbabilityMeasure m₂ := isProbabilityMeasure_of_mem_coherentDistributions hm₂
    have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
    obtain ⟨μ₁, ν₁, hrep₁, rfl⟩ := mem_coherentDistributions_iff_exists_rep.mp hm₁
    obtain ⟨μ₂, ν₂, hrep₂, rfl⟩ := mem_coherentDistributions_iff_exists_rep.mp hm₂
    have hcomb_rep : (a • μ₁ + b • μ₂, a • ν₁ + b • ν₂) ∈ coherentRepSet :=
      add_mem_coherentRepSet (smul_mem_coherentRepSet hrep₁ a) (smul_mem_coherentRepSet hrep₂ b)
    have hcomb_sum : m = (a • μ₁ + b • μ₂) + (a • ν₁ + b • ν₂) := by
      rw [add_add_add_comm, ← smul_add, ← smul_add, hcomb]
    obtain ⟨hμ_eq, hν_eq⟩ := huniq.2 _ _ hcomb_rep hcomb_sum
    obtain ⟨α, _, hα_μ, hα_ν⟩ := hmin.2 (a • μ₁) (a • ν₁) (smul_mem_coherentRepSet hrep₁ a)
      (hμ_eq ▸ Measure.le_add_right le_rfl) (hν_eq ▸ Measure.le_add_right le_rfl)
    have hα_m : a • (μ₁ + ν₁) = ENNReal.ofReal α • m := by
      rw [smul_add, hα_μ, hα_ν, ← smul_add, ← huniq.1.2]
    have ha_eq : ENNReal.ofReal α = a := by
      simpa only [smul_apply, smul_eq_mul, measure_univ, mul_one] using
        (congrArg (fun ρ : Measure _ ↦ ρ univ) hα_m).symm
    rw [ha_eq] at hα_m
    calc
      μ₁ + ν₁ = (a⁻¹ * a) • (μ₁ + ν₁) := by rw [ENNReal.inv_mul_cancel ha.ne' ha_top, one_smul]
      _ = a⁻¹ • (a • (μ₁ + ν₁)) := (smul_smul _ _ _).symm
      _ = a⁻¹ • (a • m) := by rw [hα_m]
      _ = m := by rw [smul_smul, ENNReal.inv_mul_cancel ha.ne' ha_top, one_smul]

/-- Universal-quantifier form of the extremality criterion: $m \in \mathcal{C}$ is an extreme point
of $\mathcal{C}$ if and only if every coherent representation $(\mu, \nu)$ of $m$ is both unique
and minimal. -/
theorem mem_extremePoints_coherentDistributions_iff_forall
    {m : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hm : m ∈ coherentDistributions) :
    m ∈ coherentDistributions.extremePoints ℝ≥0∞ ↔
      ∀ μ ν, IsCoherentRep m μ ν → IsUniqueCoherentRep m μ ν ∧ IsMinimalCoherentRep μ ν := by
  have hm_prob : IsProbabilityMeasure m := isProbabilityMeasure_of_mem_coherentDistributions hm
  rw [mem_extremePoints_coherentDistributions_iff hm]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨μ₀, ν₀, huniq₀, hmin₀⟩ μ ν hrep
    obtain ⟨rfl, rfl⟩ := huniq₀.2 μ ν hrep.1 hrep.2; exact ⟨huniq₀, hmin₀⟩
  · obtain ⟨μ, ν, hrep, hm_eq⟩ := mem_coherentDistributions_iff_exists_rep.mp hm
    exact ⟨μ, ν, h μ ν ⟨hrep, hm_eq⟩⟩

private lemma openSegment_nnreal_eq_ennreal
    (m₁ m₂ : Measure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :
    openSegment ℝ≥0 m₁ m₂ = openSegment ℝ≥0∞ m₁ m₂ := by
  ext m; constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a, b, ENNReal.coe_pos.mpr ha, ENNReal.coe_pos.mpr hb, by exact_mod_cast hab, rfl⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
    have hb_top : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
    refine ⟨a.toNNReal, b.toNNReal, ENNReal.toNNReal_pos ha.ne' ha_top,
      ENNReal.toNNReal_pos hb.ne' hb_top, ?_, ?_⟩
    · apply ENNReal.coe_injective
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal ha_top, ENNReal.coe_toNNReal hb_top, hab,
        ENNReal.coe_one]
    · change (a.toNNReal : ℝ≥0∞) • m₁ + (b.toNNReal : ℝ≥0∞) • m₂ = a • m₁ + b • m₂
      rw [ENNReal.coe_toNNReal ha_top, ENNReal.coe_toNNReal hb_top]

/-- The $\mathbb{R}_{\ge 0}$-extreme points and $\mathbb{R}_{\ge 0, \infty}$-extreme points of
`ProbabilityTheory.coherentDistributions` coincide. -/
theorem extremePoints_coherentDistributions_nnreal_eq :
    coherentDistributions.extremePoints ℝ≥0 = coherentDistributions.extremePoints ℝ≥0∞ := by
  ext m; simp only [mem_extremePoints_iff_left, openSegment_nnreal_eq_ennreal]

private lemma isFiniteMeasure_ennreal_smul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ⊤) : IsFiniteMeasure (c • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ univ)⟩

private instance instIsFiniteMeasureOfRealSMul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (r : ℝ) : IsFiniteMeasure (ENNReal.ofReal r • μ) :=
  isFiniteMeasure_ennreal_smul μ ENNReal.ofReal_ne_top

private lemma toSignedMeasure_ennreal_ofReal_smul
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.ofReal r • μ).toSignedMeasure = r • μ.toSignedMeasure := by
  ext s hs
  change (r.toNNReal • μ).toSignedMeasure s = (r • μ.toSignedMeasure) s
  rw [Measure.toSignedMeasure_smul, smul_apply, smul_apply,
    Measure.toSignedMeasure_apply_measurable hs, NNReal.smul_def, Real.coe_toNNReal r hr,
    smul_eq_mul]

/-- Real vector-space extreme-point bridge: a finite Borel measure $m$ on $[0, 1]^2$ is an extreme
point of $\mathcal{C}$ if and only if its associated `SignedMeasure` is an $\mathbb{R}$-extreme
point of the image of `ProbabilityTheory.coherentProbMeasures` in `SignedMeasure`. -/
theorem toSignedMeasure_mem_extremePoints_iff
    {m : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure m] :
    m.toSignedMeasure ∈
        ((fun P : ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ↦
          P.toMeasure.toSignedMeasure) '' coherentProbMeasures).extremePoints ℝ ↔
      m ∈ coherentDistributions.extremePoints ℝ≥0∞ := by
  simp only [mem_extremePoints_iff_left, mem_image, mem_coherentProbMeasures_iff]
  constructor
  · rintro ⟨⟨P, hP, hPm⟩, hext⟩
    have hm_eq : P.toMeasure = m := Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp hPm
    refine ⟨hm_eq ▸ hP, fun m₁ hm₁ m₂ hm₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hm₁_prob : IsProbabilityMeasure m₁ := isProbabilityMeasure_of_mem_coherentDistributions hm₁
    have hm₂_prob : IsProbabilityMeasure m₂ := isProbabilityMeasure_of_mem_coherentDistributions hm₂
    let P₁ : ProbabilityMeasure _ := ⟨m₁, hm₁_prob⟩
    let P₂ : ProbabilityMeasure _ := ⟨m₂, hm₂_prob⟩
    have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
    have hb_top : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
    have hfin₁ : IsFiniteMeasure (a • m₁) := isFiniteMeasure_ennreal_smul m₁ ha_top
    have hfin₂ : IsFiniteMeasure (b • m₂) := isFiniteMeasure_ennreal_smul m₂ hb_top
    have hseg_real : m.toSignedMeasure ∈
        openSegment ℝ P₁.toMeasure.toSignedMeasure P₂.toMeasure.toSignedMeasure := by
      refine ⟨a.toReal, b.toReal, ENNReal.toReal_pos ha.ne' ha_top,
        ENNReal.toReal_pos hb.ne' hb_top, ?_, ?_⟩
      · rw [← ENNReal.toReal_add ha_top hb_top, hab, ENNReal.toReal_one]
      · have hsmul₁ : a.toReal • P₁.toMeasure.toSignedMeasure = (a • m₁).toSignedMeasure := by
          rw [← toSignedMeasure_ennreal_ofReal_smul P₁.toMeasure ENNReal.toReal_nonneg]
          exact Measure.toSignedMeasure_congr (by dsimp [P₁]; rw [ENNReal.ofReal_toReal ha_top])
        have hsmul₂ : b.toReal • P₂.toMeasure.toSignedMeasure = (b • m₂).toSignedMeasure := by
          rw [← toSignedMeasure_ennreal_ofReal_smul P₂.toMeasure ENNReal.toReal_nonneg]
          exact Measure.toSignedMeasure_congr (by dsimp [P₂]; rw [ENNReal.ofReal_toReal hb_top])
        rw [hsmul₁, hsmul₂, ← Measure.toSignedMeasure_add]
        exact Measure.toSignedMeasure_congr hcomb
    exact Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
      (hext _ ⟨P₁, hm₁, rfl⟩ _ ⟨P₂, hm₂, rfl⟩ hseg_real)
  · rintro ⟨hm, hext⟩
    refine ⟨⟨⟨m, isProbabilityMeasure_of_mem_coherentDistributions hm⟩, hm, rfl⟩, ?_⟩
    rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    have hseg_enn : m ∈ openSegment ℝ≥0∞ P₁.toMeasure P₂.toMeasure := by
      refine ⟨ENNReal.ofReal a, ENNReal.ofReal b, ENNReal.ofReal_pos.mpr ha,
        ENNReal.ofReal_pos.mpr hb, ?_, ?_⟩
      · rw [← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one]
      · refine Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp ?_
        rw [Measure.toSignedMeasure_add, toSignedMeasure_ennreal_ofReal_smul _ ha.le,
          toSignedMeasure_ennreal_ofReal_smul _ hb.le, hcomb]
    exact Measure.toSignedMeasure_congr (hext _ hP₁ _ hP₂ hseg_enn)

end ExtremePoints

/-! ### Convexity and Weak* Compactness of $\mathcal{C}$ -/

section ConvexityAndCompactness

/-- The family $\mathcal{C}$ of bivariate coherent distributions is convex over
$\mathbb{R}_{\ge 0, \infty}$. -/
theorem convex_coherentDistributions_ennreal : Convex ℝ≥0∞ coherentDistributions := by
  rw [convex_iff_add_mem]
  intro m₁ hm₁ m₂ hm₂ a b _ _ hab
  have hm₁_prob : IsProbabilityMeasure m₁ := isProbabilityMeasure_of_mem_coherentDistributions hm₁
  have hm₂_prob : IsProbabilityMeasure m₂ := isProbabilityMeasure_of_mem_coherentDistributions hm₂
  have hm_prob : IsProbabilityMeasure (a • m₁ + b • m₂) := ⟨by simp [hab]⟩
  obtain ⟨μ₁, ν₁, hrep₁, rfl⟩ := mem_coherentDistributions_iff_exists_rep.mp hm₁
  obtain ⟨μ₂, ν₂, hrep₂, rfl⟩ := mem_coherentDistributions_iff_exists_rep.mp hm₂
  refine mem_coherentDistributions_iff_exists_rep.mpr
    ⟨a • μ₁ + b • μ₂, a • ν₁ + b • ν₂,
      add_mem_coherentRepSet (smul_mem_coherentRepSet hrep₁ a) (smul_mem_coherentRepSet hrep₂ b),
      ?_⟩
  rw [add_add_add_comm, ← smul_add, ← smul_add]

/-- The family $\mathcal{C}$ of bivariate coherent distributions is convex over
$\mathbb{R}_{\ge 0}$. -/
theorem convex_coherentDistributions_nnreal : Convex ℝ≥0 coherentDistributions := by
  rw [convex_iff_add_mem]
  intro m₁ hm₁ m₂ hm₂ a b _ _ hab
  exact convex_coherentDistributions_ennreal hm₁ hm₂ zero_le zero_le (by exact_mod_cast hab)

/-- The image of `ProbabilityTheory.coherentProbMeasures` in `SignedMeasure` is convex over
$\mathbb{R}$. -/
theorem convex_image_toSignedMeasure_coherentDistributions :
    Convex ℝ ((fun P : ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ↦
      P.toMeasure.toSignedMeasure) '' coherentProbMeasures) := by
  rw [convex_iff_add_mem]
  rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ a b ha hb hab
  have hab_enn : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  let m := ENNReal.ofReal a • P₁.toMeasure + ENNReal.ofReal b • P₂.toMeasure
  have hm_coh : m ∈ coherentDistributions :=
    convex_coherentDistributions_ennreal hP₁ hP₂ zero_le zero_le hab_enn
  refine ⟨⟨m, isProbabilityMeasure_of_mem_coherentDistributions hm_coh⟩, hm_coh, ?_⟩
  simp only [ProbabilityMeasure.coe_mk]
  rw [Measure.toSignedMeasure_add, toSignedMeasure_ennreal_ofReal_smul _ ha,
    toSignedMeasure_ennreal_ofReal_smul _ hb]

private lemma lintegral_eq_iff_forall_bcf {ρ₁ ρ₂ : Measure (Icc (0 : ℝ) 1)}
    [IsFiniteMeasure ρ₁] :
    (∀ A : Set (Icc (0 : ℝ) 1), MeasurableSet A →
      ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂ρ₁ = ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂ρ₂) ↔
      ∀ f : Icc (0 : ℝ) 1 →ᵇ ℝ≥0,
        ∫⁻ x, ENNReal.ofReal (1 - (x : ℝ)) * (f x : ℝ≥0∞) ∂ρ₁ =
          ∫⁻ x, ENNReal.ofReal (x : ℝ) * (f x : ℝ≥0∞) ∂ρ₂ := by
  let w₁ : Icc (0 : ℝ) 1 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 - (x : ℝ))
  let w₂ : Icc (0 : ℝ) 1 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (x : ℝ)
  have hw₁ : Measurable w₁ := by fun_prop
  have hw₂ : Measurable w₂ := by fun_prop
  have hfin : IsFiniteMeasure (ρ₁.withDensity w₁) :=
    ⟨by rw [withDensity_apply _ .univ]; exact (setLIntegral_unit_sub_ne_top ρ₁ univ).lt_top⟩
  have hwd : (∀ A : Set (Icc (0 : ℝ) 1), MeasurableSet A →
      ∫⁻ x in A, w₁ x ∂ρ₁ = ∫⁻ x in A, w₂ x ∂ρ₂) ↔
      ρ₁.withDensity w₁ = ρ₂.withDensity w₂ := by
    refine ⟨fun h ↦ Measure.ext fun A hA ↦ ?_, fun h A hA ↦ ?_⟩
    · rw [withDensity_apply _ hA, withDensity_apply _ hA, h A hA]
    · simpa only [withDensity_apply _ hA] using congrArg (fun ν : Measure _ ↦ ν A) h
  rw [hwd]
  refine ⟨fun h f ↦ ?_, fun h ↦ ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  · have h1 := lintegral_withDensity_eq_lintegral_mul ρ₁ hw₁ f.measurable_coe_ennreal_comp
    have h2 := lintegral_withDensity_eq_lintegral_mul ρ₂ hw₂ f.measurable_coe_ennreal_comp
    simp only [Pi.mul_apply, w₁, w₂] at h1 h2
    rw [← h1, ← h2, h]
  · rw [lintegral_withDensity_eq_lintegral_mul _ hw₁ f.measurable_coe_ennreal_comp,
      lintegral_withDensity_eq_lintegral_mul _ hw₂ f.measurable_coe_ennreal_comp]
    simpa only [Pi.mul_apply, w₁, w₂] using h f

private lemma isClosed_coherentRepSet_finiteMeasure :
    IsClosed {p : FiniteMeasure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ×
        FiniteMeasure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) |
      (p.1.toMeasure, p.2.toMeasure) ∈ coherentRepSet} := by
  let F₁ (f : Icc (0 : ℝ) 1 →ᵇ ℝ≥0) : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ≥0) :=
    ⟨fun z ↦ ⟨(1 - (z.1 : ℝ)) * (f z.1 : ℝ), mul_nonneg (sub_nonneg.mpr z.1.2.2) (f z.1).2⟩,
      Continuous.subtype_mk ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (NNReal.continuous_coe.comp (f.continuous.comp continuous_fst))) _⟩
  let F₂ (f : Icc (0 : ℝ) 1 →ᵇ ℝ≥0) : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ≥0) :=
    ⟨fun z ↦ ⟨(z.1 : ℝ) * (f z.1 : ℝ), mul_nonneg z.1.2.1 (f z.1).2⟩,
      Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
        (NNReal.continuous_coe.comp (f.continuous.comp continuous_fst))) _⟩
  let G₁ (g : Icc (0 : ℝ) 1 →ᵇ ℝ≥0) : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ≥0) :=
    ⟨fun z ↦ ⟨(1 - (z.2 : ℝ)) * (g z.2 : ℝ), mul_nonneg (sub_nonneg.mpr z.2.2.2) (g z.2).2⟩,
      Continuous.subtype_mk ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        (NNReal.continuous_coe.comp (g.continuous.comp continuous_snd))) _⟩
  let G₂ (g : Icc (0 : ℝ) 1 →ᵇ ℝ≥0) : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ≥0) :=
    ⟨fun z ↦ ⟨(z.2 : ℝ) * (g z.2 : ℝ), mul_nonneg z.2.2.1 (g z.2).2⟩,
      Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).mul
        (NNReal.continuous_coe.comp (g.continuous.comp continuous_snd))) _⟩
  have hset : {p : FiniteMeasure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ×
        FiniteMeasure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) |
      (p.1.toMeasure, p.2.toMeasure) ∈ coherentRepSet} =
      (⋂ f : Icc (0 : ℝ) 1 →ᵇ ℝ≥0,
        {p | ∫⁻ z, (F₁ f z : ℝ≥0∞) ∂p.1.toMeasure = ∫⁻ z, (F₂ f z : ℝ≥0∞) ∂p.2.toMeasure}) ∩
      (⋂ g : Icc (0 : ℝ) 1 →ᵇ ℝ≥0,
        {p | ∫⁻ z, (G₁ g z : ℝ≥0∞) ∂p.1.toMeasure = ∫⁻ z, (G₂ g z : ℝ≥0∞) ∂p.2.toMeasure}) := by
    ext p
    rw [mem_ofPred_eq, mem_coherentRepSet_iff, lintegral_eq_iff_forall_bcf,
      lintegral_eq_iff_forall_bcf, mem_inter_iff, mem_iInter, mem_iInter]
    refine and_congr (forall_congr' fun f ↦ ?_) (forall_congr' fun g ↦ ?_)
    · rw [mem_ofPred_eq, Measure.fst, Measure.fst,
        lintegral_map (by fun_prop) measurable_fst, lintegral_map (by fun_prop) measurable_fst]
      have hF₁ (z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
          ENNReal.ofReal (1 - (z.1 : ℝ)) * (f z.1 : ℝ≥0∞) = (F₁ f z : ℝ≥0∞) := by
        have hcoe : ((F₁ f z : ℝ≥0) : ℝ) = (1 - (z.1 : ℝ)) * (f z.1 : ℝ) := rfl
        rw [← ENNReal.ofReal_coe_nnreal (p := F₁ f z), hcoe,
          ENNReal.ofReal_mul (sub_nonneg.mpr z.1.2.2), ENNReal.ofReal_coe_nnreal]
      have hF₂ (z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
          ENNReal.ofReal (z.1 : ℝ) * (f z.1 : ℝ≥0∞) = (F₂ f z : ℝ≥0∞) := by
        have hcoe : ((F₂ f z : ℝ≥0) : ℝ) = (z.1 : ℝ) * (f z.1 : ℝ) := rfl
        rw [← ENNReal.ofReal_coe_nnreal (p := F₂ f z), hcoe,
          ENNReal.ofReal_mul z.1.2.1, ENNReal.ofReal_coe_nnreal]
      simp_rw [hF₁, hF₂]
    · rw [mem_ofPred_eq, Measure.snd, Measure.snd,
        lintegral_map (by fun_prop) measurable_snd, lintegral_map (by fun_prop) measurable_snd]
      have hG₁ (z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
          ENNReal.ofReal (1 - (z.2 : ℝ)) * (g z.2 : ℝ≥0∞) = (G₁ g z : ℝ≥0∞) := by
        have hcoe : ((G₁ g z : ℝ≥0) : ℝ) = (1 - (z.2 : ℝ)) * (g z.2 : ℝ) := rfl
        rw [← ENNReal.ofReal_coe_nnreal (p := G₁ g z), hcoe,
          ENNReal.ofReal_mul (sub_nonneg.mpr z.2.2.2), ENNReal.ofReal_coe_nnreal]
      have hG₂ (z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
          ENNReal.ofReal (z.2 : ℝ) * (g z.2 : ℝ≥0∞) = (G₂ g z : ℝ≥0∞) := by
        have hcoe : ((G₂ g z : ℝ≥0) : ℝ) = (z.2 : ℝ) * (g z.2 : ℝ) := rfl
        rw [← ENNReal.ofReal_coe_nnreal (p := G₂ g z), hcoe,
          ENNReal.ofReal_mul z.2.2.1, ENNReal.ofReal_coe_nnreal]
      simp_rw [hG₁, hG₂]
  rw [hset]
  refine IsClosed.inter (isClosed_iInter fun f ↦ ?_) (isClosed_iInter fun g ↦ ?_)
  · exact isClosed_eq
      ((FiniteMeasure.continuous_lintegral_continuousMap (F₁ f)).comp continuous_fst)
      ((FiniteMeasure.continuous_lintegral_continuousMap (F₂ f)).comp continuous_snd)
  · exact isClosed_eq
      ((FiniteMeasure.continuous_lintegral_continuousMap (G₁ g)).comp continuous_fst)
      ((FiniteMeasure.continuous_lintegral_continuousMap (G₂ g)).comp continuous_snd)

/-- The set `ProbabilityTheory.coherentProbMeasures` of bivariate coherent probability measures on
$[0, 1]^2$ is compact in the topology of weak convergence of measures. -/
theorem isCompact_coherentProbMeasures : IsCompact coherentProbMeasures := by
  let B : Set (FiniteMeasure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := {μ | μ.mass ≤ 1}
  have hB : IsCompact B := isCompact_setOfPred_finiteMeasure_le_of_compactSpace _ 1
  let K := (B ×ˢ B) ∩ {p | (p.1.toMeasure, p.2.toMeasure) ∈ coherentRepSet}
  have hK : IsCompact K := (hB.prod hB).inter_right isClosed_coherentRepSet_finiteMeasure
  have himg_compact : IsCompact (((fun p ↦ p.1 + p.2) '' K) ∩ {m | m.mass = 1}) :=
    (hK.image continuous_add).inter_right
      (isClosed_eq FiniteMeasure.continuous_mass continuous_const)
  rw [(ProbabilityMeasure.toFiniteMeasure_isEmbedding _).isCompact_iff]
  convert himg_compact using 1
  ext m
  simp only [mem_image, mem_coherentProbMeasures_iff, mem_inter_iff, mem_ofPred_eq, K, B, mem_prod]
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨μ, ν, hrep, hm_eq⟩ := mem_coherentDistributions_iff_exists_rep.mp hP
    have hfin_μ : IsFiniteMeasure μ :=
      isFiniteMeasure_of_le P.toMeasure (hm_eq ▸ Measure.le_add_right le_rfl)
    have hfin_ν : IsFiniteMeasure ν :=
      isFiniteMeasure_of_le P.toMeasure (hm_eq ▸ Measure.le_add_left le_rfl)
    let μ' : FiniteMeasure _ := ⟨μ, hfin_μ⟩
    let ν' : FiniteMeasure _ := ⟨ν, hfin_ν⟩
    have hsum : μ' + ν' = P.toFiniteMeasure := Subtype.ext hm_eq.symm
    have hmass_sum : μ'.mass + ν'.mass = 1 := by
      have hadd : μ'.mass + ν'.mass = (μ' + ν').mass := by
        change μ' univ + ν' univ = (μ' + ν') univ; simp
      rw [hadd, hsum, P.mass_toFiniteMeasure]
    exact ⟨⟨(μ', ν'), ⟨⟨hmass_sum ▸ le_self_add, hmass_sum ▸ le_add_self⟩, hrep⟩, hsum⟩,
      P.mass_toFiniteMeasure⟩
  · rintro ⟨⟨⟨μ', ν'⟩, ⟨_, hrep⟩, rfl⟩, hmass⟩
    have hm_range : μ' + ν' ∈ range ProbabilityMeasure.toFiniteMeasure := by
      rw [ProbabilityMeasure.range_toFiniteMeasure]; exact hmass
    rcases hm_range with ⟨P, hP_eq⟩
    exact ⟨P, mem_coherentDistributions_iff_exists_rep.mpr
      ⟨μ'.toMeasure, ν'.toMeasure, hrep, congrArg FiniteMeasure.toMeasure hP_eq⟩, hP_eq⟩

/-- The set `ProbabilityTheory.coherentProbMeasures` of bivariate coherent probability measures on
$[0, 1]^2$ is closed in the topology of weak convergence of measures. -/
theorem isClosed_coherentProbMeasures : IsClosed coherentProbMeasures :=
  isCompact_coherentProbMeasures.isClosed

end ConvexityAndCompactness

end ProbabilityTheory
