/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Baptista, Gabriel Coutinho, Vitor
   Marques, "Unexpected Averages of Mixing Matrices", arXiv:2308.16378 (v1),
   https://arxiv.org/abs/2308.16378. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.AverageQuantumState
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import «Papers».arxiv_2308_16378.GeneralDensities
public import «Papers».arxiv_2308_16378.CharacteristicFunctions

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Cartesian Products and Average Quantum States for Generalized Mixing Matrices

This module formalizes Sections 5 and 6 of Baptista, Coutinho, and Marques,
*"Unexpected Averages of Mixing Matrices"* (`arXiv:2308.16378v1`), under standard Lean axioms.

## Main declarations

- **Covariance properties (`\label{propCovar}`)**:
  `propCovar`, `propCovar_abs_le_sqrt_variance`.
- **Cartesian-product trace identities & uniform-mixing obstructions (`\label{cartesian}`)**:
  `theorTracCovAvMixMat`, `theorTracCovAvMixMat_map`, `corTracCartProdSelf_sq_le`,
  `corTracCartProdSelf_uniform_bound`, `not_hasUniformAvgMixingWith_completeGraph_five_boxProd`.
- **Average quantum states & quantum channel properties (`\label{average}`)**:
  `avgQuantumState_eq_sum_diag_add_offDiag`, `propLinearMapProp_trace`,
  `propLinearMapProp_posSemidef`, `propLinearMapProp_unital`, `avgQuantumState_completelyPositive`.
- **Independent differences & Hilbert–Schmidt Gram-matrix duality (`\label{avstateAMM}`)**:
  `diffProb`, `avstateAMM`, `gramMatrix_of_identDistrib`,
  `avgMixingMatrix_sub_complex_posSemidef_of_identDistrib`,
  `avgMixingMatrix_sub_posSemidef_of_identDistrib`.

## Source correspondence

- **Section 5 (`Cartesian.tex`, Cartesian Products)**:
  - `\ref{propCovar}`: `propCovar`, `propCovar_abs_le_sqrt_variance`.
  - `\ref{theorTracCovAvMixMat}`: `theorTracCovAvMixMat`, `theorTracCovAvMixMat_map`.
  - `\ref{CorTracCartProdofX_X}`: `corTracCartProdSelf_sq_le`.
  - `\ref{corTracCartProdofX_X}`: `corTracCartProdSelf_uniform_bound`.
  - $K_5 \square K_5$ non-existence of uniform average mixing:
    `not_hasUniformAvgMixingWith_completeGraph_five_boxProd`.
- **Section 6 (`others.tex`, Average States)**:
  - `\ref{def:avg}` (with canonical carrier `SimpleGraph.avgQuantumState`):
    `avgQuantumState_eq_sum_diag_add_offDiag`.
  - `\ref{propLinearMapProp}` and complete positivity:
    `propLinearMapProp_trace`, `propLinearMapProp_posSemidef`, `propLinearMapProp_unital`,
    `avgQuantumState_completelyPositive`.
  - `\ref{diffProb}`: `diffProb`.
  - `\ref{avstateAMM}`: `avstateAMM`.
  - Hilbert–Schmidt Gram matrix and positive semidefiniteness for i.i.d. differences:
    `gramMatrix_of_identDistrib`, `avgMixingMatrix_sub_complex_posSemidef_of_identDistrib`,
    `avgMixingMatrix_sub_posSemidef_of_identDistrib`.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker Matrix Polynomial
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2308_16378

/-! ### Section 5: Cartesian Products -/

section CartesianProducts

/-- Cauchy–Schwarz inequality for covariance:
`|Cov[R, S]| ≤ √(Var(R) * Var(S))` for square-integrable real random variables. -/
theorem propCovar_abs_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {R S : Ω → ℝ} (hR : MemLp R 2 P) (hS : MemLp S 2 P) :
    |covariance R S P| ≤ Real.sqrt (variance R P * variance S P) := by
  let a := variance S P
  let b := covariance R S P
  let c := variance R P
  have ha_nonneg : 0 ≤ a := variance_nonneg S P
  have hpoly : ∀ t : ℝ, 0 ≤ c + 2 * (t * b) + t ^ 2 * a := by
    intro t
    have hvar : 0 ≤ variance (R + t • S) P := variance_nonneg (R + t • S) P
    have hadd := variance_add hR (hS.const_smul t)
    rw [covariance_smul_right, variance_smul] at hadd
    dsimp [a, b, c]
    linarith
  have hsq : b ^ 2 ≤ c * a := by
    rcases eq_or_lt_of_le ha_nonneg with ha0 | ha_pos
    · by_cases hb0 : b = 0
      · rw [hb0, ← ha0]
        norm_num
      · have hneg := hpoly (-(c + 1) / (2 * b))
        have hid :
            c + 2 * ((-(c + 1) / (2 * b)) * b) + (-(c + 1) / (2 * b)) ^ 2 * a = -1 := by
          rw [← ha0]
          field_simp
          ring
        linarith
    · have hmul : 0 ≤ (c + 2 * ((-b / a) * b) + (-b / a) ^ 2 * a) * a :=
        mul_nonneg (hpoly (-b / a)) ha_nonneg
      have hid : (c + 2 * ((-b / a) * b) + (-b / a) ^ 2 * a) * a = c * a - b ^ 2 := by
        field_simp
        ring
      linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Combined covariance properties: expectation expansion, bilinearity, symmetry, Cauchy–Schwarz
inequality, and self-covariance nonnegativity. -/
theorem propCovar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R R₁ R₂ S S₁ S₂ : Ω → ℝ}
    (hR : MemLp R 2 P) (hR₁ : MemLp R₁ 2 P) (hR₂ : MemLp R₂ 2 P)
    (hS : MemLp S 2 P) (hS₁ : MemLp S₁ 2 P) (hS₂ : MemLp S₂ 2 P) (c : ℝ) :
    (covariance R S P = (∫ ω, R ω * S ω ∂P) - (∫ ω, R ω ∂P) * (∫ ω, S ω ∂P)) ∧
      (covariance (fun ω ↦ R₁ ω + R₂ ω) S P = covariance R₁ S P + covariance R₂ S P) ∧
      (covariance R (fun ω ↦ S₁ ω + S₂ ω) P = covariance R S₁ P + covariance R S₂ P) ∧
      (covariance (fun ω ↦ c * R ω) S P = c * covariance R S P) ∧
      (covariance R (fun ω ↦ c * S ω) P = c * covariance R S P) ∧
      (covariance R S P = covariance S R P) ∧
      (|covariance R S P| ≤ Real.sqrt (variance R P * variance S P)) ∧
      (covariance R R P = variance R P ∧ 0 ≤ variance R P) :=
  ⟨by simpa [Pi.mul_apply] using covariance_eq_sub hR hS,
    covariance_add_left hR₁ hR₂ hS,
    covariance_add_right hR hS₁ hS₂,
    covariance_smul_left c,
    covariance_smul_right c,
    covariance_comm R S,
    propCovar_abs_le_sqrt_variance hR hS,
    ⟨covariance_self hR.aestronglyMeasurable.aemeasurable, variance_nonneg R P⟩⟩

private lemma integrable_finset_sum_real' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero α ℝ μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real' s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsum,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_trace_mixingMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∫ t, (G.mixingMatrix t).trace ∂μ) = (G.avgMixingMatrix μ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, SimpleGraph.avgMixingMatrix_apply]
  exact integral_finset_sum_real' Finset.univ (fun u t ↦ G.mixingMatrix t u u)
    fun u _ ↦ G.integrable_mixingMatrix_apply μ u u

/-- Trace of the generalized average mixing matrix of a Cartesian product `G □ H` under a
probability measure `μ` on `ℝ` in terms of the covariance of the instantaneous mixing traces. -/
theorem theorTracCovAvMixMat {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ((G □ H).avgMixingMatrix μ).trace =
      covariance (fun t ↦ (G.mixingMatrix t).trace)
        (fun t ↦ (H.mixingMatrix t).trace) μ +
        (G.avgMixingMatrix μ).trace * (H.avgMixingMatrix μ).trace := by
  have hcov := covariance_eq_sub
    (G.memLp_two_trace_mixingMatrix μ) (H.memLp_two_trace_mixingMatrix μ)
  rw [Pi.mul_def] at hcov
  simp_rw [← G.trace_mixingMatrix_boxProd H] at hcov
  rw [integral_trace_mixingMatrix (G □ H) μ, integral_trace_mixingMatrix G μ,
    integral_trace_mixingMatrix H μ] at hcov
  linarith

private lemma continuous_trace_mixingMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Continuous (fun t : ℝ ↦ (G.mixingMatrix t).trace) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply]
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert u s hu ih =>
    simp_rw [Finset.sum_insert hu]
    exact (G.continuous_mixingMatrix_apply u u).add ih

/-- Random-variable formulation of the Cartesian-product average mixing trace identity for a
measurable sampling variable `R : Ω → ℝ` on a probability space `(Ω, P)`. -/
theorem theorTracCovAvMixMat_map {V W Ω : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [MeasurableSpace Ω]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ} (hR : AEMeasurable R P) :
    ((G □ H).avgMixingMatrix (P.map R)).trace =
      covariance (fun ω ↦ (G.mixingMatrix (R ω)).trace)
        (fun ω ↦ (H.mixingMatrix (R ω)).trace) P +
        (G.avgMixingMatrix (P.map R)).trace * (H.avgMixingMatrix (P.map R)).trace := by
  have hmap : IsProbabilityMeasure (P.map R) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hR MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hcov :
      covariance (fun t ↦ (G.mixingMatrix t).trace)
          (fun t ↦ (H.mixingMatrix t).trace) (P.map R) =
        covariance (fun ω ↦ (G.mixingMatrix (R ω)).trace)
          (fun ω ↦ (H.mixingMatrix (R ω)).trace) P :=
    covariance_map (continuous_trace_mixingMatrix G).aestronglyMeasurable
      (continuous_trace_mixingMatrix H).aestronglyMeasurable hR
  rw [theorTracCovAvMixMat G H (P.map R), hcov]

/-- Quadratic trace lower bound for the Cartesian square `G □ G`:
`(tr(M̂_μ^G))^2 ≤ tr(M̂_μ^{G □ G})`. -/
theorem corTracCartProdSelf_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ((G.avgMixingMatrix μ).trace) ^ 2 ≤ ((G □ G).avgMixingMatrix μ).trace := by
  rw [theorTracCovAvMixMat G G μ,
    covariance_self (G.memLp_two_trace_mixingMatrix μ).aestronglyMeasurable.aemeasurable]
  have hvar : 0 ≤ variance (fun t ↦ (G.mixingMatrix t).trace) μ := variance_nonneg _ μ
  nlinarith

/-- Trace obstruction to uniform average mixing on `G □ G`: if `G □ G` admits uniform average
mixing under `μ`, then the trace of the standard average mixing matrix of `G` satisfies
`tr(M̂^G) ≤ (|V| + 1) / 2`. -/
theorem corTracCartProdSelf_uniform_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : (G □ G).HasUniformAvgMixingWith μ) :
    G.stdAvgMixingMatrix.trace ≤ ((Fintype.card V : ℝ) + 1) / 2 := by
  by_cases hV : Fintype.card V = 0
  · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    have htr : G.stdAvgMixingMatrix.trace = 0 := by simp [Matrix.trace]
    rw [htr, hV]; norm_num
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hV)
  have htr1 : ((G □ G).avgMixingMatrix μ).trace = 1 :=
    (G □ G).trace_avgMixingMatrix_of_hasUniformAvgMixingWith h
  have hsq := corTracCartProdSelf_sq_le G μ
  rw [htr1] at hsq
  have htr_le : (G.avgMixingMatrix μ).trace ≤ 1 := by nlinarith
  have htr_ge := theoPropertAvgMix_trace G μ
  linarith

private lemma trace_stdAvgMixingMatrix_completeGraph_lower {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] :
    ((1 : ℝ) + ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2) / (Fintype.card V : ℝ) ≤
      (⊤ : SimpleGraph V).stdAvgMixingMatrix.trace := by
  let G : SimpleGraph V := ⊤
  let θ₀ : ℝ := ((Fintype.card V - 1 : ℕ) : ℝ)
  have hchar :
      (G.adjMatrix ℝ).charpoly =
        (Polynomial.X - Polynomial.C θ₀) *
          (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (Fintype.card V - 1) := by
    simpa [G, θ₀, sub_neg_eq_add] using SimpleGraph.charpoly_adjMatrix_top (V := V) ℝ
  have hne1 : (Polynomial.X - Polynomial.C θ₀ : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero θ₀
  have hne2 : (Polynomial.X - Polynomial.C (-1 : ℝ) : ℝ[X]) ^ (Fintype.card V - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (-1 : ℝ))
  have hroots :
      (G.adjMatrix ℝ).charpoly.roots =
        {θ₀} + (Fintype.card V - 1) • ({(-1 : ℝ)} : Multiset ℝ) := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  have hθ_ne : θ₀ ≠ (-1 : ℝ) := by
    have h0 : (0 : ℝ) ≤ θ₀ := Nat.cast_nonneg _
    linarith
  have hcount0 : (G.adjMatrix ℝ).charpoly.roots.count θ₀ = 1 := by
    rw [hroots, Multiset.count_add, Multiset.count_singleton_self, Multiset.count_nsmul,
      Multiset.count_singleton, ite_eq_right hθ_ne, mul_zero, add_zero]
  have hcount1 : (G.adjMatrix ℝ).charpoly.roots.count (-1 : ℝ) = Fintype.card V - 1 := by
    rw [hroots, Multiset.count_add, Multiset.count_singleton, ite_eq_right hθ_ne.symm, zero_add,
      Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
  have hmem0 : θ₀ ∈ G.spectrumMultiset.toFinset := by
    rw [G.spectrumMultiset_def, Multiset.mem_toFinset, ← Multiset.count_pos, hcount0]
    exact Nat.one_pos
  have hsum_le :
      ((1 : ℝ) + ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2) ≤
        ∑ θ ∈ G.spectrumMultiset.toFinset,
          (((G.adjMatrix ℝ).charpoly.roots.count θ : ℝ) ^ 2) := by
    by_cases hmem1 : (-1 : ℝ) ∈ G.spectrumMultiset.toFinset
    · have hsub : ({θ₀, (-1 : ℝ)} : Finset ℝ) ⊆ G.spectrumMultiset.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hmem0
        · exact hmem1
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun θ : ℝ ↦ ((G.adjMatrix ℝ).charpoly.roots.count θ : ℝ) ^ 2)
        fun _ _ _ ↦ sq_nonneg _
      rw [Finset.sum_pair hθ_ne, hcount0, hcount1] at hpair
      simpa using hpair
    · have hnot_mem : (-1 : ℝ) ∉ (G.adjMatrix ℝ).charpoly.roots := by
        simpa [G.spectrumMultiset_def] using hmem1
      have hcnt0 : (G.adjMatrix ℝ).charpoly.roots.count (-1 : ℝ) = 0 :=
        Multiset.count_eq_zero.mpr hnot_mem
      have hcard_sub : Fintype.card V - 1 = 0 := hcount1.symm.trans hcnt0
      have hsub : ({θ₀} : Finset ℝ) ⊆ G.spectrumMultiset.toFinset :=
        Finset.singleton_subset_iff.mpr hmem0
      have hsgl := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun θ : ℝ ↦ ((G.adjMatrix ℝ).charpoly.roots.count θ : ℝ) ^ 2)
        fun _ _ _ ↦ sq_nonneg _
      rw [Finset.sum_singleton, hcount0] at hsgl
      simpa [hcard_sub] using hsgl
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact le_trans (div_le_div_of_nonneg_right hsum_le hn_pos.le)
    G.sum_sq_count_roots_div_card_le_trace_std

/-- Non-existence of uniform average mixing on `K_5 □ K_5` under any probability measure on `ℝ`. -/
theorem not_hasUniformAvgMixingWith_completeGraph_five_boxProd
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ¬ ((⊤ : SimpleGraph (Fin 5)) □ (⊤ : SimpleGraph (Fin 5))).HasUniformAvgMixingWith μ := by
  intro hunif
  have hle := corTracCartProdSelf_uniform_bound (⊤ : SimpleGraph (Fin 5)) hunif
  have hge := trace_stdAvgMixingMatrix_completeGraph_lower (V := Fin 5)
  simp only [Fintype.card_fin] at hle hge
  norm_num at hle hge
  linarith

end CartesianProducts

/-! ### Section 6: Average States -/

section AverageStates

/-- Diagonal and off-diagonal characteristic-function decomposition of `G.avgQuantumState μ D`
under a probability measure `μ` on `ℝ`. -/
theorem avgQuantumState_eq_sum_diag_add_offDiag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (D : Matrix V V ℂ) :
    G.avgQuantumState μ D =
      (∑ θ ∈ G.spectrumMultiset.toFinset,
        (G.spectralProj θ).map Complex.ofRealHom * D *
          (G.spectralProj θ).map Complex.ofRealHom) +
      ∑ p ∈ (G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset).filter
          (fun p ↦ p.1 ≠ p.2),
        charFun μ (p.1 - p.2) •
          ((G.spectralProj p.1).map Complex.ofRealHom * D *
            (G.spectralProj p.2).map Complex.ofRealHom) := by
  let S := G.spectrumMultiset.toFinset
  let f : ℝ → ℝ → Matrix V V ℂ := fun θ₁ θ₂ ↦
    charFun μ (θ₁ - θ₂) •
      ((G.spectralProj θ₁).map Complex.ofRealHom * D *
        (G.spectralProj θ₂).map Complex.ofRealHom)
  rw [G.avgQuantumState_def, ← Finset.sum_product']
  change ∑ p ∈ S ×ˢ S, f p.1 p.2 = _
  have hsplit :
      S ×ˢ S =
        ((S ×ˢ S).filter (fun p ↦ p.1 = p.2)) ∪
          ((S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    tauto
  have hdisj :
      Disjoint ((S ×ˢ S).filter (fun p ↦ p.1 = p.2))
        ((S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact h2 h1
  have hdiag :
      ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 = p.2), f p.1 p.2 =
        ∑ θ ∈ S,
          (G.spectralProj θ).map Complex.ofRealHom * D *
            (G.spectralProj θ).map Complex.ofRealHom := by
    refine Finset.sum_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        ext
        · exact h
        · exact (Finset.mem_filter.mp hp₁).2.symm.trans
            (h.trans (Finset.mem_filter.mp hp₂).2))
      (fun θ hθ ↦ ⟨(θ, θ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hθ, hθ⟩, rfl⟩, rfl⟩)
      (fun p hp ↦ by
        have hEq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        simp [f, hEq])
  conv_lhs => rw [hsplit, Finset.sum_union hdisj, hdiag]

private lemma sum_spectralProj_map_ofReal' {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] :
    ∑ θ ∈ G.spectrumMultiset.toFinset, (G.spectralProj θ).map Complex.ofRealHom = 1 := by
  have h1 := G.sum_spectralProj_eq_one
  rw [← G.spectrumMultiset_def] at h1
  ext u v
  have huv := congrArg (fun M : Matrix U U ℝ ↦ M u v) h1
  rw [Matrix.sum_apply, Matrix.one_apply] at huv
  simp only [Matrix.sum_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    ← Complex.ofReal_sum, huv, Matrix.one_apply]
  split_ifs <;> simp

private lemma integrable_finset_sum_complex {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero α E μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_complex s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsum,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma posSemidef_of_entry_eq_integral {I : Type*} [Fintype I]
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (U : ℝ → Matrix I I ℂ) (X M : Matrix I I ℂ)
    (hX : X.PosSemidef)
    (hU_conj : ∀ t : ℝ, (U t)ᴴ = U (-t))
    (hU_cont : Continuous U)
    (hU_bound : ∀ (t : ℝ) (i j : I), ‖U t i j‖ ≤ 1)
    (hM_eq : ∀ i j : I, M i j = ∫ t : ℝ, (U t * X * U (-t)) i j ∂μ) :
    M.PosSemidef := by
  classical
  have hunitary_pos (t : ℝ) : (U t * X * U (-t)).PosSemidef := by
    rw [← hU_conj t]
    exact hX.mul_mul_conjTranspose_same (U t)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, hM_eq j i, hM_eq i j]
    have hconj : star (∫ t : ℝ, (U t * X * U (-t)) j i ∂μ) =
        ∫ t : ℝ, star ((U t * X * U (-t)) j i) ∂μ := integral_conj.symm
    rw [Complex.star_def] at hconj ⊢
    rw [hconj]
    refine integral_congr_ae (ae_of_all μ fun t ↦ ?_)
    exact congrArg (fun N : Matrix I I ℂ ↦ N i j) (hunitary_pos t).isHermitian.eq
  · have hquad_eq (t : ℝ) :
        (star x ⬝ᵥ (U t * X * U (-t)) *ᵥ x) =
          ∑ i : I, ∑ j : I, (star x i * x j) * (U t * X * U (-t)) i j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_ij (i j : I) : Integrable (fun t : ℝ ↦ (U t * X * U (-t)) i j) μ := by
      refine Integrable.of_bound
        ((continuous_apply_apply i j |>.comp
          ((hU_cont.mul continuous_const).mul (hU_cont.comp continuous_neg))).aestronglyMeasurable)
        (∑ a : I, ∑ b : I, ‖X a b‖) (ae_of_all μ fun t ↦ ?_)
      simp only [Matrix.mul_apply]
      calc ‖∑ a : I, (∑ b : I, U t i b * X b a) * U (-t) a j‖
          ≤ ∑ a : I, ‖(∑ b : I, U t i b * X b a) * U (-t) a j‖ := norm_sum_le _ _
        _ ≤ ∑ a : I, ∑ b : I, ‖X b a‖ := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [norm_mul]
            calc ‖∑ b : I, U t i b * X b a‖ * ‖U (-t) a j‖
                ≤ (∑ b : I, ‖U t i b * X b a‖) * 1 :=
                  mul_le_mul (norm_sum_le _ _) (hU_bound (-t) a j) (norm_nonneg _)
                    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              _ ≤ ∑ b : I, ‖X b a‖ := by
                  rw [mul_one]
                  refine Finset.sum_le_sum fun b _ ↦ ?_
                  rw [norm_mul]
                  calc ‖U t i b‖ * ‖X b a‖
                      ≤ 1 * ‖X b a‖ := mul_le_mul_of_nonneg_right (hU_bound t i b) (norm_nonneg _)
                    _ = ‖X b a‖ := one_mul _
        _ = ∑ a : I, ∑ b : I, ‖X a b‖ := Finset.sum_comm
    have hquad_int :
        star x ⬝ᵥ M *ᵥ x =
          ∫ t : ℝ, star x ⬝ᵥ (U t * X * U (-t)) *ᵥ x ∂μ := by
      have hquad_M :
          star x ⬝ᵥ M *ᵥ x =
            ∑ i : I, ∑ j : I, (star x i * x j) * M i j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hquad_M]
      simp_rw [hquad_eq]
      have hterm_int (i j : I) :
          Integrable (fun t : ℝ ↦ (star x i * x j) * (U t * X * U (-t)) i j) μ :=
        (hint_ij i j).const_mul _
      have h1 : ∀ i ∈ Finset.univ,
          (∫ t : ℝ, ∑ j : I, (star x i * x j) * (U t * X * U (-t)) i j ∂μ) =
          ∑ j : I, (star x i * x j) * ∫ t : ℝ, (U t * X * U (-t)) i j ∂μ := by
        intro i _
        rw [integral_finset_sum_complex Finset.univ
          (fun j (t : ℝ) ↦ (star x i * x j) * (U t * X * U (-t)) i j) fun j _ ↦ hterm_int i j]
        simp_rw [integral_const_mul]
      have hsum_i : ∀ i ∈ Finset.univ,
          Integrable (fun t : ℝ ↦ ∑ j : I, (star x i * x j) * (U t * X * U (-t)) i j) μ :=
        fun i _ ↦ integrable_finset_sum_complex Finset.univ _ fun j _ ↦ hterm_int i j
      rw [integral_finset_sum_complex Finset.univ
        (fun i (t : ℝ) ↦ ∑ j : I, (star x i * x j) * (U t * X * U (-t)) i j) hsum_i]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [h1 i hi]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hM_eq i j]
    rw [hquad_int, Complex.nonneg_iff]
    have hpt (t : ℝ) : 0 ≤ star x ⬝ᵥ (U t * X * U (-t)) *ᵥ x :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hunitary_pos t)).2 x
    have hint_quad :
        Integrable (fun t : ℝ ↦ star x ⬝ᵥ (U t * X * U (-t)) *ᵥ x) μ := by
      simp_rw [hquad_eq]
      exact integrable_finset_sum_complex Finset.univ _ fun i _ ↦
        integrable_finset_sum_complex Finset.univ _ fun j _ ↦ (hint_ij i j).const_mul _
    refine ⟨?_, ?_⟩
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_quad]
      exact integral_nonneg fun t ↦ (Complex.nonneg_iff.mp (hpt t)).1
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_quad]
      have him_zero :
          (fun t : ℝ ↦ Complex.imCLM (star x ⬝ᵥ (U t * X * U (-t)) *ᵥ x)) = fun _ ↦ 0 :=
        funext fun t ↦ (Complex.nonneg_iff.mp (hpt t)).2.symm
      simp only [him_zero, integral_zero]

/-- `G.avgQuantumState μ` is trace-preserving for any probability measure `μ` on `ℝ`. -/
theorem propLinearMapProp_trace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (D : Matrix V V ℂ) :
    (G.avgQuantumState μ D).trace = D.trace := by
  let E : ℝ → Matrix V V ℂ := fun θ ↦ (G.spectralProj θ).map Complex.ofRealHom
  have htr : ∀ θ₁ θ₂ : ℝ, (E θ₁ * D * E θ₂).trace =
      if θ₁ = θ₂ then (D * E θ₁).trace else 0 := by
    intro θ₁ θ₂
    rw [Matrix.trace_mul_cycle, ← Matrix.map_mul, G.spectralProj_mul_spectralProj]
    by_cases h : θ₁ = θ₂
    · subst h
      simp only [↓reduceIte, E]
      exact Matrix.trace_mul_comm _ D
    · have h' : θ₂ ≠ θ₁ := Ne.symm h
      simp [h, h']
  simp only [SimpleGraph.avgQuantumState_def, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  change ∑ θ₁ ∈ G.spectrumMultiset.toFinset, ∑ θ₂ ∈ G.spectrumMultiset.toFinset,
      charFun μ (θ₁ - θ₂) * (E θ₁ * D * E θ₂).trace = D.trace
  simp_rw [htr]
  have hsum : ∑ θ₁ ∈ G.spectrumMultiset.toFinset,
      ∑ θ₂ ∈ G.spectrumMultiset.toFinset,
        charFun μ (θ₁ - θ₂) * (if θ₁ = θ₂ then (D * E θ₁).trace else 0) =
      ∑ θ₁ ∈ G.spectrumMultiset.toFinset, (D * E θ₁).trace := by
    refine Finset.sum_congr rfl fun θ₁ hθ₁ ↦ ?_
    simp [Finset.sum_ite_eq, hθ₁]
  rw [hsum]
  have hsumE : ∑ θ₁ ∈ G.spectrumMultiset.toFinset, E θ₁ = 1 := sum_spectralProj_map_ofReal' G
  calc ∑ θ₁ ∈ G.spectrumMultiset.toFinset, (D * E θ₁).trace
      = (∑ θ₁ ∈ G.spectrumMultiset.toFinset, D * E θ₁).trace := by rw [Matrix.trace_sum]
    _ = (D * ∑ θ₁ ∈ G.spectrumMultiset.toFinset, E θ₁).trace := by rw [← Finset.mul_sum]
    _ = (D * 1).trace := by rw [hsumE]
    _ = D.trace := by rw [mul_one]

/-- `G.avgQuantumState μ` preserves positive semidefiniteness for any finite measure `μ` on `ℝ`.
-/
theorem propLinearMapProp_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) [IsFiniteMeasure μ] {D : Matrix V V ℂ} (hD : D.PosSemidef) :
    (G.avgQuantumState μ D).PosSemidef := by
  refine posSemidef_of_entry_eq_integral μ G.quantumWalk D (G.avgQuantumState μ D) hD
    G.quantumWalk_conjTranspose
    (continuous_pi fun i ↦ continuous_pi fun j ↦ G.quantumWalk_continuous i j)
    G.norm_quantumWalk_apply_le_one
    (G.avgQuantumState_apply_eq_integral μ D)

/-- `G.avgQuantumState μ` is unital for any probability measure `μ` on `ℝ`. -/
theorem propLinearMapProp_unital {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    G.avgQuantumState μ 1 = 1 := by
  let E : ℝ → Matrix V V ℂ := fun θ ↦ (G.spectralProj θ).map Complex.ofRealHom
  have hmul : ∀ θ₁ θ₂ : ℝ, E θ₁ * (1 : Matrix V V ℂ) * E θ₂ =
      if θ₁ = θ₂ then E θ₁ else 0 := by
    intro θ₁ θ₂
    rw [mul_one, ← Matrix.map_mul, G.spectralProj_mul_spectralProj]
    by_cases h : θ₁ = θ₂
    · subst h; simp [E]
    · simp [h]
  change ∑ θ₁ ∈ G.spectrumMultiset.toFinset, ∑ θ₂ ∈ G.spectrumMultiset.toFinset,
      charFun μ (θ₁ - θ₂) • (E θ₁ * (1 : Matrix V V ℂ) * E θ₂) = 1
  simp_rw [hmul]
  have hsum : ∑ θ₁ ∈ G.spectrumMultiset.toFinset,
      ∑ θ₂ ∈ G.spectrumMultiset.toFinset,
        charFun μ (θ₁ - θ₂) • (if θ₁ = θ₂ then E θ₁ else 0) =
      ∑ θ₁ ∈ G.spectrumMultiset.toFinset, E θ₁ := by
    refine Finset.sum_congr rfl fun θ₁ hθ₁ ↦ ?_
    simp [Finset.sum_ite_eq, hθ₁]
  rw [hsum]
  exact sum_spectralProj_map_ofReal' G

/-- Complete positivity of `G.avgQuantumState μ`: for every finite ancillary system `W`,
`G.kroneckerAvgQuantumState W μ` preserves positive semidefiniteness. -/
theorem avgQuantumState_completelyPositive {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ (W : Type*) [Fintype W] [DecidableEq W] {X : Matrix (W × V) (W × V) ℂ},
      X.PosSemidef → (G.kroneckerAvgQuantumState W μ X).PosSemidef := by
  intro W _ _ X hX
  let U : ℝ → Matrix (W × V) (W × V) ℂ := fun t ↦ (1 : Matrix W W ℂ) ⊗ₖ G.quantumWalk t
  have hU_cont : Continuous U :=
    continuous_pi fun ⟨w₁, v₁⟩ ↦ continuous_pi fun ⟨w₂, v₂⟩ ↦ by
      simp only [U, Matrix.kronecker_apply]
      exact continuous_const.mul (G.quantumWalk_continuous v₁ v₂)
  refine posSemidef_of_entry_eq_integral μ U X (G.kroneckerAvgQuantumState W μ X) hX
    (fun t ↦ by
      ext ⟨w₁, v₁⟩ ⟨w₂, v₂⟩
      simp only [U, Matrix.conjTranspose_apply, Matrix.kronecker_apply, Complex.star_def,
        star_mul']
      have hconj := congrArg (fun M : Matrix V V ℂ ↦ M v₁ v₂) (G.quantumWalk_conjTranspose t)
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hconj
      rw [hconj]
      by_cases hw : w₁ = w₂
      · subst hw; simp
      · simp [hw, Ne.symm hw])
    hU_cont
    (fun t ⟨w₁, v₁⟩ ⟨w₂, v₂⟩ ↦ by
      simp only [U, Matrix.kronecker_apply]
      by_cases hw : w₁ = w₂
      · subst hw; simp [G.norm_quantumWalk_apply_le_one t v₁ v₂]
      · simp [hw])
    (G.kroneckerAvgQuantumState_apply_eq_integral W μ X)

/-- Characteristic function of the difference `R₂ - R₁` of two independent real random variables:
`φ_{R₂ - R₁}(w) = φ_{R₂}(w) * conj(φ_{R₁}(w))`. -/
theorem diffProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {R₁ R₂ : Ω → ℝ} (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P)
    (hIndep : IndepFun R₁ R₂ P) (w : ℝ) :
    charFun (P.map (fun ω ↦ R₂ ω - R₁ ω)) w =
      charFun (P.map R₂) w * starRingEnd ℂ (charFun (P.map R₁) w) := by
  have hsub : (fun ω ↦ R₂ ω - R₁ ω) = fun ω ↦ R₂ ω + (-R₁) ω := funext fun ω ↦ sub_eq_add_neg _ _
  have hindep' : IndepFun R₂ (-R₁) P := hIndep.symm.comp measurable_id measurable_neg
  rw [hsub]
  have hprod := congrArg (fun f : ℝ → ℂ ↦ f w)
    (hindep'.charFun_map_fun_add_eq_mul hR₂ hR₁.neg)
  simp only [Pi.mul_apply] at hprod
  rw [hprod]
  congr 1
  have hneg : (-R₁) = fun ω ↦ (-1 : ℝ) * R₁ ω := funext fun ω ↦ (neg_one_mul _).symm
  rw [hneg, charFun_map_mul_comp hR₁ (-1) w, neg_one_mul, charFun_neg]

private lemma trace_conjTranspose_avgQuantumState_mul_avgQuantumState
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ₁ μ₂ : Measure ℝ) (a b : V) :
    ((G.avgQuantumState μ₁ (Matrix.single a a (1 : ℂ)))ᴴ *
        G.avgQuantumState μ₂ (Matrix.single b b (1 : ℂ))).trace =
      ∑ θ₁ ∈ G.spectrumMultiset.toFinset, ∑ θ₂ ∈ G.spectrumMultiset.toFinset,
        (charFun μ₂ (θ₁ - θ₂) * starRingEnd ℂ (charFun μ₁ (θ₁ - θ₂))) *
          ((G.spectralProj θ₁ a b * G.spectralProj θ₂ a b : ℝ) : ℂ) := by
  let S := G.spectrumMultiset.toFinset
  let E : ℝ → Matrix V V ℂ := fun θ ↦ (G.spectralProj θ).map Complex.ofRealHom
  have hE_herm (θ : ℝ) : (E θ)ᴴ = E θ := by
    ext u v
    have ht := congrArg (fun M : Matrix V V ℝ ↦ M u v) (G.spectralProj_transpose θ)
    simp only [Matrix.transpose_apply] at ht
    simp [E, ht]
  have hE_mul (θ₁ θ₂ : ℝ) : E θ₁ * E θ₂ = if θ₁ = θ₂ then E θ₁ else 0 := by
    rw [← Matrix.map_mul, G.spectralProj_mul_spectralProj]
    split_ifs <;> simp [E]
  have hD_herm (v : V) : (Matrix.single v v (1 : ℂ))ᴴ = Matrix.single v v (1 : ℂ) := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  have hpsi1_conj :
      (G.avgQuantumState μ₁ (Matrix.single a a (1 : ℂ)))ᴴ =
        ∑ θ₁ ∈ S, ∑ θ₂ ∈ S,
          starRingEnd ℂ (charFun μ₁ (θ₁ - θ₂)) •
            (E θ₂ * Matrix.single a a (1 : ℂ) * E θ₁) := by
    rw [SimpleGraph.avgQuantumState_def, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun θ₁ _ ↦ ?_
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun θ₂ _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hE_herm θ₂, hD_herm a, hE_herm θ₁, mul_assoc]
  have hpsi2 :
      G.avgQuantumState μ₂ (Matrix.single b b (1 : ℂ)) =
        ∑ η₁ ∈ S, ∑ η₂ ∈ S,
          charFun μ₂ (η₁ - η₂) • (E η₁ * Matrix.single b b (1 : ℂ) * E η₂) := rfl
  have hterm_tr (θ₁ θ₂ η₁ η₂ : ℝ) :
      ((E θ₂ * Matrix.single a a (1 : ℂ) * E θ₁) *
        (E η₁ * Matrix.single b b (1 : ℂ) * E η₂)).trace =
      if θ₁ = η₁ ∧ θ₂ = η₂ then
        ((G.spectralProj θ₁ a b * G.spectralProj θ₂ a b : ℝ) : ℂ)
      else 0 := by
    have hassoc :
        (E θ₂ * Matrix.single a a (1 : ℂ) * E θ₁) * (E η₁ * Matrix.single b b (1 : ℂ) * E η₂) =
        E θ₂ * Matrix.single a a (1 : ℂ) * (E θ₁ * E η₁) * Matrix.single b b (1 : ℂ) * E η₂ := by
      simp only [mul_assoc]
    rw [hassoc, hE_mul θ₁ η₁]
    by_cases h1 : θ₁ = η₁
    · subst h1
      simp only [↓reduceIte]
      have hcyc :
          (E θ₂ * Matrix.single a a (1 : ℂ) * E θ₁ * Matrix.single b b (1 : ℂ) * E η₂).trace =
          (Matrix.single a a (1 : ℂ) * E θ₁ * Matrix.single b b (1 : ℂ) * (E η₂ * E θ₂)).trace :=
        by
        calc (E θ₂ * Matrix.single a a (1 : ℂ) * E θ₁ * Matrix.single b b (1 : ℂ) * E η₂).trace
            = ((E θ₂ * Matrix.single a a (1 : ℂ) * E θ₁ * Matrix.single b b (1 : ℂ)) *
                E η₂).trace := rfl
          _ = (E η₂ * (E θ₂ * Matrix.single a a (1 : ℂ) * E θ₁ *
                Matrix.single b b (1 : ℂ))).trace := Matrix.trace_mul_comm _ _
          _ = ((E η₂ * E θ₂) * (Matrix.single a a (1 : ℂ) * E θ₁ *
                Matrix.single b b (1 : ℂ))).trace := by simp only [mul_assoc]
          _ = (Matrix.single a a (1 : ℂ) * E θ₁ * Matrix.single b b (1 : ℂ) *
                (E η₂ * E θ₂)).trace := Matrix.trace_mul_comm _ _
      rw [hcyc, hE_mul η₂ θ₂]
      by_cases h2 : η₂ = θ₂
      · subst h2
        simp only [↓reduceIte, true_and]
        have htrace_prod :
            (Matrix.single a a (1 : ℂ) * E θ₁ * Matrix.single b b (1 : ℂ) * E η₂).trace =
              E θ₁ a b * E η₂ b a := by
          rw [Matrix.single_mul_mul_single, Matrix.trace_single_mul]
          simp [smul_eq_mul]
        rw [htrace_prod]
        have hE1 : E θ₁ a b = (G.spectralProj θ₁ a b : ℂ) := rfl
        have hE2 : E η₂ b a = (G.spectralProj η₂ a b : ℂ) := by
          have ht := congrArg (fun M : Matrix V V ℝ ↦ M b a) (G.spectralProj_transpose η₂)
          simp only [Matrix.transpose_apply] at ht
          simp [E, ht]
        rw [hE1, hE2, ← Complex.ofReal_mul]
      · simp [h2, Ne.symm h2]
    · simp [h1]
  rw [hpsi1_conj, hpsi2]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, hterm_tr]
  refine Finset.sum_congr rfl fun θ₁ hθ₁ ↦ Finset.sum_congr rfl fun θ₂ hθ₂ ↦ ?_
  have hη₁ : ∀ η₁ ∈ S, (∑ η₂ ∈ S,
      starRingEnd ℂ (charFun μ₁ (θ₁ - θ₂)) *
        (charFun μ₂ (η₁ - η₂) *
          (if θ₁ = η₁ ∧ θ₂ = η₂ then
            ((G.spectralProj θ₁ a b * G.spectralProj θ₂ a b : ℝ) : ℂ)
          else 0))) =
      if θ₁ = η₁ then
        (charFun μ₂ (θ₁ - θ₂) * starRingEnd ℂ (charFun μ₁ (θ₁ - θ₂))) *
          ((G.spectralProj θ₁ a b * G.spectralProj θ₂ a b : ℝ) : ℂ)
      else 0 := by
    intro η₁ _
    by_cases h1 : θ₁ = η₁
    · subst h1
      simp only [true_and, ↓reduceIte]
      have hterm2 : ∀ η₂ ∈ S,
          starRingEnd ℂ (charFun μ₁ (θ₁ - θ₂)) *
            (charFun μ₂ (θ₁ - η₂) *
              (if θ₂ = η₂ then
                ((G.spectralProj θ₁ a b * G.spectralProj θ₂ a b : ℝ) : ℂ)
              else 0)) =
          if θ₂ = η₂ then
            (charFun μ₂ (θ₁ - θ₂) * starRingEnd ℂ (charFun μ₁ (θ₁ - θ₂))) *
              ((G.spectralProj θ₁ a b * G.spectralProj θ₂ a b : ℝ) : ℂ)
          else 0 := by
        intro η₂ _
        by_cases h2 : θ₂ = η₂
        · subst h2; simp; ring
        · simp [h2]
      rw [Finset.sum_congr rfl hterm2, Finset.sum_ite_eq, ite_eq_left hθ₂]
    · simp [h1]
  rw [Finset.sum_congr rfl hη₁, Finset.sum_ite_eq, ite_eq_left hθ₁]

/-- Entries of the average mixing matrix under `R₂ - R₁` for independent real random variables
`R₁, R₂` as Hilbert–Schmidt inner products of average vertex density states `Matrix.single a a 1`.
-/
theorem avstateAMM {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {R₁ R₂ : Ω → ℝ} (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P)
    (hIndep : IndepFun R₁ R₂ P)
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    ((G.avgMixingMatrix (P.map (fun ω ↦ R₂ ω - R₁ ω)) a b : ℝ) : ℂ) =
      ((G.avgQuantumState (P.map R₁) (Matrix.single a a (1 : ℂ)))ᴴ *
        G.avgQuantumState (P.map R₂) (Matrix.single b b (1 : ℂ))).trace := by
  let ν := P.map (fun ω ↦ R₂ ω - R₁ ω)
  have hsub_meas : AEMeasurable (fun ω ↦ R₂ ω - R₁ ω) P := hR₂.sub hR₁
  have hPsub : IsProbabilityMeasure ν :=
    ⟨by
      dsimp only [ν]
      rw [Measure.map_apply_of_aemeasurable hsub_meas MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
  rw [trace_conjTranspose_avgQuantumState_mul_avgQuantumState G (P.map R₁) (P.map R₂) a b]
  let S := G.spectrumMultiset.toFinset
  have hterm :
      ∑ θ₁ ∈ S, ∑ θ₂ ∈ S,
        (charFun (P.map R₂) (θ₁ - θ₂) * starRingEnd ℂ (charFun (P.map R₁) (θ₁ - θ₂))) *
          ((G.spectralProj θ₁ a b * G.spectralProj θ₂ a b : ℝ) : ℂ) =
      ∑ θ₁ ∈ S, ∑ θ₂ ∈ S,
        ((charFun ν (θ₁ - θ₂)).re : ℂ) *
          ((G.spectralProj θ₁ a b * G.spectralProj θ₂ a b : ℝ) : ℂ) := by
    let g : ℝ → ℝ → ℂ := fun θ₁ θ₂ ↦
      charFun ν (θ₁ - θ₂) * ((G.spectralProj θ₁ a b * G.spectralProj θ₂ a b : ℝ) : ℂ)
    have hE2_sym (θ₁ θ₂ : ℝ) :
        ((G.spectralProj θ₂ a b * G.spectralProj θ₁ a b : ℝ) : ℂ) =
          ((G.spectralProj θ₁ a b * G.spectralProj θ₂ a b : ℝ) : ℂ) := by
      rw [mul_comm (G.spectralProj θ₂ a b)]
    have h1 :
        ∑ θ₁ ∈ S, ∑ θ₂ ∈ S,
          (charFun (P.map R₂) (θ₁ - θ₂) * starRingEnd ℂ (charFun (P.map R₁) (θ₁ - θ₂))) *
            ((G.spectralProj θ₁ a b * G.spectralProj θ₂ a b : ℝ) : ℂ) =
        ∑ θ₁ ∈ S, ∑ θ₂ ∈ S, g θ₁ θ₂ := by
      refine Finset.sum_congr rfl fun θ₁ _ ↦ Finset.sum_congr rfl fun θ₂ _ ↦ ?_
      rw [← diffProb hR₁ hR₂ hIndep]
    have h2 :
        (2 : ℂ) * ∑ θ₁ ∈ S, ∑ θ₂ ∈ S, g θ₁ θ₂ =
          ∑ θ₁ ∈ S, ∑ θ₂ ∈ S, (g θ₁ θ₂ + g θ₂ θ₁) := by
      rw [two_mul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_add_distrib]
    have h3 :
        ∑ θ₁ ∈ S, ∑ θ₂ ∈ S, (g θ₁ θ₂ + g θ₂ θ₁) =
          (2 : ℂ) * ∑ θ₁ ∈ S, ∑ θ₂ ∈ S,
            ((charFun ν (θ₁ - θ₂)).re : ℂ) *
              ((G.spectralProj θ₁ a b * G.spectralProj θ₂ a b : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ₂ _ ↦ ?_
      dsimp only [g]
      rw [hE2_sym θ₁ θ₂, ← add_mul, ← neg_sub θ₁ θ₂, charFun_neg, Complex.add_conj]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    exact h1.trans (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (h2.trans h3))
  rw [hterm]
  change (G.avgMixingMatrix ν a b : ℂ) = _
  rw [avgMixingMatrix_eq_charFun_grid G P (fun ω ↦ R₂ ω - R₁ ω) hsub_meas a b]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  rfl

/-- Gram-matrix representation of `M̂_{R₂ - R₁}` for independent identically distributed real
random variables `R₁, R₂`. -/
theorem gramMatrix_of_identDistrib {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R₁ R₂ : Ω → ℝ} (hIndep : IndepFun R₁ R₂ P) (hIdent : IdentDistrib R₁ R₂ P P)
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    (G.avgMixingMatrix (P.map (fun ω ↦ R₂ ω - R₁ ω)) a b : ℂ) =
      ((G.avgQuantumState (P.map R₁) (Matrix.single a a (1 : ℂ)))ᴴ *
        G.avgQuantumState (P.map R₁) (Matrix.single b b (1 : ℂ))).trace := by
  have h1 := avstateAMM hIdent.aemeasurable_fst hIdent.aemeasurable_snd hIndep G a b
  simpa [hIdent.map_eq] using h1

private lemma posSemidef_gramMatrix_trace {V W : Type*} [Finite V] [Fintype W]
    (Ψ : V → Matrix W W ℂ) :
    (Matrix.of fun a b ↦ ((Ψ a)ᴴ * Ψ b).trace).PosSemidef := by
  cases nonempty_fintype V
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · let S : Matrix W W ℂ := ∑ a : V, x a • Ψ a
    have hS_conj : Sᴴ = ∑ a : V, star (x a) • (Ψ a)ᴴ := by
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Matrix.conjTranspose_smul _ _
    have hquad :
        star x ⬝ᵥ (Matrix.of fun a b ↦ ((Ψ a)ᴴ * Ψ b).trace) *ᵥ x = (Sᴴ * S).trace := by
      calc star x ⬝ᵥ (Matrix.of fun a b ↦ ((Ψ a)ᴴ * Ψ b).trace) *ᵥ x
          = ∑ a : V, star (x a) * ∑ b : V, ((Ψ a)ᴴ * Ψ b).trace * x b := by
              simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
              congr! 2
        _ = ∑ a : V, ∑ b : V, (star (x a) * x b) * ((Ψ a)ᴴ * Ψ b).trace := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ ↦ by ring
        _ = (Sᴴ * S).trace := by
              rw [hS_conj, Finset.sum_mul, Matrix.trace_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum, Matrix.trace_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
                smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [hquad, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_mul']
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity

/-- Positive semidefiniteness of the complexified average mixing matrix under `R₂ - R₁` for
i.i.d. real random variables `R₁, R₂`, via its Hilbert–Schmidt Gram-matrix structure. -/
theorem avgMixingMatrix_sub_complex_posSemidef_of_identDistrib
    {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {R₁ R₂ : Ω → ℝ} (hIndep : IndepFun R₁ R₂ P) (hIdent : IdentDistrib R₁ R₂ P P)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.avgMixingMatrix (P.map (fun ω ↦ R₂ ω - R₁ ω))).map
      Complex.ofRealHom).PosSemidef := by
  let Ψ : V → Matrix V V ℂ :=
    fun a ↦ G.avgQuantumState (P.map R₁) (Matrix.single a a (1 : ℂ))
  have heq :
      (G.avgMixingMatrix (P.map (fun ω ↦ R₂ ω - R₁ ω))).map Complex.ofRealHom =
        Matrix.of fun a b ↦ ((Ψ a)ᴴ * Ψ b).trace := by
    ext a b
    simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.of_apply]
    exact gramMatrix_of_identDistrib hIndep hIdent G a b
  rw [heq]
  exact posSemidef_gramMatrix_trace Ψ

/-- Positive semidefiniteness of the real average mixing matrix under `R₂ - R₁` for i.i.d. real
random variables `R₁, R₂`. -/
theorem avgMixingMatrix_sub_posSemidef_of_identDistrib
    {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {R₁ R₂ : Ω → ℝ} (hIndep : IndepFun R₁ R₂ P) (hIdent : IdentDistrib R₁ R₂ P P)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.avgMixingMatrix (P.map (fun ω ↦ R₂ ω - R₁ ω))).PosSemidef := by
  have hc := avgMixingMatrix_sub_complex_posSemidef_of_identDistrib hIndep hIdent G
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hc ⊢
  refine ⟨theoPropertAvgMix_symm G _, fun x ↦ ?_⟩
  have hcx := hc.2 (fun i ↦ (x i : ℂ))
  have hcast :
      ((star x ⬝ᵥ G.avgMixingMatrix (P.map (fun ω ↦ R₂ ω - R₁ ω)) *ᵥ x : ℝ) : ℂ) =
        star (fun i ↦ (x i : ℂ)) ⬝ᵥ
          ((G.avgMixingMatrix (P.map (fun ω ↦ R₂ ω - R₁ ω))).map Complex.ofRealHom) *ᵥ
            (fun i ↦ (x i : ℂ)) := by
    simp [dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [← hcast] at hcx
  exact Complex.zero_le_real.mp hcx

end AverageStates

end Papers.arxiv_2308_16378
