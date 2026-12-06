module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Andreas Bärmann,
   Kristin Braun, Frauke Liers, Sebastian Pokutta, Oskar Schneider, Kartikey Sharma, Sebastian
   Tschuppik, "Data-driven Distributionally Robust Optimization over Time", arXiv:2304.05377v1,
   https://arxiv.org/abs/2304.05377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05377.DualReformulations

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Finite-Sample Guarantees and Asymptotic Convergence for DRO over Time

This module formalizes the probabilistic guarantees and asymptotic convergence theory of Aigner et
al. (*Data-driven Distributionally Robust Optimization over Time*, `arXiv:2304.05377v1`, Section
2.4 and Appendix A.1):

1. **Distribution inclusion (Lemma 6.1)**: finite-sample and uniform horizon-wide
   containment guarantees (`thm_dist_incl_l2`, `thm_dist_incl_kernel`, `thm_dist_incl_uniform_l2`,
   `thm_dist_incl_uniform_kernel`) for `l2AmbiguitySetSeq` and `kernelAmbiguitySetSeq`.
2. **Finite-sample out-of-sample guarantee (Lemma 6.2)**:
   `thm_finite_guaran`, `thm_finite_guaran_of_isDroOverTimeSeq`, and unconditional i.i.d.
   instantiations `thm_finite_guaran_l2` and `thm_finite_guaran_kernel`.
3. **Convergence of distributions (Lemma 6.4)**: `ambRadiusToTrue`, deterministic
   shrinking bounds (`ambRadiusToTrue_l2AmbiguitySet_le`, `ambRadiusToTrue_kernelAmbiguitySet_le`,
   `ambRadiusToTrue_ciAmbiguitySet_le`), radius decay limits (`tendsto_l2Radius_deltaSeq`,
   `tendsto_kernelRadius_deltaSeq`, `tendsto_ciRadius_deltaSeq`), and Borel–Cantelli almost-sure
   shrinkage `lem_conv_of_distr` with instantiations `lem_conv_of_distr_l2`,
   `lem_conv_of_distr_kernel`, and `lem_conv_of_distr_ci`.
4. **Asymptotic consistency (Theorem 2.2)**: `thm_asymp_consis`, compactness
   specialization `thm_asymp_consis_of_isCompact`, shifted-index (`P (t - 1) ω`) variants matching
   Algorithm 1, and instantiations for all three ambiguity-set families.
5. **Convergence of optimal solutions (Theorem 2.3)**: `thm_soln_conv`, existence of
   optimal cluster points `thm_soln_conv_exists`, shifted `IsDroOverTimeSeq` variants,
   instantiations for all three ambiguity-set families, and a joint `Fin 2` i.i.d. witness
   `exists_convergence_fin_two` on `fin2NonDiagKernel`.

## Main declarations

- `Papers.arxiv_2304_05377.thm_dist_incl_l2`,
  `Papers.arxiv_2304_05377.thm_dist_incl_kernel`,
  `Papers.arxiv_2304_05377.thm_dist_incl_uniform_l2`,
  `Papers.arxiv_2304_05377.thm_dist_incl_uniform_kernel`
- `Papers.arxiv_2304_05377.droInnerVal_eq_droOptVal_of_isMinOn`,
  `Papers.arxiv_2304_05377.expectedObj_le_droOptVal_of_mem_of_isMinOn`,
  `Papers.arxiv_2304_05377.thm_finite_guaran`,
  `Papers.arxiv_2304_05377.thm_finite_guaran_l2`,
  `Papers.arxiv_2304_05377.thm_finite_guaran_kernel`
- `Papers.arxiv_2304_05377.ambRadiusToTrue`,
  `Papers.arxiv_2304_05377.ambRadiusToTrue_l2AmbiguitySet_le`,
  `Papers.arxiv_2304_05377.ambRadiusToTrue_kernelAmbiguitySet_le`,
  `Papers.arxiv_2304_05377.ambRadiusToTrue_ciAmbiguitySet_le`,
  `Papers.arxiv_2304_05377.tendsto_l2Radius_deltaSeq`,
  `Papers.arxiv_2304_05377.tendsto_kernelRadius_deltaSeq`,
  `Papers.arxiv_2304_05377.tendsto_ciRadius_deltaSeq`,
  `Papers.arxiv_2304_05377.lem_conv_of_distr`,
  `Papers.arxiv_2304_05377.lem_conv_of_distr_l2`,
  `Papers.arxiv_2304_05377.lem_conv_of_distr_kernel`,
  `Papers.arxiv_2304_05377.lem_conv_of_distr_ci`
- `Papers.arxiv_2304_05377.thm_asymp_consis`,
  `Papers.arxiv_2304_05377.thm_asymp_consis_of_isCompact`,
  `Papers.arxiv_2304_05377.thm_asymp_consis_l2`,
  `Papers.arxiv_2304_05377.thm_asymp_consis_kernel`,
  `Papers.arxiv_2304_05377.thm_asymp_consis_ci`
- `Papers.arxiv_2304_05377.thm_soln_conv`,
  `Papers.arxiv_2304_05377.thm_soln_conv_exists`,
  `Papers.arxiv_2304_05377.thm_soln_conv_l2`,
  `Papers.arxiv_2304_05377.thm_soln_conv_kernel`,
  `Papers.arxiv_2304_05377.thm_soln_conv_ci`,
  `Papers.arxiv_2304_05377.exists_convergence_fin_two`

## Source correspondence

- `extension.tex`, Lemma 6.1: `thm_dist_incl_l2`, `thm_dist_incl_kernel`,
  `thm_dist_incl_uniform_finite_l2`, `thm_dist_incl_uniform_l2`,
  `thm_dist_incl_uniform_finite_kernel`, `thm_dist_incl_uniform_kernel`.
- `extension.tex`, Lemma 6.2: `thm_finite_guaran`,
  `thm_finite_guaran_of_isDroOverTimeSeq`, `thm_finite_guaran_l2`, `thm_finite_guaran_kernel`.
- `extension.tex`, Lemma 6.4: `ambRadiusToTrue`, `lem_conv_of_distr`,
  `lem_conv_of_distr_l2`, `lem_conv_of_distr_kernel`, `lem_conv_of_distr_ci`. The confidence
  interval radius bound `ambRadiusToTrue_ciAmbiguitySet_le_log` uses the sharp factor
  `4 * log (π * t / √(6 * δ))` inherited from `stdNormQuantile_sq_le`.
- `data_driven_dro_v2.tex`, Theorem 2.2 and `extension.tex`, Proof of
  Theorem 2.2: `abs_expectedObj_sub_expectedObj_le`, `thm_asymp_consis`,
  `thm_asymp_consis_of_isCompact`, `thm_asymp_consis_l2`, `thm_asymp_consis_kernel`,
  `thm_asymp_consis_ci`, plus shifted-index `P (t - 1) ω` variants (`thm_asymp_consis_shift*`).
  The Cauchy–Schwarz bound `abs_expectedObj_sub_expectedObj_le` carries the sharp factor
  `√|S| * G` from `∑ s, f x s ^ 2 ≤ |S| * G ^ 2`.
- `data_driven_dro_v2.tex`, Theorem 2.3 and `extension.tex`, Proof of
  Theorem 2.3: `thm_soln_conv`, `thm_soln_conv_exists`, `thm_soln_conv_l2`,
  `thm_soln_conv_kernel`, `thm_soln_conv_ci`, and shifted `IsDroOverTimeSeq` variants.

## Formalization notes

See `AmbiguitySets.lean` and `README.md#formalization-notes` for the `4 * log (π * t)` Gaussian
quantile note.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2304_05377

/-! ### 1. Distribution Inclusion Guarantees -/

section DistributionInclusion

/-- Distribution inclusion for $\ell_2$-norm ambiguity sets: at every round `t ≥ 1`,
`l2AmbiguitySetSeq X δ t ω` contains `pStar` with probability at least `1 - deltaSeq δ t`. -/
theorem thm_dist_incl_l2 {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → S}
    (hX : ∀ k, Measurable (X k)) (h_indep : iIndepFun X μ) {pStar : S → ℝ}
    (hpStar : pStar ∈ probSimplex S) (hlaw : ∀ k s, μ.real {ω | X k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ t : ℕ, 1 ≤ t → 1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ l2AmbiguitySetSeq X δ t ω} :=
  fun _ ht ↦ l2AmbiguitySetSeq_containment hX h_indep hpStar hlaw hδ0 hδ1 ht

/-- Distribution inclusion for kernel-based ambiguity sets: at every round `t ≥ 1`,
`kernelAmbiguitySetSeq M C X δ t ω` contains `pStar` with probability at least `1 - deltaSeq δ t`.
-/
theorem thm_dist_incl_kernel {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix S S ℝ} (hM : M.PosSemidef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    {X : ℕ → Ω → S} (hX : ∀ k, Measurable (X k)) (h_indep : iIndepFun X μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | X k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ t : ℕ, 1 ≤ t →
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ kernelAmbiguitySetSeq M C X δ t ω} :=
  fun _ ht ↦ kernelAmbiguitySetSeq_containment hM hdiag hX h_indep hpStar hlaw hδ0 hδ1 ht

/-- Finite-horizon uniform distribution inclusion for $\ell_2$-norm ambiguity sets. -/
theorem thm_dist_incl_uniform_finite_l2 {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → S}
    (hX : ∀ k, Measurable (X k)) (h_indep : iIndepFun X μ) {pStar : S → ℝ}
    (hpStar : pStar ∈ probSimplex S) (hlaw : ∀ k s, μ.real {ω | X k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (T : ℕ) :
    1 - δ ≤ μ.real {ω | ∀ t ≤ T, pStar ∈ l2AmbiguitySetSeq X δ t ω} :=
  lemma_union_bound_finite hδ0.le T (fun ω ↦ l2AmbiguitySetSeq_zero X δ ω) hpStar
    (fun t _ ↦ (measurableSet_mem_l2AmbiguitySetSeq hX pStar δ t).nullMeasurableSet)
    fun t ht ↦ thm_dist_incl_l2 hX h_indep hpStar hlaw hδ0 hδ1 t (Finset.mem_Icc.mp ht).1

/-- Infinite-horizon uniform distribution inclusion for $\ell_2$-norm ambiguity sets. -/
theorem thm_dist_incl_uniform_l2 {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → S}
    (hX : ∀ k, Measurable (X k)) (h_indep : iIndepFun X μ) {pStar : S → ℝ}
    (hpStar : pStar ∈ probSimplex S) (hlaw : ∀ k s, μ.real {ω | X k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | ∀ t : ℕ, pStar ∈ l2AmbiguitySetSeq X δ t ω} :=
  lemma_union_bound_infinite hδ0.le (fun ω ↦ l2AmbiguitySetSeq_zero X δ ω) hpStar
    (fun t _ ↦ (measurableSet_mem_l2AmbiguitySetSeq hX pStar δ t).nullMeasurableSet)
    (thm_dist_incl_l2 hX h_indep hpStar hlaw hδ0 hδ1)

/-- Finite-horizon uniform distribution inclusion for kernel-based ambiguity sets. -/
theorem thm_dist_incl_uniform_finite_kernel {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix S S ℝ} (hM : M.PosSemidef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    {X : ℕ → Ω → S} (hX : ∀ k, Measurable (X k)) (h_indep : iIndepFun X μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | X k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (T : ℕ) :
    1 - δ ≤ μ.real {ω | ∀ t ≤ T, pStar ∈ kernelAmbiguitySetSeq M C X δ t ω} :=
  lemma_union_bound_finite hδ0.le T (fun ω ↦ kernelAmbiguitySetSeq_zero M C X δ ω) hpStar
    (fun t _ ↦ (measurableSet_mem_kernelAmbiguitySetSeq M C hX pStar δ t).nullMeasurableSet)
    fun t ht ↦ thm_dist_incl_kernel hM hdiag hX h_indep hpStar hlaw hδ0 hδ1 t
      (Finset.mem_Icc.mp ht).1

/-- Infinite-horizon uniform distribution inclusion for kernel-based ambiguity sets. -/
theorem thm_dist_incl_uniform_kernel {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix S S ℝ} (hM : M.PosSemidef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    {X : ℕ → Ω → S} (hX : ∀ k, Measurable (X k)) (h_indep : iIndepFun X μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | X k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | ∀ t : ℕ, pStar ∈ kernelAmbiguitySetSeq M C X δ t ω} :=
  lemma_union_bound_infinite hδ0.le (fun ω ↦ kernelAmbiguitySetSeq_zero M C X δ ω) hpStar
    (fun t _ ↦ (measurableSet_mem_kernelAmbiguitySetSeq M C hX pStar δ t).nullMeasurableSet)
    (thm_dist_incl_kernel hM hdiag hX h_indep hpStar hlaw hδ0 hδ1)

end DistributionInclusion

/-! ### 2. Finite-Sample Out-of-Sample Guarantees -/

section FiniteSampleGuarantee

/-- Any minimizer `x ∈ X` of `droInnerVal f P` achieves the DRO optimal value `droOptVal f X P`.
-/
theorem droInnerVal_eq_droOptVal_of_isMinOn {χ S : Type*} [Fintype S]
    {f : χ → S → ℝ} {X : Set χ} {P : Set (S → ℝ)} {x : χ}
    (hx : x ∈ X) (hmin : IsMinOn (droInnerVal f P) X x) :
    droInnerVal f P x = droOptVal f X P := by
  rw [droOptVal_def]
  have hbdd : BddBelow ((fun y ↦ droInnerVal f P y) '' X) :=
    ⟨droInnerVal f P x, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  refine le_antisymm (le_csInf ⟨_, ⟨x, hx, rfl⟩⟩ ?_) (csInf_le hbdd ⟨x, hx, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact hmin hy

/-- If `pStar ∈ P ⊆ probSimplex S` and `x ∈ X` minimizes `droInnerVal f P` over `X`, then
`expectedObj f x pStar ≤ droOptVal f X P`. -/
theorem expectedObj_le_droOptVal_of_mem_of_isMinOn {χ S : Type*} [Fintype S]
    {f : χ → S → ℝ} {X : Set χ} {P : Set (S → ℝ)} {pStar : S → ℝ} {x : χ}
    (hP : P ⊆ probSimplex S) (hpStar : pStar ∈ P)
    (hx : x ∈ X) (hmin : IsMinOn (droInnerVal f P) X x) :
    expectedObj f x pStar ≤ droOptVal f X P :=
  (expectedObj_le_droInnerVal hP hpStar).trans_eq (droInnerVal_eq_droOptVal_of_isMinOn hx hmin)

/-- **Finite-sample performance guarantee**: if `P t ω ⊆ probSimplex S` contains `pStar` with
probability at least `1 - deltaSeq δ t` and `x t ω` is an exact DRO minimizer for `P t ω`, then
`expectedObj f (x t ω) pStar ≤ droOptVal f X (P t ω)` holds with probability at least
`1 - deltaSeq δ t`. -/
theorem thm_finite_guaran {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Ω → Set (S → ℝ)} {x : ℕ → Ω → χ} {pStar : S → ℝ} {δ : ℝ} {t : ℕ}
    (hP_sub : ∀ ω, P t ω ⊆ probSimplex S)
    (hcont : 1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ P t ω})
    (hmin : ∀ ω, x t ω ∈ X ∧ IsMinOn (droInnerVal f (P t ω)) X (x t ω)) :
    1 - deltaSeq δ t ≤
      μ.real {ω | expectedObj f (x t ω) pStar ≤ droOptVal f X (P t ω)} :=
  hcont.trans (measureReal_mono fun ω hω ↦
    expectedObj_le_droOptVal_of_mem_of_isMinOn (hP_sub ω) hω (hmin ω).1 (hmin ω).2)

/-- Shifted finite-sample guarantee for `IsDroOverTimeSeq`: since `x (t + 1) ω` minimizes
`droInnerVal f (P t ω)`, `expectedObj f (x (t + 1) ω) pStar ≤ droOptVal f X (P t ω)` holds with
probability at least `1 - deltaSeq δ t`. -/
theorem thm_finite_guaran_of_isDroOverTimeSeq {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Ω → Set (S → ℝ)} {x : ℕ → Ω → χ} {pStar : S → ℝ} {δ : ℝ} {t : ℕ}
    (hP_sub : ∀ ω, P t ω ⊆ probSimplex S)
    (hcont : 1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ P t ω})
    (hSeq : IsDroOverTimeSeq f X P x) :
    1 - deltaSeq δ t ≤
      μ.real {ω | expectedObj f (x (t + 1) ω) pStar ≤ droOptVal f X (P t ω)} :=
  thm_finite_guaran hP_sub hcont (x := fun k ω ↦ x (k + 1) ω) fun ω ↦ by
    simpa using hSeq ω (t + 1) (by omega)

/-- Unconditional finite-sample guarantee for $\ell_2$-norm ambiguity sets. -/
theorem thm_finite_guaran_l2 {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : ℕ → Ω → χ}
    (hmin : ∀ ω t, 1 ≤ t →
      x t ω ∈ X ∧ IsMinOn (droInnerVal f (l2AmbiguitySetSeq Xobs δ t ω)) X (x t ω)) :
    ∀ t : ℕ, 1 ≤ t →
      1 - deltaSeq δ t ≤ μ.real {ω | expectedObj f (x t ω) pStar ≤
        droOptVal f X (l2AmbiguitySetSeq Xobs δ t ω)} :=
  fun t ht ↦ thm_finite_guaran (fun ω ↦ l2AmbiguitySetSeq_subset_probSimplex Xobs δ t ω)
    (thm_dist_incl_l2 hXobs h_indep hpStar hlaw hδ0 hδ1 t ht) (fun ω ↦ hmin ω t ht)

/-- Shifted finite-sample guarantee for $\ell_2$-norm ambiguity sets along `IsDroOverTimeSeq`. -/
theorem thm_finite_guaran_l2_of_isDroOverTimeSeq {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : ℕ → Ω → χ}
    (hSeq : IsDroOverTimeSeq f X (l2AmbiguitySetSeq Xobs δ) x) :
    ∀ t : ℕ, 1 ≤ t →
      1 - deltaSeq δ t ≤ μ.real {ω | expectedObj f (x (t + 1) ω) pStar ≤
        droOptVal f X (l2AmbiguitySetSeq Xobs δ t ω)} :=
  fun t ht ↦ thm_finite_guaran_of_isDroOverTimeSeq
    (fun ω ↦ l2AmbiguitySetSeq_subset_probSimplex Xobs δ t ω)
    (thm_dist_incl_l2 hXobs h_indep hpStar hlaw hδ0 hδ1 t ht) hSeq

/-- Unconditional finite-sample guarantee for kernel-based ambiguity sets. -/
theorem thm_finite_guaran_kernel {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {M : Matrix S S ℝ} (hM : M.PosSemidef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : ℕ → Ω → χ}
    (hmin : ∀ ω t, 1 ≤ t →
      x t ω ∈ X ∧ IsMinOn (droInnerVal f (kernelAmbiguitySetSeq M C Xobs δ t ω)) X (x t ω)) :
    ∀ t : ℕ, 1 ≤ t →
      1 - deltaSeq δ t ≤ μ.real {ω | expectedObj f (x t ω) pStar ≤
        droOptVal f X (kernelAmbiguitySetSeq M C Xobs δ t ω)} :=
  fun t ht ↦ thm_finite_guaran (fun ω ↦ kernelAmbiguitySetSeq_subset_probSimplex M C Xobs δ t ω)
    (thm_dist_incl_kernel hM hdiag hXobs h_indep hpStar hlaw hδ0 hδ1 t ht) (fun ω ↦ hmin ω t ht)

/-- Shifted finite-sample guarantee for kernel-based ambiguity sets along `IsDroOverTimeSeq`. -/
theorem thm_finite_guaran_kernel_of_isDroOverTimeSeq {Ω χ S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {M : Matrix S S ℝ} (hM : M.PosSemidef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : ℕ → Ω → χ}
    (hSeq : IsDroOverTimeSeq f X (kernelAmbiguitySetSeq M C Xobs δ) x) :
    ∀ t : ℕ, 1 ≤ t →
      1 - deltaSeq δ t ≤ μ.real {ω | expectedObj f (x (t + 1) ω) pStar ≤
        droOptVal f X (kernelAmbiguitySetSeq M C Xobs δ t ω)} :=
  fun t ht ↦ thm_finite_guaran_of_isDroOverTimeSeq
    (fun ω ↦ kernelAmbiguitySetSeq_subset_probSimplex M C Xobs δ t ω)
    (thm_dist_incl_kernel hM hdiag hXobs h_indep hpStar hlaw hδ0 hδ1 t ht) hSeq

end FiniteSampleGuarantee

/-! ### 3. Convergence of Ambiguity Sets to the True Distribution -/

section ConvergenceOfDistributions

/-- Worst-case $\ell_2$ deviation `sup_{p ∈ P} ‖p - pStar‖₂` of an ambiguity set `P` from
`pStar`. -/
def ambRadiusToTrue {S : Type*} [Fintype S] (P : Set (S → ℝ)) (pStar : S → ℝ) : ℝ :=
  sSup ((fun p ↦ l2Norm (p - pStar)) '' P)

/-- Definitional equation for `ambRadiusToTrue`. -/
theorem ambRadiusToTrue_def {S : Type*} [Fintype S] (P : Set (S → ℝ)) (pStar : S → ℝ) :
    ambRadiusToTrue P pStar = sSup ((fun p ↦ l2Norm (p - pStar)) '' P) := by rfl

/-- `ambRadiusToTrue` is always nonnegative. -/
theorem ambRadiusToTrue_nonneg {S : Type*} [Fintype S] (P : Set (S → ℝ)) (pStar : S → ℝ) :
    0 ≤ ambRadiusToTrue P pStar :=
  Real.sSup_nonneg (by rintro _ ⟨p, _, rfl⟩; exact l2Norm_nonneg _)

/-- Any subset `P ⊆ probSimplex S` has bounded image under `p ↦ l2Norm (p - pStar)`. -/
theorem bddAbove_l2Norm_image_of_subset {S : Type*} [Fintype S] {P : Set (S → ℝ)}
    (hP : P ⊆ probSimplex S) (pStar : S → ℝ) :
    BddAbove ((fun p ↦ l2Norm (p - pStar)) '' P) :=
  ((isCompact_probSimplex S).image (continuous_l2Norm.comp (continuous_id.sub continuous_const)))
    |>.bddAbove.mono (Set.image_mono hP)

/-- Every `p ∈ P` satisfies `l2Norm (p - pStar) ≤ ambRadiusToTrue P pStar` when the image is
bounded above. -/
theorem le_ambRadiusToTrue {S : Type*} [Fintype S] {P : Set (S → ℝ)} {pStar p : S → ℝ}
    (hbdd : BddAbove ((fun q ↦ l2Norm (q - pStar)) '' P)) (hp : p ∈ P) :
    l2Norm (p - pStar) ≤ ambRadiusToTrue P pStar :=
  le_csSup hbdd ⟨p, hp, rfl⟩

/-- Characterization of `ambRadiusToTrue P pStar ≤ r` on nonempty bounded sets. -/
theorem ambRadiusToTrue_le_iff {S : Type*} [Fintype S] {P : Set (S → ℝ)} {pStar : S → ℝ}
    (hP_ne : P.Nonempty) (hbdd : BddAbove ((fun p ↦ l2Norm (p - pStar)) '' P)) {r : ℝ} :
    ambRadiusToTrue P pStar ≤ r ↔ ∀ p ∈ P, l2Norm (p - pStar) ≤ r :=
  ⟨fun h p hp ↦ (le_csSup hbdd ⟨p, hp, rfl⟩).trans h,
   fun h ↦ csSup_le (hP_ne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)⟩

/-- Upper bound on `ambRadiusToTrue P pStar` from a uniform pointwise bound on nonempty `P`. -/
theorem ambRadiusToTrue_le_of_forall {S : Type*} [Fintype S] {P : Set (S → ℝ)} {pStar : S → ℝ}
    {r : ℝ} (hP_ne : P.Nonempty) (h : ∀ p ∈ P, l2Norm (p - pStar) ≤ r) :
    ambRadiusToTrue P pStar ≤ r :=
  csSup_le (hP_ne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

/-- Whenever `pStar ∈ l2AmbiguitySet pHat ε`, every point in the set lies within `2 * ε` of
`pStar`. -/
theorem ambRadiusToTrue_l2AmbiguitySet_le {S : Type*} [Fintype S] {pHat pStar : S → ℝ}
    {ε : ℝ} (hpStar : pStar ∈ l2AmbiguitySet pHat ε) :
    ambRadiusToTrue (l2AmbiguitySet pHat ε) pStar ≤ 2 * ε := by
  refine ambRadiusToTrue_le_of_forall ⟨pStar, hpStar⟩ fun p hp ↦ ?_
  have h1 := l2Norm_sub_le p pHat pStar
  have h2 := l2Norm_sub_comm pHat pStar
  linarith [hp.2, hpStar.2]

/-- Whenever `pStar ∈ kernelAmbiguitySet M pHat ε` for positive-definite `M`,
`ambRadiusToTrue (kernelAmbiguitySet M pHat ε) pStar ≤ 2 * ε / √hM.isHermitian.minEigenvalue`. -/
theorem ambRadiusToTrue_kernelAmbiguitySet_le {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : M.PosDef) {pHat pStar : S → ℝ} {ε : ℝ}
    (hpStar : pStar ∈ kernelAmbiguitySet M pHat ε) :
    ambRadiusToTrue (kernelAmbiguitySet M pHat ε) pStar ≤
      2 * ε / Real.sqrt hM.isHermitian.minEigenvalue := by
  have hsqrt_pos : 0 < Real.sqrt hM.isHermitian.minEigenvalue :=
    Real.sqrt_pos.mpr hM.minEigenvalue_pos
  refine ambRadiusToTrue_le_of_forall ⟨pStar, hpStar⟩ fun p hp ↦ ?_
  have h1 := l2Norm_le_kernelNorm_div_sqrt hM (p - pStar)
  have h2 : kernelNorm M (p - pStar) ≤ 2 * ε := by
    rw [show p - pStar = (p - pHat) + (pHat - pStar) by abel]
    calc kernelNorm M ((p - pHat) + (pHat - pStar))
        ≤ kernelNorm M (p - pHat) + kernelNorm M (pHat - pStar) :=
          kernelNorm_add_le hM.posSemidef _ _
      _ = kernelNorm M (p - pHat) + kernelNorm M (pStar - pHat) := by
          rw [kernelNorm_sub_comm M pHat pStar]
      _ ≤ ε + ε := add_le_add hp.2 hpStar.2
      _ = 2 * ε := by ring
  exact h1.trans (div_le_div_of_nonneg_right h2 hsqrt_pos.le)

/-- Whenever `pStar ∈ ciAmbiguitySet pHat δ t` for `t ≥ 1`,
`ambRadiusToTrue (ciAmbiguitySet pHat δ t) pStar ≤ 2 * √|S| * ciRadius δ t`. -/
theorem ambRadiusToTrue_ciAmbiguitySet_le {S : Type*} [Fintype S] {pHat pStar : S → ℝ}
    {δ : ℝ} {t : ℕ} (ht : 1 ≤ t) (hpStar : pStar ∈ ciAmbiguitySet pHat δ t) :
    ambRadiusToTrue (ciAmbiguitySet pHat δ t) pStar ≤
      2 * Real.sqrt (Fintype.card S) * ciRadius δ t := by
  have ht0 : t ≠ 0 := by omega
  have hmem_box : pStar ∈ boxAmbiguitySet (ciLower pHat δ t) (ciUpper pHat δ t) := by
    simpa [ciAmbiguitySet_def, ht0] using hpStar
  have hr_nn : 0 ≤ ciRadius δ t := by
    obtain ⟨s₀⟩ := nonempty_of_mem_probSimplex hmem_box.1
    have hbox : pHat s₀ - ciRadius δ t ≤ pStar s₀ ∧ pStar s₀ ≤ pHat s₀ + ciRadius δ t := by
      simpa only [ciLower_apply, ciUpper_apply] using hmem_box.2 s₀
    linarith
  refine ambRadiusToTrue_le_of_forall ⟨pStar, hpStar⟩ fun p hp ↦ ?_
  have hp_box : p ∈ boxAmbiguitySet (ciLower pHat δ t) (ciUpper pHat δ t) := by
    simpa [ciAmbiguitySet_def, ht0] using hp
  have hsum : ∑ s : S, (p s - pStar s) ^ 2 ≤
      (Fintype.card S : ℝ) * (2 * ciRadius δ t) ^ 2 := by
    calc ∑ s : S, (p s - pStar s) ^ 2
        ≤ ∑ _s : S, (2 * ciRadius δ t) ^ 2 := Finset.sum_le_sum fun s _ ↦ by
          have h1 : pHat s - ciRadius δ t ≤ p s ∧ p s ≤ pHat s + ciRadius δ t := by
            simpa only [ciLower_apply, ciUpper_apply] using hp_box.2 s
          have h2 : pHat s - ciRadius δ t ≤ pStar s ∧ pStar s ≤ pHat s + ciRadius δ t := by
            simpa only [ciLower_apply, ciUpper_apply] using hmem_box.2 s
          have habs : |p s - pStar s| ≤ 2 * ciRadius δ t := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [← sq_abs (p s - pStar s)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (Fintype.card S : ℝ) * (2 * ciRadius δ t) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  rw [l2Norm_def]
  calc Real.sqrt (∑ s : S, (p s - pStar s) ^ 2)
      ≤ Real.sqrt ((Fintype.card S : ℝ) * (2 * ciRadius δ t) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * Real.sqrt (Fintype.card S) * ciRadius δ t := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by linarith)]
        ring

/-- Upper bound `2 * √|S| * ciRadius δ t ≤ √(4 * |S| * log(π t / √(6 δ)) / t)` for `0 < δ < 1`
and `t ≥ 1`. -/
theorem two_mul_sqrt_card_mul_ciRadius_le (S : Type*) [Fintype S] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ} (ht : 1 ≤ t) :
    2 * Real.sqrt (Fintype.card S) * ciRadius δ t ≤
      Real.sqrt (4 * (Fintype.card S : ℝ) *
        Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) / (t : ℝ)) := by
  have ht0 : t ≠ 0 := by omega
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  refine Real.le_sqrt_of_sq_le ?_
  have hinv_eq : 1 / deltaSeq δ t = (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) ^ 2 := by
    rw [deltaSeq_def, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_ne_zero, ht_pos.ne', hδ0.ne']
  have hlog_eq : 2 * Real.log (1 / deltaSeq δ t) =
      4 * Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) := by
    rw [hinv_eq, Real.log_pow]
    ring
  have hq : stdNormQuantile (1 - deltaSeq δ t / 2) ^ 2 ≤
      4 * Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) :=
    (stdNormQuantile_sq_le (deltaSeq_pos hδ0 ht) (deltaSeq_lt_one hδ1 ht)).trans_eq hlog_eq
  have hci_sq : (2 * Real.sqrt (Fintype.card S) * ciRadius δ t) ^ 2 =
      (Fintype.card S : ℝ) * stdNormQuantile (1 - deltaSeq δ t / 2) ^ 2 / (t : ℝ) := by
    rw [ciRadius_def]
    split_ifs with hzero
    · exact absurd hzero ht0
    · have h1 : (2 * Real.sqrt (Fintype.card S) *
          (stdNormQuantile (1 - deltaSeq δ t / 2) / (2 * Real.sqrt t))) ^ 2 =
          (Real.sqrt (Fintype.card S) ^ 2 * stdNormQuantile (1 - deltaSeq δ t / 2) ^ 2) /
            (Real.sqrt t) ^ 2 := by
        field_simp [(Real.sqrt_pos.mpr ht_pos).ne']
      rw [h1, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt ht_pos.le]
  rw [hci_sq]
  calc (Fintype.card S : ℝ) * stdNormQuantile (1 - deltaSeq δ t / 2) ^ 2 / (t : ℝ)
      ≤ (Fintype.card S : ℝ) *
          (4 * Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ))) / (t : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)) ht_pos.le
    _ = 4 * (Fintype.card S : ℝ) *
          Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) / (t : ℝ) := by ring

/-- Explicit $\mathcal{O}(\sqrt{\log t / t})$ bound on `ambRadiusToTrue` for confidence-interval
ambiguity sets with `0 < δ < 1` and `t ≥ 1`. -/
theorem ambRadiusToTrue_ciAmbiguitySet_le_log {S : Type*} [Fintype S] {pHat pStar : S → ℝ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ} (ht : 1 ≤ t)
    (hpStar : pStar ∈ ciAmbiguitySet pHat δ t) :
    ambRadiusToTrue (ciAmbiguitySet pHat δ t) pStar ≤
      Real.sqrt (4 * (Fintype.card S : ℝ) *
        Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) / (t : ℝ)) :=
  (ambRadiusToTrue_ciAmbiguitySet_le ht hpStar).trans
    (two_mul_sqrt_card_mul_ciRadius_le S hδ0 hδ1 ht)

private lemma tendsto_log_natCast_div_atTop :
    Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ)) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_const_mul_sq_div_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℕ ↦ Real.log (a * (t : ℝ) ^ 2) / (t : ℝ)) atTop (𝓝 0) := by
  have heq : (fun t : ℕ ↦ Real.log (a * (t : ℝ) ^ 2) / (t : ℝ)) =ᶠ[atTop]
      fun t : ℕ ↦ Real.log a / (t : ℝ) + 2 * (Real.log (t : ℝ) / (t : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [Real.log_mul ha.ne' (pow_ne_zero 2 ht_pos.ne'), Real.log_pow]
    ring
  have h1 : Tendsto (fun t : ℕ ↦ Real.log a / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun t : ℕ ↦ 2 * (Real.log (t : ℝ) / (t : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_log_natCast_div_atTop.const_mul 2
  have hlim : Tendsto (fun t : ℕ ↦
      Real.log a / (t : ℝ) + 2 * (Real.log (t : ℝ) / (t : ℝ))) atTop (𝓝 0) := by
    simpa using h1.add h2
  exact hlim.congr' heq.symm

private lemma tendsto_log_const_mul_div_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℕ ↦ Real.log (a * (t : ℝ)) / (t : ℝ)) atTop (𝓝 0) := by
  have heq : (fun t : ℕ ↦ Real.log (a * (t : ℝ)) / (t : ℝ)) =ᶠ[atTop]
      fun t : ℕ ↦ Real.log a / (t : ℝ) + Real.log (t : ℝ) / (t : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [Real.log_mul ha.ne' ht_pos.ne']
    ring
  have h1 : Tendsto (fun t : ℕ ↦ Real.log a / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun t : ℕ ↦
      Real.log a / (t : ℝ) + Real.log (t : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
    simpa using h1.add tendsto_log_natCast_div_atTop
  exact hlim.congr' heq.symm

private lemma tendsto_sqrt_natCast_atTop :
    Tendsto (fun t : ℕ ↦ Real.sqrt (t : ℝ)) atTop atTop :=
  (tendsto_atTop_atTop.mpr fun b ↦
    ⟨max b 0 ^ 2, fun _ hx ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩).comp
    tendsto_natCast_atTop_atTop

/-- The $\ell_2$ ambiguity radius `l2Radius S t (deltaSeq δ t)` converges to `0` as `t → ∞`. -/
theorem tendsto_l2Radius_deltaSeq (S : Type*) [Fintype S] {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun t ↦ l2Radius S t (deltaSeq δ t)) atTop (𝓝 0) := by
  have ha : 0 < Real.pi ^ 2 / (3 * δ) := by positivity
  have heq : (fun t : ℕ ↦
      2 * (Fintype.card S : ℝ) * Real.log (2 / deltaSeq δ t) / (t : ℝ)) =ᶠ[atTop]
      fun t : ℕ ↦ 2 * (Fintype.card S : ℝ) *
        (Real.log (Real.pi ^ 2 / (3 * δ) * (t : ℝ) ^ 2) / (t : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with t _
    have hdiv : 2 / deltaSeq δ t = Real.pi ^ 2 / (3 * δ) * (t : ℝ) ^ 2 := by
      rw [deltaSeq_def]
      field_simp [hδ0.ne']
      ring
    rw [hdiv]
    ring
  have hscaled : Tendsto (fun t : ℕ ↦ 2 * (Fintype.card S : ℝ) *
      (Real.log (Real.pi ^ 2 / (3 * δ) * (t : ℝ) ^ 2) / (t : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_log_const_mul_sq_div_atTop ha).const_mul (2 * (Fintype.card S : ℝ))
  have hinner :
      Tendsto (fun t : ℕ ↦ 2 * (Fintype.card S : ℝ) * Real.log (2 / deltaSeq δ t) / (t : ℝ))
        atTop (𝓝 0) :=
    hscaled.congr' heq.symm
  simpa only [l2Radius_def, Function.comp_def, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hinner

/-- The kernel ambiguity radius `kernelRadius C t (deltaSeq δ t)` converges to `0` as `t → ∞`.
-/
theorem tendsto_kernelRadius_deltaSeq (C : ℝ) {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun t ↦ kernelRadius C t (deltaSeq δ t)) atTop (𝓝 0) := by
  have ha : 0 < Real.pi ^ 2 / (6 * δ) := by positivity
  have hterm1 : Tendsto (fun t : ℕ ↦ 2 * Real.sqrt C / Real.sqrt (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop
  have hlog :
      Tendsto (fun t : ℕ ↦ 2 * Real.log (1 / deltaSeq δ t) / (t : ℝ)) atTop (𝓝 0) := by
    have heq : (fun t : ℕ ↦ 2 * Real.log (1 / deltaSeq δ t) / (t : ℝ)) =ᶠ[atTop]
        fun t : ℕ ↦ 2 * (Real.log (Real.pi ^ 2 / (6 * δ) * (t : ℝ) ^ 2) / (t : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with t _
      have hdiv : 1 / deltaSeq δ t = Real.pi ^ 2 / (6 * δ) * (t : ℝ) ^ 2 := by
        rw [deltaSeq_def]
        field_simp [hδ0.ne']
      rw [hdiv]
      ring
    have hscaled : Tendsto (fun t : ℕ ↦
        2 * (Real.log (Real.pi ^ 2 / (6 * δ) * (t : ℝ) ^ 2) / (t : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_log_const_mul_sq_div_atTop ha).const_mul 2
    exact hscaled.congr' heq.symm
  have hterm2 :
      Tendsto (fun t : ℕ ↦
          Real.sqrt C * (Real.sqrt (2 * Real.log (1 / deltaSeq δ t)) / Real.sqrt (t : ℝ)))
        atTop (𝓝 0) := by
    have hsqrt_log :
        Tendsto (fun t : ℕ ↦ Real.sqrt (2 * Real.log (1 / deltaSeq δ t) / (t : ℝ)))
          atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hlog
    have hbig : ∀ᶠ t : ℕ in atTop, 6 * δ / Real.pi ^ 2 ≤ (t : ℝ) ^ 2 :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop (6 * δ / Real.pi ^ 2)
    have hlim : Tendsto (fun t : ℕ ↦
        Real.sqrt C * Real.sqrt (2 * Real.log (1 / deltaSeq δ t) / (t : ℝ))) atTop (𝓝 0) := by
      simpa using hsqrt_log.const_mul (Real.sqrt C)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hbig] with t ht1 htsq
    have hd_le : deltaSeq δ t ≤ 1 := by
      rw [deltaSeq_def, div_le_one (by positivity)]
      exact (div_le_iff₀' (by positivity : (0 : ℝ) < Real.pi ^ 2)).mp htsq
    have hlog_nn : 0 ≤ 2 * Real.log (1 / deltaSeq δ t) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (one_le_one_div (deltaSeq_pos hδ0 ht1) hd_le))
    rw [Real.sqrt_div hlog_nn (t : ℝ)]
  have hsum : Tendsto (fun t : ℕ ↦
      2 * Real.sqrt C / Real.sqrt (t : ℝ) +
        Real.sqrt C * (Real.sqrt (2 * Real.log (1 / deltaSeq δ t)) / Real.sqrt (t : ℝ)))
      atTop (𝓝 0) := by
    simpa using hterm1.add hterm2
  refine hsum.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [kernelRadius_def]
  ring

/-- The confidence-interval half-width `ciRadius δ t` converges to `0` as `t → ∞` for
`0 < δ < 1`. -/
theorem tendsto_ciRadius_deltaSeq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (ciRadius δ) atTop (𝓝 0) := by
  have hlog := tendsto_log_const_mul_div_atTop (by positivity : 0 < Real.pi / Real.sqrt (6 * δ))
  have hupper :
      Tendsto (fun t : ℕ ↦ Real.sqrt (Real.log (Real.pi / Real.sqrt (6 * δ) * (t : ℝ)) / (t : ℝ)))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hlog
  refine squeeze_zero' (Eventually.of_forall fun t ↦ (ciRadius_pos hδ0 hδ1 t).le) ?_ hupper
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hunit := two_mul_sqrt_card_mul_ciRadius_le Unit hδ0 hδ1 ht
  simp only [Fintype.card_unit, Nat.cast_one, Real.sqrt_one, mul_one] at hunit
  have harg_nn : 0 ≤ 4 * Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) / (t : ℝ) := by
    by_contra hlt
    push Not at hlt
    rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hunit
    have := ciRadius_pos hδ0 hδ1 t
    linarith
  have hsq' := pow_le_pow_left₀ (mul_nonneg (by norm_num) (ciRadius_pos hδ0 hδ1 t).le) hunit 2
  rw [Real.sq_sqrt harg_nn, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_assoc] at hsq'
  refine Real.le_sqrt_of_sq_le ?_
  rw [show Real.pi / Real.sqrt (6 * δ) * (t : ℝ) = Real.pi * (t : ℝ) / Real.sqrt (6 * δ) by ring]
  linarith

/-- Scaled confidence-interval radius `2 * √|S| * ciRadius δ t` converges to `0` as `t → ∞`. -/
theorem tendsto_ciAmbRadius_deltaSeq (S : Type*) [Fintype S] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun t ↦ 2 * Real.sqrt (Fintype.card S) * ciRadius δ t) atTop (𝓝 0) := by
  simpa using (tendsto_ciRadius_deltaSeq hδ0 hδ1).const_mul (2 * Real.sqrt (Fintype.card S))

/-- Summability of failure probabilities `∑' t, μ {ω | pStar ∉ P t ω} ≠ ⊤` from per-round
containment bounds `1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ P t ω}`. -/
theorem tsum_measure_notMem_ne_top_of_containment {Ω S : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ℕ → Ω → Set (S → ℝ)} {pStar : S → ℝ}
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hmeas : ∀ t : ℕ, 1 ≤ t → NullMeasurableSet {ω | pStar ∈ P t ω} μ)
    (hcont : ∀ t : ℕ, 1 ≤ t → 1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ P t ω}) :
    ∑' t, μ {ω | pStar ∉ P t ω} ≠ ⊤ := by
  let g : ℕ → ℝ := fun t ↦ if t = 0 then 1 else deltaSeq δ t
  have hg_nn : ∀ t : ℕ, 0 ≤ g t := fun t ↦ by
    dsimp only [g]
    split_ifs
    · norm_num
    · rw [deltaSeq_def]
      exact div_nonneg (mul_nonneg (by norm_num) hδ0) (by positivity)
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr (summable_deltaSeq_nat δ)).congr fun t ↦ by simp [g]
  have hle : ∀ t : ℕ, μ {ω | pStar ∉ P t ω} ≤ ENNReal.ofReal (g t) := fun t ↦ by
    by_cases ht0 : t = 0
    · subst ht0; simp only [g, ↓reduceIte, ENNReal.ofReal_one]; exact prob_le_one
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      have hcr : μ.real {ω | pStar ∉ P t ω} ≤ g t := by
        have hc : {ω | pStar ∉ P t ω} = ({ω | pStar ∈ P t ω})ᶜ := by rfl
        rw [hc, measureReal_compl₀ (hmeas t ht1), probReal_univ]
        simp only [g, ht0, ↓reduceIte]
        linarith [hcont t ht1]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | pStar ∉ P t ω})]
      exact ENNReal.ofReal_le_ofReal hcr
  have hsum_le : ∑' t, μ {ω | pStar ∉ P t ω} ≤ ∑' t, ENNReal.ofReal (g t) := tsum_le_tsum hle
  rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum] at hsum_le
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le

/-- Almost sure eventual containment `∀ᵐ ω ∂μ, ∀ᶠ t in atTop, pStar ∈ P t ω` deduced via
Borel–Cantelli from per-round `1 - deltaSeq δ t` containment bounds. -/
theorem ae_eventually_mem_of_containment {Ω S : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ℕ → Ω → Set (S → ℝ)} {pStar : S → ℝ}
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hmeas : ∀ t : ℕ, 1 ≤ t → NullMeasurableSet {ω | pStar ∈ P t ω} μ)
    (hcont : ∀ t : ℕ, 1 ≤ t → 1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ P t ω}) :
    ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, pStar ∈ P t ω := by
  simpa using (lemma_borel_cantelli (tsum_measure_notMem_ne_top_of_containment hδ0 hmeas hcont)).2

/-- Almost sure eventual containment of `pStar` in `l2AmbiguitySetSeq`. -/
theorem ae_eventually_mem_l2AmbiguitySetSeq {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → S}
    (hX : ∀ k, Measurable (X k)) (h_indep : iIndepFun X μ) {pStar : S → ℝ}
    (hpStar : pStar ∈ probSimplex S) (hlaw : ∀ k s, μ.real {ω | X k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, pStar ∈ l2AmbiguitySetSeq X δ t ω :=
  ae_eventually_mem_of_containment hδ0.le
    (fun t _ ↦ (measurableSet_mem_l2AmbiguitySetSeq hX pStar δ t).nullMeasurableSet)
    (thm_dist_incl_l2 hX h_indep hpStar hlaw hδ0 hδ1)

/-- Almost sure eventual containment of `pStar` in `kernelAmbiguitySetSeq`. -/
theorem ae_eventually_mem_kernelAmbiguitySetSeq {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix S S ℝ} (hM : M.PosSemidef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    {X : ℕ → Ω → S} (hX : ∀ k, Measurable (X k)) (h_indep : iIndepFun X μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | X k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, pStar ∈ kernelAmbiguitySetSeq M C X δ t ω :=
  ae_eventually_mem_of_containment hδ0.le
    (fun t _ ↦ (measurableSet_mem_kernelAmbiguitySetSeq M C hX pStar δ t).nullMeasurableSet)
    (thm_dist_incl_kernel hM hdiag hX h_indep hpStar hlaw hδ0 hδ1)

/-- **Convergence of distributions**: if `P t ω ⊆ probSimplex S`, failure events
`{ω | pStar ∉ P t ω}` have summable measure, `pStar ∈ P t ω` bounds
`ambRadiusToTrue (P t ω) pStar ≤ r t` for `t ≥ 1`, and `r t → 0`, then almost surely
`ambRadiusToTrue (P t ω) pStar → 0` as `t → ∞`. -/
theorem lem_conv_of_distr {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} {P : ℕ → Ω → Set (S → ℝ)} {pStar : S → ℝ} {r : ℕ → ℝ}
    (hP_sub : ∀ ω t, P t ω ⊆ probSimplex S)
    (hsum : ∑' t, μ {ω | pStar ∉ P t ω} ≠ ⊤)
    (hP_bound : ∀ t, 1 ≤ t → ∀ ω, pStar ∈ P t ω → ambRadiusToTrue (P t ω) pStar ≤ r t)
    (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ambRadiusToTrue (P t ω) pStar) atTop (𝓝 0) := by
  have hbc : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, pStar ∈ P t ω := by
    simpa using (lemma_borel_cantelli hsum).2
  filter_upwards [hbc] with ω hω
  have _ := fun t ↦ bddAbove_l2Norm_image_of_subset (hP_sub ω t) pStar
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    (Eventually.of_forall fun t ↦ ambRadiusToTrue_nonneg (P t ω) pStar) ?_
  filter_upwards [eventually_ge_atTop 1, hω] with t ht hmem
  exact hP_bound t ht ω hmem

/-- Unconditional almost-sure convergence of `l2AmbiguitySetSeq` to `{pStar}`. -/
theorem lem_conv_of_distr_l2 {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → S}
    (hX : ∀ k, Measurable (X k)) (h_indep : iIndepFun X μ) {pStar : S → ℝ}
    (hpStar : pStar ∈ probSimplex S) (hlaw : ∀ k s, μ.real {ω | X k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ambRadiusToTrue (l2AmbiguitySetSeq X δ t ω) pStar) atTop (𝓝 0) := by
  have hsum := tsum_measure_notMem_ne_top_of_containment hδ0.le
    (fun t _ ↦ (measurableSet_mem_l2AmbiguitySetSeq hX pStar δ t).nullMeasurableSet)
    (thm_dist_incl_l2 hX h_indep hpStar hlaw hδ0 hδ1)
  refine lem_conv_of_distr (fun ω t ↦ l2AmbiguitySetSeq_subset_probSimplex X δ t ω) hsum ?_
    (by simpa only [mul_zero] using (tendsto_l2Radius_deltaSeq S hδ0).const_mul 2)
  intro t ht ω hmem
  have ht0 : t ≠ 0 := by omega
  have hmem' : pStar ∈ l2AmbiguitySet (empiricalDist X t ω) (l2Radius S t (deltaSeq δ t)) := by
    simpa [l2AmbiguitySetSeq_def, ht0] using hmem
  simpa [l2AmbiguitySetSeq_def, ht0] using ambRadiusToTrue_l2AmbiguitySet_le hmem'

/-- Unconditional almost-sure convergence of `kernelAmbiguitySetSeq` to `{pStar}` when
`M.PosDef`. -/
theorem lem_conv_of_distr_kernel {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    {X : ℕ → Ω → S} (hX : ∀ k, Measurable (X k)) (h_indep : iIndepFun X μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | X k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ambRadiusToTrue (kernelAmbiguitySetSeq M C X δ t ω) pStar)
      atTop (𝓝 0) := by
  have hS : Nonempty S := nonempty_of_mem_probSimplex hpStar
  have hsum := tsum_measure_notMem_ne_top_of_containment hδ0.le
    (fun t _ ↦ (measurableSet_mem_kernelAmbiguitySetSeq M C hX pStar δ t).nullMeasurableSet)
    (thm_dist_incl_kernel hM.posSemidef hdiag hX h_indep hpStar hlaw hδ0 hδ1)
  have hr : Tendsto (fun t ↦ 2 * kernelRadius C t (deltaSeq δ t) /
      Real.sqrt hM.isHermitian.minEigenvalue) atTop (𝓝 0) := by
    simpa using ((tendsto_kernelRadius_deltaSeq C hδ0).const_mul 2).div_const
      (Real.sqrt hM.isHermitian.minEigenvalue)
  refine lem_conv_of_distr (fun ω t ↦ kernelAmbiguitySetSeq_subset_probSimplex M C X δ t ω) hsum ?_
    hr
  intro t ht ω hmem
  have ht0 : t ≠ 0 := by omega
  have hmem' : pStar ∈ kernelAmbiguitySet M (empiricalDist X t ω)
      (kernelRadius C t (deltaSeq δ t)) := by
    simpa [kernelAmbiguitySetSeq_def, ht0] using hmem
  simpa [kernelAmbiguitySetSeq_def, ht0] using ambRadiusToTrue_kernelAmbiguitySet_le hM hmem'

/-- Almost-sure convergence of confidence-interval ambiguity sets `ciAmbiguitySet` to `{pStar}`
under finite total non-inclusion measure. -/
theorem lem_conv_of_distr_ci_of_tsum {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} {pHat : ℕ → Ω → S → ℝ} {pStar : S → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsum : ∑' t, μ {ω | pStar ∉ ciAmbiguitySet (pHat t ω) δ t} ≠ ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ambRadiusToTrue (ciAmbiguitySet (pHat t ω) δ t) pStar)
      atTop (𝓝 0) :=
  lem_conv_of_distr (fun ω t ↦ ciAmbiguitySet_subset_probSimplex (pHat t ω) δ t) hsum
    (fun _ ht _ hmem ↦ ambRadiusToTrue_ciAmbiguitySet_le ht hmem)
    (tendsto_ciAmbRadius_deltaSeq S hδ0 hδ1)

/-- Almost-sure convergence of confidence-interval ambiguity sets `ciAmbiguitySet` to `{pStar}`
under per-round containment guarantees `1 - deltaSeq δ t`. -/
theorem lem_conv_of_distr_ci {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {pHat : ℕ → Ω → S → ℝ} {pStar : S → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hmeas : ∀ t : ℕ, 1 ≤ t → NullMeasurableSet {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t} μ)
    (hcont : ∀ t : ℕ, 1 ≤ t →
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t}) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ambRadiusToTrue (ciAmbiguitySet (pHat t ω) δ t) pStar)
      atTop (𝓝 0) :=
  lem_conv_of_distr_ci_of_tsum hδ0 hδ1
    (tsum_measure_notMem_ne_top_of_containment hδ0.le hmeas hcont)

end ConvergenceOfDistributions

/-! ### 4. Asymptotic Consistency (Theorem 2.2) -/

section AsymptoticConsistency

/-- Cauchy–Schwarz expectation difference bound: if `|f x s| ≤ G` for all `s`, then
`|expectedObj f x p - expectedObj f x q| ≤ √|S| * G * l2Norm (p - q)`. -/
theorem abs_expectedObj_sub_expectedObj_le {χ S : Type*} [Fintype S]
    {f : χ → S → ℝ} {x : χ} {p q : S → ℝ} {G : ℝ} (hf : ∀ s, |f x s| ≤ G) :
    |expectedObj f x p - expectedObj f x q| ≤
      Real.sqrt (Fintype.card S) * G * l2Norm (p - q) := by
  by_cases hS : Nonempty S
  · rcases hS with ⟨s₀⟩
    have hG : 0 ≤ G := (abs_nonneg (f x s₀)).trans (hf s₀)
    have hdiff : expectedObj f x p - expectedObj f x q = ∑ s : S, f x s * (p s - q s) := by
      simp only [expectedObj_def, ← Finset.sum_sub_distrib, mul_sub]
    rw [hdiff]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s : S ↦ f x s) fun s ↦ p s - q s
    have hfsq : ∑ s : S, (f x s) ^ 2 ≤ (Fintype.card S : ℝ) * G ^ 2 := by
      calc ∑ s : S, (f x s) ^ 2
          ≤ ∑ _s : S, G ^ 2 := Finset.sum_le_sum fun s _ ↦ by
            rw [← sq_abs (f x s)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hf s) 2
        _ = (Fintype.card S : ℝ) * G ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsq : (∑ s : S, f x s * (p s - q s)) ^ 2 ≤
        (Real.sqrt (Fintype.card S) * G * l2Norm (p - q)) ^ 2 := by
      calc (∑ s : S, f x s * (p s - q s)) ^ 2
          ≤ (∑ s : S, (f x s) ^ 2) * (∑ s : S, (p s - q s) ^ 2) := hcs
        _ ≤ ((Fintype.card S : ℝ) * G ^ 2) * l2Norm (p - q) ^ 2 :=
            mul_le_mul hfsq (l2Norm_sq (p - q)).ge
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = (Real.sqrt (Fintype.card S) * G * l2Norm (p - q)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hG) (l2Norm_nonneg _)))
  · rw [not_nonempty_iff] at hS
    simp [expectedObj_def, Fintype.card_eq_zero]

/-- Deterministic asymptotic consistency: if `P t ⊆ probSimplex S` eventually, `pStar ∈ P t`
eventually, and `ambRadiusToTrue (P t) pStar → 0`, then `droOptVal f X (P t) → soOptVal f X pStar`.
-/
theorem tendsto_droOptVal_of_tendsto_ambRadiusToTrue {χ S : Type*} [Fintype S]
    {f : χ → S → ℝ} {X : Set χ} {P : ℕ → Set (S → ℝ)} {pStar : S → ℝ} {G : ℝ}
    (hX_ne : X.Nonempty) (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G)
    (hpStar : pStar ∈ probSimplex S) (hP_sub : ∀ᶠ t in atTop, P t ⊆ probSimplex S)
    (hP_mem : ∀ᶠ t in atTop, pStar ∈ P t)
    (hP_rad : Tendsto (fun t ↦ ambRadiusToTrue (P t) pStar) atTop (𝓝 0)) :
    Tendsto (fun t ↦ droOptVal f X (P t)) atTop (𝓝 (soOptVal f X pStar)) := by
  have ⟨x₀, hx₀⟩ := hX_ne
  have ⟨s₀⟩ := nonempty_of_mem_probSimplex hpStar
  have hG : 0 ≤ G := (abs_nonneg (f x₀ s₀)).trans (hf x₀ hx₀ s₀)
  let C : ℝ := Real.sqrt (Fintype.card S) * G
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hG
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hso_lt : soOptVal f X pStar < soOptVal f X pStar + ε / 2 := by linarith
  have hbdd_so : BddBelow ((fun x ↦ expectedObj f x pStar) '' X) :=
    bddBelow_expectedObj_image hpStar hf
  rw [soOptVal_def, csInf_lt_iff hbdd_so (hX_ne.image _)] at hso_lt
  obtain ⟨_, ⟨x_ε, hx_ε, rfl⟩, hx_ε_lt⟩ := hso_lt
  have hrad_mul : Tendsto (fun t ↦ C * ambRadiusToTrue (P t) pStar) atTop (𝓝 0) := by
    simpa using hP_rad.const_mul C
  have hrad_ev := hrad_mul.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  have hev : ∀ᶠ t in atTop, dist (droOptVal f X (P t)) (soOptVal f X pStar) < ε := by
    filter_upwards [hP_sub, hP_mem, hrad_ev] with t ht_sub ht_mem ht_rad
    have hlo : soOptVal f X pStar ≤ droOptVal f X (P t) :=
      soOptVal_le_droOptVal hX_ne ht_mem ht_sub hf
    have hbdd_norm := bddAbove_l2Norm_image_of_subset ht_sub pStar
    have hinner : droInnerVal f (P t) x_ε ≤
        expectedObj f x_ε pStar + C * ambRadiusToTrue (P t) pStar := by
      rw [droInnerVal_def]
      refine csSup_le (Set.Nonempty.image _ ⟨pStar, ht_mem⟩) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hdiff := (abs_le.mp (abs_expectedObj_sub_expectedObj_le (p := p) (q := pStar)
        (hf x_ε hx_ε))).2
      have hmul := mul_le_mul_of_nonneg_left (le_ambRadiusToTrue hbdd_norm hp) hC
      dsimp only [C] at hmul ⊢
      linarith
    have hhi : droOptVal f X (P t) ≤ droInnerVal f (P t) x_ε := by
      rw [droOptVal_def]
      exact csInf_le (bddBelow_droInnerVal_image ⟨pStar, ht_mem⟩ ht_sub hf) ⟨x_ε, hx_ε, rfl⟩
    dsimp only at hx_ε_lt
    rw [← soOptVal_def] at hx_ε_lt
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact eventually_atTop.mp hev

private lemma tendsto_sub_one_atTop :
    Tendsto (fun t : ℕ ↦ t - 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun _ ht ↦ by omega⟩

/-- **Asymptotic consistency**: almost-sure convergence `droOptVal f X (P t ω) → soOptVal f X pStar`
from eventual containment and `ambRadiusToTrue (P t ω) pStar → 0`. -/
theorem thm_asymp_consis {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} {f : χ → S → ℝ} {X : Set χ} {P : ℕ → Ω → Set (S → ℝ)}
    {pStar : S → ℝ} {G : ℝ}
    (hX_ne : X.Nonempty) (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G)
    (hpStar : pStar ∈ probSimplex S) (hP_sub : ∀ ω t, P t ω ⊆ probSimplex S)
    (h_ae_mem : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, pStar ∈ P t ω)
    (h_ae_rad : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ambRadiusToTrue (P t ω) pStar) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (P t ω)) atTop (𝓝 (soOptVal f X pStar)) := by
  filter_upwards [h_ae_mem, h_ae_rad] with ω hmem hrad
  exact tendsto_droOptVal_of_tendsto_ambRadiusToTrue hX_ne hf hpStar
    (Eventually.of_forall (hP_sub ω)) hmem hrad

/-- Shifted-index asymptotic consistency (`P (t - 1) ω`). -/
theorem thm_asymp_consis_shift {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} {f : χ → S → ℝ} {X : Set χ} {P : ℕ → Ω → Set (S → ℝ)}
    {pStar : S → ℝ} {G : ℝ}
    (hX_ne : X.Nonempty) (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G)
    (hpStar : pStar ∈ probSimplex S) (hP_sub : ∀ ω t, P t ω ⊆ probSimplex S)
    (h_ae_mem : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, pStar ∈ P t ω)
    (h_ae_rad : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ambRadiusToTrue (P t ω) pStar) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (P (t - 1) ω)) atTop (𝓝 (soOptVal f X pStar)) := by
  filter_upwards [thm_asymp_consis hX_ne hf hpStar hP_sub h_ae_mem h_ae_rad] with ω hω
  exact hω.comp tendsto_sub_one_atTop

/-- Uniform boundedness of `f` on `X × S` when `X` is compact and `f · s` is continuous on `X`.
-/
theorem exists_uniform_bound_of_isCompact {χ S : Type*} [TopologicalSpace χ] [Finite S]
    {X : Set χ} (hX_comp : IsCompact X) {f : χ → S → ℝ}
    (hf_cont : ∀ s, ContinuousOn (fun x ↦ f x s) X) :
    ∃ G ≥ 0, ∀ x ∈ X, ∀ s, |f x s| ≤ G := by
  have := Fintype.ofFinite S
  have hbound : ∀ s : S, ∃ C : ℝ, ∀ x ∈ X, |f x s| ≤ C := fun s ↦ by
    simpa [Real.norm_eq_abs] using hX_comp.exists_bound_of_continuousOn (hf_cont s)
  let C : S → ℝ := fun s ↦ (hbound s).choose
  refine ⟨∑ s : S, max (C s) 0, Finset.sum_nonneg fun s _ ↦ le_max_right _ _, fun x hx s ↦ ?_⟩
  exact ((hbound s).choose_spec x hx).trans
    ((le_max_left (C s) 0).trans (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _)
      (Finset.mem_univ s)))

/-- Compactness specialization of asymptotic consistency. -/
theorem thm_asymp_consis_of_isCompact {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ]
    [Fintype S] {μ : Measure Ω} {f : χ → S → ℝ} {X : Set χ} {P : ℕ → Ω → Set (S → ℝ)}
    {pStar : S → ℝ} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun x ↦ f x s) X)
    (hpStar : pStar ∈ probSimplex S) (hP_sub : ∀ ω t, P t ω ⊆ probSimplex S)
    (h_ae_mem : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, pStar ∈ P t ω)
    (h_ae_rad : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ambRadiusToTrue (P t ω) pStar) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (P t ω)) atTop (𝓝 (soOptVal f X pStar)) := by
  obtain ⟨G, -, hG⟩ := exists_uniform_bound_of_isCompact hX_comp hf_cont
  exact thm_asymp_consis hX_ne hG hpStar hP_sub h_ae_mem h_ae_rad

/-- Asymptotic consistency for $\ell_2$-norm ambiguity sets (Theorem 2.2). -/
theorem thm_asymp_consis_l2 {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ} {G : ℝ}
    (hX_ne : X.Nonempty) (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G)
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (l2AmbiguitySetSeq Xobs δ t ω))
      atTop (𝓝 (soOptVal f X pStar)) :=
  thm_asymp_consis (P := l2AmbiguitySetSeq Xobs δ) hX_ne hf hpStar
    (fun ω t ↦ l2AmbiguitySetSeq_subset_probSimplex Xobs δ t ω)
    (ae_eventually_mem_l2AmbiguitySetSeq hXobs h_indep hpStar hlaw hδ0 hδ1)
    (lem_conv_of_distr_l2 hXobs h_indep hpStar hlaw hδ0 hδ1)

/-- Shifted-index asymptotic consistency for $\ell_2$-norm ambiguity sets. -/
theorem thm_asymp_consis_shift_l2 {Ω χ S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ} {G : ℝ}
    (hX_ne : X.Nonempty) (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G)
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (l2AmbiguitySetSeq Xobs δ (t - 1) ω))
      atTop (𝓝 (soOptVal f X pStar)) := by
  filter_upwards [thm_asymp_consis_l2 hX_ne hf hXobs h_indep hpStar hlaw hδ0 hδ1] with ω hω
  exact hω.comp tendsto_sub_one_atTop

/-- Asymptotic consistency for positive-definite kernel-based ambiguity sets
(Theorem 2.2). -/
theorem thm_asymp_consis_kernel {Ω χ S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ} {G : ℝ}
    (hX_ne : X.Nonempty) (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G)
    {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (kernelAmbiguitySetSeq M C Xobs δ t ω))
      atTop (𝓝 (soOptVal f X pStar)) :=
  thm_asymp_consis (P := kernelAmbiguitySetSeq M C Xobs δ) hX_ne hf hpStar
    (fun ω t ↦ kernelAmbiguitySetSeq_subset_probSimplex M C Xobs δ t ω)
    (ae_eventually_mem_kernelAmbiguitySetSeq hM.posSemidef hdiag hXobs h_indep hpStar hlaw hδ0 hδ1)
    (lem_conv_of_distr_kernel hM hdiag hXobs h_indep hpStar hlaw hδ0 hδ1)

/-- Shifted-index asymptotic consistency for positive-definite kernel-based ambiguity sets. -/
theorem thm_asymp_consis_shift_kernel {Ω χ S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ} {G : ℝ}
    (hX_ne : X.Nonempty) (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G)
    {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (kernelAmbiguitySetSeq M C Xobs δ (t - 1) ω))
      atTop (𝓝 (soOptVal f X pStar)) := by
  filter_upwards [thm_asymp_consis_kernel hX_ne hf hM hdiag hXobs h_indep hpStar hlaw hδ0 hδ1]
    with ω hω
  exact hω.comp tendsto_sub_one_atTop

/-- Asymptotic consistency for confidence-interval ambiguity sets under per-round containment
(Theorem 2.2). -/
theorem thm_asymp_consis_ci {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ} {G : ℝ}
    (hX_ne : X.Nonempty) (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G)
    {pHat : ℕ → Ω → S → ℝ} {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hmeas : ∀ t : ℕ, 1 ≤ t → NullMeasurableSet {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t} μ)
    (hcont : ∀ t : ℕ, 1 ≤ t →
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t}) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (ciAmbiguitySet (pHat t ω) δ t))
      atTop (𝓝 (soOptVal f X pStar)) :=
  thm_asymp_consis (P := fun t ω ↦ ciAmbiguitySet (pHat t ω) δ t)
    hX_ne hf hpStar (fun ω t ↦ ciAmbiguitySet_subset_probSimplex (pHat t ω) δ t)
    (ae_eventually_mem_of_containment hδ0.le hmeas hcont)
    (lem_conv_of_distr_ci hδ0 hδ1 hmeas hcont)

/-- Shifted-index asymptotic consistency for confidence-interval ambiguity sets. -/
theorem thm_asymp_consis_shift_ci {Ω χ S : Type*} [MeasurableSpace Ω]
    [Fintype S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ} {G : ℝ}
    (hX_ne : X.Nonempty) (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G)
    {pHat : ℕ → Ω → S → ℝ} {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hmeas : ∀ t : ℕ, 1 ≤ t → NullMeasurableSet {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t} μ)
    (hcont : ∀ t : ℕ, 1 ≤ t →
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t}) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (ciAmbiguitySet (pHat (t - 1) ω) δ (t - 1)))
      atTop (𝓝 (soOptVal f X pStar)) := by
  filter_upwards [thm_asymp_consis_ci hX_ne hf hpStar hδ0 hδ1 hmeas hcont] with ω hω
  exact hω.comp tendsto_sub_one_atTop

end AsymptoticConsistency

/-! ### 5. Convergence of Optimal Solutions (Theorem 2.3) -/

section SolutionConvergence

/-- Continuity of `droInnerVal f P` on `X` whenever each `f · s` is continuous on `X` and `P` is a
nonempty subset of `probSimplex S`. -/
theorem continuousOn_droInnerVal {χ S : Type*} [TopologicalSpace χ] [Fintype S]
    {f : χ → S → ℝ} {X : Set χ} {P : Set (S → ℝ)}
    (hf_cont : ∀ s, ContinuousOn (fun x ↦ f x s) X)
    (hP_ne : P.Nonempty) (hP_sub : P ⊆ probSimplex S) :
    ContinuousOn (droInnerVal f P) X := by
  intro y₀ hy₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hf_ev : ∀ᶠ y in 𝓝[X] y₀, ∀ s : S, |f y s - f y₀ s| < ε / 2 := by
    rw [Filter.eventually_all]
    intro s
    have hcont := (hf_cont s y₀ hy₀).tendsto
    rw [Metric.tendsto_nhds] at hcont
    filter_upwards [hcont (ε / 2) (by linarith)] with y hy
    simpa [Real.dist_eq] using hy
  filter_upwards [hf_ev] with y hy
  have hdiff_exp : ∀ p ∈ P, |expectedObj f y p - expectedObj f y₀ p| ≤ ε / 2 := fun p hp ↦ by
    have hp_simp := hP_sub hp
    calc |expectedObj f y p - expectedObj f y₀ p|
        = |∑ s : S, (f y s - f y₀ s) * p s| := by
          simp only [expectedObj_def, ← Finset.sum_sub_distrib, sub_mul]
      _ ≤ ∑ s : S, |(f y s - f y₀ s) * p s| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : S, |f y s - f y₀ s| * p s :=
          Finset.sum_congr rfl fun s _ ↦ by rw [abs_mul, abs_of_nonneg (hp_simp.1 s)]
      _ ≤ ∑ s : S, (ε / 2) * p s :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hy s).le (hp_simp.1 s)
      _ = ε / 2 := by rw [← Finset.mul_sum, hp_simp.2, mul_one]
  have h1 : droInnerVal f P y ≤ droInnerVal f P y₀ + ε / 2 := by
    rw [droInnerVal_def]
    refine csSup_le (hP_ne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    linarith [(abs_le.mp (hdiff_exp p hp)).2,
      expectedObj_le_droInnerVal hP_sub hp (f := f) (x := y₀)]
  have h2 : droInnerVal f P y₀ ≤ droInnerVal f P y + ε / 2 := by
    rw [droInnerVal_def]
    refine csSup_le (hP_ne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    linarith [(abs_le.mp (hdiff_exp p hp)).1,
      expectedObj_le_droInnerVal hP_sub hp (f := f) (x := y)]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Existence of an exact DRO minimizer in nonempty compact `X` when `f · s` is continuous on `X`
and `P` is a nonempty subset of `probSimplex S`. -/
theorem exists_isMinOn_droInnerVal {χ S : Type*} [TopologicalSpace χ] [Fintype S]
    {f : χ → S → ℝ} {X : Set χ} {P : Set (S → ℝ)}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun x ↦ f x s) X)
    (hP_ne : P.Nonempty) (hP_sub : P ⊆ probSimplex S) :
    ∃ x ∈ X, IsMinOn (droInnerVal f P) X x :=
  hX_comp.exists_isMinOn hX_ne (continuousOn_droInnerVal hf_cont hP_ne hP_sub)

/-- Deterministic accumulation-point optimality lemma: any cluster point of DRO minimizers `x t`
lies in `X` and minimizes `expectedObj f · pStar` on `X` whenever `droOptVal f X (P t)`
converges to `soOptVal f X pStar`. -/
theorem isMinOn_of_mapClusterPt_droOptVal {χ S : Type*} [TopologicalSpace χ] [T2Space χ]
    [Fintype S] {f : χ → S → ℝ} {X : Set χ} {P : ℕ → Set (S → ℝ)} {x : ℕ → χ}
    {pStar : S → ℝ} (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun y ↦ f y s) X)
    (hP_sub : ∀ᶠ t in atTop, P t ⊆ probSimplex S) (hP_mem : ∀ᶠ t in atTop, pStar ∈ P t)
    (hval : Tendsto (fun t ↦ droOptVal f X (P t)) atTop (𝓝 (soOptVal f X pStar)))
    (hx_mem : ∀ᶠ t in atTop, x t ∈ X)
    (hx_min : ∀ᶠ t in atTop, IsMinOn (droInnerVal f (P t)) X (x t))
    {xStar : χ} (hxStar : MapClusterPt xStar atTop x) :
    xStar ∈ X ∧ IsMinOn (fun y ↦ expectedObj f y pStar) X xStar := by
  have hxStar_mem : xStar ∈ X := hX_comp.isClosed.mem_of_mapClusterPt hxStar hx_mem
  refine ⟨hxStar_mem, ?_⟩
  let g : χ → ℝ := fun y ↦ expectedObj f y pStar
  have hg_cont : ContinuousOn g X := by
    simp only [g, expectedObj_def]
    exact continuousOn_finsetSum _ fun s _ ↦ (hf_cont s).mul continuousOn_const
  have hg_le_dro : ∀ᶠ t in atTop, g (x t) ≤ droOptVal f X (P t) := by
    filter_upwards [hP_sub, hP_mem, hx_mem, hx_min] with t ht_sub ht_mem ht_x ht_min
    exact expectedObj_le_droOptVal_of_mem_of_isMinOn ht_sub ht_mem ht_x ht_min
  have hmap_le : 𝓝 xStar ⊓ map x atTop ≤ 𝓝[X] xStar :=
    inf_le_inf_left _ (le_principal_iff.mpr (mem_map.mpr hx_mem))
  have hg_cluster : MapClusterPt (g xStar) atTop (g ∘ x) :=
    hxStar.tendsto_comp' ((hg_cont xStar hxStar_mem).tendsto.mono_left hmap_le)
  have hg_le_so : g xStar ≤ soOptVal f X pStar := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_upper : ∀ᶠ t in atTop, g (x t) < soOptVal f X pStar + ε / 2 := by
      filter_upwards [hg_le_dro, hval.eventually (gt_mem_nhds (by linarith :
        soOptVal f X pStar < soOptVal f X pStar + ε / 2))] with t h1 h2
      exact h1.trans_lt h2
    obtain ⟨t, h1, h2⟩ := ((hg_cluster.frequently
      (lt_mem_nhds (by linarith : g xStar - ε / 2 < g xStar))).and_eventually hev_upper).exists
    dsimp only [Function.comp_def] at h1
    linarith
  have hbdd_g : BddBelow (g '' X) := (hX_comp.image_of_continuousOn hg_cont).bddBelow
  intro y hy
  refine hg_le_so.trans ?_
  rw [soOptVal_def]
  exact csInf_le hbdd_g ⟨y, hy, rfl⟩

/-- **Convergence of optimal solutions**: on compact `X` with `f` continuous in `x`, almost
surely every accumulation point of exact DRO minimizers `x t ω` lies in `X` and solves the nominal
problem for `pStar`. -/
theorem thm_soln_conv {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ] [T2Space χ]
    [Fintype S] {μ : Measure Ω} {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Ω → Set (S → ℝ)} {x : ℕ → Ω → χ} {pStar : S → ℝ}
    (hX_comp : IsCompact X) (hf_cont : ∀ s, ContinuousOn (fun y ↦ f y s) X)
    (hP_sub : ∀ ω t, P t ω ⊆ probSimplex S)
    (h_ae_mem : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, pStar ∈ P t ω)
    (h_ae_val : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (P t ω)) atTop (𝓝 (soOptVal f X pStar)))
    (hx_min : ∀ ω t, 1 ≤ t → x t ω ∈ X ∧ IsMinOn (droInnerVal f (P t ω)) X (x t ω)) :
    ∀ᵐ ω ∂μ, ∀ xStar, MapClusterPt xStar atTop (fun t ↦ x t ω) →
      xStar ∈ X ∧ IsMinOn (fun y ↦ expectedObj f y pStar) X xStar := by
  filter_upwards [h_ae_mem, h_ae_val] with ω hmem hval xStar hxStar
  exact isMinOn_of_mapClusterPt_droOptVal hX_comp hf_cont
    (Eventually.of_forall (hP_sub ω)) hmem hval
    (eventually_atTop.mpr ⟨1, fun t ht ↦ (hx_min ω t ht).1⟩)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ (hx_min ω t ht).2⟩) hxStar

/-- Existence of an optimal accumulation point of `x t ω` in `X` under compactness of `X`. -/
theorem thm_soln_conv_exists {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ] [T2Space χ]
    [Fintype S] {μ : Measure Ω} {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Ω → Set (S → ℝ)} {x : ℕ → Ω → χ} {pStar : S → ℝ}
    (hX_comp : IsCompact X) (hf_cont : ∀ s, ContinuousOn (fun y ↦ f y s) X)
    (hP_sub : ∀ ω t, P t ω ⊆ probSimplex S)
    (h_ae_mem : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, pStar ∈ P t ω)
    (h_ae_val : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (P t ω)) atTop (𝓝 (soOptVal f X pStar)))
    (hx_min : ∀ ω t, 1 ≤ t → x t ω ∈ X ∧ IsMinOn (droInnerVal f (P t ω)) X (x t ω)) :
    ∀ᵐ ω ∂μ, ∃ xStar ∈ X, MapClusterPt xStar atTop (fun t ↦ x t ω) ∧
      IsMinOn (fun y ↦ expectedObj f y pStar) X xStar := by
  filter_upwards [thm_soln_conv hX_comp hf_cont hP_sub h_ae_mem h_ae_val hx_min] with ω hω
  have hle : map (fun t ↦ x t ω) atTop ≤ 𝓟 X :=
    le_principal_iff.mpr (mem_map.mpr (eventually_atTop.mpr ⟨1, fun t ht ↦ (hx_min ω t ht).1⟩))
  obtain ⟨xStar, hxStar_mem, hxStar_cl⟩ := hX_comp.exists_clusterPt hle
  exact ⟨xStar, hxStar_mem, hxStar_cl, (hω xStar hxStar_cl).2⟩

/-- Shifted-index solution convergence for any `IsDroOverTimeSeq f X P x`. -/
theorem thm_soln_conv_shift {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ] [T2Space χ]
    [Fintype S] {μ : Measure Ω} {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Ω → Set (S → ℝ)} {x : ℕ → Ω → χ} {pStar : S → ℝ}
    (hX_comp : IsCompact X) (hf_cont : ∀ s, ContinuousOn (fun y ↦ f y s) X)
    (hP_sub : ∀ ω t, P t ω ⊆ probSimplex S)
    (h_ae_mem : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, pStar ∈ P t ω)
    (h_ae_val : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (P (t - 1) ω)) atTop
      (𝓝 (soOptVal f X pStar)))
    (hSeq : IsDroOverTimeSeq f X P x) :
    ∀ᵐ ω ∂μ, ∀ xStar, MapClusterPt xStar atTop (fun t ↦ x t ω) →
      xStar ∈ X ∧ IsMinOn (fun y ↦ expectedObj f y pStar) X xStar := by
  have h_ae_mem_shift : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, pStar ∈ P (t - 1) ω := by
    filter_upwards [h_ae_mem] with ω hmem
    exact tendsto_sub_one_atTop.eventually hmem
  exact thm_soln_conv (P := fun t ω ↦ P (t - 1) ω) hX_comp hf_cont
    (fun ω t ↦ hP_sub ω (t - 1)) h_ae_mem_shift h_ae_val fun ω t ht ↦ hSeq ω t ht

/-- Shifted-index existence of an optimal accumulation point for `IsDroOverTimeSeq`. -/
theorem thm_soln_conv_shift_exists {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ]
    [T2Space χ] [Fintype S] {μ : Measure Ω} {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Ω → Set (S → ℝ)} {x : ℕ → Ω → χ} {pStar : S → ℝ}
    (hX_comp : IsCompact X) (hf_cont : ∀ s, ContinuousOn (fun y ↦ f y s) X)
    (hP_sub : ∀ ω t, P t ω ⊆ probSimplex S)
    (h_ae_mem : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, pStar ∈ P t ω)
    (h_ae_val : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (P (t - 1) ω)) atTop
      (𝓝 (soOptVal f X pStar)))
    (hSeq : IsDroOverTimeSeq f X P x) :
    ∀ᵐ ω ∂μ, ∃ xStar ∈ X, MapClusterPt xStar atTop (fun t ↦ x t ω) ∧
      IsMinOn (fun y ↦ expectedObj f y pStar) X xStar := by
  have h_ae_mem_shift : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, pStar ∈ P (t - 1) ω := by
    filter_upwards [h_ae_mem] with ω hmem
    exact tendsto_sub_one_atTop.eventually hmem
  exact thm_soln_conv_exists (P := fun t ω ↦ P (t - 1) ω) hX_comp hf_cont
    (fun ω t ↦ hP_sub ω (t - 1)) h_ae_mem_shift h_ae_val fun ω t ht ↦ hSeq ω t ht

/-- Convergence of optimal solutions for $\ell_2$-norm ambiguity sets. -/
theorem thm_soln_conv_l2 {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ] [T2Space χ]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun y ↦ f y s) X)
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : ℕ → Ω → χ}
    (hx_min : ∀ ω t, 1 ≤ t →
      x t ω ∈ X ∧ IsMinOn (droInnerVal f (l2AmbiguitySetSeq Xobs δ t ω)) X (x t ω)) :
    ∀ᵐ ω ∂μ, ∀ xStar, MapClusterPt xStar atTop (fun t ↦ x t ω) →
      xStar ∈ X ∧ IsMinOn (fun y ↦ expectedObj f y pStar) X xStar := by
  obtain ⟨G, -, hfG⟩ := exists_uniform_bound_of_isCompact hX_comp hf_cont
  exact thm_soln_conv (P := l2AmbiguitySetSeq Xobs δ) hX_comp hf_cont
    (fun ω t ↦ l2AmbiguitySetSeq_subset_probSimplex Xobs δ t ω)
    (ae_eventually_mem_l2AmbiguitySetSeq hXobs h_indep hpStar hlaw hδ0 hδ1)
    (thm_asymp_consis_l2 hX_ne hfG hXobs h_indep hpStar hlaw hδ0 hδ1) hx_min

/-- Shifted-index solution convergence for $\ell_2$-norm ambiguity sets along `IsDroOverTimeSeq`.
-/
theorem thm_soln_conv_shift_l2 {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ]
    [T2Space χ] [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun y ↦ f y s) X)
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : ℕ → Ω → χ}
    (hSeq : IsDroOverTimeSeq f X (l2AmbiguitySetSeq Xobs δ) x) :
    ∀ᵐ ω ∂μ, ∀ xStar, MapClusterPt xStar atTop (fun t ↦ x t ω) →
      xStar ∈ X ∧ IsMinOn (fun y ↦ expectedObj f y pStar) X xStar := by
  obtain ⟨G, -, hfG⟩ := exists_uniform_bound_of_isCompact hX_comp hf_cont
  exact thm_soln_conv_shift (P := l2AmbiguitySetSeq Xobs δ) hX_comp hf_cont
    (fun ω t ↦ l2AmbiguitySetSeq_subset_probSimplex Xobs δ t ω)
    (ae_eventually_mem_l2AmbiguitySetSeq hXobs h_indep hpStar hlaw hδ0 hδ1)
    (thm_asymp_consis_shift_l2 hX_ne hfG hXobs h_indep hpStar hlaw hδ0 hδ1) hSeq

/-- Convergence of optimal solutions for positive-definite kernel-based ambiguity sets. -/
theorem thm_soln_conv_kernel {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ] [T2Space χ]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun y ↦ f y s) X)
    {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : ℕ → Ω → χ}
    (hx_min : ∀ ω t, 1 ≤ t →
      x t ω ∈ X ∧ IsMinOn (droInnerVal f (kernelAmbiguitySetSeq M C Xobs δ t ω)) X (x t ω)) :
    ∀ᵐ ω ∂μ, ∀ xStar, MapClusterPt xStar atTop (fun t ↦ x t ω) →
      xStar ∈ X ∧ IsMinOn (fun y ↦ expectedObj f y pStar) X xStar := by
  obtain ⟨G, -, hfG⟩ := exists_uniform_bound_of_isCompact hX_comp hf_cont
  exact thm_soln_conv (P := kernelAmbiguitySetSeq M C Xobs δ) hX_comp hf_cont
    (fun ω t ↦ kernelAmbiguitySetSeq_subset_probSimplex M C Xobs δ t ω)
    (ae_eventually_mem_kernelAmbiguitySetSeq hM.posSemidef hdiag hXobs h_indep hpStar hlaw hδ0 hδ1)
    (thm_asymp_consis_kernel hX_ne hfG hM hdiag hXobs h_indep hpStar hlaw hδ0 hδ1) hx_min

/-- Shifted-index solution convergence for positive-definite kernel-based ambiguity sets along
`IsDroOverTimeSeq`. -/
theorem thm_soln_conv_shift_kernel {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ]
    [T2Space χ] [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun y ↦ f y s) X)
    {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : ℕ → Ω → χ}
    (hSeq : IsDroOverTimeSeq f X (kernelAmbiguitySetSeq M C Xobs δ) x) :
    ∀ᵐ ω ∂μ, ∀ xStar, MapClusterPt xStar atTop (fun t ↦ x t ω) →
      xStar ∈ X ∧ IsMinOn (fun y ↦ expectedObj f y pStar) X xStar := by
  obtain ⟨G, -, hfG⟩ := exists_uniform_bound_of_isCompact hX_comp hf_cont
  exact thm_soln_conv_shift (P := kernelAmbiguitySetSeq M C Xobs δ) hX_comp hf_cont
    (fun ω t ↦ kernelAmbiguitySetSeq_subset_probSimplex M C Xobs δ t ω)
    (ae_eventually_mem_kernelAmbiguitySetSeq hM.posSemidef hdiag hXobs h_indep hpStar hlaw hδ0 hδ1)
    (thm_asymp_consis_shift_kernel hX_ne hfG hM hdiag hXobs h_indep hpStar hlaw hδ0 hδ1) hSeq

/-- Convergence of optimal solutions for confidence-interval ambiguity sets under per-round
containment. -/
theorem thm_soln_conv_ci {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ] [T2Space χ]
    [Fintype S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun y ↦ f y s) X)
    {pHat : ℕ → Ω → S → ℝ} {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hmeas : ∀ t : ℕ, 1 ≤ t → NullMeasurableSet {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t} μ)
    (hcont : ∀ t : ℕ, 1 ≤ t →
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t})
    {x : ℕ → Ω → χ}
    (hx_min : ∀ ω t, 1 ≤ t →
      x t ω ∈ X ∧ IsMinOn (droInnerVal f (ciAmbiguitySet (pHat t ω) δ t)) X (x t ω)) :
    ∀ᵐ ω ∂μ, ∀ xStar, MapClusterPt xStar atTop (fun t ↦ x t ω) →
      xStar ∈ X ∧ IsMinOn (fun y ↦ expectedObj f y pStar) X xStar := by
  obtain ⟨G, -, hfG⟩ := exists_uniform_bound_of_isCompact hX_comp hf_cont
  exact thm_soln_conv (P := fun t ω ↦ ciAmbiguitySet (pHat t ω) δ t) hX_comp hf_cont
    (fun ω t ↦ ciAmbiguitySet_subset_probSimplex (pHat t ω) δ t)
    (ae_eventually_mem_of_containment hδ0.le hmeas hcont)
    (thm_asymp_consis_ci hX_ne hfG hpStar hδ0 hδ1 hmeas hcont) hx_min

/-- Shifted-index solution convergence for confidence-interval ambiguity sets along
`IsDroOverTimeSeq`. -/
theorem thm_soln_conv_shift_ci {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ] [T2Space χ]
    [Fintype S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun y ↦ f y s) X)
    {pHat : ℕ → Ω → S → ℝ} {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hmeas : ∀ t : ℕ, 1 ≤ t → NullMeasurableSet {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t} μ)
    (hcont : ∀ t : ℕ, 1 ≤ t →
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t})
    {x : ℕ → Ω → χ}
    (hSeq : IsDroOverTimeSeq f X (fun t ω ↦ ciAmbiguitySet (pHat t ω) δ t) x) :
    ∀ᵐ ω ∂μ, ∀ xStar, MapClusterPt xStar atTop (fun t ↦ x t ω) →
      xStar ∈ X ∧ IsMinOn (fun y ↦ expectedObj f y pStar) X xStar := by
  obtain ⟨G, -, hfG⟩ := exists_uniform_bound_of_isCompact hX_comp hf_cont
  exact thm_soln_conv_shift (P := fun t ω ↦ ciAmbiguitySet (pHat t ω) δ t) hX_comp hf_cont
    (fun ω t ↦ ciAmbiguitySet_subset_probSimplex (pHat t ω) δ t)
    (ae_eventually_mem_of_containment hδ0.le hmeas hcont)
    (thm_asymp_consis_shift_ci hX_ne hfG hpStar hδ0 hδ1 hmeas hcont) hSeq

/-- Joint non-vacuity sanity check on `Fin 2` with the non-diagonal positive-definite kernel matrix
`fin2NonDiagKernel`, an i.i.d. Bernoulli(1/2) observation stream under `Measure.infinitePi`, a
strictly convex quadratic objective `f x = ![x ^ 2, (1 - x) ^ 2]` on `[0, 1]` with unique true
minimizer `xStar = 1 / 2`, and an `IsDroOverTimeSeq` realizing every convergence theorem
simultaneously. -/
theorem exists_convergence_fin_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Xobs : ℕ → Ω → Fin 2) (pStar : Fin 2 → ℝ) (P : ℕ → Ω → Set (Fin 2 → ℝ))
      (x : ℕ → Ω → ℝ) (f : ℝ → Fin 2 → ℝ) (Xset : Set ℝ),
      pStar = ![1 / 2, 1 / 2] ∧
      Xset = Set.Icc 0 1 ∧
      P = kernelAmbiguitySetSeq fin2NonDiagKernel 2 Xobs (1 / 2) ∧
      (∀ t, 1 ≤ t → 1 - deltaSeq (1 / 2) t ≤ μ.real {ω | pStar ∈ P t ω}) ∧
      (1 - (1 / 2 : ℝ) ≤ μ.real {ω | ∀ t : ℕ, pStar ∈ P t ω}) ∧
      IsDroOverTimeSeq f Xset P x ∧
      (∀ t, 1 ≤ t → 1 - deltaSeq (1 / 2) t ≤
        μ.real {ω | expectedObj f (x (t + 1) ω) pStar ≤ droOptVal f Xset (P t ω)}) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t ↦ ambRadiusToTrue (P t ω) pStar) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f Xset (P (t - 1) ω)) atTop
        (𝓝 (soOptVal f Xset pStar))) ∧
      (∀ᵐ ω ∂μ, (∃ xStar ∈ Xset, MapClusterPt xStar atTop (fun t ↦ x t ω)) ∧
        ∀ xStar, MapClusterPt xStar atTop (fun t ↦ x t ω) → xStar = 1 / 2) := by
  let ν : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, one_div,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  let μ : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let Xobs : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
  let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let P : ℕ → (ℕ → Fin 2) → Set (Fin 2 → ℝ) :=
    kernelAmbiguitySetSeq fin2NonDiagKernel 2 Xobs (1 / 2)
  let f : ℝ → Fin 2 → ℝ := fun y k ↦ if k = 0 then y ^ 2 else (1 - y) ^ 2
  let Xset : Set ℝ := Set.Icc 0 1
  have hX_ne : Xset.Nonempty := ⟨1 / 2, by norm_num [Xset]⟩
  have hX_comp : IsCompact Xset := isCompact_Icc
  have hf_cont : ∀ k : Fin 2, ContinuousOn (fun y ↦ f y k) Xset := fun k ↦ by
    have h0 : ContinuousOn (fun y : ℝ ↦ y ^ 2) Xset := by fun_prop
    have h1 : ContinuousOn (fun y : ℝ ↦ (1 - y) ^ 2) Xset := by fun_prop
    fin_cases k
    · simpa only [f, Fin.zero_eta, Fin.isValue, ↓reduceIte] using h0
    · simpa only [f, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte] using h1
  have hXobs_meas : ∀ k, Measurable (Xobs k) := fun k ↦ measurable_pi_apply k
  have h_indep : iIndepFun Xobs μ := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hpStar : pStar ∈ probSimplex (Fin 2) := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [pStar], ?_⟩
    norm_num [pStar, Fin.sum_univ_two]
  have hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s := fun k s ↦ by
    have hmap : μ.map (Xobs k) = ν := Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k
    have hpre : {ω : ℕ → Fin 2 | Xobs k ω = s} = (Xobs k) ⁻¹' {s} := by rfl
    rw [hpre, measureReal_def, ← Measure.map_apply (hXobs_meas k) (measurableSet_singleton s), hmap]
    fin_cases s <;> simp [ν, pStar, ENNReal.toReal_inv]
  have hM : fin2NonDiagKernel.PosDef := posDef_fin2NonDiagKernel
  have hdiag : ∀ s : Fin 2, fin2NonDiagKernel s s ≤ 2 := fun s ↦ by simp
  have hex_min : ∀ (ω : ℕ → Fin 2) (t : ℕ),
      ∃ y ∈ Xset, IsMinOn (droInnerVal f (P t ω)) Xset y := fun ω t ↦
    exists_isMinOn_droInnerVal hX_ne hX_comp hf_cont
      (kernelAmbiguitySetSeq_nonempty fin2NonDiagKernel 2 Xobs (1 / 2) t ω)
      (kernelAmbiguitySetSeq_subset_probSimplex fin2NonDiagKernel 2 Xobs (1 / 2) t ω)
  let x : ℕ → (ℕ → Fin 2) → ℝ := fun t ω ↦
    if t = 0 then 1 / 2 else (hex_min ω (t - 1)).choose
  have hSeq : IsDroOverTimeSeq f Xset P x := fun ω t ht ↦ by
    have ht0 : t ≠ 0 := by omega
    simp only [x, ht0, ↓reduceIte]
    exact (hex_min ω (t - 1)).choose_spec
  have h_ae_sol := thm_soln_conv_shift_kernel hX_ne hX_comp hf_cont hM hdiag hXobs_meas h_indep
    hpStar hlaw (by norm_num) (by norm_num) hSeq
  have h_ae_mem := ae_eventually_mem_kernelAmbiguitySetSeq hM.posSemidef hdiag hXobs_meas h_indep
    hpStar hlaw (δ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨G, -, hfG⟩ := exists_uniform_bound_of_isCompact hX_comp hf_cont
  have h_ae_val := thm_asymp_consis_shift_kernel hX_ne hfG hM hdiag hXobs_meas
    h_indep hpStar hlaw (δ := 1 / 2) (by norm_num) (by norm_num)
  have h_ae_ex := thm_soln_conv_shift_exists hX_comp hf_cont
    (fun ω t ↦ kernelAmbiguitySetSeq_subset_probSimplex fin2NonDiagKernel 2 Xobs (1 / 2) t ω)
    h_ae_mem h_ae_val hSeq
  refine ⟨ℕ → Fin 2, inferInstance, μ, inferInstance, Xobs, pStar, P, x, f, Xset,
    rfl, rfl, rfl, ?_, ?_, hSeq, ?_, ?_, h_ae_val, ?_⟩
  · exact thm_dist_incl_kernel hM.posSemidef hdiag hXobs_meas h_indep hpStar hlaw
      (by norm_num) (by norm_num)
  · exact thm_dist_incl_uniform_kernel hM.posSemidef hdiag hXobs_meas h_indep hpStar hlaw
      (by norm_num) (by norm_num)
  · exact thm_finite_guaran_kernel_of_isDroOverTimeSeq hM.posSemidef hdiag hXobs_meas h_indep
      hpStar hlaw (by norm_num) (by norm_num) hSeq
  · exact lem_conv_of_distr_kernel hM hdiag hXobs_meas h_indep hpStar hlaw
      (by norm_num) (by norm_num)
  · filter_upwards [h_ae_sol, h_ae_ex] with ω hω_sol ⟨xEx, hxEx_mem, hxEx_cl, _⟩
    refine ⟨⟨xEx, hxEx_mem, hxEx_cl⟩, fun xStar hxStar ↦ ?_⟩
    have hmin : expectedObj f xStar pStar ≤ expectedObj f (1 / 2) pStar :=
      (hω_sol xStar hxStar).2 (show (1 / 2 : ℝ) ∈ Xset by norm_num [Xset])
    have hexp : ∀ y : ℝ, expectedObj f y pStar = (y - 1 / 2) ^ 2 + 1 / 4 := fun y ↦ by
      simp only [expectedObj_def, Fin.sum_univ_two, f, pStar, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      ring
    rw [hexp xStar, hexp (1 / 2)] at hmin
    have hsq0 : (xStar - 1 / 2) ^ 2 ≤ 0 := by linarith
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))

end SolutionConvergence

end Papers.arxiv_2304_05377

end
