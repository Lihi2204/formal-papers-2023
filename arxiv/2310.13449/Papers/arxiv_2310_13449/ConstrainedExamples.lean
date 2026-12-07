module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Differential Calculus on
   Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology",
   arXiv:2310.13449 (v1, arXiv:2310.13449v2), https://arxiv.org/abs/2310.13449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_13449.WeightedAndLocalized
public import Papers.arxiv_2310_13449.IndependenceExamples
public import TauCeti.Algebra.Homology.ModuleCat.Basic

import Mathlib.Tactic.FinCases

/-!
# Finite Examples of Constrained Homology and Cohomology on `Fin 3`

Formalization of Section 4.3 Example 4.7(1) (`\label{ex-8.778}`, lines 1765–1821) of
Shiquan Ren, *Differential Calculus on Hypergraphs and Mayer-Vietoris Sequences for the Constrained
Persistent Homology* (`arXiv:2310.13449v2`, `main.tex`), together
with a public re-export of Example 4.7(2) from `IndependenceExamples`. All results are proved
under standard Lean axioms.

## Main declarations

- **Example 4.7(1) simplicial complexes & partial derivatives**: `ex46SimplicialK1`,
  `ex46SimplicialK2`, `ex46SimplicialK1_inf_K2_faces`, `ex46SimplicialK1_sup_K2_faces`,
  `fin3Simplex`, `mem_ex46_sup_iff`, `mem_ex46_inf_iff`, and the nine degree-1 partial derivative
  identities `ex46_partialDeriv_01_j0` .. `ex46_partialDeriv_02_j2`.
- **Example 4.7(1) degree-0 homology `H_0`**: all twelve evaluations
  `ex46_K1_H0_j0` .. `ex46_K1_sup_K2_H0_j2`.
- **Example 4.7(1) degree-1 homology `H_1`, counterexamples & usual `H_1`**: the four vanishing
  theorems (`subsingleton_ex46_K1_H1_j0`, `subsingleton_ex46_K2_H1_j1`,
  `subsingleton_ex46_K1_inf_K2_H1_j0`, `subsingleton_ex46_K1_inf_K2_H1_j1`), the eight sharp
  isomorphisms `≃ₗ[R] R` (`ex46_K1_H1_j1_equiv` .. `ex46_K1_sup_K2_H1_j2_equiv`),
  non-vanishing counterexamples `ex46_1_H1_counterexamples`, and `ex46_K1_sup_K2_usual_H1_equiv`.
- **Example 4.7(2) independence hypergraphs, coboundaries & cohomology `H^0, H^1, H^2`**
  (re-exported from `Papers.arxiv_2310_13449.IndependenceExamples`): `ex46IndependenceL1`,
  `ex46IndependenceL2`, `ex46IndependenceL1_inf_L2_faces`, `ex46IndependenceL1_sup_L2_faces`,
  `fin3IndEdge`, `mem_ex46IndependenceL1_iff`, `mem_ex46IndependenceL2_iff`, `mem_ex46_L_inf_iff`,
  `mem_ex46_L_sup_iff`, direct `dv_j` identities `ex46_dv_0_j0` .. `ex46_dv_01_j2`, and all 36
  evaluations `ex46_L1_H0_j0` .. `ex46_L1_sup_L2_H2_j2`.

## Source correspondence

- Example 4.7(1) (`main.tex` lines 1765–1821): `ex46SimplicialK1`, `ex46SimplicialK2`,
  `ex46_K1_H0_j0`..`ex46_K1_sup_K2_H0_j2`, `subsingleton_ex46_*`, `ex46_*_H1_j*_equiv`,
  `ex46_1_H1_counterexamples`, `ex46_K1_sup_K2_usual_H1_equiv`.
- Example 4.7(2) (`main.tex` lines 1823–1887): `ex46IndependenceL1`, `ex46IndependenceL2`,
  `ex46_L1_H0_j0`..`ex46_L1_sup_L2_H2_j2`.

## Formalization Notes

- Example 4.7(1) (`arXiv:2310.13449v2`, `main.tex` lines 1788, 1802, 1816) asserts that
  $H_1(\mathcal{K}_i, \partial/\partial v_j) = 0$ for all $i \in \{1,2\}$ and $j \in \{0,1,2\}$,
  and likewise for $\mathcal{K}_1 \cap \mathcal{K}_2$ and $\mathcal{K}_1 \cup \mathcal{K}_2$.
  For every pair where a $1$-simplex does not contain $v_j$, $\partial/\partial v_j$ kills that
  $1$-simplex and there are no $2$-simplices, so $H_1 \simeq_R R$ (non-zero over any
  `[Nontrivial R]`). Formalized via `ex46_1_H1_counterexamples` and the eight sharp `≃ₗ[R] R`
  isomorphisms.
-/

public section

namespace Papers.arxiv_2310_13449

noncomputable section

open CategoryTheory
open scoped BigOperators PreAbstractSimplicialComplex

/-! ### 1. Generic Retraction Helpers for Constrained (Co)Homology -/

section Retractions

private lemma chain_eq_zero_of_cycle {V R : Type*} [LinearOrder V] [CommRing R]
    (K : PreAbstractSimplicialComplex V) (α : ⋀[R]^(2 * 0 + 1) (V →₀ R)) (n : ℕ)
    {x : HyperedgeChain (simplicialToHypergraph K) R (n + 1)}
    (hx : (constrainedChainComplex K α 0).d (n + 1) n
      ((constrainedZeroChainEquiv (simplicialToHypergraph K) R (n + 1)).symm x) = 0) :
    constrainedZeroChainEquiv (simplicialToHypergraph K) R n (constrainedChainDiff K α 0 n
      ((constrainedZeroChainEquiv (simplicialToHypergraph K) R (n + 1)).symm x)) = 0 := by
  have hx0 : (constrainedChainDiff K α 0 n)
      ((constrainedZeroChainEquiv (simplicialToHypergraph K) R (n + 1)).symm x) = 0 := by
    rwa [constrainedChainComplex_d] at hx
  simp [hx0]

private lemma cochain_eq_zero_of_cocycle {V R : Type*} [LinearOrder V] [CommRing R]
    (L : IndependenceHypergraph V) (ω : ⋀[R]^(2 * 0 + 1) (V →₀ R)) (n : ℕ)
    {x : HyperedgeChain L.toHypergraph R n}
    (hx : (constrainedCochainComplex L ω 0).d n (n + 1)
      ((constrainedZeroChainEquiv L.toHypergraph R n).symm x) = 0) :
    constrainedZeroChainEquiv L.toHypergraph R (n + 1) (constrainedCochainDiff L ω 0 n
      ((constrainedZeroChainEquiv L.toHypergraph R n).symm x)) = 0 := by
  have hx0 : (constrainedCochainDiff L ω 0 n)
      ((constrainedZeroChainEquiv L.toHypergraph R n).symm x) = 0 := by
    rwa [constrainedCochainComplex_d] at hx
  simp [hx0]

private def homRetractEquiv {R Z A C_prev : Type*} [CommRing R] [AddCommGroup Z] [Module R Z]
    [AddCommGroup A] [Module R A] [AddCommGroup C_prev] [Module R C_prev]
    {ι : Type*} {c : ComplexShape ι} (C : HomologicalComplex (ModuleCat R) c)
    {n m p : ι} (hm : c.next n = m) (hp : c.prev n = p)
    (eₙ : C.X n ≃ₗ[R] A) (eₚ : C.X p ≃ₗ[R] C_prev)
    (δ_in : C_prev →ₗ[R] A) (hδ_in : ∀ y : C.X p, eₙ (C.d p n y) = δ_in (eₚ y))
    (j : Z →ₗ[R] A) (π : A →ₗ[R] Z) (hπj : ∀ z, π (j z) = z)
    (hdj : ∀ z, C.d n m (eₙ.symm (j z)) = 0) (hπd : ∀ y : C_prev, π (δ_in y) = 0)
    (hsurj : ∀ x : A, C.d n m (eₙ.symm x) = 0 → ∃ y : C_prev, δ_in y = x - j (π x)) :
    (C.homology n : Type _) ≃ₗ[R] Z :=
  (LinearEquiv.ofBijective (C.moduleCatHomologyClass hm (eₙ.symm.toLinearMap ∘ₗ j) hdj)
    ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ by
      rw [C.moduleCatHomologyClass_eq_zero_iff hm _ hdj hp] at hz
      obtain ⟨y, hy⟩ := hz
      have h0 : δ_in (eₚ y) = j z := by rw [← hδ_in, hy]; exact eₙ.apply_symm_apply _
      have h1 := congrArg π h0; rw [hπd, hπj] at h1; exact h1.symm,
    fun h ↦ by
      obtain ⟨x, hx, rfl⟩ := C.exists_homologyπ_moduleCatCyclesMk_eq m hm h
      obtain ⟨y, hy⟩ := hsurj (eₙ x) (by rwa [eₙ.symm_apply_apply])
      refine ⟨π (eₙ x), ?_⟩
      rw [HomologicalComplex.moduleCatHomologyClass_apply]
      refine C.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d (eₚ.symm (-y)) ?_
      rw [C.iCycles_moduleCatCyclesMk, C.iCycles_moduleCatCyclesMk]
      apply eₙ.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub, eₙ.apply_symm_apply, hδ_in,
        eₚ.apply_symm_apply, map_neg, hy, neg_sub]⟩).symm

private def homKerEquiv {R Z A : Type*} [CommRing R] [AddCommGroup Z] [Module R Z]
    [AddCommGroup A] [Module R A]
    {ι : Type*} {c : ComplexShape ι} (C : HomologicalComplex (ModuleCat R) c)
    {n m p : ι} (hm : c.next n = m) (hp : c.prev n = p)
    (eₙ : C.X n ≃ₗ[R] A) (hp_zero : ∀ y : C.X p, C.d p n y = 0)
    (j : Z →ₗ[R] A) (π : A →ₗ[R] Z) (hπj : ∀ z, π (j z) = z)
    (hdj : ∀ z, C.d n m (eₙ.symm (j z)) = 0)
    (hker : ∀ x : A, C.d n m (eₙ.symm x) = 0 → x = j (π x)) :
    (C.homology n : Type _) ≃ₗ[R] Z :=
  (LinearEquiv.ofBijective (C.moduleCatHomologyClass hm (eₙ.symm.toLinearMap ∘ₗ j) hdj)
    ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ by
      rw [C.moduleCatHomologyClass_eq_zero_iff hm _ hdj hp] at hz
      obtain ⟨y, hy⟩ := hz; rw [hp_zero] at hy
      have h0 : j z = 0 := eₙ.symm.injective (by rw [map_zero]; exact hy.symm)
      rw [← hπj z, h0, map_zero],
    fun h ↦ by
      obtain ⟨x, hx, rfl⟩ := C.exists_homologyπ_moduleCatCyclesMk_eq m hm h
      have hrep := hker (eₙ x) (by rwa [eₙ.symm_apply_apply])
      refine ⟨π (eₙ x), ?_⟩
      rw [HomologicalComplex.moduleCatHomologyClass_apply]; congr 1
      apply C.moduleCat_iCycles_injective n
      rw [C.iCycles_moduleCatCyclesMk, C.iCycles_moduleCatCyclesMk]
      exact eₙ.injective (by simp [hrep.symm])⟩).symm

private lemma subsingleton_of_ker_zero {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {ι : Type*} {c : ComplexShape ι} (C : HomologicalComplex (ModuleCat R) c) {n m : ι}
    (hm : c.next n = m) (eₙ : C.X n ≃ₗ[R] A)
    (hker : ∀ x : A, C.d n m (eₙ.symm x) = 0 → x = 0) :
    Subsingleton (C.homology n : Type _) :=
  subsingleton_iff_forall_eq 0 |>.mpr fun h ↦ by
    obtain ⟨x, hx, rfl⟩ := C.exists_homologyπ_moduleCatCyclesMk_eq m hm h
    have hx0 : x = 0 :=
      eₙ.injective (by rw [map_zero]; exact hker (eₙ x) (by rwa [eₙ.symm_apply_apply]))
    rw [← map_zero (C.homologyπ n).hom]; congr 1
    exact C.moduleCat_iCycles_injective n (by rw [C.iCycles_moduleCatCyclesMk, map_zero, hx0])

private def constrainedHomologyZeroEquiv {V R Z : Type*} [LinearOrder V] [CommRing R]
    [AddCommGroup Z] [Module R Z]
    (K : PreAbstractSimplicialComplex V) (α : ⋀[R]^(2 * 0 + 1) (V →₀ R))
    (j : Z →ₗ[R] HyperedgeChain (simplicialToHypergraph K) R 0)
    (π : HyperedgeChain (simplicialToHypergraph K) R 0 →ₗ[R] Z) (hπj : ∀ z, π (j z) = z)
    (hπd : ∀ y : HyperedgeChain (simplicialToHypergraph K) R 1,
      π (constrainedZeroChainEquiv (simplicialToHypergraph K) R 0 (constrainedChainDiff K α 0 0
        ((constrainedZeroChainEquiv (simplicialToHypergraph K) R 1).symm y))) = 0)
    (hsurj : ∀ x, ∃ y : HyperedgeChain (simplicialToHypergraph K) R 1,
      constrainedZeroChainEquiv (simplicialToHypergraph K) R 0 (constrainedChainDiff K α 0 0
        ((constrainedZeroChainEquiv (simplicialToHypergraph K) R 1).symm y)) = x - j (π x)) :
    (constrainedHomology K α 0 0 : Type _) ≃ₗ[R] Z :=
  let C := constrainedChainComplex K α 0
  let e₀ := constrainedZeroChainEquiv (simplicialToHypergraph K) R 0
  let e₁ := constrainedZeroChainEquiv (simplicialToHypergraph K) R 1
  homRetractEquiv C ChainComplex.next_nat_zero (ChainComplex.prev ℕ 0) e₀ e₁
    (e₀.toLinearMap ∘ₗ constrainedChainDiff K α 0 0 ∘ₗ e₁.symm.toLinearMap)
    (fun y ↦ by change e₀ ((C.d (0 + 1) 0) y) = _; rw [constrainedChainComplex_d]; simp [e₀, e₁])
    j π hπj (fun z ↦ by rw [C.shape 0 0 (by simp)]; rfl) hπd fun x _ ↦ hsurj x

private lemma subsingleton_constrainedHomologyOne {V R : Type*} [LinearOrder V] [CommRing R]
    (K : PreAbstractSimplicialComplex V) (α : ⋀[R]^(2 * 0 + 1) (V →₀ R))
    (hker : ∀ x : HyperedgeChain (simplicialToHypergraph K) R 1,
      constrainedZeroChainEquiv (simplicialToHypergraph K) R 0 (constrainedChainDiff K α 0 0
        ((constrainedZeroChainEquiv (simplicialToHypergraph K) R 1).symm x)) = 0 → x = 0) :
    Subsingleton (constrainedHomology K α 0 1 : Type _) :=
  subsingleton_of_ker_zero _ (ChainComplex.next_nat_succ 0)
    (constrainedZeroChainEquiv (simplicialToHypergraph K) R 1)
    fun x hx ↦ hker x (chain_eq_zero_of_cycle K α 0 hx)

private def constrainedHomologyOneEquiv {V R Z : Type*} [LinearOrder V] [CommRing R]
    [AddCommGroup Z] [Module R Z]
    (K : PreAbstractSimplicialComplex V) (α : ⋀[R]^(2 * 0 + 1) (V →₀ R))
    (hempty : IsEmpty (EdgeOfDim (simplicialToHypergraph K) 2))
    (j : Z →ₗ[R] HyperedgeChain (simplicialToHypergraph K) R 1)
    (π : HyperedgeChain (simplicialToHypergraph K) R 1 →ₗ[R] Z) (hπj : ∀ z, π (j z) = z)
    (hdj : ∀ z, constrainedZeroChainEquiv (simplicialToHypergraph K) R 0
      (constrainedChainDiff K α 0 0
        ((constrainedZeroChainEquiv (simplicialToHypergraph K) R 1).symm (j z))) = 0)
    (hker : ∀ x : HyperedgeChain (simplicialToHypergraph K) R 1,
      constrainedZeroChainEquiv (simplicialToHypergraph K) R 0 (constrainedChainDiff K α 0 0
        ((constrainedZeroChainEquiv (simplicialToHypergraph K) R 1).symm x)) = 0 →
      x = j (π x)) :
    (constrainedHomology K α 0 1 : Type _) ≃ₗ[R] Z :=
  let e₀ := constrainedZeroChainEquiv (simplicialToHypergraph K) R 0
  let e₂ := constrainedZeroChainEquiv (simplicialToHypergraph K) R 2
  homKerEquiv (constrainedChainComplex K α 0) (ChainComplex.next_nat_succ 0)
    (ChainComplex.prev ℕ 1) (constrainedZeroChainEquiv (simplicialToHypergraph K) R 1)
    (fun y ↦ by
      have hy0 : y = 0 := e₂.injective (by rw [map_zero]; ext a; exact hempty.elim a)
      rw [hy0, map_zero])
    j π hπj
    (fun z ↦ by
      rw [constrainedChainComplex_d]; exact e₀.injective (by rw [map_zero]; exact hdj z))
    fun x hx ↦ hker x (chain_eq_zero_of_cycle K α 0 hx)

private lemma subsingleton_constrainedCohomologyZero {V R : Type*} [LinearOrder V] [CommRing R]
    (L : IndependenceHypergraph V) (ω : ⋀[R]^(2 * 0 + 1) (V →₀ R))
    (hker : ∀ x : HyperedgeChain L.toHypergraph R 0,
      constrainedZeroChainEquiv L.toHypergraph R 1 (constrainedCochainDiff L ω 0 0
        ((constrainedZeroChainEquiv L.toHypergraph R 0).symm x)) = 0 → x = 0) :
    Subsingleton (constrainedCohomology L ω 0 0 : Type _) :=
  subsingleton_of_ker_zero _ (CochainComplex.next ℕ 0)
    (constrainedZeroChainEquiv L.toHypergraph R 0)
    fun x hx ↦ hker x (cochain_eq_zero_of_cocycle L ω 0 hx)

private def constrainedCohomologyZeroEquiv {V R Z : Type*} [LinearOrder V] [CommRing R]
    [AddCommGroup Z] [Module R Z]
    (L : IndependenceHypergraph V) (ω : ⋀[R]^(2 * 0 + 1) (V →₀ R))
    (j : Z →ₗ[R] HyperedgeChain L.toHypergraph R 0)
    (π : HyperedgeChain L.toHypergraph R 0 →ₗ[R] Z) (hπj : ∀ z, π (j z) = z)
    (hdj : ∀ z, constrainedZeroChainEquiv L.toHypergraph R 1 (constrainedCochainDiff L ω 0 0
      ((constrainedZeroChainEquiv L.toHypergraph R 0).symm (j z))) = 0)
    (hker : ∀ x : HyperedgeChain L.toHypergraph R 0,
      constrainedZeroChainEquiv L.toHypergraph R 1 (constrainedCochainDiff L ω 0 0
        ((constrainedZeroChainEquiv L.toHypergraph R 0).symm x)) = 0 →
      x = j (π x)) :
    (constrainedCohomology L ω 0 0 : Type _) ≃ₗ[R] Z :=
  let C := constrainedCochainComplex L ω 0
  let e₁ := constrainedZeroChainEquiv L.toHypergraph R 1
  homKerEquiv C (CochainComplex.next ℕ 0) CochainComplex.prev_nat_zero
    (constrainedZeroChainEquiv L.toHypergraph R 0)
    (fun y ↦ by rw [C.shape 0 0 (by simp)]; rfl)
    j π hπj
    (fun z ↦ by
      rw [constrainedCochainComplex_d]; exact e₁.injective (by rw [map_zero]; exact hdj z))
    fun x hx ↦ hker x (cochain_eq_zero_of_cocycle L ω 0 hx)

private lemma subsingleton_constrainedCohomologySucc {V R : Type*} [LinearOrder V] [CommRing R]
    (L : IndependenceHypergraph V) (ω : ⋀[R]^(2 * 0 + 1) (V →₀ R)) (n : ℕ)
    (hsurj : ∀ x : HyperedgeChain L.toHypergraph R (n + 1),
      constrainedZeroChainEquiv L.toHypergraph R (n + 2) (constrainedCochainDiff L ω 0 (n + 1)
        ((constrainedZeroChainEquiv L.toHypergraph R (n + 1)).symm x)) = 0 →
      ∃ y : HyperedgeChain L.toHypergraph R n, constrainedZeroChainEquiv L.toHypergraph R (n + 1)
        (constrainedCochainDiff L ω 0 n ((constrainedZeroChainEquiv L.toHypergraph R n).symm y)) =
        x) :
    Subsingleton (constrainedCohomology L ω 0 (n + 1) : Type _) := by
  let C := constrainedCochainComplex L ω 0
  let e₀ := constrainedZeroChainEquiv L.toHypergraph R n
  let e₁ := constrainedZeroChainEquiv L.toHypergraph R (n + 1)
  refine subsingleton_iff_forall_eq 0 |>.mpr fun h ↦ ?_
  obtain ⟨x, hx, rfl⟩ := C.exists_homologyπ_moduleCatCyclesMk_eq (n + 2)
    (CochainComplex.next ℕ (n + 1)) h
  obtain ⟨y, hy⟩ := hsurj (e₁ x) (cochain_eq_zero_of_cocycle L ω (n + 1)
    (by rwa [e₁.symm_apply_apply]))
  rw [C.moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ n)]
  refine ⟨e₀.symm y, C.moduleCat_iCycles_injective (n + 1) ?_⟩
  rw [C.moduleCat_iCycles_toCycles_apply, C.iCycles_moduleCatCyclesMk, constrainedCochainComplex_d]
  exact e₁.injective hy

private def constrainedCohomologySuccEquiv {V R Z : Type*} [LinearOrder V] [CommRing R]
    [AddCommGroup Z] [Module R Z]
    (L : IndependenceHypergraph V) (ω : ⋀[R]^(2 * 0 + 1) (V →₀ R)) (n : ℕ)
    (j : Z →ₗ[R] HyperedgeChain L.toHypergraph R (n + 1))
    (π : HyperedgeChain L.toHypergraph R (n + 1) →ₗ[R] Z) (hπj : ∀ z, π (j z) = z)
    (hdj : ∀ z, constrainedZeroChainEquiv L.toHypergraph R (n + 2)
      (constrainedCochainDiff L ω 0 (n + 1)
        ((constrainedZeroChainEquiv L.toHypergraph R (n + 1)).symm (j z))) = 0)
    (hπd : ∀ y : HyperedgeChain L.toHypergraph R n,
      π (constrainedZeroChainEquiv L.toHypergraph R (n + 1) (constrainedCochainDiff L ω 0 n
        ((constrainedZeroChainEquiv L.toHypergraph R n).symm y))) = 0)
    (hsurj : ∀ x : HyperedgeChain L.toHypergraph R (n + 1),
      constrainedZeroChainEquiv L.toHypergraph R (n + 2) (constrainedCochainDiff L ω 0 (n + 1)
        ((constrainedZeroChainEquiv L.toHypergraph R (n + 1)).symm x)) = 0 →
      ∃ y : HyperedgeChain L.toHypergraph R n, constrainedZeroChainEquiv L.toHypergraph R (n + 1)
        (constrainedCochainDiff L ω 0 n ((constrainedZeroChainEquiv L.toHypergraph R n).symm y)) =
        x - j (π x)) :
    (constrainedCohomology L ω 0 (n + 1) : Type _) ≃ₗ[R] Z :=
  let C := constrainedCochainComplex L ω 0
  let e₀ := constrainedZeroChainEquiv L.toHypergraph R n
  let e₁ := constrainedZeroChainEquiv L.toHypergraph R (n + 1)
  let e₂ := constrainedZeroChainEquiv L.toHypergraph R (n + 2)
  homRetractEquiv C (CochainComplex.next ℕ (n + 1)) (CochainComplex.prev_nat_succ n) e₁ e₀
    (e₁.toLinearMap ∘ₗ constrainedCochainDiff L ω 0 n ∘ₗ e₀.symm.toLinearMap)
    (fun y ↦ by rw [constrainedCochainComplex_d]; simp [e₀, e₁])
    j π hπj
    (fun z ↦ by
      rw [constrainedCochainComplex_d]; exact e₂.injective (by rw [map_zero]; exact hdj z))
    hπd fun x hx ↦ hsurj x (cochain_eq_zero_of_cocycle L ω (n + 1) hx)

private lemma nontrivial_of_equiv_R {M R : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Nontrivial R] (e : M ≃ₗ[R] R) : ¬ Subsingleton M := fun hsub ↦ by
  have : Subsingleton R := ⟨fun a b ↦ e.symm.injective (hsub.elim (e.symm a) (e.symm b))⟩
  exact false_of_nontrivial_of_subsingleton R

end Retractions

/-! ### 2. Example 4.7(1): Simplicial Complexes on `Fin 3` -/

section Example46Part1

/-- Simplicial complex $\mathcal{K}_1 = \{\{0,1\}, \{0,2\}, \{0\}, \{1\}, \{2\}\}$ on `Fin 3`
(`main.tex` line 1767). -/
def ex46SimplicialK1 : PreAbstractSimplicialComplex (Fin 3) :=
  ⟨{{0, 1}, {0, 2}, {0}, {1}, {2}}, by
    rintro σ (rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨by decide, fun τ hle hne ↦ by fin_cases τ <;> revert hle hne <;> decide⟩⟩

/-- Simplicial complex $\mathcal{K}_2 = \{\{0,1\}, \{1,2\}, \{0\}, \{1\}, \{2\}\}$ on `Fin 3`
(`main.tex` line 1768). -/
def ex46SimplicialK2 : PreAbstractSimplicialComplex (Fin 3) :=
  ⟨{{0, 1}, {1, 2}, {0}, {1}, {2}}, by
    rintro σ (rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨by decide, fun τ hle hne ↦ by fin_cases τ <;> revert hle hne <;> decide⟩⟩

@[simp] private lemma mem_ex46SimplicialK1_iff {σ : Finset (Fin 3)} :
    σ ∈ ex46SimplicialK1 ↔ σ ∈ ({{0, 1}, {0, 2}, {0}, {1}, {2}} : Set (Finset (Fin 3))) := Iff.rfl

@[simp] private lemma mem_ex46SimplicialK2_iff {σ : Finset (Fin 3)} :
    σ ∈ ex46SimplicialK2 ↔ σ ∈ ({{0, 1}, {1, 2}, {0}, {1}, {2}} : Set (Finset (Fin 3))) := Iff.rfl

/-- Intersection face set $(\mathcal{K}_1 \cap \mathcal{K}_2).\mathrm{faces} =
\{\{0,1\}, \{0\}, \{1\}, \{2\}\}$ (`main.tex` line 1792). -/
theorem ex46SimplicialK1_inf_K2_faces :
    (ex46SimplicialK1 ⊓ ex46SimplicialK2).faces = {{0, 1}, {0}, {1}, {2}} := by
  ext σ; change σ ∈ ex46SimplicialK1.faces ∩ ex46SimplicialK2.faces ↔ _
  simp only [ex46SimplicialK1, ex46SimplicialK2, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  fin_cases σ <;> decide

/-- Union face set $(\mathcal{K}_1 \cup \mathcal{K}_2).\mathrm{faces} =
\{\{0,1\}, \{1,2\}, \{0,2\}, \{0\}, \{1\}, \{2\}\}$ (`main.tex` line 1806). -/
theorem ex46SimplicialK1_sup_K2_faces :
    (ex46SimplicialK1 ⊔ ex46SimplicialK2).faces = {{0, 1}, {1, 2}, {0, 2}, {0}, {1}, {2}} := by
  ext σ; change σ ∈ ex46SimplicialK1.faces ∪ ex46SimplicialK2.faces ↔ _
  simp only [ex46SimplicialK1, ex46SimplicialK2, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  fin_cases σ <;> decide

/-- Canonical `n`-simplex in `simplicialToHypergraph K` for a complex on `Fin 3`. -/
def fin3Simplex {K : PreAbstractSimplicialComplex (Fin 3)} (σ : Finset (Fin 3)) {n : ℕ}
    (hmem : σ ∈ K) (hcard : σ.card = n + 1) : EdgeOfDim (simplicialToHypergraph K) n :=
  ⟨σ, coe_mem_simplicialToHypergraph_edgeSet_iff.mpr hmem, hcard⟩

private def sVert {K : PreAbstractSimplicialComplex (Fin 3)} (i : Fin 3)
    (hi : ({i} : Finset (Fin 3)) ∈ K) : EdgeOfDim (simplicialToHypergraph K) 0 :=
  fin3Simplex {i} hi (by simp)

private def sEdge {K : PreAbstractSimplicialComplex (Fin 3)} (σ : Finset (Fin 3))
    (h : σ ∈ K) (hc : σ.card = 2) : EdgeOfDim (simplicialToHypergraph K) 1 :=
  fin3Simplex σ h hc

private lemma sVert_ne {K : PreAbstractSimplicialComplex (Fin 3)} {i j : Fin 3} (hij : i ≠ j)
    (hi : ({i} : Finset (Fin 3)) ∈ K) (hj : ({j} : Finset (Fin 3)) ∈ K) :
    sVert i hi ≠ sVert j hj := fun h ↦ hij (Finset.singleton_injective (congrArg (·.val) h))

private lemma edge1_ne_val {K : PreAbstractSimplicialComplex (Fin 3)}
    {e₁ e₂ : EdgeOfDim (simplicialToHypergraph K) 1} {σ₁ σ₂ : Finset (Fin 3)}
    (h1 : e₁.val = σ₁) (h2 : e₂.val = σ₂) (hne : σ₁ ≠ σ₂) : e₁ ≠ e₂ :=
  fun h ↦ hne (h1.symm.trans ((congrArg (·.val) h).trans h2))

private lemma fin3_one_edge_mem_iff {K : PreAbstractSimplicialComplex (Fin 3)}
    (e : EdgeOfDim (simplicialToHypergraph K) 1) :
    e.val = {0, 1} ∨ e.val = {0, 2} ∨ e.val = {1, 2} := by
  have hc : e.val.card = 2 := e.card_eq
  have hmem : ∀ s : Finset (Fin 3), s.card = 2 → s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} := by
    decide
  exact hmem e.val hc

private lemma fin3_two_edge_empty {K : PreAbstractSimplicialComplex (Fin 3)}
    (hno : ({0, 1, 2} : Finset (Fin 3)) ∉ K) :
    IsEmpty (EdgeOfDim (simplicialToHypergraph K) 2) := ⟨fun e ↦ hno <| by
  have hmem := coe_mem_simplicialToHypergraph_edgeSet_iff.mp e.mem_edgeSet
  have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  rwa [huniv, ← Finset.eq_univ_of_card e.val (by simpa using e.card_eq)]⟩

private lemma simp_pd_eq {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*} [CommRing R]
    (v w : Fin 3) (e : EdgeOfDim (simplicialToHypergraph K) 1)
    (hw : ({w} : Finset (Fin 3)) ∈ K) (σ : Finset (Fin 3)) (he : e.val = σ)
    (h : v ∈ σ ∧ σ.erase v = {w}) (k : ℕ) (hk : (σ.filter (· < v)).card = k)
    (c : R) (hc : (-1 : R) ^ k = c) (r : R) :
    simplicialHyperedgePartialDeriv K v 0 (Finsupp.single e r) =
      Finsupp.single (sVert w hw) (c * r) := by
  rw [simplicialHyperedgePartialDeriv_single]
  have hv' : v ∈ e.val := he ▸ h.1
  have hfc : ((-1 : R) ^ (e.val.filter (· < v)).card) = c := by rw [he, hk, hc]
  simp only [hv', ↓reduceDIte, hfc, Finsupp.smul_single, smul_eq_mul]
  exact congrArg (fun a ↦ Finsupp.single a (c * r))
    (EdgeOfDim.ext (by rw [val_eraseSimplicialEdge, he, h.2]; rfl))

private lemma simp_pd_pos {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*} [CommRing R]
    (v w : Fin 3) (e : EdgeOfDim (simplicialToHypergraph K) 1)
    (hw : ({w} : Finset (Fin 3)) ∈ K) (σ : Finset (Fin 3)) (he : e.val = σ)
    (h : v ∈ σ ∧ σ.erase v = {w} ∧ (σ.filter (· < v)).card = 0) (r : R) :
    simplicialHyperedgePartialDeriv K v 0 (Finsupp.single e r) =
      Finsupp.single (sVert w hw) r := by
  simpa using simp_pd_eq v w e hw σ he ⟨h.1, h.2.1⟩ 0 h.2.2 1 (pow_zero _) r

private lemma simp_pd_neg {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*} [CommRing R]
    (v w : Fin 3) (e : EdgeOfDim (simplicialToHypergraph K) 1)
    (hw : ({w} : Finset (Fin 3)) ∈ K) (σ : Finset (Fin 3)) (he : e.val = σ)
    (h : v ∈ σ ∧ σ.erase v = {w} ∧ (σ.filter (· < v)).card = 1) (r : R) :
    simplicialHyperedgePartialDeriv K v 0 (Finsupp.single e r) =
      -Finsupp.single (sVert w hw) r := by
  simpa [Finsupp.single_neg] using
    simp_pd_eq v w e hw σ he ⟨h.1, h.2.1⟩ 1 h.2.2 (-1) (pow_one _) r

private lemma simp_pd_zero {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*} [CommRing R]
    (v : Fin 3) (e : EdgeOfDim (simplicialToHypergraph K) 1)
    (σ : Finset (Fin 3)) (he : e.val = σ) (hv : v ∉ σ) (r : R) :
    simplicialHyperedgePartialDeriv K v 0 (Finsupp.single e r) = 0 := by
  rw [simplicialHyperedgePartialDeriv_single]; have hv' : v ∉ e.val := he ▸ hv; simp [hv']

@[simp] theorem mem_ex46_sup_iff {σ : Finset (Fin 3)} :
    σ ∈ ex46SimplicialK1 ⊔ ex46SimplicialK2 ↔
      σ ∈ ({{0, 1}, {1, 2}, {0, 2}, {0}, {1}, {2}} : Set (Finset (Fin 3))) := by
  change σ ∈ (ex46SimplicialK1 ⊔ ex46SimplicialK2).faces ↔ _
  rw [ex46SimplicialK1_sup_K2_faces]

/-- Membership characterization for $\mathcal{K}_1 \cap \mathcal{K}_2$ (`main.tex` line 1791). -/
theorem mem_ex46_inf_iff {σ : Finset (Fin 3)} :
    σ ∈ ex46SimplicialK1 ⊓ ex46SimplicialK2 ↔
      σ ∈ ({{0, 1}, {0}, {1}, {2}} : Set (Finset (Fin 3))) := by
  change σ ∈ (ex46SimplicialK1 ⊓ ex46SimplicialK2).faces ↔ _
  rw [ex46SimplicialK1_inf_K2_faces]

/-- `∂_0 {0,1} = {1}` on `K₁ ⊔ K₂` (`main.tex` line 1772). -/
theorem ex46_partialDeriv_01_j0 {R : Type*} [CommRing R] (r : R) :
    simplicialHyperedgePartialDeriv (ex46SimplicialK1 ⊔ ex46SimplicialK2) 0 0
        (Finsupp.single (fin3Simplex {0, 1} (by simp) (by decide)) r) =
      Finsupp.single (fin3Simplex {1} (by simp) (by decide)) r :=
  simp_pd_pos 0 1 _ (by simp) {0, 1} rfl (by decide) r

/-- `∂_1 {0,1} = -{0}` on `K₁ ⊔ K₂` (`main.tex` line 1772). -/
theorem ex46_partialDeriv_01_j1 {R : Type*} [CommRing R] (r : R) :
    simplicialHyperedgePartialDeriv (ex46SimplicialK1 ⊔ ex46SimplicialK2) 1 0
        (Finsupp.single (fin3Simplex {0, 1} (by simp) (by decide)) r) =
      -Finsupp.single (fin3Simplex {0} (by simp) (by decide)) r :=
  simp_pd_neg 1 0 _ (by simp) {0, 1} rfl (by decide) r

/-- `∂_2 {0,1} = 0` on `K₁ ⊔ K₂` (`main.tex` line 1773). -/
theorem ex46_partialDeriv_01_j2 {R : Type*} [CommRing R] (r : R) :
    simplicialHyperedgePartialDeriv (ex46SimplicialK1 ⊔ ex46SimplicialK2) 2 0
        (Finsupp.single (fin3Simplex {0, 1} (by simp) (by decide)) r) = 0 :=
  simp_pd_zero 2 _ {0, 1} rfl (by decide) r

/-- `∂_0 {1,2} = 0` on `K₁ ⊔ K₂` (`main.tex` line 1774). -/
theorem ex46_partialDeriv_12_j0 {R : Type*} [CommRing R] (r : R) :
    simplicialHyperedgePartialDeriv (ex46SimplicialK1 ⊔ ex46SimplicialK2) 0 0
        (Finsupp.single (fin3Simplex {1, 2} (by simp) (by decide)) r) = 0 :=
  simp_pd_zero 0 _ {1, 2} rfl (by decide) r

/-- `∂_1 {1,2} = {2}` on `K₁ ⊔ K₂` (`main.tex` line 1774). -/
theorem ex46_partialDeriv_12_j1 {R : Type*} [CommRing R] (r : R) :
    simplicialHyperedgePartialDeriv (ex46SimplicialK1 ⊔ ex46SimplicialK2) 1 0
        (Finsupp.single (fin3Simplex {1, 2} (by simp) (by decide)) r) =
      Finsupp.single (fin3Simplex {2} (by simp) (by decide)) r :=
  simp_pd_pos 1 2 _ (by simp) {1, 2} rfl (by decide) r

/-- `∂_2 {1,2} = -{1}` on `K₁ ⊔ K₂` (`main.tex` line 1775). -/
theorem ex46_partialDeriv_12_j2 {R : Type*} [CommRing R] (r : R) :
    simplicialHyperedgePartialDeriv (ex46SimplicialK1 ⊔ ex46SimplicialK2) 2 0
        (Finsupp.single (fin3Simplex {1, 2} (by simp) (by decide)) r) =
      -Finsupp.single (fin3Simplex {1} (by simp) (by decide)) r :=
  simp_pd_neg 2 1 _ (by simp) {1, 2} rfl (by decide) r

/-- `∂_0 {0,2} = {2}` on `K₁ ⊔ K₂` (`main.tex` line 1776). -/
theorem ex46_partialDeriv_02_j0 {R : Type*} [CommRing R] (r : R) :
    simplicialHyperedgePartialDeriv (ex46SimplicialK1 ⊔ ex46SimplicialK2) 0 0
        (Finsupp.single (fin3Simplex {0, 2} (by simp) (by decide)) r) =
      Finsupp.single (fin3Simplex {2} (by simp) (by decide)) r :=
  simp_pd_pos 0 2 _ (by simp) {0, 2} rfl (by decide) r

/-- `∂_1 {0,2} = 0` on `K₁ ⊔ K₂` (`main.tex` line 1776). -/
theorem ex46_partialDeriv_02_j1 {R : Type*} [CommRing R] (r : R) :
    simplicialHyperedgePartialDeriv (ex46SimplicialK1 ⊔ ex46SimplicialK2) 1 0
        (Finsupp.single (fin3Simplex {0, 2} (by simp) (by decide)) r) = 0 :=
  simp_pd_zero 1 _ {0, 2} rfl (by decide) r

/-- `∂_2 {0,2} = -{0}` on `K₁ ⊔ K₂` (`main.tex` line 1777). -/
theorem ex46_partialDeriv_02_j2 {R : Type*} [CommRing R] (r : R) :
    simplicialHyperedgePartialDeriv (ex46SimplicialK1 ⊔ ex46SimplicialK2) 2 0
        (Finsupp.single (fin3Simplex {0, 2} (by simp) (by decide)) r) =
      -Finsupp.single (fin3Simplex {0} (by simp) (by decide)) r :=
  simp_pd_neg 2 0 _ (by simp) {0, 2} rfl (by decide) r

private lemma simpZeroDecomp {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*} [CommRing R]
    {v0 v1 v2 : Fin 3} (h0 : ({v0} : Finset (Fin 3)) ∈ K) (h1 : ({v1} : Finset (Fin 3)) ∈ K)
    (h2 : ({v2} : Finset (Fin 3)) ∈ K) (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
    (x : HyperedgeChain (simplicialToHypergraph K) R 0) :
    x = Finsupp.single (sVert v0 h0) (x (sVert v0 h0)) +
        Finsupp.single (sVert v1 h1) (x (sVert v1 h1)) +
        Finsupp.single (sVert v2 h2) (x (sVert v2 h2)) := by
  ext e
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp e.card_eq
  have heq : v = v0 ∨ v = v1 ∨ v = v2 := by
    fin_cases v <;> fin_cases v0 <;> fin_cases v1 <;> fin_cases v2 <;> simp_all
  have hs01 := sVert_ne h01 h0 h1; have hs02 := sVert_ne h02 h0 h2; have hs12 := sVert_ne h12 h1 h2
  rcases heq with rfl | rfl | rfl
  · rw [show e = sVert v h0 from EdgeOfDim.ext hv]
    simp [Finsupp.single_eq_of_ne hs01, Finsupp.single_eq_of_ne hs02]
  · rw [show e = sVert v h1 from EdgeOfDim.ext hv]
    simp [Finsupp.single_eq_of_ne hs01.symm, Finsupp.single_eq_of_ne hs12]
  · rw [show e = sVert v h2 from EdgeOfDim.ext hv]
    simp [Finsupp.single_eq_of_ne hs02.symm, Finsupp.single_eq_of_ne hs12.symm]

private lemma simp_pd_linear_kill {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*}
    [CommRing R] (j : Fin 3) {Z : Type*} [AddCommGroup Z] [Module R Z]
    (π : HyperedgeChain (simplicialToHypergraph K) R 0 →ₗ[R] Z)
    (hk : ∀ e : EdgeOfDim (simplicialToHypergraph K) 1,
      π (simplicialHyperedgePartialDeriv K j 0 (Finsupp.single e (1 : R))) = 0)
    (y : HyperedgeChain (simplicialToHypergraph K) R 1) :
    π (constrainedZeroChainEquiv (simplicialToHypergraph K) R 0
      (constrainedChainDiff K (singlePartialExtGen R j) 0 0
        ((constrainedZeroChainEquiv (simplicialToHypergraph K) R 1).symm y))) = 0 := by
  rw [constrainedZeroChainEquiv_singlePartialExtGen_chainDiff]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | single e r =>
    rw [show simplicialHyperedgePartialDeriv K j 0 (Finsupp.single e r) =
      r • simplicialHyperedgePartialDeriv K j 0 (Finsupp.single e (1 : R)) by
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, hk e, smul_zero]

private lemma unit_smul_single {α R : Type*} [CommRing R] (a : α) (c x : R)
    (hc : c = 1 ∨ c = -1) : ∃ s : R, s • Finsupp.single a (c * 1) = Finsupp.single a x := by
  rcases hc with rfl | rfl
  · exact ⟨x, by rw [one_mul, Finsupp.smul_single, smul_eq_mul, mul_one]⟩
  · exact ⟨-x, by rw [neg_one_mul, Finsupp.smul_single, smul_eq_mul, mul_neg_one, neg_neg]⟩

private lemma coeff_eq_zero_of_unit_mul {R : Type*} [CommRing R] {c x : R}
    (hc : c = 1 ∨ c = -1) (h : c * x = 0) : x = 0 := by
  rcases hc with rfl | rfl <;> simpa using h

private lemma pd_kill_of_not_pair {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*}
    [CommRing R] (j v : Fin 3) (hv : ({v} : Finset (Fin 3)) ∈ K)
    (h : j = v ∨ ({j, v} : Finset (Fin 3)) ∉ K)
    (e : EdgeOfDim (simplicialToHypergraph K) 1) :
    (simplicialHyperedgePartialDeriv K j 0 (Finsupp.single e (1 : R))) (sVert v hv) = 0 := by
  rw [simplicialHyperedgePartialDeriv_single]
  split_ifs with hj
  · simp only [Finsupp.smul_apply, smul_eq_mul]
    suffices hne : eraseSimplicialEdge K e hj ≠ sVert v hv by
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
    intro heq
    have her : e.val.erase j = {v} := congrArg (·.val) heq
    rcases h with rfl | hnot
    · exact (Finset.notMem_erase j e.val) (her ▸ Finset.mem_singleton_self j)
    · have hev : ({j, v} : Finset (Fin 3)) = e.val := by rw [← her, Finset.insert_erase hj]
      exact hnot (hev ▸ coe_mem_simplicialToHypergraph_edgeSet_iff.mp e.mem_edgeSet)
  · simp

private def simpH0Equiv1 {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*} [CommRing R]
    (j v0 v1 v2 : Fin 3) (hv0 : ({v0} : Finset (Fin 3)) ∈ K)
    (hv1 : ({v1} : Finset (Fin 3)) ∈ K) (hv2 : ({v2} : Finset (Fin 3)) ∈ K)
    (σ1 σ2 : Finset (Fin 3)) (hσ1 : σ1 ∈ K) (hσ2 : σ2 ∈ K) (hc1 : σ1.card = 2) (hc2 : σ2.card = 2)
    (h1 : j ∈ σ1 ∧ σ1.erase j = {v1}) (h2 : j ∈ σ2 ∧ σ2.erase j = {v2})
    (k1 k2 : ℕ) (hk1 : (σ1.filter (· < j)).card = k1) (hk2 : (σ2.filter (· < j)).card = k2)
    (c1 c2 : R) (hc1v : (-1 : R) ^ k1 = c1) (hc2v : (-1 : R) ^ k2 = c2)
    (hu1 : c1 = 1 ∨ c1 = -1) (hu2 : c2 = 1 ∨ c2 = -1)
    (hne01 : v0 ≠ v1) (hne02 : v0 ≠ v2) (hne12 : v1 ≠ v2)
    (hk : j = v0 ∨ ({j, v0} : Finset (Fin 3)) ∉ K) :
    (constrainedHomology K (singlePartialExtGen R j) 0 0 : Type _) ≃ₗ[R] R := by
  classical
  refine constrainedHomologyZeroEquiv K (singlePartialExtGen R j)
    (Finsupp.lsingle (sVert v0 hv0)) (Finsupp.lapply (sVert v0 hv0)) (fun _ ↦ by simp)
    (simp_pd_linear_kill j _ fun e ↦ by
      simp only [Finsupp.lapply_apply]; exact pd_kill_of_not_pair j v0 hv0 hk e)
    fun x ↦ ?_
  obtain ⟨s1, hs1⟩ := unit_smul_single (sVert v1 hv1) c1 (x (sVert v1 hv1)) hu1
  obtain ⟨s2, hs2⟩ := unit_smul_single (sVert v2 hv2) c2 (x (sVert v2 hv2)) hu2
  refine ⟨s1 • Finsupp.single (fin3Simplex σ1 hσ1 hc1) 1 +
    s2 • Finsupp.single (fin3Simplex σ2 hσ2 hc2) 1, ?_⟩
  rw [constrainedZeroChainEquiv_singlePartialExtGen_chainDiff, map_add, map_smul, map_smul,
    simp_pd_eq j v1 _ hv1 σ1 rfl h1 k1 hk1 c1 hc1v 1,
    simp_pd_eq j v2 _ hv2 σ2 rfl h2 k2 hk2 c2 hc2v 1,
    hs1, hs2, Finsupp.lsingle_apply, Finsupp.lapply_apply]
  conv_rhs => lhs; rw [simpZeroDecomp hv0 hv1 hv2 hne01 hne02 hne12 x]
  abel

private def simpH0Equiv2 {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*} [CommRing R]
    (j v0 v1 v2 : Fin 3) (hv0 : ({v0} : Finset (Fin 3)) ∈ K)
    (hv1 : ({v1} : Finset (Fin 3)) ∈ K) (hv2 : ({v2} : Finset (Fin 3)) ∈ K)
    (σ2 : Finset (Fin 3)) (hσ2 : σ2 ∈ K) (hc2 : σ2.card = 2) (h2 : j ∈ σ2 ∧ σ2.erase j = {v2})
    (k2 : ℕ) (hk2 : (σ2.filter (· < j)).card = k2) (c2 : R) (hc2v : (-1 : R) ^ k2 = c2)
    (hu2 : c2 = 1 ∨ c2 = -1) (hne01 : v0 ≠ v1) (hne02 : v0 ≠ v2) (hne12 : v1 ≠ v2)
    (hk0 : j = v0 ∨ ({j, v0} : Finset (Fin 3)) ∉ K)
    (hk1 : j = v1 ∨ ({j, v1} : Finset (Fin 3)) ∉ K) :
    (constrainedHomology K (singlePartialExtGen R j) 0 0 : Type _) ≃ₗ[R] R × R := by
  classical
  let jMap : R × R →ₗ[R] HyperedgeChain (simplicialToHypergraph K) R 0 :=
    (Finsupp.lsingle (sVert v0 hv0)).comp (LinearMap.fst R R R) +
      (Finsupp.lsingle (sVert v1 hv1)).comp (LinearMap.snd R R R)
  let piMap : HyperedgeChain (simplicialToHypergraph K) R 0 →ₗ[R] R × R :=
    (Finsupp.lapply (sVert v0 hv0)).prod (Finsupp.lapply (sVert v1 hv1))
  refine constrainedHomologyZeroEquiv K (singlePartialExtGen R j) jMap piMap
    (fun z ↦ by
      ext <;> simp [jMap, piMap, Finsupp.single_eq_of_ne (sVert_ne hne01 hv0 hv1),
        Finsupp.single_eq_of_ne (sVert_ne hne01.symm hv1 hv0)])
    (simp_pd_linear_kill j piMap fun e ↦
      Prod.ext (pd_kill_of_not_pair j v0 hv0 hk0 e) (pd_kill_of_not_pair j v1 hv1 hk1 e))
    fun x ↦ ?_
  obtain ⟨s2, hs2⟩ := unit_smul_single (sVert v2 hv2) c2 (x (sVert v2 hv2)) hu2
  refine ⟨s2 • Finsupp.single (fin3Simplex σ2 hσ2 hc2) 1, ?_⟩
  rw [constrainedZeroChainEquiv_singlePartialExtGen_chainDiff, map_smul,
    simp_pd_eq j v2 _ hv2 σ2 rfl h2 k2 hk2 c2 hc2v 1, hs2]
  have hpi : jMap (piMap x) = Finsupp.single (sVert v0 hv0) (x (sVert v0 hv0)) +
      Finsupp.single (sVert v1 hv1) (x (sVert v1 hv1)) := by simp [jMap, piMap]
  rw [hpi]; conv_rhs => lhs; rw [simpZeroDecomp hv0 hv1 hv2 hne01 hne02 hne12 x]
  abel

private def simpH0Equiv3 {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*} [CommRing R]
    (j : Fin 3) (h0 : ({0} : Finset (Fin 3)) ∈ K) (h1 : ({1} : Finset (Fin 3)) ∈ K)
    (h2 : ({2} : Finset (Fin 3)) ∈ K)
    (hzero : ∀ e : EdgeOfDim (simplicialToHypergraph K) 1,
      simplicialHyperedgePartialDeriv K j 0 (Finsupp.single e (1 : R)) = 0) :
    (constrainedHomology K (singlePartialExtGen R j) 0 0 : Type _) ≃ₗ[R] (Fin 3 → R) := by
  classical
  let jMap : (Fin 3 → R) →ₗ[R] HyperedgeChain (simplicialToHypergraph K) R 0 :=
    { toFun := fun z ↦ Finsupp.single (sVert 0 h0) (z 0) +
        Finsupp.single (sVert 1 h1) (z 1) + Finsupp.single (sVert 2 h2) (z 2)
      map_add' := fun a b ↦ by simp only [Pi.add_apply, Finsupp.single_add]; abel
      map_smul' := fun r a ↦ by simp only [Pi.smul_apply, Finsupp.smul_single, RingHom.id_apply,
        smul_add] }
  let piMap : HyperedgeChain (simplicialToHypergraph K) R 0 →ₗ[R] (Fin 3 → R) :=
    { toFun := fun x i ↦
        match i with | 0 => x (sVert 0 h0) | 1 => x (sVert 1 h1) | 2 => x (sVert 2 h2)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  have h01 := sVert_ne (by decide) h0 h1; have h02 := sVert_ne (by decide) h0 h2
  have h12 := sVert_ne (by decide) h1 h2
  refine constrainedHomologyZeroEquiv K (singlePartialExtGen R j) jMap piMap
    (fun z ↦ by ext i; fin_cases i <;> simp [jMap, piMap, Finsupp.single_eq_of_ne h01,
      Finsupp.single_eq_of_ne h02, Finsupp.single_eq_of_ne h12, Finsupp.single_eq_of_ne h01.symm,
      Finsupp.single_eq_of_ne h02.symm, Finsupp.single_eq_of_ne h12.symm])
    (simp_pd_linear_kill j piMap fun e ↦ by rw [hzero e, map_zero]) fun x ↦ ⟨0, by
      rw [map_zero, map_zero]
      have hpi : jMap (piMap x) = Finsupp.single (sVert 0 h0) (x (sVert 0 h0)) +
          Finsupp.single (sVert 1 h1) (x (sVert 1 h1)) +
          Finsupp.single (sVert 2 h2) (x (sVert 2 h2)) := rfl
      rw [hpi, ← simpZeroDecomp h0 h1 h2 (by decide) (by decide) (by decide) x, sub_self]; rfl⟩

private def simpH1Equiv {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*} [CommRing R]
    (j : Fin 3) (hno2 : ({0, 1, 2} : Finset (Fin 3)) ∉ K)
    (e0 : EdgeOfDim (simplicialToHypergraph K) 1)
    (he0 : simplicialHyperedgePartialDeriv K j 0 (Finsupp.single e0 (1 : R)) = 0)
    (hunique : ∀ x : HyperedgeChain (simplicialToHypergraph K) R 1,
      simplicialHyperedgePartialDeriv K j 0 x = 0 → x = Finsupp.single e0 (x e0)) :
    (constrainedHomology K (singlePartialExtGen R j) 0 1 : Type _) ≃ₗ[R] R :=
  constrainedHomologyOneEquiv K (singlePartialExtGen R j) (fin3_two_edge_empty hno2)
    (Finsupp.lsingle e0) (Finsupp.lapply e0) (fun _ ↦ by simp)
    (fun z ↦ by
      rw [constrainedZeroChainEquiv_singlePartialExtGen_chainDiff, Finsupp.lsingle_apply,
        show Finsupp.single e0 z = z • Finsupp.single e0 (1 : R) by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, he0, smul_zero])
    fun x hx ↦ hunique x (by rwa [constrainedZeroChainEquiv_singlePartialExtGen_chainDiff] at hx)

private lemma fin3_edge_decomp_1 {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*}
    [CommRing R] (e0 : EdgeOfDim (simplicialToHypergraph K) 1)
    (huniq : ∀ e : EdgeOfDim (simplicialToHypergraph K) 1, e = e0)
    (x : HyperedgeChain (simplicialToHypergraph K) R 1) : x = Finsupp.single e0 (x e0) := by
  ext e; rw [huniq e]; simp

private lemma fin3_edge_decomp_2 {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*}
    [CommRing R] {e0 e1 : EdgeOfDim (simplicialToHypergraph K) 1} (hne : e0 ≠ e1)
    (hmem : ∀ e : EdgeOfDim (simplicialToHypergraph K) 1, e = e0 ∨ e = e1)
    (x : HyperedgeChain (simplicialToHypergraph K) R 1) :
    x = Finsupp.single e0 (x e0) + Finsupp.single e1 (x e1) := by
  ext e; rcases hmem e with rfl | rfl <;>
    simp [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm]

private lemma fin3_edge_decomp_3 {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*}
    [CommRing R] (e01 e02 e12 : EdgeOfDim (simplicialToHypergraph K) 1)
    (h01 : e01.val = {0, 1}) (h02 : e02.val = {0, 2}) (h12 : e12.val = {1, 2})
    (x : HyperedgeChain (simplicialToHypergraph K) R 1) :
    x = Finsupp.single e01 (x e01) + Finsupp.single e02 (x e02) +
        Finsupp.single e12 (x e12) := by
  have nab : e01 ≠ e02 := edge1_ne_val h01 h02 (by decide)
  have nac : e01 ≠ e12 := edge1_ne_val h01 h12 (by decide)
  have nbc : e02 ≠ e12 := edge1_ne_val h02 h12 (by decide)
  ext e; rcases fin3_one_edge_mem_iff e with he | he | he
  · rw [show e = e01 from EdgeOfDim.ext (he.trans h01.symm)]
    simp [Finsupp.single_eq_of_ne nab, Finsupp.single_eq_of_ne nac]
  · rw [show e = e02 from EdgeOfDim.ext (he.trans h02.symm)]
    simp [Finsupp.single_eq_of_ne nab.symm, Finsupp.single_eq_of_ne nbc]
  · rw [show e = e12 from EdgeOfDim.ext (he.trans h12.symm)]
    simp [Finsupp.single_eq_of_ne nac.symm, Finsupp.single_eq_of_ne nbc.symm]

private lemma not_mem_ex46K1 {σ : Finset (Fin 3)}
    (h : σ ∉ ({{0, 1}, {0, 2}, {0}, {1}, {2}} : Set (Finset (Fin 3)))) :
    σ ∉ ex46SimplicialK1 := fun hm ↦ h (mem_ex46SimplicialK1_iff.mp hm)

private lemma not_mem_ex46K2 {σ : Finset (Fin 3)}
    (h : σ ∉ ({{0, 1}, {1, 2}, {0}, {1}, {2}} : Set (Finset (Fin 3)))) :
    σ ∉ ex46SimplicialK2 := fun hm ↦ h (mem_ex46SimplicialK2_iff.mp hm)

private lemma not_mem_ex46K_inf {σ : Finset (Fin 3)}
    (h : σ ∉ ({{0, 1}, {0}, {1}, {2}} : Set (Finset (Fin 3)))) :
    σ ∉ ex46SimplicialK1 ⊓ ex46SimplicialK2 := fun hm ↦ h (mem_ex46_inf_iff.mp hm)

private lemma not_mem_ex46K_sup {σ : Finset (Fin 3)}
    (h : σ ∉ ({{0, 1}, {1, 2}, {0, 2}, {0}, {1}, {2}} : Set (Finset (Fin 3)))) :
    σ ∉ ex46SimplicialK1 ⊔ ex46SimplicialK2 := fun hm ↦ h (mem_ex46_sup_iff.mp hm)

/-- $H_0(\mathcal{K}_1, \partial/\partial v_0) \simeq_R R$ (`main.tex` line 1781). -/
def ex46_K1_H0_j0 {R : Type*} [CommRing R] :
    (constrainedHomology ex46SimplicialK1 (singlePartialExtGen R 0) 0 0 : Type _) ≃ₗ[R] R :=
  simpH0Equiv1 0 0 1 2 (by simp) (by simp) (by simp) {0, 1} {0, 2} (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) 0 0 (by decide) (by decide) 1 1
    (pow_zero _) (pow_zero _) (.inl rfl) (.inl rfl) (by decide) (by decide) (by decide) (.inl rfl)

/-- $H_0(\mathcal{K}_1, \partial/\partial v_1) \simeq_R R^{\oplus 2}$ (`main.tex` line 1782). -/
def ex46_K1_H0_j1 {R : Type*} [CommRing R] :
    (constrainedHomology ex46SimplicialK1 (singlePartialExtGen R 1) 0 0 : Type _) ≃ₗ[R] R × R :=
  simpH0Equiv2 1 1 2 0 (by simp) (by simp) (by simp) {0, 1} (by simp) (by decide) (by decide)
    1 (by decide) (-1) (pow_one _) (.inr rfl) (by decide) (by decide) (by decide)
    (.inl rfl) (.inr (not_mem_ex46K1 (by decide)))

/-- $H_0(\mathcal{K}_1, \partial/\partial v_2) \simeq_R R^{\oplus 2}$ (`main.tex` line 1782). -/
def ex46_K1_H0_j2 {R : Type*} [CommRing R] :
    (constrainedHomology ex46SimplicialK1 (singlePartialExtGen R 2) 0 0 : Type _) ≃ₗ[R] R × R :=
  simpH0Equiv2 2 1 2 0 (by simp) (by simp) (by simp) {0, 2} (by simp) (by decide) (by decide)
    1 (by decide) (-1) (pow_one _) (.inr rfl) (by decide) (by decide) (by decide)
    (.inr (not_mem_ex46K1 (by decide))) (.inl rfl)

/-- $H_0(\mathcal{K}_2, \partial/\partial v_0) \simeq_R R^{\oplus 2}$ (`main.tex` line 1784). -/
def ex46_K2_H0_j0 {R : Type*} [CommRing R] :
    (constrainedHomology ex46SimplicialK2 (singlePartialExtGen R 0) 0 0 : Type _) ≃ₗ[R] R × R :=
  simpH0Equiv2 0 0 2 1 (by simp) (by simp) (by simp) {0, 1} (by simp) (by decide) (by decide)
    0 (by decide) 1 (pow_zero _) (.inl rfl) (by decide) (by decide) (by decide)
    (.inl rfl) (.inr (not_mem_ex46K2 (by decide)))

/-- $H_0(\mathcal{K}_2, \partial/\partial v_1) \simeq_R R$ (`main.tex` line 1783). -/
def ex46_K2_H0_j1 {R : Type*} [CommRing R] :
    (constrainedHomology ex46SimplicialK2 (singlePartialExtGen R 1) 0 0 : Type _) ≃ₗ[R] R :=
  simpH0Equiv1 1 1 0 2 (by simp) (by simp) (by simp) {0, 1} {1, 2} (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) 1 0 (by decide) (by decide) (-1) 1
    (pow_one _) (pow_zero _) (.inr rfl) (.inl rfl) (by decide) (by decide) (by decide) (.inl rfl)

/-- $H_0(\mathcal{K}_2, \partial/\partial v_2) \simeq_R R^{\oplus 2}$ (`main.tex` line 1784). -/
def ex46_K2_H0_j2 {R : Type*} [CommRing R] :
    (constrainedHomology ex46SimplicialK2 (singlePartialExtGen R 2) 0 0 : Type _) ≃ₗ[R] R × R :=
  simpH0Equiv2 2 0 2 1 (by simp) (by simp) (by simp) {1, 2} (by simp) (by decide) (by decide)
    1 (by decide) (-1) (pow_one _) (.inr rfl) (by decide) (by decide) (by decide)
    (.inr (not_mem_ex46K2 (by decide))) (.inl rfl)

/-- $H_0(\mathcal{K}_1 \cap \mathcal{K}_2, \partial/\partial v_0) \simeq_R R^{\oplus 2}$
(`main.tex` line 1796). -/
def ex46_K1_inf_K2_H0_j0 {R : Type*} [CommRing R] :
    (constrainedHomology (ex46SimplicialK1 ⊓ ex46SimplicialK2)
      (singlePartialExtGen R 0) 0 0 : Type _) ≃ₗ[R] R × R :=
  simpH0Equiv2 0 0 2 1 (by simp) (by simp) (by simp) {0, 1} (by simp) (by decide) (by decide)
    0 (by decide) 1 (pow_zero _) (.inl rfl) (by decide) (by decide) (by decide)
    (.inl rfl) (.inr (not_mem_ex46K_inf (by decide)))

/-- $H_0(\mathcal{K}_1 \cap \mathcal{K}_2, \partial/\partial v_1) \simeq_R R^{\oplus 2}$
(`main.tex` line 1797). -/
def ex46_K1_inf_K2_H0_j1 {R : Type*} [CommRing R] :
    (constrainedHomology (ex46SimplicialK1 ⊓ ex46SimplicialK2)
      (singlePartialExtGen R 1) 0 0 : Type _) ≃ₗ[R] R × R :=
  simpH0Equiv2 1 1 2 0 (by simp) (by simp) (by simp) {0, 1} (by simp) (by decide) (by decide)
    1 (by decide) (-1) (pow_one _) (.inr rfl) (by decide) (by decide) (by decide)
    (.inl rfl) (.inr (not_mem_ex46K_inf (by decide)))

/-- $H_0(\mathcal{K}_1 \cap \mathcal{K}_2, \partial/\partial v_2) \simeq_R R^{\oplus 3}$
(`main.tex` line 1798). -/
def ex46_K1_inf_K2_H0_j2 {R : Type*} [CommRing R] :
    (constrainedHomology (ex46SimplicialK1 ⊓ ex46SimplicialK2)
      (singlePartialExtGen R 2) 0 0 : Type _) ≃ₗ[R] (Fin 3 → R) :=
  simpH0Equiv3 2 (by simp) (by simp) (by simp) fun e ↦ by
    have hmem := coe_mem_simplicialToHypergraph_edgeSet_iff.mp e.mem_edgeSet
    rcases fin3_one_edge_mem_iff e with he | he | he
    · exact simp_pd_zero 2 e {0, 1} he (by decide) (1 : R)
    · exact (not_mem_ex46K_inf (by decide) (he ▸ hmem)).elim
    · exact (not_mem_ex46K_inf (by decide) (he ▸ hmem)).elim

/-- $H_0(\mathcal{K}_1 \cup \mathcal{K}_2, \partial/\partial v_0) \simeq_R R$
(`main.tex` line 1810). -/
def ex46_K1_sup_K2_H0_j0 {R : Type*} [CommRing R] :
    (constrainedHomology (ex46SimplicialK1 ⊔ ex46SimplicialK2)
      (singlePartialExtGen R 0) 0 0 : Type _) ≃ₗ[R] R :=
  simpH0Equiv1 0 0 1 2 (by simp) (by simp) (by simp) {0, 1} {0, 2} (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) 0 0 (by decide) (by decide) 1 1
    (pow_zero _) (pow_zero _) (.inl rfl) (.inl rfl) (by decide) (by decide) (by decide) (.inl rfl)

/-- $H_0(\mathcal{K}_1 \cup \mathcal{K}_2, \partial/\partial v_1) \simeq_R R$
(`main.tex` line 1811). -/
def ex46_K1_sup_K2_H0_j1 {R : Type*} [CommRing R] :
    (constrainedHomology (ex46SimplicialK1 ⊔ ex46SimplicialK2)
      (singlePartialExtGen R 1) 0 0 : Type _) ≃ₗ[R] R :=
  simpH0Equiv1 1 1 0 2 (by simp) (by simp) (by simp) {0, 1} {1, 2} (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) 1 0 (by decide) (by decide) (-1) 1
    (pow_one _) (pow_zero _) (.inr rfl) (.inl rfl) (by decide) (by decide) (by decide) (.inl rfl)

/-- $H_0(\mathcal{K}_1 \cup \mathcal{K}_2, \partial/\partial v_2) \simeq_R R$
(`main.tex` line 1812). -/
def ex46_K1_sup_K2_H0_j2 {R : Type*} [CommRing R] :
    (constrainedHomology (ex46SimplicialK1 ⊔ ex46SimplicialK2)
      (singlePartialExtGen R 2) 0 0 : Type _) ≃ₗ[R] R :=
  simpH0Equiv1 2 2 0 1 (by simp) (by simp) (by simp) {0, 2} {1, 2} (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) 1 1 (by decide) (by decide) (-1) (-1)
    (pow_one _) (pow_one _) (.inr rfl) (.inr rfl) (by decide) (by decide) (by decide) (.inl rfl)

private lemma ker_2edge_injective {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*}
    [CommRing R] (j v1 v2 : Fin 3) (hv1 : ({v1} : Finset (Fin 3)) ∈ K)
    (hv2 : ({v2} : Finset (Fin 3)) ∈ K) (hne12 : v1 ≠ v2)
    (e1 e2 : EdgeOfDim (simplicialToHypergraph K) 1) (hee : e1 ≠ e2)
    (hmem : ∀ e : EdgeOfDim (simplicialToHypergraph K) 1, e = e1 ∨ e = e2)
    (c1 c2 : R) (hc1 : c1 = 1 ∨ c1 = -1) (hc2 : c2 = 1 ∨ c2 = -1)
    (hd1 : ∀ r : R, simplicialHyperedgePartialDeriv K j 0 (Finsupp.single e1 r) =
      Finsupp.single (sVert v1 hv1) (c1 * r))
    (hd2 : ∀ r : R, simplicialHyperedgePartialDeriv K j 0 (Finsupp.single e2 r) =
      Finsupp.single (sVert v2 hv2) (c2 * r))
    (x : HyperedgeChain (simplicialToHypergraph K) R 1)
    (hx : constrainedZeroChainEquiv (simplicialToHypergraph K) R 0
      (constrainedChainDiff K (singlePartialExtGen R j) 0 0
        ((constrainedZeroChainEquiv (simplicialToHypergraph K) R 1).symm x)) = 0) :
    x = 0 := by
  rw [constrainedZeroChainEquiv_singlePartialExtGen_chainDiff] at hx
  have hdec := fin3_edge_decomp_2 hee hmem x
  have hx' := hx; rw [hdec, map_add, hd1 (x e1), hd2 (x e2)] at hx'
  have hsv := sVert_ne hne12 hv1 hv2
  have hx1 : x e1 = 0 := coeff_eq_zero_of_unit_mul hc1
    (by simpa [hsv] using congrArg (· (sVert v1 hv1)) hx')
  have hx2 : x e2 = 0 := coeff_eq_zero_of_unit_mul hc2
    (by simpa [hsv.symm] using congrArg (· (sVert v2 hv2)) hx')
  conv_lhs => rw [hdec, hx1, hx2, Finsupp.single_zero, Finsupp.single_zero, add_zero]

private lemma ker_1edge_injective {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*}
    [CommRing R] (j v1 : Fin 3) (hv1 : ({v1} : Finset (Fin 3)) ∈ K)
    (e1 : EdgeOfDim (simplicialToHypergraph K) 1)
    (hmem : ∀ e : EdgeOfDim (simplicialToHypergraph K) 1, e = e1)
    (c1 : R) (hc1 : c1 = 1 ∨ c1 = -1)
    (hd1 : ∀ r : R, simplicialHyperedgePartialDeriv K j 0 (Finsupp.single e1 r) =
      Finsupp.single (sVert v1 hv1) (c1 * r))
    (x : HyperedgeChain (simplicialToHypergraph K) R 1)
    (hx : constrainedZeroChainEquiv (simplicialToHypergraph K) R 0
      (constrainedChainDiff K (singlePartialExtGen R j) 0 0
        ((constrainedZeroChainEquiv (simplicialToHypergraph K) R 1).symm x)) = 0) :
    x = 0 := by
  rw [constrainedZeroChainEquiv_singlePartialExtGen_chainDiff] at hx
  have hdec := fin3_edge_decomp_1 e1 hmem x
  have hx' := hx; rw [hdec, hd1 (x e1)] at hx'
  have hx1 : x e1 = 0 := coeff_eq_zero_of_unit_mul hc1
    (by simpa using congrArg (· (sVert v1 hv1)) hx')
  conv_lhs => rw [hdec, hx1, Finsupp.single_zero]

private lemma ker_2edge_kill_unique {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*}
    [CommRing R] (j v1 : Fin 3) (hv1 : ({v1} : Finset (Fin 3)) ∈ K)
    (e0 e1 : EdgeOfDim (simplicialToHypergraph K) 1) (hne : e0 ≠ e1)
    (hmem : ∀ e : EdgeOfDim (simplicialToHypergraph K) 1, e = e0 ∨ e = e1)
    (he0 : ∀ r : R, simplicialHyperedgePartialDeriv K j 0 (Finsupp.single e0 r) = 0)
    (c1 : R) (hc1 : c1 = 1 ∨ c1 = -1)
    (hd1 : ∀ r : R, simplicialHyperedgePartialDeriv K j 0 (Finsupp.single e1 r) =
      Finsupp.single (sVert v1 hv1) (c1 * r))
    (x : HyperedgeChain (simplicialToHypergraph K) R 1)
    (hx : simplicialHyperedgePartialDeriv K j 0 x = 0) :
    x = Finsupp.single e0 (x e0) := by
  have hdec := fin3_edge_decomp_2 hne hmem x
  have hx' := hx; rw [hdec, map_add, he0 (x e0), zero_add, hd1 (x e1)] at hx'
  have hx10 : x e1 = 0 :=
    coeff_eq_zero_of_unit_mul hc1 (by simpa using congrArg (· (sVert v1 hv1)) hx')
  conv_lhs => rw [hdec, hx10, Finsupp.single_zero, add_zero]

private lemma ker_3edge_kill_unique {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*}
    [CommRing R] (j v1 v2 : Fin 3) (hv1 : ({v1} : Finset (Fin 3)) ∈ K)
    (hv2 : ({v2} : Finset (Fin 3)) ∈ K) (hne12 : v1 ≠ v2)
    (e0 e1 e2 : EdgeOfDim (simplicialToHypergraph K) 1)
    (he0 : ∀ r : R, simplicialHyperedgePartialDeriv K j 0 (Finsupp.single e0 r) = 0)
    (c1 c2 : R) (hc1 : c1 = 1 ∨ c1 = -1) (hc2 : c2 = 1 ∨ c2 = -1)
    (hd1 : ∀ r : R, simplicialHyperedgePartialDeriv K j 0 (Finsupp.single e1 r) =
      Finsupp.single (sVert v1 hv1) (c1 * r))
    (hd2 : ∀ r : R, simplicialHyperedgePartialDeriv K j 0 (Finsupp.single e2 r) =
      Finsupp.single (sVert v2 hv2) (c2 * r))
    (hsum : ∀ x : HyperedgeChain (simplicialToHypergraph K) R 1,
      x = Finsupp.single e0 (x e0) + Finsupp.single e1 (x e1) + Finsupp.single e2 (x e2))
    (x : HyperedgeChain (simplicialToHypergraph K) R 1)
    (hx : simplicialHyperedgePartialDeriv K j 0 x = 0) :
    x = Finsupp.single e0 (x e0) := by
  have hdec := hsum x; have hx' := hx
  rw [hdec, map_add, map_add, he0 (x e0), zero_add, hd1 (x e1), hd2 (x e2)] at hx'
  have hsv := sVert_ne hne12 hv1 hv2
  have hx10 : x e1 = 0 :=
    coeff_eq_zero_of_unit_mul hc1 (by simpa [hsv] using congrArg (· (sVert v1 hv1)) hx')
  have hx20 : x e2 = 0 :=
    coeff_eq_zero_of_unit_mul hc2 (by simpa [hsv.symm] using congrArg (· (sVert v2 hv2)) hx')
  conv_lhs => rw [hdec, hx10, hx20, Finsupp.single_zero, Finsupp.single_zero, add_zero, add_zero]

private lemma simp_pd_ne_pair {K : PreAbstractSimplicialComplex (Fin 3)}
    {e : EdgeOfDim (simplicialToHypergraph K) 1}
    {σ : Finset (Fin 3)} (hnot : σ ∉ K) (he : e.val = σ) : False :=
  hnot (he ▸ coe_mem_simplicialToHypergraph_edgeSet_iff.mp e.mem_edgeSet)

private lemma k1_edge_cases (e : EdgeOfDim (simplicialToHypergraph ex46SimplicialK1) 1) :
    e = sEdge {0, 1} (by simp) (by decide) ∨ e = sEdge {0, 2} (by simp) (by decide) := by
  rcases fin3_one_edge_mem_iff e with h | h | h
  · exact .inl (EdgeOfDim.ext h)
  · exact .inr (EdgeOfDim.ext h)
  · exact (simp_pd_ne_pair (not_mem_ex46K1 (by decide)) h).elim

private lemma k2_edge_cases (e : EdgeOfDim (simplicialToHypergraph ex46SimplicialK2) 1) :
    e = sEdge {0, 1} (by simp) (by decide) ∨ e = sEdge {1, 2} (by simp) (by decide) := by
  rcases fin3_one_edge_mem_iff e with h | h | h
  · exact .inl (EdgeOfDim.ext h)
  · exact (simp_pd_ne_pair (not_mem_ex46K2 (by decide)) h).elim
  · exact .inr (EdgeOfDim.ext h)

private lemma inf_edge_uniq
    (e : EdgeOfDim (simplicialToHypergraph (ex46SimplicialK1 ⊓ ex46SimplicialK2)) 1) :
    e = sEdge {0, 1} (by simp) (by decide) := by
  rcases fin3_one_edge_mem_iff e with h | h | h
  · exact EdgeOfDim.ext h
  · exact (simp_pd_ne_pair (not_mem_ex46K_inf (by decide)) h).elim
  · exact (simp_pd_ne_pair (not_mem_ex46K_inf (by decide)) h).elim

private lemma k12H1Zero_2 {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*} [CommRing R]
    (j v1 v2 : Fin 3) (hv1 : ({v1} : Finset (Fin 3)) ∈ K) (hv2 : ({v2} : Finset (Fin 3)) ∈ K)
    (hne12 : v1 ≠ v2) (e1 e2 : EdgeOfDim (simplicialToHypergraph K) 1) (hee : e1 ≠ e2)
    (hmem : ∀ e, e = e1 ∨ e = e2) (σ1 σ2 : Finset (Fin 3)) (h1e : e1.val = σ1)
    (h2e : e2.val = σ2) (h1 : j ∈ σ1 ∧ σ1.erase j = {v1}) (h2 : j ∈ σ2 ∧ σ2.erase j = {v2})
    (k1 k2 : ℕ) (hk1 : (σ1.filter (· < j)).card = k1) (hk2 : (σ2.filter (· < j)).card = k2)
    (c1 c2 : R) (hc1 : (-1 : R) ^ k1 = c1) (hc2 : (-1 : R) ^ k2 = c2)
    (hu1 : c1 = 1 ∨ c1 = -1) (hu2 : c2 = 1 ∨ c2 = -1) :
    Subsingleton (constrainedHomology K (singlePartialExtGen R j) 0 1 : Type _) :=
  subsingleton_constrainedHomologyOne _ _ <|
    ker_2edge_injective j v1 v2 hv1 hv2 hne12 e1 e2 hee hmem c1 c2 hu1 hu2
      (simp_pd_eq j v1 e1 hv1 σ1 h1e h1 k1 hk1 c1 hc1)
      (simp_pd_eq j v2 e2 hv2 σ2 h2e h2 k2 hk2 c2 hc2)

private def k12H1Equiv_2 {K : PreAbstractSimplicialComplex (Fin 3)} {R : Type*} [CommRing R]
    (j v1 : Fin 3) (hno2 : ({0, 1, 2} : Finset (Fin 3)) ∉ K) (hv1 : ({v1} : Finset (Fin 3)) ∈ K)
    (e0 e1 : EdgeOfDim (simplicialToHypergraph K) 1) (hne : e0 ≠ e1)
    (hmem : ∀ e, e = e0 ∨ e = e1) (σ0 σ1 : Finset (Fin 3)) (h0e : e0.val = σ0)
    (h1e : e1.val = σ1) (hj0 : j ∉ σ0) (h1 : j ∈ σ1 ∧ σ1.erase j = {v1}) (k1 : ℕ)
    (hk1 : (σ1.filter (· < j)).card = k1) (c1 : R) (hc1 : (-1 : R) ^ k1 = c1)
    (hu1 : c1 = 1 ∨ c1 = -1) :
    (constrainedHomology K (singlePartialExtGen R j) 0 1 : Type _) ≃ₗ[R] R :=
  simpH1Equiv j hno2 e0 (simp_pd_zero j e0 σ0 h0e hj0 1) fun x hx ↦
    ker_2edge_kill_unique j v1 hv1 e0 e1 hne hmem (simp_pd_zero j e0 σ0 h0e hj0) c1 hu1
      (simp_pd_eq j v1 e1 hv1 σ1 h1e h1 k1 hk1 c1 hc1) x hx

private def kSupH1Equiv {R : Type*} [CommRing R] (j v1 v2 : Fin 3) (hne12 : v1 ≠ v2)
    (e0 e1 e2 : EdgeOfDim (simplicialToHypergraph (ex46SimplicialK1 ⊔ ex46SimplicialK2)) 1)
    (σ0 σ1 σ2 : Finset (Fin 3)) (h0e : e0.val = σ0) (h1e : e1.val = σ1) (h2e : e2.val = σ2)
    (hj0 : j ∉ σ0) (h1 : j ∈ σ1 ∧ σ1.erase j = {v1}) (h2 : j ∈ σ2 ∧ σ2.erase j = {v2})
    (k1 k2 : ℕ) (hk1 : (σ1.filter (· < j)).card = k1) (hk2 : (σ2.filter (· < j)).card = k2)
    (c1 c2 : R) (hc1 : (-1 : R) ^ k1 = c1) (hc2 : (-1 : R) ^ k2 = c2)
    (hu1 : c1 = 1 ∨ c1 = -1) (hu2 : c2 = 1 ∨ c2 = -1)
    (hsum : ∀ x : HyperedgeChain (simplicialToHypergraph
        (ex46SimplicialK1 ⊔ ex46SimplicialK2)) R 1,
      x = Finsupp.single e0 (x e0) + Finsupp.single e1 (x e1) + Finsupp.single e2 (x e2)) :
    (constrainedHomology (ex46SimplicialK1 ⊔ ex46SimplicialK2)
      (singlePartialExtGen R j) 0 1 : Type _) ≃ₗ[R] R :=
  have hv1 : ({v1} : Finset (Fin 3)) ∈ ex46SimplicialK1 ⊔ ex46SimplicialK2 := by
    fin_cases v1 <;> simp
  have hv2 : ({v2} : Finset (Fin 3)) ∈ ex46SimplicialK1 ⊔ ex46SimplicialK2 := by
    fin_cases v2 <;> simp
  simpH1Equiv j (not_mem_ex46K_sup (by decide)) e0 (simp_pd_zero j e0 σ0 h0e hj0 1) fun x hx ↦
    ker_3edge_kill_unique j v1 v2 hv1 hv2 hne12 e0 e1 e2
      (simp_pd_zero j e0 σ0 h0e hj0) c1 c2 hu1 hu2
      (simp_pd_eq j v1 e1 hv1 σ1 h1e h1 k1 hk1 c1 hc1)
      (simp_pd_eq j v2 e2 hv2 σ2 h2e h2 k2 hk2 c2 hc2) hsum x hx

/-- $H_1(\mathcal{K}_1, \partial/\partial v_0) = 0$ (`main.tex` line 1788, true case). -/
theorem subsingleton_ex46_K1_H1_j0 {R : Type*} [CommRing R] :
    Subsingleton (constrainedHomology ex46SimplicialK1 (singlePartialExtGen R 0) 0 1 : Type _) :=
  k12H1Zero_2 0 1 2 (by simp) (by simp) (by decide) _ _ (edge1_ne_val rfl rfl (by decide))
    k1_edge_cases {0, 1} {0, 2} rfl rfl (by decide) (by decide) 0 0 (by decide) (by decide)
    1 1 (pow_zero _) (pow_zero _) (.inl rfl) (.inl rfl)

/-- $H_1(\mathcal{K}_2, \partial/\partial v_1) = 0$ (`main.tex` line 1788, true case). -/
theorem subsingleton_ex46_K2_H1_j1 {R : Type*} [CommRing R] :
    Subsingleton (constrainedHomology ex46SimplicialK2 (singlePartialExtGen R 1) 0 1 : Type _) :=
  k12H1Zero_2 1 0 2 (by simp) (by simp) (by decide) _ _ (edge1_ne_val rfl rfl (by decide))
    k2_edge_cases {0, 1} {1, 2} rfl rfl (by decide) (by decide) 1 0 (by decide) (by decide)
    (-1) 1 (pow_one _) (pow_zero _) (.inr rfl) (.inl rfl)

/-- $H_1(\mathcal{K}_1 \cap \mathcal{K}_2, \partial/\partial v_0) = 0$
(`main.tex` line 1802, true case). -/
theorem subsingleton_ex46_K1_inf_K2_H1_j0 {R : Type*} [CommRing R] :
    Subsingleton (constrainedHomology (ex46SimplicialK1 ⊓ ex46SimplicialK2)
      (singlePartialExtGen R 0) 0 1 : Type _) :=
  subsingleton_constrainedHomologyOne _ _ <|
    ker_1edge_injective 0 1 (by simp) _ inf_edge_uniq 1 (.inl rfl)
      (simp_pd_eq 0 1 _ (by simp) {0, 1} rfl (by decide) 0 (by decide) 1 (pow_zero _))

/-- $H_1(\mathcal{K}_1 \cap \mathcal{K}_2, \partial/\partial v_1) = 0$
(`main.tex` line 1802, true case). -/
theorem subsingleton_ex46_K1_inf_K2_H1_j1 {R : Type*} [CommRing R] :
    Subsingleton (constrainedHomology (ex46SimplicialK1 ⊓ ex46SimplicialK2)
      (singlePartialExtGen R 1) 0 1 : Type _) :=
  subsingleton_constrainedHomologyOne _ _ <|
    ker_1edge_injective 1 0 (by simp) _ inf_edge_uniq (-1) (.inr rfl)
      (simp_pd_eq 1 0 _ (by simp) {0, 1} rfl (by decide) 1 (by decide) (-1) (pow_one _))

/-- $H_1(\mathcal{K}_1, \partial/\partial v_1) \simeq_R R$ generated by `{0, 2}`
(refuting `main.tex` line 1788). -/
def ex46_K1_H1_j1_equiv {R : Type*} [CommRing R] :
    (constrainedHomology ex46SimplicialK1 (singlePartialExtGen R 1) 0 1 : Type _) ≃ₗ[R] R :=
  k12H1Equiv_2 1 0 (not_mem_ex46K1 (by decide)) (by simp) _ _ (edge1_ne_val rfl rfl (by decide))
    (fun e ↦ (k1_edge_cases e).symm) {0, 2} {0, 1} rfl rfl (by decide) (by decide)
    1 (by decide) (-1) (pow_one _) (.inr rfl)

/-- $H_1(\mathcal{K}_1, \partial/\partial v_2) \simeq_R R$ generated by `{0, 1}`
(refuting `main.tex` line 1788). -/
def ex46_K1_H1_j2_equiv {R : Type*} [CommRing R] :
    (constrainedHomology ex46SimplicialK1 (singlePartialExtGen R 2) 0 1 : Type _) ≃ₗ[R] R :=
  k12H1Equiv_2 2 0 (not_mem_ex46K1 (by decide)) (by simp) _ _ (edge1_ne_val rfl rfl (by decide))
    k1_edge_cases {0, 1} {0, 2} rfl rfl (by decide) (by decide)
    1 (by decide) (-1) (pow_one _) (.inr rfl)

/-- $H_1(\mathcal{K}_2, \partial/\partial v_0) \simeq_R R$ generated by `{1, 2}`
(refuting `main.tex` line 1788). -/
def ex46_K2_H1_j0_equiv {R : Type*} [CommRing R] :
    (constrainedHomology ex46SimplicialK2 (singlePartialExtGen R 0) 0 1 : Type _) ≃ₗ[R] R :=
  k12H1Equiv_2 0 1 (not_mem_ex46K2 (by decide)) (by simp) _ _ (edge1_ne_val rfl rfl (by decide))
    (fun e ↦ (k2_edge_cases e).symm) {1, 2} {0, 1} rfl rfl (by decide) (by decide)
    0 (by decide) 1 (pow_zero _) (.inl rfl)

/-- $H_1(\mathcal{K}_2, \partial/\partial v_2) \simeq_R R$ generated by `{0, 1}`
(refuting `main.tex` line 1788). -/
def ex46_K2_H1_j2_equiv {R : Type*} [CommRing R] :
    (constrainedHomology ex46SimplicialK2 (singlePartialExtGen R 2) 0 1 : Type _) ≃ₗ[R] R :=
  k12H1Equiv_2 2 1 (not_mem_ex46K2 (by decide)) (by simp) _ _ (edge1_ne_val rfl rfl (by decide))
    k2_edge_cases {0, 1} {1, 2} rfl rfl (by decide) (by decide)
    1 (by decide) (-1) (pow_one _) (.inr rfl)

/-- $H_1(\mathcal{K}_1 \cap \mathcal{K}_2, \partial/\partial v_2) \simeq_R R$ generated by
`{0, 1}` (refuting `main.tex` line 1802). -/
def ex46_K1_inf_K2_H1_j2_equiv {R : Type*} [CommRing R] :
    (constrainedHomology (ex46SimplicialK1 ⊓ ex46SimplicialK2)
      (singlePartialExtGen R 2) 0 1 : Type _) ≃ₗ[R] R :=
  simpH1Equiv 2 (not_mem_ex46K_inf (by decide)) _ (simp_pd_zero 2 _ {0, 1} rfl (by decide) 1)
    fun x _ ↦ fin3_edge_decomp_1 _ inf_edge_uniq x

private lemma kSup_edge_decomp {R : Type*} [CommRing R]
    (y : HyperedgeChain (simplicialToHypergraph (ex46SimplicialK1 ⊔ ex46SimplicialK2)) R 1) :
    y = Finsupp.single (sEdge {0, 1} (by simp) (by decide))
          (y (sEdge {0, 1} (by simp) (by decide))) +
        Finsupp.single (sEdge {0, 2} (by simp) (by decide))
          (y (sEdge {0, 2} (by simp) (by decide))) +
        Finsupp.single (sEdge {1, 2} (by simp) (by decide))
          (y (sEdge {1, 2} (by simp) (by decide))) :=
  fin3_edge_decomp_3 _ _ _ rfl rfl rfl y

/-- $H_1(\mathcal{K}_1 \cup \mathcal{K}_2, \partial/\partial v_0) \simeq_R R$ generated by
`{1, 2}` (refuting `main.tex` line 1816). -/
def ex46_K1_sup_K2_H1_j0_equiv {R : Type*} [CommRing R] :
    (constrainedHomology (ex46SimplicialK1 ⊔ ex46SimplicialK2)
      (singlePartialExtGen R 0) 0 1 : Type _) ≃ₗ[R] R :=
  kSupH1Equiv 0 1 2 (by decide) (sEdge {1, 2} (by simp) (by decide))
    (sEdge {0, 1} (by simp) (by decide)) (sEdge {0, 2} (by simp) (by decide))
    {1, 2} {0, 1} {0, 2} rfl rfl rfl (by decide) (by decide) (by decide) 0 0 (by decide) (by decide)
    1 1 (pow_zero _) (pow_zero _) (.inl rfl) (.inl rfl) fun y ↦ (kSup_edge_decomp y).trans (by abel)

/-- $H_1(\mathcal{K}_1 \cup \mathcal{K}_2, \partial/\partial v_1) \simeq_R R$ generated by
`{0, 2}` (refuting `main.tex` line 1816). -/
def ex46_K1_sup_K2_H1_j1_equiv {R : Type*} [CommRing R] :
    (constrainedHomology (ex46SimplicialK1 ⊔ ex46SimplicialK2)
      (singlePartialExtGen R 1) 0 1 : Type _) ≃ₗ[R] R :=
  kSupH1Equiv 1 0 2 (by decide) (sEdge {0, 2} (by simp) (by decide))
    (sEdge {0, 1} (by simp) (by decide)) (sEdge {1, 2} (by simp) (by decide))
    {0, 2} {0, 1} {1, 2} rfl rfl rfl (by decide) (by decide) (by decide) 1 0 (by decide) (by decide)
    (-1) 1 (pow_one _) (pow_zero _) (.inr rfl) (.inl rfl)
    fun y ↦ (kSup_edge_decomp y).trans (by abel)

/-- $H_1(\mathcal{K}_1 \cup \mathcal{K}_2, \partial/\partial v_2) \simeq_R R$ generated by
`{0, 1}` (refuting `main.tex` line 1816). -/
def ex46_K1_sup_K2_H1_j2_equiv {R : Type*} [CommRing R] :
    (constrainedHomology (ex46SimplicialK1 ⊔ ex46SimplicialK2)
      (singlePartialExtGen R 2) 0 1 : Type _) ≃ₗ[R] R :=
  kSupH1Equiv 2 0 1 (by decide) (sEdge {0, 1} (by simp) (by decide))
    (sEdge {0, 2} (by simp) (by decide)) (sEdge {1, 2} (by simp) (by decide))
    {0, 1} {0, 2} {1, 2} rfl rfl rfl (by decide) (by decide) (by decide) 1 1 (by decide) (by decide)
    (-1) (-1) (pow_one _) (pow_one _) (.inr rfl) (.inr rfl) kSup_edge_decomp

/-- Counterexample refuting the eight nonzero $H_1(\cdot, \partial/\partial v_j) = 0$ claims in
Example 4.7(1) (`main.tex` lines 1788, 1802, 1816) over any `[Nontrivial R]`. -/
theorem ex46_1_H1_counterexamples {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ Subsingleton (constrainedHomology ex46SimplicialK1 (singlePartialExtGen R 1) 0 1 : Type _) ∧
    ¬ Subsingleton (constrainedHomology ex46SimplicialK1 (singlePartialExtGen R 2) 0 1 : Type _) ∧
    ¬ Subsingleton (constrainedHomology ex46SimplicialK2 (singlePartialExtGen R 0) 0 1 : Type _) ∧
    ¬ Subsingleton (constrainedHomology ex46SimplicialK2 (singlePartialExtGen R 2) 0 1 : Type _) ∧
    ¬ Subsingleton (constrainedHomology (ex46SimplicialK1 ⊓ ex46SimplicialK2)
      (singlePartialExtGen R 2) 0 1 : Type _) ∧
    ¬ Subsingleton (constrainedHomology (ex46SimplicialK1 ⊔ ex46SimplicialK2)
      (singlePartialExtGen R 0) 0 1 : Type _) ∧
    ¬ Subsingleton (constrainedHomology (ex46SimplicialK1 ⊔ ex46SimplicialK2)
      (singlePartialExtGen R 1) 0 1 : Type _) ∧
    ¬ Subsingleton (constrainedHomology (ex46SimplicialK1 ⊔ ex46SimplicialK2)
      (singlePartialExtGen R 2) 0 1 : Type _) :=
  ⟨nontrivial_of_equiv_R ex46_K1_H1_j1_equiv, nontrivial_of_equiv_R ex46_K1_H1_j2_equiv,
   nontrivial_of_equiv_R ex46_K2_H1_j0_equiv, nontrivial_of_equiv_R ex46_K2_H1_j2_equiv,
   nontrivial_of_equiv_R ex46_K1_inf_K2_H1_j2_equiv,
   nontrivial_of_equiv_R ex46_K1_sup_K2_H1_j0_equiv,
   nontrivial_of_equiv_R ex46_K1_sup_K2_H1_j1_equiv,
   nontrivial_of_equiv_R ex46_K1_sup_K2_H1_j2_equiv⟩

private def kSupV (i : Fin 3) :
    EdgeOfDim (simplicialToHypergraph (ex46SimplicialK1 ⊔ ex46SimplicialK2)) 0 :=
  sVert i (by fin_cases i <;> simp)

private lemma kSupV_ne {i j : Fin 3} (h : i ≠ j) : kSupV i ≠ kSupV j :=
  fun heq ↦ h (Finset.singleton_injective (congrArg (·.val) heq))

private lemma kSup_usual_diff_eval {R : Type*} [CommRing R]
    (x : HyperedgeChain (simplicialToHypergraph (ex46SimplicialK1 ⊔ ex46SimplicialK2)) R 1) :
    constrainedZeroChainEquiv (simplicialToHypergraph (ex46SimplicialK1 ⊔ ex46SimplicialK2)) R 0
      (constrainedChainDiff (ex46SimplicialK1 ⊔ ex46SimplicialK2) (usualBoundaryExtGen R) 0 0
        ((constrainedZeroChainEquiv (simplicialToHypergraph
          (ex46SimplicialK1 ⊔ ex46SimplicialK2)) R 1).symm x)) =
      (x (sEdge {0, 1} (by simp) (by decide))) •
        (Finsupp.single (kSupV 1) 1 - Finsupp.single (kSupV 0) 1) +
      (x (sEdge {0, 2} (by simp) (by decide))) •
        (Finsupp.single (kSupV 2) 1 - Finsupp.single (kSupV 0) 1) +
      (x (sEdge {1, 2} (by simp) (by decide))) •
        (Finsupp.single (kSupV 2) 1 - Finsupp.single (kSupV 1) 1) := by
  let e01 := sEdge (K := ex46SimplicialK1 ⊔ ex46SimplicialK2) {0, 1} (by simp) (by decide)
  let e02 := sEdge (K := ex46SimplicialK1 ⊔ ex46SimplicialK2) {0, 2} (by simp) (by decide)
  let e12 := sEdge (K := ex46SimplicialK1 ⊔ ex46SimplicialK2) {1, 2} (by simp) (by decide)
  have hdiff : ∀ (e : EdgeOfDim (simplicialToHypergraph
        (ex46SimplicialK1 ⊔ ex46SimplicialK2)) 1) (r : R),
      constrainedZeroChainEquiv (simplicialToHypergraph (ex46SimplicialK1 ⊔ ex46SimplicialK2)) R 0
        (constrainedChainDiff (ex46SimplicialK1 ⊔ ex46SimplicialK2) (usualBoundaryExtGen R) 0 0
          ((constrainedZeroChainEquiv (simplicialToHypergraph
            (ex46SimplicialK1 ⊔ ex46SimplicialK2)) R 1).symm (Finsupp.single e r))) =
        ∑ v : Fin 3, simplicialHyperedgePartialDeriv (ex46SimplicialK1 ⊔ ex46SimplicialK2)
          v 0 (Finsupp.single e r) := fun e r ↦ by
    rw [constrainedChainDiff_usualBoundaryExtGen_eq_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun v _ ↦
      constrainedZeroChainEquiv_singlePartialExtGen_chainDiff _ v 0 _
  conv_lhs =>
    rw [kSup_edge_decomp x, map_add, map_add, map_add, map_add, map_add, map_add,
      hdiff e01 (x e01), hdiff e02 (x e02), hdiff e12 (x e12),
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  rw [simp_pd_pos 0 1 e01 (by simp) {0, 1} rfl (by decide),
    simp_pd_neg 1 0 e01 (by simp) {0, 1} rfl (by decide),
    simp_pd_zero 2 e01 {0, 1} rfl (by decide),
    simp_pd_pos 0 2 e02 (by simp) {0, 2} rfl (by decide),
    simp_pd_zero 1 e02 {0, 2} rfl (by decide),
    simp_pd_neg 2 0 e02 (by simp) {0, 2} rfl (by decide),
    simp_pd_zero 0 e12 {1, 2} rfl (by decide),
    simp_pd_pos 1 2 e12 (by simp) {1, 2} rfl (by decide),
    simp_pd_neg 2 1 e12 (by simp) {1, 2} rfl (by decide)]
  change Finsupp.single (kSupV 1) (x e01) + -Finsupp.single (kSupV 0) (x e01) + 0 +
      (Finsupp.single (kSupV 2) (x e02) + 0 + -Finsupp.single (kSupV 0) (x e02)) +
      (0 + Finsupp.single (kSupV 2) (x e12) + -Finsupp.single (kSupV 1) (x e12)) = _
  simp only [add_zero, zero_add, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- Usual simplicial homology $H_1(\mathcal{K}_1 \cup \mathcal{K}_2; R) \simeq_R R$ generated by
$\{0, 1\} - \{0, 2\} + \{1, 2\}$ (`main.tex` line 1820). -/
def ex46_K1_sup_K2_usual_H1_equiv {R : Type*} [CommRing R] :
    (constrainedHomology (ex46SimplicialK1 ⊔ ex46SimplicialK2)
      (usualBoundaryExtGen R) 0 1 : Type _) ≃ₗ[R] R := by
  let e01 := sEdge (K := ex46SimplicialK1 ⊔ ex46SimplicialK2) {0, 1} (by simp) (by decide)
  let e02 := sEdge (K := ex46SimplicialK1 ⊔ ex46SimplicialK2) {0, 2} (by simp) (by decide)
  let e12 := sEdge (K := ex46SimplicialK1 ⊔ ex46SimplicialK2) {1, 2} (by simp) (by decide)
  let jMap : R →ₗ[R] HyperedgeChain (simplicialToHypergraph
      (ex46SimplicialK1 ⊔ ex46SimplicialK2)) R 1 :=
    { toFun := fun r ↦ Finsupp.single e01 r - Finsupp.single e02 r + Finsupp.single e12 r
      map_add' := fun a b ↦ by simp only [Finsupp.single_add]; abel
      map_smul' := fun r a ↦ by simp only [RingHom.id_apply, smul_add, smul_sub,
        Finsupp.smul_single, smul_eq_mul] }
  let piMap : HyperedgeChain (simplicialToHypergraph
      (ex46SimplicialK1 ⊔ ex46SimplicialK2)) R 1 →ₗ[R] R := Finsupp.lapply e01
  have h0102 : e01 ≠ e02 := edge1_ne_val rfl rfl (by decide)
  have h0112 : e01 ≠ e12 := edge1_ne_val rfl rfl (by decide)
  have h0212 : e02 ≠ e12 := edge1_ne_val rfl rfl (by decide)
  have hj01 : ∀ r : R, jMap r e01 = r := fun r ↦ by
    simp [jMap, Finsupp.single_eq_of_ne h0102, Finsupp.single_eq_of_ne h0112]
  have hj02 : ∀ r : R, jMap r e02 = -r := fun r ↦ by
    simp [jMap, Finsupp.single_eq_of_ne h0102.symm, Finsupp.single_eq_of_ne h0212]
  have hj12 : ∀ r : R, jMap r e12 = r := fun r ↦ by
    simp [jMap, Finsupp.single_eq_of_ne h0112.symm, Finsupp.single_eq_of_ne h0212.symm]
  refine constrainedHomologyOneEquiv (ex46SimplicialK1 ⊔ ex46SimplicialK2)
    (usualBoundaryExtGen R) (fin3_two_edge_empty (not_mem_ex46K_sup (by decide))) jMap piMap
    (fun z ↦ by simpa [piMap] using hj01 z)
    (fun z ↦ by rw [kSup_usual_diff_eval, hj01 z, hj02 z, hj12 z]; module)
    fun x hx ↦ ?_
  rw [kSup_usual_diff_eval x] at hx
  have n01 := kSupV_ne (i := 0) (j := 1) (by decide)
  have n02 := kSupV_ne (i := 0) (j := 2) (by decide)
  have n12 := kSupV_ne (i := 1) (j := 2) (by decide)
  have hs0 : x e02 = -x e01 := by
    have h := congrArg (· (kSupV 0)) hx
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne n01, Finsupp.single_eq_of_ne n02, smul_eq_mul,
      Finsupp.zero_apply] at h
    exact eq_neg_of_add_eq_zero_right (by linear_combination -h)
  have hs1 : x e12 = x e01 := by
    have h := congrArg (· (kSupV 1)) hx
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne n01.symm, Finsupp.single_eq_of_ne n12, smul_eq_mul,
      Finsupp.zero_apply] at h
    exact eq_of_sub_eq_zero (by linear_combination -h)
  rw [kSup_edge_decomp x, hs0, hs1]
  have hpx : piMap (Finsupp.single e01 (x e01) + Finsupp.single e02 (-x e01) +
      Finsupp.single e12 (x e01)) = x e01 := by
    simp [piMap, Finsupp.single_eq_of_ne h0102, Finsupp.single_eq_of_ne h0112]
  change _ = jMap (piMap (Finsupp.single e01 (x e01) + Finsupp.single e02 (-x e01) +
    Finsupp.single e12 (x e01)))
  rw [hpx, Finsupp.single_neg]
  change _ = Finsupp.single e01 (x e01) - Finsupp.single e02 (x e01) + Finsupp.single e12 (x e01)
  rw [sub_eq_add_neg]

end Example46Part1

end

end Papers.arxiv_2310_13449

end
