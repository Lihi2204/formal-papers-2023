module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Differential Calculus on
   Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology",
   arXiv:2310.13449 (v1, arXiv:2310.13449v1), https://arxiv.org/abs/2310.13449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_13449.WeightedAndLocalized
public import TauCeti.Algebra.Homology.ModuleCat.Basic

import Mathlib.Tactic.FinCases

/-!
# Independence Hypergraph Cohomology Examples on `Fin 3`

Formalization of Section 4.3 Example 4.7(2) (`\label{ex-8.778}`, lines 1823–1887) of
Shiquan Ren, *Differential Calculus on Hypergraphs and Mayer-Vietoris Sequences for the Constrained
Persistent Homology* (`arXiv:2310.13449v1`, `main.tex`). All
results are proved under standard Lean axioms.

## Main declarations

- **Independence hypergraphs & face identities**: `ex46IndependenceL1`, `ex46IndependenceL2`,
  `mem_ex46IndependenceL1_iff`, `mem_ex46IndependenceL2_iff`, `ex46IndependenceL1_inf_L2_faces`,
  `ex46IndependenceL1_sup_L2_faces`, `mem_ex46_L_inf_iff`, `mem_ex46_L_sup_iff`, `fin3IndEdge`.
- **Coboundary operator identities (`main.tex` lines 1830–1833)**: `ex46_dv_0_j0` ..
  `ex46_dv_01_j2`.
- **Constrained cohomology `H^0, H^1, H^2` (`main.tex` lines 1837–1885)**: all 36 evaluations
  `ex46_L1_H0_j0` .. `ex46_L1_sup_L2_H2_j2` for $\mathcal{L}_1$, $\mathcal{L}_2$,
  $\mathcal{L}_1 \cap \mathcal{L}_2$, and $\mathcal{L}_1 \cup \mathcal{L}_2$.
-/

public section

namespace Papers.arxiv_2310_13449

noncomputable section

open CategoryTheory
open scoped BigOperators

/-! ### 1. Cochain Retraction Helpers -/

section CochainRetractions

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

private def cochainRetractEquiv {R Z A C_prev : Type*} [CommRing R] [AddCommGroup Z] [Module R Z]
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

private lemma subsingleton_constrainedCohomologyZero {V R : Type*} [LinearOrder V] [CommRing R]
    (L : IndependenceHypergraph V) (ω : ⋀[R]^(2 * 0 + 1) (V →₀ R))
    (hker : ∀ x : HyperedgeChain L.toHypergraph R 0,
      constrainedZeroChainEquiv L.toHypergraph R 1 (constrainedCochainDiff L ω 0 0
        ((constrainedZeroChainEquiv L.toHypergraph R 0).symm x)) = 0 → x = 0) :
    Subsingleton (constrainedCohomology L ω 0 0 : Type _) :=
  subsingleton_iff_forall_eq 0 |>.mpr fun h ↦ by
    let C := constrainedCochainComplex L ω 0
    let e₀ := constrainedZeroChainEquiv L.toHypergraph R 0
    obtain ⟨x, hx, rfl⟩ := C.exists_homologyπ_moduleCatCyclesMk_eq 1 (CochainComplex.next ℕ 0) h
    have hx0 : x = 0 := e₀.injective (by
      rw [map_zero]
      exact hker (e₀ x) (cochain_eq_zero_of_cocycle L ω 0 (by rwa [e₀.symm_apply_apply])))
    rw [← map_zero (C.homologyπ 0).hom]; congr 1
    exact C.moduleCat_iCycles_injective 0 (by rw [C.iCycles_moduleCatCyclesMk, map_zero, hx0])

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
  let e₀ := constrainedZeroChainEquiv L.toHypergraph R 0
  let e₁ := constrainedZeroChainEquiv L.toHypergraph R 1
  (LinearEquiv.ofBijective (C.moduleCatHomologyClass (CochainComplex.next ℕ 0)
    (e₀.symm.toLinearMap ∘ₗ j) fun z ↦ by
      rw [constrainedCochainComplex_d]; exact e₁.injective (by rw [map_zero]; exact hdj z))
    ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ by
      rw [C.moduleCatHomologyClass_eq_zero_iff (CochainComplex.next ℕ 0) _ _
        CochainComplex.prev_nat_zero] at hz
      obtain ⟨y, hy⟩ := hz; rw [C.shape 0 0 (by simp)] at hy
      have h0 : j z = 0 := e₀.symm.injective (by rw [map_zero]; exact hy.symm)
      rw [← hπj z, h0, map_zero],
    fun h ↦ by
      obtain ⟨x, hx, rfl⟩ := C.exists_homologyπ_moduleCatCyclesMk_eq 1 (CochainComplex.next ℕ 0) h
      have hrep := hker (e₀ x) (cochain_eq_zero_of_cocycle L ω 0 (by rwa [e₀.symm_apply_apply]))
      refine ⟨π (e₀ x), ?_⟩
      rw [HomologicalComplex.moduleCatHomologyClass_apply]; congr 1
      apply C.moduleCat_iCycles_injective 0
      rw [C.iCycles_moduleCatCyclesMk, C.iCycles_moduleCatCyclesMk]
      exact e₀.injective (by simp [hrep.symm])⟩).symm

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
  cochainRetractEquiv C (CochainComplex.next ℕ (n + 1)) (CochainComplex.prev_nat_succ n) e₁ e₀
    (e₁.toLinearMap ∘ₗ constrainedCochainDiff L ω 0 n ∘ₗ e₀.symm.toLinearMap)
    (fun y ↦ by rw [constrainedCochainComplex_d]; simp [e₀, e₁])
    j π hπj
    (fun z ↦ by
      rw [constrainedCochainComplex_d]; exact e₂.injective (by rw [map_zero]; exact hdj z))
    hπd fun x hx ↦ hsurj x (cochain_eq_zero_of_cocycle L ω (n + 1) hx)

private lemma unit_smul_single {α R : Type*} [CommRing R] (a : α) (c x : R)
    (hc : c = 1 ∨ c = -1) : ∃ s : R, s • Finsupp.single a (c * 1) = Finsupp.single a x := by
  rcases hc with rfl | rfl
  · exact ⟨x, by rw [one_mul, Finsupp.smul_single, smul_eq_mul, mul_one]⟩
  · exact ⟨-x, by rw [neg_one_mul, Finsupp.smul_single, smul_eq_mul, mul_neg_one, neg_neg]⟩

private lemma coeff_eq_zero_of_unit_mul {R : Type*} [CommRing R] {c x : R}
    (hc : c = 1 ∨ c = -1) (h : c * x = 0) : x = 0 := by
  rcases hc with rfl | rfl <;> simpa using h

end CochainRetractions

/-! ### 2. Example 4.7(2): Independence Hypergraphs and Constrained Cohomology on `Fin 3` -/

section Example46Part2

/-- Independence hypergraph $\mathcal{L}_1 = \{\{0,1,2\}, \{0,2\}, \{0,1\}, \{0\}\}$ on `Fin 3`
(`main.tex` line 1825). -/
def ex46IndependenceL1 : IndependenceHypergraph (Fin 3) :=
  ⟨{{0, 1, 2}, {0, 2}, {0, 1}, {0}}, by
    rintro σ (rfl | rfl | rfl | rfl) <;> decide, by
    rintro σ τ (rfl | rfl | rfl | rfl) hsub <;> fin_cases τ <;> revert hsub <;> decide⟩

/-- Independence hypergraph $\mathcal{L}_2 = \{\{0,1,2\}, \{0,2\}, \{1,2\}, \{2\}\}$ on `Fin 3`
(`main.tex` line 1826). -/
def ex46IndependenceL2 : IndependenceHypergraph (Fin 3) :=
  ⟨{{0, 1, 2}, {0, 2}, {1, 2}, {2}}, by
    rintro σ (rfl | rfl | rfl | rfl) <;> decide, by
    rintro σ τ (rfl | rfl | rfl | rfl) hsub <;> fin_cases τ <;> revert hsub <;> decide⟩

@[simp] theorem mem_ex46IndependenceL1_iff {σ : Finset (Fin 3)} :
    σ ∈ ex46IndependenceL1 ↔ σ ∈ ({{0, 1, 2}, {0, 2}, {0, 1}, {0}} : Set (Finset (Fin 3))) :=
  Iff.rfl

@[simp] theorem mem_ex46IndependenceL2_iff {σ : Finset (Fin 3)} :
    σ ∈ ex46IndependenceL2 ↔ σ ∈ ({{0, 1, 2}, {0, 2}, {1, 2}, {2}} : Set (Finset (Fin 3))) :=
  Iff.rfl

/-- Intersection $(\mathcal{L}_1 \cap \mathcal{L}_2).\mathrm{faces} = \{\{0,1,2\}, \{0,2\}\}$
(`main.tex` line 1859). -/
theorem ex46IndependenceL1_inf_L2_faces :
    (ex46IndependenceL1 ⊓ ex46IndependenceL2).faces = {{0, 1, 2}, {0, 2}} := by
  ext σ; change σ ∈ ex46IndependenceL1.faces ∩ ex46IndependenceL2.faces ↔ _
  simp only [mem_ex46IndependenceL1_iff, mem_ex46IndependenceL2_iff,
    IndependenceHypergraph.mem_faces, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  fin_cases σ <;> decide

/-- Union $(\mathcal{L}_1 \cup \mathcal{L}_2).\mathrm{faces} =
\{\{0,1,2\}, \{0,1\}, \{0,2\}, \{1,2\}, \{0\}, \{2\}\}$ (`main.tex` line 1871). -/
theorem ex46IndependenceL1_sup_L2_faces :
    (ex46IndependenceL1 ⊔ ex46IndependenceL2).faces =
      {{0, 1, 2}, {0, 1}, {0, 2}, {1, 2}, {0}, {2}} := by
  ext σ; change σ ∈ ex46IndependenceL1.faces ∪ ex46IndependenceL2.faces ↔ _
  simp only [mem_ex46IndependenceL1_iff, mem_ex46IndependenceL2_iff,
    IndependenceHypergraph.mem_faces, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  fin_cases σ <;> decide

/-- Membership characterization for $\mathcal{L}_1 \cap \mathcal{L}_2$ (`main.tex` line 1859). -/
theorem mem_ex46_L_inf_iff {σ : Finset (Fin 3)} :
    σ ∈ ex46IndependenceL1 ⊓ ex46IndependenceL2 ↔
      σ ∈ ({{0, 1, 2}, {0, 2}} : Set (Finset (Fin 3))) := by
  change σ ∈ (ex46IndependenceL1 ⊓ ex46IndependenceL2).faces ↔ _
  rw [ex46IndependenceL1_inf_L2_faces]

/-- Membership characterization for $\mathcal{L}_1 \cup \mathcal{L}_2$ (`main.tex` line 1871). -/
theorem mem_ex46_L_sup_iff {σ : Finset (Fin 3)} :
    σ ∈ ex46IndependenceL1 ⊔ ex46IndependenceL2 ↔
      σ ∈ ({{0, 1, 2}, {0, 1}, {0, 2}, {1, 2}, {0}, {2}} : Set (Finset (Fin 3))) := by
  change σ ∈ (ex46IndependenceL1 ⊔ ex46IndependenceL2).faces ↔ _
  rw [ex46IndependenceL1_sup_L2_faces]

/-- Canonical `n`-hyperedge in `L.toHypergraph` for an independence hypergraph on `Fin 3`. -/
def fin3IndEdge {L : IndependenceHypergraph (Fin 3)} (σ : Finset (Fin 3)) {n : ℕ}
    (hmem : σ ∈ L) (hcard : σ.card = n + 1) : EdgeOfDim L.toHypergraph n :=
  ⟨σ, IndependenceHypergraph.coe_mem_toHypergraph_edgeSet_iff.mpr hmem, hcard⟩

private def iVert {L : IndependenceHypergraph (Fin 3)} (σ : Finset (Fin 3))
    (h : σ ∈ L) (hc : σ.card = 1) : EdgeOfDim L.toHypergraph 0 := fin3IndEdge σ h hc
private def iEdge {L : IndependenceHypergraph (Fin 3)} (σ : Finset (Fin 3))
    (h : σ ∈ L) (hc : σ.card = 2) : EdgeOfDim L.toHypergraph 1 := fin3IndEdge σ h hc
private def iFace {L : IndependenceHypergraph (Fin 3)} (h : ({0, 1, 2} : Finset (Fin 3)) ∈ L) :
    EdgeOfDim L.toHypergraph 2 := fin3IndEdge {0, 1, 2} h (by decide)

private lemma ind_dv_eq {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin 3) (e : EdgeOfDim L.toHypergraph n) (s : EdgeOfDim L.toHypergraph (n + 1))
    (σ : Finset (Fin 3)) (he : e.val = σ) (h : v ∉ σ ∧ insert v σ = s.val)
    (k : ℕ) (hk : (σ.filter (· < v)).card = k) (c : R) (hc : (-1 : R) ^ k = c) (r : R) :
    independenceHyperedgePartialDiff L v n (Finsupp.single e r) = Finsupp.single s (c * r) := by
  rw [independenceHyperedgePartialDiff_single]
  have hv' : v ∉ e.val := he ▸ h.1
  have hfc : ((-1 : R) ^ (e.val.filter (· < v)).card) = c := by rw [he, hk, hc]
  simp only [hv', ↓reduceDIte, hfc, Finsupp.smul_single, smul_eq_mul]
  exact congrArg (fun a ↦ Finsupp.single a (c * r))
    (EdgeOfDim.ext (by rw [val_insertIndependenceEdge, he, h.2]))

private lemma ind_dv_pos {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin 3) (e : EdgeOfDim L.toHypergraph n) (s : EdgeOfDim L.toHypergraph (n + 1))
    (σ : Finset (Fin 3)) (he : e.val = σ)
    (h : v ∉ σ ∧ insert v σ = s.val ∧ ((σ.filter (· < v)).card = 0 ∨
      (σ.filter (· < v)).card = 2)) (r : R) :
    independenceHyperedgePartialDiff L v n (Finsupp.single e r) = Finsupp.single s r := by
  rcases h.2.2 with hk | hk
  · simpa using ind_dv_eq v e s σ he ⟨h.1, h.2.1⟩ 0 hk 1 (pow_zero _) r
  · simpa using ind_dv_eq v e s σ he ⟨h.1, h.2.1⟩ 2 hk 1 (by norm_num) r

private lemma ind_dv_neg {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin 3) (e : EdgeOfDim L.toHypergraph n) (s : EdgeOfDim L.toHypergraph (n + 1))
    (σ : Finset (Fin 3)) (he : e.val = σ)
    (h : v ∉ σ ∧ insert v σ = s.val ∧ (σ.filter (· < v)).card = 1) (r : R) :
    independenceHyperedgePartialDiff L v n (Finsupp.single e r) = -Finsupp.single s r := by
  simpa [Finsupp.single_neg] using ind_dv_eq v e s σ he ⟨h.1, h.2.1⟩ 1 h.2.2 (-1) (pow_one _) r

private lemma ind_dv_zero {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin 3) (e : EdgeOfDim L.toHypergraph n) (σ : Finset (Fin 3)) (he : e.val = σ)
    (hv : v ∈ σ) (r : R) :
    independenceHyperedgePartialDiff L v n (Finsupp.single e r) = 0 := by
  rw [independenceHyperedgePartialDiff_single]; have hv' : v ∈ e.val := he ▸ hv; simp [hv']

private lemma ind_edge1_ne {L : IndependenceHypergraph (Fin 3)} {e₁ e₂ : EdgeOfDim L.toHypergraph 1}
    {σ₁ σ₂ : Finset (Fin 3)} (h1 : e₁.val = σ₁) (h2 : e₂.val = σ₂) (hne : σ₁ ≠ σ₂) :
    e₁ ≠ e₂ := fun h ↦ hne (h1.symm.trans ((congrArg (·.val) h).trans h2))

private lemma fin3_ind_zero_mem_iff {L : IndependenceHypergraph (Fin 3)}
    (e : EdgeOfDim L.toHypergraph 0) : e.val = {0} ∨ e.val = {1} ∨ e.val = {2} := by
  have hc : e.val.card = 1 := e.card_eq
  have h : ∀ s : Finset (Fin 3), s.card = 1 → s = {0} ∨ s = {1} ∨ s = {2} := by decide
  exact h e.val hc

private lemma fin3_ind_one_mem_iff {L : IndependenceHypergraph (Fin 3)}
    (e : EdgeOfDim L.toHypergraph 1) :
    e.val = {0, 1} ∨ e.val = {0, 2} ∨ e.val = {1, 2} := by
  have hc : e.val.card = 2 := e.card_eq
  have h : ∀ s : Finset (Fin 3), s.card = 2 → s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} := by decide
  exact h e.val hc

private lemma fin3_ind_two_uniq {L : IndependenceHypergraph (Fin 3)}
    (f : EdgeOfDim L.toHypergraph 2) (e : EdgeOfDim L.toHypergraph 2) : e = f :=
  EdgeOfDim.ext ((Finset.eq_univ_of_card e.val (by simpa using e.card_eq)).trans
    (Finset.eq_univ_of_card f.val (by simpa using f.card_eq)).symm)

private lemma fin3_ind_three_empty {L : IndependenceHypergraph (Fin 3)} :
    IsEmpty (EdgeOfDim L.toHypergraph 3) :=
  ⟨fun e ↦ by have h := Finset.card_le_univ e.val; rw [e.card_eq] at h; revert h; decide⟩

private lemma ind_dv_diff_0 {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R]
    (v : Fin 3) (x : HyperedgeChain L.toHypergraph R 0) :
    constrainedZeroChainEquiv L.toHypergraph R 1
      (constrainedCochainDiff L (singlePartialExtGen R v) 0 0
        ((constrainedZeroChainEquiv L.toHypergraph R 0).symm x)) =
      independenceHyperedgePartialDiff L v 0 x :=
  constrainedZeroChainEquiv_singlePartialExtGen_cochainDiff L v 0 x

private lemma ind_dv_diff_1 {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R]
    (v : Fin 3) (x : HyperedgeChain L.toHypergraph R 1) :
    constrainedZeroChainEquiv L.toHypergraph R 2
      (constrainedCochainDiff L (singlePartialExtGen R v) 0 1
        ((constrainedZeroChainEquiv L.toHypergraph R 1).symm x)) =
      independenceHyperedgePartialDiff L v 1 x :=
  constrainedZeroChainEquiv_singlePartialExtGen_cochainDiff L v 1 x

private lemma ind_dv_diff_2_zero {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R]
    (v : Fin 3) (x : HyperedgeChain L.toHypergraph R 2) :
    constrainedZeroChainEquiv L.toHypergraph R 3
      (constrainedCochainDiff L (singlePartialExtGen R v) 0 2
        ((constrainedZeroChainEquiv L.toHypergraph R 2).symm x)) = 0 := by
  ext e; exact fin3_ind_three_empty.elim e

private lemma ind_linear_kill {L : IndependenceHypergraph (Fin 3)} {R Z : Type*} [CommRing R]
    [AddCommGroup Z] [Module R Z] (j : Fin 3) (n : ℕ)
    (π : HyperedgeChain L.toHypergraph R (n + 1) →ₗ[R] Z)
    (hk : ∀ e : EdgeOfDim L.toHypergraph n,
      π (independenceHyperedgePartialDiff L j n (Finsupp.single e (1 : R))) = 0)
    (y : HyperedgeChain L.toHypergraph R n) :
    π (constrainedZeroChainEquiv L.toHypergraph R (n + 1)
      (constrainedCochainDiff L (singlePartialExtGen R j) 0 n
        ((constrainedZeroChainEquiv L.toHypergraph R n).symm y))) = 0 := by
  rw [constrainedZeroChainEquiv_singlePartialExtGen_cochainDiff]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | single e r =>
    have hsm : independenceHyperedgePartialDiff L j n (Finsupp.single e r) =
        r • independenceHyperedgePartialDiff L j n (Finsupp.single e (1 : R)) := by
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsm, map_smul, hk e, smul_zero]

private lemma indH0Zero {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R] (j : Fin 3)
    (hker : ∀ x : HyperedgeChain L.toHypergraph R 0,
      independenceHyperedgePartialDiff L j 0 x = 0 → x = 0) :
    Subsingleton (constrainedCohomology L (singlePartialExtGen R j) 0 0 : Type _) :=
  subsingleton_constrainedCohomologyZero L _ fun x hx ↦ hker x (by rwa [ind_dv_diff_0] at hx)

private lemma indH0Empty {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R] (j : Fin 3)
    (hemp : IsEmpty (EdgeOfDim L.toHypergraph 0)) :
    Subsingleton (constrainedCohomology L (singlePartialExtGen R j) 0 0 : Type _) :=
  indH0Zero j fun _ _ ↦ by ext e; exact hemp.elim e

private lemma indH0Kill {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R] (j : Fin 3)
    (v : EdgeOfDim L.toHypergraph 0) (huniq : ∀ a : EdgeOfDim L.toHypergraph 0, a = v)
    (e : EdgeOfDim L.toHypergraph 1) (c : R) (hc : c = 1 ∨ c = -1)
    (hv : ∀ r : R, independenceHyperedgePartialDiff L j 0 (Finsupp.single v r) =
      Finsupp.single e (c * r)) :
    Subsingleton (constrainedCohomology L (singlePartialExtGen R j) 0 0 : Type _) :=
  indH0Zero j fun x hx ↦ by
    have hdec : x = Finsupp.single v (x v) := by ext a; rw [huniq a, Finsupp.single_eq_same]
    have hx' := hx; rw [hdec, hv (x v)] at hx'
    have hxv : x v = 0 := coeff_eq_zero_of_unit_mul hc (by simpa using congrArg (· e) hx')
    conv_lhs => rw [hdec, hxv, Finsupp.single_zero]

private def indH0OneEquiv {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R]
    (j : Fin 3) (v0 : EdgeOfDim L.toHypergraph 0)
    (huniq : ∀ e : EdgeOfDim L.toHypergraph 0, e = v0)
    (hv0 : independenceHyperedgePartialDiff L j 0 (Finsupp.single v0 (1 : R)) = 0) :
    (constrainedCohomology L (singlePartialExtGen R j) 0 0 : Type _) ≃ₗ[R] R :=
  constrainedCohomologyZeroEquiv L (singlePartialExtGen R j) (Finsupp.lsingle v0)
    (Finsupp.lapply v0) (fun _ ↦ by simp)
    (fun z ↦ by
      rw [ind_dv_diff_0, Finsupp.lsingle_apply,
        show Finsupp.single v0 z = z • Finsupp.single v0 (1 : R) by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, hv0, smul_zero])
    fun x _ ↦ by ext e; rw [huniq e]; simp

private lemma indH2Zero {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R] (j : Fin 3)
    (f : EdgeOfDim L.toHypergraph 2) (e : EdgeOfDim L.toHypergraph 1) (c : R) (hc : c = 1 ∨ c = -1)
    (he : independenceHyperedgePartialDiff L j 1 (Finsupp.single e (1 : R)) =
      Finsupp.single f (c * 1)) :
    Subsingleton (constrainedCohomology L (singlePartialExtGen R j) 0 2 : Type _) :=
  subsingleton_constrainedCohomologySucc L (singlePartialExtGen R j) 1 fun x _ ↦ by
    obtain ⟨s, hs⟩ := unit_smul_single f c (x f) hc
    refine ⟨s • Finsupp.single e 1, ?_⟩
    rw [ind_dv_diff_1, map_smul, he, hs]
    ext a; rw [fin3_ind_two_uniq f a, Finsupp.single_eq_same]

private def indH2Equiv {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R] (j : Fin 3)
    (f : EdgeOfDim L.toHypergraph 2)
    (hk : ∀ e : EdgeOfDim L.toHypergraph 1,
      independenceHyperedgePartialDiff L j 1 (Finsupp.single e (1 : R)) = 0) :
    (constrainedCohomology L (singlePartialExtGen R j) 0 2 : Type _) ≃ₗ[R] R :=
  constrainedCohomologySuccEquiv L (singlePartialExtGen R j) 1 (Finsupp.lsingle f)
    (Finsupp.lapply (R := R) (M := R) f) (fun _ ↦ by simp) (fun _ ↦ ind_dv_diff_2_zero j _)
    (ind_linear_kill j 1 (Finsupp.lapply (R := R) (M := R) f) fun e ↦ by
      simp only [Finsupp.lapply_apply]; rw [hk e, Finsupp.zero_apply])
    fun x _ ↦ ⟨0, by
      simp only [map_zero, Finsupp.lsingle_apply, Finsupp.lapply_apply]
      have hx : x = Finsupp.single f (x f) := by
        ext a; rw [fin3_ind_two_uniq f a, Finsupp.single_eq_same]
      conv_rhs => lhs; rw [hx]
      rw [sub_self]⟩

private lemma indH1Zero_kill_2 {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R]
    (j : Fin 3) (e1 e2 : EdgeOfDim L.toHypergraph 1) (hne : e1 ≠ e2)
    (hmem : ∀ a : EdgeOfDim L.toHypergraph 1, a = e1 ∨ a = e2) (f : EdgeOfDim L.toHypergraph 2)
    (v : EdgeOfDim L.toHypergraph 0) (c1 c2 : R) (hc1 : c1 = 1 ∨ c1 = -1)
    (hc2 : c2 = 1 ∨ c2 = -1)
    (hd1 : independenceHyperedgePartialDiff L j 1 (Finsupp.single e1 (1 : R)) = 0)
    (hd2 : ∀ r : R, independenceHyperedgePartialDiff L j 1 (Finsupp.single e2 r) =
      Finsupp.single f (c2 * r))
    (hv : ∀ r : R, independenceHyperedgePartialDiff L j 0 (Finsupp.single v r) =
      Finsupp.single e1 (c1 * r)) :
    Subsingleton (constrainedCohomology L (singlePartialExtGen R j) 0 1 : Type _) :=
  subsingleton_constrainedCohomologySucc L (singlePartialExtGen R j) 0 fun x hx ↦ by
    have hx' : independenceHyperedgePartialDiff L j 1 x = 0 := by rwa [ind_dv_diff_1] at hx
    have hdec : x = Finsupp.single e1 (x e1) + Finsupp.single e2 (x e2) := by
      ext a; rcases hmem a with rfl | rfl <;>
        simp [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm]
    have hd1r : independenceHyperedgePartialDiff L j 1 (Finsupp.single e1 (x e1)) = 0 := by
      rw [show Finsupp.single e1 (x e1) = (x e1) • Finsupp.single e1 (1 : R) by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, hd1, smul_zero]
    have hxd := hx'; rw [hdec, map_add, hd1r, zero_add, hd2 (x e2)] at hxd
    have hx2 : x e2 = 0 := coeff_eq_zero_of_unit_mul hc2 (by simpa using congrArg (· f) hxd)
    obtain ⟨s1, hs1⟩ := unit_smul_single e1 c1 (x e1) hc1
    have hx0 : x = Finsupp.single e1 (x e1) := by
      conv_lhs => rw [hdec, hx2, Finsupp.single_zero, add_zero]
    refine ⟨s1 • Finsupp.single v 1, ?_⟩
    rw [ind_dv_diff_0, map_smul, hv 1, hs1]; exact hx0.symm

private def indH1OneEquiv {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R] (j : Fin 3)
    (e0 : EdgeOfDim L.toHypergraph 1)
    (hd : independenceHyperedgePartialDiff L j 1 (Finsupp.single e0 (1 : R)) = 0)
    (hker : ∀ x : HyperedgeChain L.toHypergraph R 1,
      independenceHyperedgePartialDiff L j 1 x = 0 → x = Finsupp.single e0 (x e0))
    (hkill : ∀ v : EdgeOfDim L.toHypergraph 0,
      (independenceHyperedgePartialDiff L j 0 (Finsupp.single v (1 : R))) e0 = 0) :
    (constrainedCohomology L (singlePartialExtGen R j) 0 1 : Type _) ≃ₗ[R] R :=
  constrainedCohomologySuccEquiv L (singlePartialExtGen R j) 0 (Finsupp.lsingle e0)
    (Finsupp.lapply (R := R) (M := R) e0) (fun _ ↦ by simp)
    (fun z ↦ by
      rw [ind_dv_diff_1, Finsupp.lsingle_apply,
        show Finsupp.single e0 z = z • Finsupp.single e0 (1 : R) by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, hd, smul_zero])
    (ind_linear_kill j 0 (Finsupp.lapply (R := R) (M := R) e0) fun v ↦ by
      simp only [Finsupp.lapply_apply]; exact hkill v)
    fun x hx ↦ ⟨0, by
      simp only [map_zero, Finsupp.lsingle_apply, Finsupp.lapply_apply]
      rw [← hker x (by rwa [ind_dv_diff_1] at hx), sub_self]⟩

private def indH1TwoEquiv {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R] (j : Fin 3)
    (e1 e2 : EdgeOfDim L.toHypergraph 1) (hne : e1 ≠ e2)
    (hmem : ∀ a : EdgeOfDim L.toHypergraph 1, a = e1 ∨ a = e2)
    (hd1 : independenceHyperedgePartialDiff L j 1 (Finsupp.single e1 (1 : R)) = 0)
    (hd2 : independenceHyperedgePartialDiff L j 1 (Finsupp.single e2 (1 : R)) = 0)
    (hkill : ∀ v : EdgeOfDim L.toHypergraph 0,
      independenceHyperedgePartialDiff L j 0 (Finsupp.single v (1 : R)) = 0) :
    (constrainedCohomology L (singlePartialExtGen R j) 0 1 : Type _) ≃ₗ[R] R × R := by
  let jMap : R × R →ₗ[R] HyperedgeChain L.toHypergraph R 1 :=
    (Finsupp.lsingle e1).comp (LinearMap.fst R R R) +
      (Finsupp.lsingle e2).comp (LinearMap.snd R R R)
  let piMap : HyperedgeChain L.toHypergraph R 1 →ₗ[R] R × R :=
    (Finsupp.lapply e1).prod (Finsupp.lapply e2)
  refine constrainedCohomologySuccEquiv L (singlePartialExtGen R j) 0 jMap piMap
    (fun z ↦ by ext <;> simp [jMap, piMap, Finsupp.single_eq_of_ne hne,
      Finsupp.single_eq_of_ne hne.symm])
    (fun z ↦ by
      rw [ind_dv_diff_1]
      have hj : jMap z = z.1 • Finsupp.single e1 (1 : R) + z.2 • Finsupp.single e2 (1 : R) := by
        simp [jMap, Finsupp.smul_single]
      rw [hj, map_add, map_smul, map_smul, hd1, hd2, smul_zero, smul_zero, add_zero])
    (ind_linear_kill j 0 piMap fun v ↦ by rw [hkill v, map_zero])
    fun x _ ↦ ⟨0, by
      simp only [map_zero]
      have hx : jMap (piMap x) = x := by
        ext a; rcases hmem a with rfl | rfl <;>
          simp [jMap, piMap, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm]
      rw [hx, sub_self]⟩

private def indH1OneOfThreeEquiv {L : IndependenceHypergraph (Fin 3)} {R : Type*} [CommRing R]
    (j : Fin 3) (e0 e1 e2 : EdgeOfDim L.toHypergraph 1) (f : EdgeOfDim L.toHypergraph 2)
    (hne01 : e0 ≠ e1)
    (hdecomp : ∀ x : HyperedgeChain L.toHypergraph R 1,
      x = Finsupp.single e0 (x e0) + Finsupp.single e1 (x e1) + Finsupp.single e2 (x e2))
    (hd0 : independenceHyperedgePartialDiff L j 1 (Finsupp.single e0 (1 : R)) = 0)
    (hd1 : independenceHyperedgePartialDiff L j 1 (Finsupp.single e1 (1 : R)) = 0)
    (hd2 : independenceHyperedgePartialDiff L j 1 (Finsupp.single e2 (1 : R)) =
      Finsupp.single f (1 * 1))
    (v0 : EdgeOfDim L.toHypergraph 0) (c1 : R) (hc1 : c1 = 1 ∨ c1 = -1)
    (hv0 : independenceHyperedgePartialDiff L j 0 (Finsupp.single v0 (1 : R)) =
      Finsupp.single e1 (c1 * 1))
    (hkill : ∀ v : EdgeOfDim L.toHypergraph 0,
      (independenceHyperedgePartialDiff L j 0 (Finsupp.single v (1 : R))) e0 = 0) :
    (constrainedCohomology L (singlePartialExtGen R j) 0 1 : Type _) ≃ₗ[R] R :=
  constrainedCohomologySuccEquiv L (singlePartialExtGen R j) 0 (Finsupp.lsingle e0)
    (Finsupp.lapply (R := R) (M := R) e0) (fun _ ↦ by simp)
    (fun z ↦ by
      rw [ind_dv_diff_1, Finsupp.lsingle_apply,
        show Finsupp.single e0 z = z • Finsupp.single e0 (1 : R) by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, hd0, smul_zero])
    (ind_linear_kill j 0 (Finsupp.lapply (R := R) (M := R) e0) fun v ↦ by
      simp only [Finsupp.lapply_apply]; exact hkill v)
    fun x hx ↦ by
      have hx' : independenceHyperedgePartialDiff L j 1 x = 0 := by rwa [ind_dv_diff_1] at hx
      have hdz : ∀ e r, independenceHyperedgePartialDiff L j 1 (Finsupp.single e (1 : R)) = 0 →
          independenceHyperedgePartialDiff L j 1 (Finsupp.single e r) = 0 := fun e r h ↦ by
        rw [show Finsupp.single e r = r • Finsupp.single e (1 : R) by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, h, smul_zero]
      have h2r : independenceHyperedgePartialDiff L j 1 (Finsupp.single e2 (x e2)) =
          Finsupp.single f (x e2) := by
        rw [show Finsupp.single e2 (x e2) = (x e2) • Finsupp.single e2 (1 : R) by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, hd2, one_mul,
          Finsupp.smul_single, smul_eq_mul, mul_one]
      have hx'' := hx'
      rw [hdecomp x, map_add, map_add, hdz e0 (x e0) hd0, hdz e1 (x e1) hd1, h2r, zero_add,
        zero_add] at hx''
      have hx2 : x e2 = 0 := by simpa using congrArg (· f) hx''
      obtain ⟨s1, hs1⟩ := unit_smul_single e1 c1 (x e1) hc1
      refine ⟨s1 • Finsupp.single v0 1, ?_⟩
      rw [ind_dv_diff_0, map_smul, hv0, hs1, Finsupp.lsingle_apply, Finsupp.lapply_apply]
      ext a; rw [hdecomp x, hx2, Finsupp.single_zero, add_zero]
      simp [Finsupp.single_eq_of_ne hne01, Finsupp.single_eq_of_ne hne01.symm]

/-- $dv_0 \{0\} = 0$ on $\mathcal{L}_1 \cup \mathcal{L}_2$ (`main.tex` line 1830). -/
theorem ex46_dv_0_j0 {R : Type*} [CommRing R] (r : R) :
    independenceHyperedgePartialDiff (ex46IndependenceL1 ⊔ ex46IndependenceL2) 0 0
      (Finsupp.single (fin3IndEdge {0} (by simp) (by simp)) r) = 0 :=
  ind_dv_zero 0 _ {0} rfl (by decide) r

/-- $dv_0 \{2\} = \{0, 2\}$ on $\mathcal{L}_1 \cup \mathcal{L}_2$ (`main.tex` line 1830). -/
theorem ex46_dv_2_j0 {R : Type*} [CommRing R] (r : R) :
    independenceHyperedgePartialDiff (ex46IndependenceL1 ⊔ ex46IndependenceL2) 0 0
      (Finsupp.single (fin3IndEdge {2} (by simp) (by simp)) r) =
      Finsupp.single (fin3IndEdge {0, 2} (by simp) (by decide)) r :=
  ind_dv_pos 0 _ _ {2} rfl (by decide) r

/-- $dv_1 \{0\} = -\{0, 1\}$ on $\mathcal{L}_1 \cup \mathcal{L}_2$ (`main.tex` line 1830). -/
theorem ex46_dv_0_j1 {R : Type*} [CommRing R] (r : R) :
    independenceHyperedgePartialDiff (ex46IndependenceL1 ⊔ ex46IndependenceL2) 1 0
      (Finsupp.single (fin3IndEdge {0} (by simp) (by simp)) r) =
      -Finsupp.single (fin3IndEdge {0, 1} (by simp) (by decide)) r :=
  ind_dv_neg 1 _ _ {0} rfl (by decide) r

/-- $dv_1 \{2\} = \{1, 2\}$ on $\mathcal{L}_1 \cup \mathcal{L}_2$ (`main.tex` line 1831). -/
theorem ex46_dv_2_j1 {R : Type*} [CommRing R] (r : R) :
    independenceHyperedgePartialDiff (ex46IndependenceL1 ⊔ ex46IndependenceL2) 1 0
      (Finsupp.single (fin3IndEdge {2} (by simp) (by simp)) r) =
      Finsupp.single (fin3IndEdge {1, 2} (by simp) (by decide)) r :=
  ind_dv_pos 1 _ _ {2} rfl (by decide) r

/-- $dv_2 \{0\} = -\{0, 2\}$ on $\mathcal{L}_1 \cup \mathcal{L}_2$ (`main.tex` line 1831). -/
theorem ex46_dv_0_j2 {R : Type*} [CommRing R] (r : R) :
    independenceHyperedgePartialDiff (ex46IndependenceL1 ⊔ ex46IndependenceL2) 2 0
      (Finsupp.single (fin3IndEdge {0} (by simp) (by simp)) r) =
      -Finsupp.single (fin3IndEdge {0, 2} (by simp) (by decide)) r :=
  ind_dv_neg 2 _ _ {0} rfl (by decide) r

/-- $dv_2 \{2\} = 0$ on $\mathcal{L}_1 \cup \mathcal{L}_2$ (`main.tex` line 1831). -/
theorem ex46_dv_2_j2 {R : Type*} [CommRing R] (r : R) :
    independenceHyperedgePartialDiff (ex46IndependenceL1 ⊔ ex46IndependenceL2) 2 0
      (Finsupp.single (fin3IndEdge {2} (by simp) (by simp)) r) = 0 :=
  ind_dv_zero 2 _ {2} rfl (by decide) r

/-- $dv_0 \{1, 2\} = \{0, 1, 2\}$ on $\mathcal{L}_1 \cup \mathcal{L}_2$ (`main.tex` line 1833). -/
theorem ex46_dv_12_j0 {R : Type*} [CommRing R] (r : R) :
    independenceHyperedgePartialDiff (ex46IndependenceL1 ⊔ ex46IndependenceL2) 0 1
      (Finsupp.single (fin3IndEdge {1, 2} (by simp) (by decide)) r) =
      Finsupp.single (fin3IndEdge {0, 1, 2} (by simp) (by decide)) r :=
  ind_dv_pos 0 _ _ {1, 2} rfl (by decide) r

/-- $dv_1 \{0, 2\} = -\{0, 1, 2\}$ on $\mathcal{L}_1 \cup \mathcal{L}_2$ (`main.tex` line 1833). -/
theorem ex46_dv_02_j1 {R : Type*} [CommRing R] (r : R) :
    independenceHyperedgePartialDiff (ex46IndependenceL1 ⊔ ex46IndependenceL2) 1 1
      (Finsupp.single (fin3IndEdge {0, 2} (by simp) (by decide)) r) =
      -Finsupp.single (fin3IndEdge {0, 1, 2} (by simp) (by decide)) r :=
  ind_dv_neg 1 _ _ {0, 2} rfl (by decide) r

/-- $dv_2 \{0, 1\} = \{0, 1, 2\}$ on $\mathcal{L}_1 \cup \mathcal{L}_2$ (`main.tex` line 1833). -/
theorem ex46_dv_01_j2 {R : Type*} [CommRing R] (r : R) :
    independenceHyperedgePartialDiff (ex46IndependenceL1 ⊔ ex46IndependenceL2) 2 1
      (Finsupp.single (fin3IndEdge {0, 1} (by simp) (by decide)) r) =
      Finsupp.single (fin3IndEdge {0, 1, 2} (by simp) (by decide)) r :=
  ind_dv_pos 2 _ _ {0, 1} rfl (by decide) r

private lemma ind_edge_not_mem {L : IndependenceHypergraph (Fin 3)} {n : ℕ}
    (e : EdgeOfDim L.toHypergraph n) {σ : Finset (Fin 3)} (hnot : σ ∉ L) (he : e.val = σ) :
    False :=
  hnot (he ▸ IndependenceHypergraph.coe_mem_toHypergraph_edgeSet_iff.mp e.mem_edgeSet)

private lemma not_mem_ex46L1 {σ : Finset (Fin 3)}
    (h : σ ∉ ({{0, 1, 2}, {0, 2}, {0, 1}, {0}} : Set (Finset (Fin 3)))) :
    σ ∉ ex46IndependenceL1 := fun hm ↦ h (mem_ex46IndependenceL1_iff.mp hm)

private lemma not_mem_ex46L2 {σ : Finset (Fin 3)}
    (h : σ ∉ ({{0, 1, 2}, {0, 2}, {1, 2}, {2}} : Set (Finset (Fin 3)))) :
    σ ∉ ex46IndependenceL2 := fun hm ↦ h (mem_ex46IndependenceL2_iff.mp hm)

private lemma not_mem_ex46L_inf {σ : Finset (Fin 3)}
    (h : σ ∉ ({{0, 1, 2}, {0, 2}} : Set (Finset (Fin 3)))) :
    σ ∉ ex46IndependenceL1 ⊓ ex46IndependenceL2 := fun hm ↦ h (mem_ex46_L_inf_iff.mp hm)

private lemma l1_v_uniq (e : EdgeOfDim ex46IndependenceL1.toHypergraph 0) :
    e = iVert {0} (by simp) (by simp) := by
  rcases fin3_ind_zero_mem_iff e with h | h | h
  · exact EdgeOfDim.ext h
  · exact (ind_edge_not_mem e (not_mem_ex46L1 (by decide)) h).elim
  · exact (ind_edge_not_mem e (not_mem_ex46L1 (by decide)) h).elim

private lemma l2_v_uniq (e : EdgeOfDim ex46IndependenceL2.toHypergraph 0) :
    e = iVert {2} (by simp) (by simp) := by
  rcases fin3_ind_zero_mem_iff e with h | h | h
  · exact (ind_edge_not_mem e (not_mem_ex46L2 (by decide)) h).elim
  · exact (ind_edge_not_mem e (not_mem_ex46L2 (by decide)) h).elim
  · exact EdgeOfDim.ext h

private lemma l1_e_cases (e : EdgeOfDim ex46IndependenceL1.toHypergraph 1) :
    e = iEdge {0, 2} (by simp) (by decide) ∨ e = iEdge {0, 1} (by simp) (by decide) := by
  rcases fin3_ind_one_mem_iff e with h | h | h
  · exact .inr (EdgeOfDim.ext h)
  · exact .inl (EdgeOfDim.ext h)
  · exact (ind_edge_not_mem e (not_mem_ex46L1 (by decide)) h).elim

private lemma l2_e_cases (e : EdgeOfDim ex46IndependenceL2.toHypergraph 1) :
    e = iEdge {0, 2} (by simp) (by decide) ∨ e = iEdge {1, 2} (by simp) (by decide) := by
  rcases fin3_ind_one_mem_iff e with h | h | h
  · exact (ind_edge_not_mem e (not_mem_ex46L2 (by decide)) h).elim
  · exact .inl (EdgeOfDim.ext h)
  · exact .inr (EdgeOfDim.ext h)

private lemma linf_e_uniq (e : EdgeOfDim (ex46IndependenceL1 ⊓ ex46IndependenceL2).toHypergraph 1) :
    e = iEdge {0, 2} (by simp) (by decide) := by
  rcases fin3_ind_one_mem_iff e with h | h | h
  · exact (ind_edge_not_mem e (not_mem_ex46L_inf (by decide)) h).elim
  · exact EdgeOfDim.ext h
  · exact (ind_edge_not_mem e (not_mem_ex46L_inf (by decide)) h).elim

private lemma lsup_v_cases
    (e : EdgeOfDim (ex46IndependenceL1 ⊔ ex46IndependenceL2).toHypergraph 0) :
    e = iVert {0} (by simp) (by simp) ∨ e = iVert {2} (by simp) (by simp) := by
  rcases fin3_ind_zero_mem_iff e with h | h | h
  · exact .inl (EdgeOfDim.ext h)
  · exact (ind_edge_not_mem e (fun hm ↦ by
      have hm' := mem_ex46_L_sup_iff.mp hm; revert hm'; decide) h).elim
  · exact .inr (EdgeOfDim.ext h)

private lemma lsup_e_decomp {R : Type*} [CommRing R]
    (e0 e1 e2 : EdgeOfDim (ex46IndependenceL1 ⊔ ex46IndependenceL2).toHypergraph 1)
    (h0 : e0.val = {0, 1}) (h1 : e1.val = {0, 2}) (h2 : e2.val = {1, 2})
    (x : HyperedgeChain (ex46IndependenceL1 ⊔ ex46IndependenceL2).toHypergraph R 1) :
    x = Finsupp.single e0 (x e0) + Finsupp.single e1 (x e1) + Finsupp.single e2 (x e2) := by
  have n01 := ind_edge1_ne h0 h1 (by decide)
  have n02 := ind_edge1_ne h0 h2 (by decide)
  have n12 := ind_edge1_ne h1 h2 (by decide)
  ext a; rcases fin3_ind_one_mem_iff a with ha | ha | ha
  · rw [show a = e0 from EdgeOfDim.ext (ha.trans h0.symm)]
    simp [Finsupp.single_eq_of_ne n01, Finsupp.single_eq_of_ne n02]
  · rw [show a = e1 from EdgeOfDim.ext (ha.trans h1.symm)]
    simp [Finsupp.single_eq_of_ne n01.symm, Finsupp.single_eq_of_ne n12]
  · rw [show a = e2 from EdgeOfDim.ext (ha.trans h2.symm)]
    simp [Finsupp.single_eq_of_ne n02.symm, Finsupp.single_eq_of_ne n12.symm]

/-- $H^0(\mathcal{L}_1, dv_0) \simeq_R R$ (`main.tex` line 1837). -/
def ex46_L1_H0_j0 {R : Type*} [CommRing R] :
    (constrainedCohomology ex46IndependenceL1 (singlePartialExtGen R 0) 0 0 : Type _) ≃ₗ[R] R :=
  indH0OneEquiv 0 _ l1_v_uniq (ind_dv_zero 0 _ {0} rfl (by decide) 1)

/-- $H^0(\mathcal{L}_1, dv_1) = 0$ (`main.tex` line 1838). -/
theorem ex46_L1_H0_j1 {R : Type*} [CommRing R] :
    Subsingleton
      (constrainedCohomology ex46IndependenceL1 (singlePartialExtGen R 1) 0 0 : Type _) :=
  indH0Kill 1 _ l1_v_uniq _ (-1) (.inr rfl)
    (ind_dv_eq 1 _ (iEdge {0, 1} (by simp) (by decide)) {0} rfl (by decide) 1 (by decide) (-1)
      (pow_one _))

/-- $H^0(\mathcal{L}_1, dv_2) = 0$ (`main.tex` line 1838). -/
theorem ex46_L1_H0_j2 {R : Type*} [CommRing R] :
    Subsingleton
      (constrainedCohomology ex46IndependenceL1 (singlePartialExtGen R 2) 0 0 : Type _) :=
  indH0Kill 2 _ l1_v_uniq _ (-1) (.inr rfl)
    (ind_dv_eq 2 _ (iEdge {0, 2} (by simp) (by decide)) {0} rfl (by decide) 1 (by decide) (-1)
      (pow_one _))

/-- $H^0(\mathcal{L}_2, dv_0) = 0$ (`main.tex` line 1840). -/
theorem ex46_L2_H0_j0 {R : Type*} [CommRing R] :
    Subsingleton
      (constrainedCohomology ex46IndependenceL2 (singlePartialExtGen R 0) 0 0 : Type _) :=
  indH0Kill 0 _ l2_v_uniq _ 1 (.inl rfl)
    (ind_dv_eq 0 _ (iEdge {0, 2} (by simp) (by decide)) {2} rfl (by decide) 0 (by decide) 1
      (pow_zero _))

/-- $H^0(\mathcal{L}_2, dv_1) = 0$ (`main.tex` line 1840). -/
theorem ex46_L2_H0_j1 {R : Type*} [CommRing R] :
    Subsingleton
      (constrainedCohomology ex46IndependenceL2 (singlePartialExtGen R 1) 0 0 : Type _) :=
  indH0Kill 1 _ l2_v_uniq _ 1 (.inl rfl)
    (ind_dv_eq 1 _ (iEdge {1, 2} (by simp) (by decide)) {2} rfl (by decide) 0 (by decide) 1
      (pow_zero _))

/-- $H^0(\mathcal{L}_2, dv_2) \simeq_R R$ (`main.tex` line 1839). -/
def ex46_L2_H0_j2 {R : Type*} [CommRing R] :
    (constrainedCohomology ex46IndependenceL2 (singlePartialExtGen R 2) 0 0 : Type _) ≃ₗ[R] R :=
  indH0OneEquiv 2 _ l2_v_uniq (ind_dv_zero 2 _ {2} rfl (by decide) 1)

/-- $H^1(\mathcal{L}_1, dv_0) \simeq_R R^{\oplus 2}$ (`main.tex` line 1843). -/
def ex46_L1_H1_j0 {R : Type*} [CommRing R] :
    (constrainedCohomology ex46IndependenceL1 (singlePartialExtGen R 0) 0 1 : Type _) ≃ₗ[R] R × R :=
  indH1TwoEquiv 0 _ _ (ind_edge1_ne rfl rfl (by decide)) l1_e_cases
    (ind_dv_zero 0 _ {0, 2} rfl (by decide) 1) (ind_dv_zero 0 _ {0, 1} rfl (by decide) 1)
    fun v ↦ by rw [l1_v_uniq v]; exact ind_dv_zero 0 _ {0} rfl (by decide) 1

/-- $H^1(\mathcal{L}_1, dv_1) = 0$ (`main.tex` line 1844). -/
theorem ex46_L1_H1_j1 {R : Type*} [CommRing R] :
    Subsingleton
      (constrainedCohomology ex46IndependenceL1 (singlePartialExtGen R 1) 0 1 : Type _) :=
  indH1Zero_kill_2 1 _ _ (ind_edge1_ne rfl rfl (by decide)) (fun a ↦ (l1_e_cases a).symm)
    (iFace (by simp)) (iVert {0} (by simp) (by simp)) (-1) (-1) (.inr rfl) (.inr rfl)
    (ind_dv_zero 1 _ {0, 1} rfl (by decide) 1)
    (ind_dv_eq 1 _ (iFace (by simp)) {0, 2} rfl (by decide) 1 (by decide) (-1) (pow_one _))
    (ind_dv_eq 1 (iVert {0} (by simp) (by simp)) (iEdge {0, 1} (by simp) (by decide)) {0} rfl
      (by decide) 1 (by decide) (-1) (pow_one _))

/-- $H^1(\mathcal{L}_1, dv_2) = 0$ (`main.tex` line 1845). -/
theorem ex46_L1_H1_j2 {R : Type*} [CommRing R] :
    Subsingleton
      (constrainedCohomology ex46IndependenceL1 (singlePartialExtGen R 2) 0 1 : Type _) :=
  indH1Zero_kill_2 2 _ _ (ind_edge1_ne rfl rfl (by decide)) l1_e_cases (iFace (by simp))
    (iVert {0} (by simp) (by simp)) (-1) 1 (.inr rfl) (.inl rfl)
    (ind_dv_zero 2 _ {0, 2} rfl (by decide) 1)
    (ind_dv_eq 2 _ (iFace (by simp)) {0, 1} rfl (by decide) 2 (by decide) 1 (by norm_num))
    (ind_dv_eq 2 (iVert {0} (by simp) (by simp)) (iEdge {0, 2} (by simp) (by decide)) {0} rfl
      (by decide) 1 (by decide) (-1) (pow_one _))

/-- $H^1(\mathcal{L}_2, dv_2) \simeq_R R^{\oplus 2}$ (`main.tex` line 1846). -/
def ex46_L2_H1_j2 {R : Type*} [CommRing R] :
    (constrainedCohomology ex46IndependenceL2 (singlePartialExtGen R 2) 0 1 : Type _) ≃ₗ[R] R × R :=
  indH1TwoEquiv 2 _ _ (ind_edge1_ne rfl rfl (by decide)) l2_e_cases
    (ind_dv_zero 2 _ {0, 2} rfl (by decide) 1) (ind_dv_zero 2 _ {1, 2} rfl (by decide) 1)
    fun v ↦ by rw [l2_v_uniq v]; exact ind_dv_zero 2 _ {2} rfl (by decide) 1

/-- $H^1(\mathcal{L}_2, dv_0) = 0$ (`main.tex` line 1847). -/
theorem ex46_L2_H1_j0 {R : Type*} [CommRing R] :
    Subsingleton
      (constrainedCohomology ex46IndependenceL2 (singlePartialExtGen R 0) 0 1 : Type _) :=
  indH1Zero_kill_2 0 _ _ (ind_edge1_ne rfl rfl (by decide)) l2_e_cases (iFace (by simp))
    (iVert {2} (by simp) (by simp)) 1 1 (.inl rfl) (.inl rfl)
    (ind_dv_zero 0 _ {0, 2} rfl (by decide) 1)
    (ind_dv_eq 0 _ (iFace (by simp)) {1, 2} rfl (by decide) 0 (by decide) 1 (pow_zero _))
    (ind_dv_eq 0 (iVert {2} (by simp) (by simp)) (iEdge {0, 2} (by simp) (by decide)) {2} rfl
      (by decide) 0 (by decide) 1 (pow_zero _))

/-- $H^1(\mathcal{L}_2, dv_1) = 0$ (`main.tex` line 1848). -/
theorem ex46_L2_H1_j1 {R : Type*} [CommRing R] :
    Subsingleton
      (constrainedCohomology ex46IndependenceL2 (singlePartialExtGen R 1) 0 1 : Type _) :=
  indH1Zero_kill_2 1 _ _ (ind_edge1_ne rfl rfl (by decide)) (fun a ↦ (l2_e_cases a).symm)
    (iFace (by simp)) (iVert {2} (by simp) (by simp)) 1 (-1) (.inl rfl) (.inr rfl)
    (ind_dv_zero 1 _ {1, 2} rfl (by decide) 1)
    (ind_dv_eq 1 _ (iFace (by simp)) {0, 2} rfl (by decide) 1 (by decide) (-1) (pow_one _))
    (ind_dv_eq 1 (iVert {2} (by simp) (by simp)) (iEdge {1, 2} (by simp) (by decide)) {2} rfl
      (by decide) 0 (by decide) 1 (pow_zero _))

/-- $H^2(\mathcal{L}_1, dv_0) \simeq_R R$ (`main.tex` line 1852). -/
def ex46_L1_H2_j0 {R : Type*} [CommRing R] :
    (constrainedCohomology ex46IndependenceL1 (singlePartialExtGen R 0) 0 2 : Type _) ≃ₗ[R] R :=
  indH2Equiv 0 (iFace (by simp)) fun e ↦ by
    rcases l1_e_cases e with rfl | rfl
    · exact ind_dv_zero 0 _ {0, 2} rfl (by decide) 1
    · exact ind_dv_zero 0 _ {0, 1} rfl (by decide) 1

/-- $H^2(\mathcal{L}_1, dv_1) = 0$ (`main.tex` line 1853). -/
theorem ex46_L1_H2_j1 {R : Type*} [CommRing R] :
    Subsingleton
      (constrainedCohomology ex46IndependenceL1 (singlePartialExtGen R 1) 0 2 : Type _) :=
  indH2Zero 1 (iFace (by simp)) (iEdge {0, 2} (by simp) (by decide)) (-1) (.inr rfl)
    (ind_dv_eq 1 (iEdge {0, 2} (by simp) (by decide)) (iFace (by simp)) {0, 2} rfl (by decide) 1
      (by decide) (-1) (pow_one _) 1)

/-- $H^2(\mathcal{L}_1, dv_2) = 0$ (`main.tex` line 1853). -/
theorem ex46_L1_H2_j2 {R : Type*} [CommRing R] :
    Subsingleton
      (constrainedCohomology ex46IndependenceL1 (singlePartialExtGen R 2) 0 2 : Type _) :=
  indH2Zero 2 (iFace (by simp)) (iEdge {0, 1} (by simp) (by decide)) 1 (.inl rfl)
    (ind_dv_eq 2 (iEdge {0, 1} (by simp) (by decide)) (iFace (by simp)) {0, 1} rfl (by decide) 2
      (by decide) 1 (by norm_num) 1)

/-- $H^2(\mathcal{L}_2, dv_2) \simeq_R R$ (`main.tex` line 1854). -/
def ex46_L2_H2_j2 {R : Type*} [CommRing R] :
    (constrainedCohomology ex46IndependenceL2 (singlePartialExtGen R 2) 0 2 : Type _) ≃ₗ[R] R :=
  indH2Equiv 2 (iFace (by simp)) fun e ↦ by
    rcases l2_e_cases e with rfl | rfl
    · exact ind_dv_zero 2 _ {0, 2} rfl (by decide) 1
    · exact ind_dv_zero 2 _ {1, 2} rfl (by decide) 1

/-- $H^2(\mathcal{L}_2, dv_0) = 0$ (`main.tex` line 1855). -/
theorem ex46_L2_H2_j0 {R : Type*} [CommRing R] :
    Subsingleton
      (constrainedCohomology ex46IndependenceL2 (singlePartialExtGen R 0) 0 2 : Type _) :=
  indH2Zero 0 (iFace (by simp)) (iEdge {1, 2} (by simp) (by decide)) 1 (.inl rfl)
    (ind_dv_eq 0 (iEdge {1, 2} (by simp) (by decide)) (iFace (by simp)) {1, 2} rfl (by decide) 0
      (by decide) 1 (pow_zero _) 1)

/-- $H^2(\mathcal{L}_2, dv_1) = 0$ (`main.tex` line 1855). -/
theorem ex46_L2_H2_j1 {R : Type*} [CommRing R] :
    Subsingleton
      (constrainedCohomology ex46IndependenceL2 (singlePartialExtGen R 1) 0 2 : Type _) :=
  indH2Zero 1 (iFace (by simp)) (iEdge {0, 2} (by simp) (by decide)) (-1) (.inr rfl)
    (ind_dv_eq 1 (iEdge {0, 2} (by simp) (by decide)) (iFace (by simp)) {0, 2} rfl (by decide) 1
      (by decide) (-1) (pow_one _) 1)

private lemma linf_v_empty :
    IsEmpty (EdgeOfDim (ex46IndependenceL1 ⊓ ex46IndependenceL2).toHypergraph 0) := ⟨fun e ↦ by
  rcases fin3_ind_zero_mem_iff e with h | h | h <;>
    exact ind_edge_not_mem e (not_mem_ex46L_inf (by decide)) h⟩

/-- $H^0(\mathcal{L}_1 \cap \mathcal{L}_2, dv_0) = 0$ (`main.tex` line 1863). -/
theorem ex46_L1_inf_L2_H0_j0 {R : Type*} [CommRing R] :
    Subsingleton (constrainedCohomology (ex46IndependenceL1 ⊓ ex46IndependenceL2)
      (singlePartialExtGen R 0) 0 0 : Type _) := indH0Empty 0 linf_v_empty

/-- $H^0(\mathcal{L}_1 \cap \mathcal{L}_2, dv_1) = 0$ (`main.tex` line 1863). -/
theorem ex46_L1_inf_L2_H0_j1 {R : Type*} [CommRing R] :
    Subsingleton (constrainedCohomology (ex46IndependenceL1 ⊓ ex46IndependenceL2)
      (singlePartialExtGen R 1) 0 0 : Type _) := indH0Empty 1 linf_v_empty

/-- $H^0(\mathcal{L}_1 \cap \mathcal{L}_2, dv_2) = 0$ (`main.tex` line 1863). -/
theorem ex46_L1_inf_L2_H0_j2 {R : Type*} [CommRing R] :
    Subsingleton (constrainedCohomology (ex46IndependenceL1 ⊓ ex46IndependenceL2)
      (singlePartialExtGen R 2) 0 0 : Type _) := indH0Empty 2 linf_v_empty

/-- $H^1(\mathcal{L}_1 \cap \mathcal{L}_2, dv_0) \simeq_R R$ (`main.tex` line 1864). -/
def ex46_L1_inf_L2_H1_j0 {R : Type*} [CommRing R] :
    (constrainedCohomology (ex46IndependenceL1 ⊓ ex46IndependenceL2)
      (singlePartialExtGen R 0) 0 1 : Type _) ≃ₗ[R] R :=
  indH1OneEquiv 0 _ (ind_dv_zero 0 _ {0, 2} rfl (by decide) 1)
    (fun x _ ↦ by ext a; rw [linf_e_uniq a, Finsupp.single_eq_same]) fun v ↦ linf_v_empty.elim v

/-- $H^1(\mathcal{L}_1 \cap \mathcal{L}_2, dv_1) = 0$ (`main.tex` line 1865). -/
theorem ex46_L1_inf_L2_H1_j1 {R : Type*} [CommRing R] :
    Subsingleton (constrainedCohomology (ex46IndependenceL1 ⊓ ex46IndependenceL2)
      (singlePartialExtGen R 1) 0 1 : Type _) :=
  subsingleton_constrainedCohomologySucc _ _ 0 fun x hx ↦ by
    have hx' : independenceHyperedgePartialDiff (ex46IndependenceL1 ⊓ ex46IndependenceL2) 1 1 x =
        0 := by rwa [ind_dv_diff_1] at hx
    have hdec : x = Finsupp.single (iEdge {0, 2} (by simp) (by decide))
        (x (iEdge {0, 2} (by simp) (by decide))) := by
      ext a; rw [linf_e_uniq a, Finsupp.single_eq_same]
    have hxd := hx'
    rw [hdec, ind_dv_eq 1 _ (iFace (by simp)) {0, 2} rfl (by decide) 1 (by decide) (-1)
      (pow_one _)] at hxd
    have h0 : (-1 : R) * x (iEdge {0, 2} (by simp) (by decide)) = 0 := by
      have hc := congrArg (· (iFace (by simp))) hxd
      simpa using neg_eq_zero.mp (by simpa using hc)
    refine ⟨0, ?_⟩
    simp only [map_zero]
    rw [hdec, coeff_eq_zero_of_unit_mul (.inr rfl) h0, Finsupp.single_zero]

/-- $H^1(\mathcal{L}_1 \cap \mathcal{L}_2, dv_2) \simeq_R R$ (`main.tex` line 1864). -/
def ex46_L1_inf_L2_H1_j2 {R : Type*} [CommRing R] :
    (constrainedCohomology (ex46IndependenceL1 ⊓ ex46IndependenceL2)
      (singlePartialExtGen R 2) 0 1 : Type _) ≃ₗ[R] R :=
  indH1OneEquiv 2 _ (ind_dv_zero 2 _ {0, 2} rfl (by decide) 1)
    (fun x _ ↦ by ext a; rw [linf_e_uniq a, Finsupp.single_eq_same]) fun v ↦ linf_v_empty.elim v

/-- $H^2(\mathcal{L}_1 \cap \mathcal{L}_2, dv_0) \simeq_R R$ (`main.tex` line 1867). -/
def ex46_L1_inf_L2_H2_j0 {R : Type*} [CommRing R] :
    (constrainedCohomology (ex46IndependenceL1 ⊓ ex46IndependenceL2)
      (singlePartialExtGen R 0) 0 2 : Type _) ≃ₗ[R] R :=
  indH2Equiv 0 (iFace (by simp)) fun e ↦ by
    rw [linf_e_uniq e]; exact ind_dv_zero 0 _ {0, 2} rfl (by decide) 1

/-- $H^2(\mathcal{L}_1 \cap \mathcal{L}_2, dv_1) = 0$ (`main.tex` line 1866). -/
theorem ex46_L1_inf_L2_H2_j1 {R : Type*} [CommRing R] :
    Subsingleton (constrainedCohomology (ex46IndependenceL1 ⊓ ex46IndependenceL2)
      (singlePartialExtGen R 1) 0 2 : Type _) :=
  indH2Zero 1 (iFace (by simp)) (iEdge {0, 2} (by simp) (by decide)) (-1) (.inr rfl)
    (ind_dv_eq 1 (iEdge {0, 2} (by simp) (by decide)) (iFace (by simp)) {0, 2} rfl (by decide) 1
      (by decide) (-1) (pow_one _) 1)

/-- $H^2(\mathcal{L}_1 \cap \mathcal{L}_2, dv_2) \simeq_R R$ (`main.tex` line 1867). -/
def ex46_L1_inf_L2_H2_j2 {R : Type*} [CommRing R] :
    (constrainedCohomology (ex46IndependenceL1 ⊓ ex46IndependenceL2)
      (singlePartialExtGen R 2) 0 2 : Type _) ≃ₗ[R] R :=
  indH2Equiv 2 (iFace (by simp)) fun e ↦ by
    rw [linf_e_uniq e]; exact ind_dv_zero 2 _ {0, 2} rfl (by decide) 1

private lemma lsup_v_decomp {R : Type*} [CommRing R]
    (x : HyperedgeChain (ex46IndependenceL1 ⊔ ex46IndependenceL2).toHypergraph R 0) :
    x = Finsupp.single (iVert {0} (by simp) (by simp))
          (x (iVert {0} (by simp) (by simp))) +
        Finsupp.single (iVert {2} (by simp) (by simp))
          (x (iVert {2} (by simp) (by simp))) := by
  have n02 : iVert (L := ex46IndependenceL1 ⊔ ex46IndependenceL2) {0} (by simp) (by simp) ≠
      iVert {2} (by simp) (by simp) := fun h ↦ by have hv := congrArg (·.val) h; revert hv; decide
  ext a; rcases lsup_v_cases a with rfl | rfl <;>
    simp [Finsupp.single_eq_of_ne n02, Finsupp.single_eq_of_ne n02.symm]

private def lsupH0OneEquiv {R : Type*} [CommRing R] (j : Fin 3)
    (v0 v1 : EdgeOfDim (ex46IndependenceL1 ⊔ ex46IndependenceL2).toHypergraph 0)
    (hdec : ∀ x : HyperedgeChain _ R 0, x = Finsupp.single v0 (x v0) +
      Finsupp.single v1 (x v1))
    (e : EdgeOfDim (ex46IndependenceL1 ⊔ ex46IndependenceL2).toHypergraph 1)
    (c : R) (hc : c = 1 ∨ c = -1)
    (hd0 : ∀ r : R, independenceHyperedgePartialDiff _ j 0 (Finsupp.single v0 r) = 0)
    (hd1 : ∀ r : R, independenceHyperedgePartialDiff _ j 0 (Finsupp.single v1 r) =
      Finsupp.single e (c * r)) :
    (constrainedCohomology (ex46IndependenceL1 ⊔ ex46IndependenceL2)
      (singlePartialExtGen R j) 0 0 : Type _) ≃ₗ[R] R :=
  constrainedCohomologyZeroEquiv _ (singlePartialExtGen R j) (Finsupp.lsingle v0)
    (Finsupp.lapply (R := R) (M := R) v0) (fun _ ↦ by simp)
    (fun z ↦ by rw [ind_dv_diff_0, Finsupp.lsingle_apply]; exact hd0 z)
    fun x hx ↦ by
      rw [ind_dv_diff_0] at hx
      have hx' := hx; rw [hdec x, map_add, hd0 (x v0), zero_add, hd1 (x v1)] at hx'
      have hx1 : x v1 = 0 := coeff_eq_zero_of_unit_mul hc (by simpa using congrArg (· e) hx')
      have hv0 := hdec x; rw [hx1, Finsupp.single_zero, add_zero] at hv0
      simpa only [Finsupp.lsingle_apply, Finsupp.lapply_apply] using hv0

/-- $H^0(\mathcal{L}_1 \cup \mathcal{L}_2, dv_0) \simeq_R R$ (`main.tex` line 1875). -/
def ex46_L1_sup_L2_H0_j0 {R : Type*} [CommRing R] :
    (constrainedCohomology (ex46IndependenceL1 ⊔ ex46IndependenceL2)
      (singlePartialExtGen R 0) 0 0 : Type _) ≃ₗ[R] R :=
  lsupH0OneEquiv 0 _ _ lsup_v_decomp (iEdge {0, 2} (by simp) (by decide)) 1 (.inl rfl)
    (ind_dv_zero 0 _ {0} rfl (by decide))
    (ind_dv_eq 0 _ (iEdge {0, 2} (by simp) (by decide)) {2} rfl (by decide) 0 (by decide) 1
      (pow_zero _))

/-- $H^0(\mathcal{L}_1 \cup \mathcal{L}_2, dv_1) = 0$ (`main.tex` line 1876). -/
theorem ex46_L1_sup_L2_H0_j1 {R : Type*} [CommRing R] :
    Subsingleton (constrainedCohomology (ex46IndependenceL1 ⊔ ex46IndependenceL2)
      (singlePartialExtGen R 1) 0 0 : Type _) :=
  indH0Zero 1 fun x hx ↦ by
    let v0 := iVert (L := ex46IndependenceL1 ⊔ ex46IndependenceL2) {0} (by simp) (by simp)
    let v2 := iVert (L := ex46IndependenceL1 ⊔ ex46IndependenceL2) {2} (by simp) (by simp)
    let e01 := iEdge (L := ex46IndependenceL1 ⊔ ex46IndependenceL2) {0, 1} (by simp) (by decide)
    let e12 := iEdge (L := ex46IndependenceL1 ⊔ ex46IndependenceL2) {1, 2} (by simp) (by decide)
    have hx' := hx
    rw [lsup_v_decomp x, map_add,
      ind_dv_eq 1 v0 e01 {0} rfl (by decide) 1 (by decide) (-1 : R) (pow_one _),
      ind_dv_eq 1 v2 e12 {2} rfl (by decide) 0 (by decide) (1 : R) (pow_zero _)] at hx'
    have n0112 : e01 ≠ e12 := ind_edge1_ne rfl rfl (by decide)
    have hx0 : x v0 = 0 := by
      have h := congrArg (· e01) hx'
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne n0112,
        add_zero, Finsupp.zero_apply] at h
      exact coeff_eq_zero_of_unit_mul (.inr rfl) h
    have hx2 : x v2 = 0 := by
      have h := congrArg (· e12) hx'
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne n0112.symm, Finsupp.single_eq_same,
        zero_add, Finsupp.zero_apply] at h
      exact coeff_eq_zero_of_unit_mul (.inl rfl) h
    rw [lsup_v_decomp x, hx0, hx2, Finsupp.single_zero, Finsupp.single_zero, add_zero]

/-- $H^0(\mathcal{L}_1 \cup \mathcal{L}_2, dv_2) \simeq_R R$ (`main.tex` line 1877). -/
def ex46_L1_sup_L2_H0_j2 {R : Type*} [CommRing R] :
    (constrainedCohomology (ex46IndependenceL1 ⊔ ex46IndependenceL2)
      (singlePartialExtGen R 2) 0 0 : Type _) ≃ₗ[R] R :=
  lsupH0OneEquiv 2 _ _ (fun y ↦ (lsup_v_decomp y).trans (add_comm _ _))
    (iEdge {0, 2} (by simp) (by decide)) (-1) (.inr rfl) (ind_dv_zero 2 _ {2} rfl (by decide))
    (ind_dv_eq 2 _ (iEdge {0, 2} (by simp) (by decide)) {0} rfl (by decide) 1 (by decide) (-1)
      (pow_one _))

/-- $H^1(\mathcal{L}_1 \cup \mathcal{L}_2, dv_0) \simeq_R R$ (`main.tex` line 1880). -/
def ex46_L1_sup_L2_H1_j0 {R : Type*} [CommRing R] :
    (constrainedCohomology (ex46IndependenceL1 ⊔ ex46IndependenceL2)
      (singlePartialExtGen R 0) 0 1 : Type _) ≃ₗ[R] R :=
  indH1OneOfThreeEquiv 0 (iEdge {0, 1} (by simp) (by decide))
    (iEdge {0, 2} (by simp) (by decide)) (iEdge {1, 2} (by simp) (by decide)) (iFace (by simp))
    (ind_edge1_ne rfl rfl (by decide)) (lsup_e_decomp _ _ _ rfl rfl rfl)
    (ind_dv_zero 0 _ {0, 1} rfl (by decide) 1) (ind_dv_zero 0 _ {0, 2} rfl (by decide) 1)
    (ind_dv_eq 0 _ (iFace (by simp)) {1, 2} rfl (by decide) 0 (by decide) 1 (pow_zero _) 1)
    (iVert {2} (by simp) (by simp)) 1 (.inl rfl)
    (ind_dv_eq 0 (iVert {2} (by simp) (by simp)) (iEdge {0, 2} (by simp) (by decide)) {2} rfl
      (by decide) 0 (by decide) 1 (pow_zero _) 1)
    fun v ↦ by
      rcases lsup_v_cases v with rfl | rfl
      · rw [ind_dv_zero 0 _ {0} rfl (by decide)]; simp
      · rw [ind_dv_eq 0 (iVert {2} (by simp) (by simp)) (iEdge {0, 2} (by simp) (by decide))
          {2} rfl (by decide) 0 (by decide) (1 : R) (pow_zero _) 1]
        exact Finsupp.single_eq_of_ne (ind_edge1_ne rfl rfl (by decide))

/-- $H^1(\mathcal{L}_1 \cup \mathcal{L}_2, dv_1) = 0$ (`main.tex` line 1881). -/
theorem ex46_L1_sup_L2_H1_j1 {R : Type*} [CommRing R] :
    Subsingleton (constrainedCohomology (ex46IndependenceL1 ⊔ ex46IndependenceL2)
      (singlePartialExtGen R 1) 0 1 : Type _) :=
  subsingleton_constrainedCohomologySucc _ _ 0 fun x hx ↦ by
    let e01 := iEdge (L := ex46IndependenceL1 ⊔ ex46IndependenceL2) {0, 1} (by simp) (by decide)
    let e02 := iEdge (L := ex46IndependenceL1 ⊔ ex46IndependenceL2) {0, 2} (by simp) (by decide)
    let e12 := iEdge (L := ex46IndependenceL1 ⊔ ex46IndependenceL2) {1, 2} (by simp) (by decide)
    have hx' : independenceHyperedgePartialDiff (ex46IndependenceL1 ⊔ ex46IndependenceL2) 1 1 x =
        0 := by rwa [ind_dv_diff_1] at hx
    have hdec := lsup_e_decomp e01 e02 e12 rfl rfl rfl x
    have hxd := hx'
    rw [hdec, map_add, map_add, ind_dv_zero 1 e01 {0, 1} rfl (by decide),
      ind_dv_zero 1 e12 {1, 2} rfl (by decide), zero_add, add_zero,
      ind_dv_eq 1 e02 (iFace (by simp)) {0, 2} rfl (by decide) 1 (by decide) (-1) (pow_one _)]
      at hxd
    have hx02 : x e02 = 0 := by
      have h := congrArg (· (iFace (by simp))) hxd
      rw [Finsupp.single_eq_same, Finsupp.zero_apply] at h
      exact coeff_eq_zero_of_unit_mul (.inr rfl) h
    have h02 : x = Finsupp.single e01 (x e01) + Finsupp.single e12 (x e12) := by
      conv_lhs => rw [hdec, hx02, Finsupp.single_zero, add_zero]
    refine ⟨-(x e01) • Finsupp.single (iVert {0} (by simp) (by simp)) 1 +
        x e12 • Finsupp.single (iVert {2} (by simp) (by simp)) 1, ?_⟩
    rw [ind_dv_diff_0, map_add, map_smul, map_smul,
      ind_dv_eq 1 _ e01 {0} rfl (by decide) 1 (by decide) (-1 : R) (pow_one _),
      ind_dv_eq 1 _ e12 {2} rfl (by decide) 0 (by decide) (1 : R) (pow_zero _)]
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one, mul_neg, neg_neg]
    exact h02.symm

/-- $H^1(\mathcal{L}_1 \cup \mathcal{L}_2, dv_2) \simeq_R R$ (`main.tex` line 1882). -/
def ex46_L1_sup_L2_H1_j2 {R : Type*} [CommRing R] :
    (constrainedCohomology (ex46IndependenceL1 ⊔ ex46IndependenceL2)
      (singlePartialExtGen R 2) 0 1 : Type _) ≃ₗ[R] R :=
  indH1OneOfThreeEquiv 2 (iEdge {1, 2} (by simp) (by decide))
    (iEdge {0, 2} (by simp) (by decide)) (iEdge {0, 1} (by simp) (by decide)) (iFace (by simp))
    (ind_edge1_ne rfl rfl (by decide))
    (fun y ↦ by
      have hy := lsup_e_decomp (iEdge {0, 1} (by simp) (by decide))
        (iEdge {0, 2} (by simp) (by decide)) (iEdge {1, 2} (by simp) (by decide)) rfl rfl rfl y
      conv_lhs => rw [hy]
      abel)
    (ind_dv_zero 2 _ {1, 2} rfl (by decide) 1) (ind_dv_zero 2 _ {0, 2} rfl (by decide) 1)
    (ind_dv_eq 2 _ (iFace (by simp)) {0, 1} rfl (by decide) 2 (by decide) 1 (by norm_num) 1)
    (iVert {0} (by simp) (by simp)) (-1) (.inr rfl)
    (ind_dv_eq 2 (iVert {0} (by simp) (by simp)) (iEdge {0, 2} (by simp) (by decide)) {0} rfl
      (by decide) 1 (by decide) (-1) (pow_one _) 1)
    fun v ↦ by
      rcases lsup_v_cases v with rfl | rfl
      · rw [ind_dv_eq 2 (iVert {0} (by simp) (by simp)) (iEdge {0, 2} (by simp) (by decide))
          {0} rfl (by decide) 1 (by decide) (-1 : R) (pow_one _) 1]
        exact Finsupp.single_eq_of_ne (ind_edge1_ne rfl rfl (by decide))
      · rw [ind_dv_zero 2 _ {2} rfl (by decide)]; simp

/-- $H^2(\mathcal{L}_1 \cup \mathcal{L}_2, dv_0) = 0$ (`main.tex` line 1885). -/
theorem ex46_L1_sup_L2_H2_j0 {R : Type*} [CommRing R] :
    Subsingleton (constrainedCohomology (ex46IndependenceL1 ⊔ ex46IndependenceL2)
      (singlePartialExtGen R 0) 0 2 : Type _) :=
  indH2Zero 0 (iFace (by simp)) (iEdge {1, 2} (by simp) (by decide)) 1 (.inl rfl)
    (ind_dv_eq 0 (iEdge {1, 2} (by simp) (by decide)) (iFace (by simp)) {1, 2} rfl (by decide) 0
      (by decide) 1 (pow_zero _) 1)

/-- $H^2(\mathcal{L}_1 \cup \mathcal{L}_2, dv_1) = 0$ (`main.tex` line 1885). -/
theorem ex46_L1_sup_L2_H2_j1 {R : Type*} [CommRing R] :
    Subsingleton (constrainedCohomology (ex46IndependenceL1 ⊔ ex46IndependenceL2)
      (singlePartialExtGen R 1) 0 2 : Type _) :=
  indH2Zero 1 (iFace (by simp)) (iEdge {0, 2} (by simp) (by decide)) (-1) (.inr rfl)
    (ind_dv_eq 1 (iEdge {0, 2} (by simp) (by decide)) (iFace (by simp)) {0, 2} rfl (by decide) 1
      (by decide) (-1) (pow_one _) 1)

/-- $H^2(\mathcal{L}_1 \cup \mathcal{L}_2, dv_2) = 0$ (`main.tex` line 1885). -/
theorem ex46_L1_sup_L2_H2_j2 {R : Type*} [CommRing R] :
    Subsingleton (constrainedCohomology (ex46IndependenceL1 ⊔ ex46IndependenceL2)
      (singlePartialExtGen R 2) 0 2 : Type _) :=
  indH2Zero 2 (iFace (by simp)) (iEdge {0, 1} (by simp) (by decide)) 1 (.inl rfl)
    (ind_dv_eq 2 (iEdge {0, 1} (by simp) (by decide)) (iFace (by simp)) {0, 1} rfl (by decide) 2
      (by decide) 1 (by norm_num) 1)

end Example46Part2

end

end Papers.arxiv_2310_13449

end
