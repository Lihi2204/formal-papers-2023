module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.FreeCosets

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linear Combinations Within a Right $\mathfrak{S}_{k,k}$-Coset

Linear combinations of tensor flattenings within a single right $\mathfrak{S}_{k,k}$-coset and
the exact $\mathfrak{S}_k$-freeness characterization of Lemma `\label{lem:free-with-coeff-SN}`
(`\eqref{ConditionLinearComb}`).

## Main declarations

- `limitLinearComb`, `finiteLinearComb`: limiting and finite-$N$ linear combinations within a
  right $\mathfrak{S}_{k,k}$-coset.
- `isSkCentered_limitLinearComb`, `isSkCircular_limitLinearComb`: centering and
  $\mathfrak{S}_k$-circularity of linear combinations.
- `convergesInSkDist_finiteLinearComb`, `convergesInStarDist_finiteLinearComb`: finite-$N$
  convergence in $\mathfrak{S}_k^*$ and scalar $*$-distribution.
- `condExp_limitLinearComb_mul_incl_mul_star`, `condExp_limitLinearComb_star_mul_incl_mul`,
  `condExp_limitLinearComb_same_bool_eq_zero`, `condExp_limitLinearComb_off_diag_eq_zero`:
  exact $\mathfrak{S}_k$-covariance formulas.
- `isSkFree_linearComb_of_forall`, `isSkFree_pair_linearComb_iff`: general and pairwise
  $\mathfrak{S}_k$-freeness criteria (`\label{lem:free-with-coeff-SN}`, item 1).

## Source correspondence

Formalizes the definitions, $\mathfrak{S}_k$-circularity, convergence, and $\mathfrak{S}_k$-freeness
characterization of Lemma `\label{lem:free-with-coeff-SN}` (`\eqref{ConditionLinearComb}`) of
`arXiv:2307.11439v1`. The scalar-circularity counterexample and two-sided shift repairs appear in
`Papers.arxiv_2307_11439.FreeLinearCombRepairs`.

## Formalization Notes

See `Papers.arxiv_2307_11439.FreeLinearCombRepairs` for the standard-Lean-axioms refutation of
the scalar circularity claim in `\label{lem:free-with-coeff-SN}` without right-shift vanishing.
-/

public section

open Filter Finset MeasureTheory TauCeti
open scoped ComplexConjugate Matrix Topology SkGroupAlgStar

namespace Papers.arxiv_2307_11439

local notation3 "SkAlg " k:arg => MonoidAlgebra ℂ (Equiv.Perm (Fin k))

section LinearCombinations

/-- Limiting linear combination of flattenings within the right $\mathfrak{S}_{k,k}$-coset of
$\sigma$: $\sum_{\eta_1, \eta_2 \in \mathfrak{S}_k} a(\eta_1, \eta_2)\,
m_{(\eta_1 \sqcup \eta_2)\sigma}$. -/
noncomputable def limitLinearComb (k : ℕ) (σ : Equiv.Perm (Fin (2 * k)))
    (a : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ) : LimitAlg k :=
  ∑ η₁ : Equiv.Perm (Fin k), ∑ η₂ : Equiv.Perm (Fin k),
    a (η₁, η₂) • limitGen k (permGluing η₁ η₂ * σ)

theorem limitLinearComb_def (k : ℕ) (σ : Equiv.Perm (Fin (2 * k)))
    (a : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ) :
    limitLinearComb k σ a =
      ∑ η₁ : Equiv.Perm (Fin k), ∑ η₂ : Equiv.Perm (Fin k),
        a (η₁, η₂) • limitGen k (permGluing η₁ η₂ * σ) := by
  rw [limitLinearComb]

/-- Finite-$N$ linear combination of flattenings within the right $\mathfrak{S}_{k,k}$-coset of
$\sigma$: $\sum_{\eta_1, \eta_2 \in \mathfrak{S}_k} a(\eta_1, \eta_2)\,
M_{N, (\eta_1 \sqcup \eta_2)\sigma}$. -/
noncomputable def finiteLinearComb {N k : ℕ} (M : (Fin (2 * k) → Fin N) → ℂ)
    (σ : Equiv.Perm (Fin (2 * k))) (a : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ) :
    Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ :=
  ∑ η₁ : Equiv.Perm (Fin k), ∑ η₂ : Equiv.Perm (Fin k),
    a (η₁, η₂) • flattening M (permGluing η₁ η₂ * σ)

theorem finiteLinearComb_def {N k : ℕ} (M : (Fin (2 * k) → Fin N) → ℂ)
    (σ : Equiv.Perm (Fin (2 * k))) (a : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ) :
    finiteLinearComb M σ a =
      ∑ η₁ : Equiv.Perm (Fin k), ∑ η₂ : Equiv.Perm (Fin k),
        a (η₁, η₂) • flattening M (permGluing η₁ η₂ * σ) := by
  rw [finiteLinearComb]

private noncomputable def cosetCoeff {k : ℕ} (σ : Equiv.Perm (Fin (2 * k)))
    (a : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ)
    (τ : Equiv.Perm (Fin (2 * k))) : ℂ :=
  by classical
     exact ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
       if permGluing p.1 p.2 * σ = τ then a p else 0

private lemma limitLinearComb_eq_sum_perm {k : ℕ} (σ : Equiv.Perm (Fin (2 * k)))
    (a : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ) :
    limitLinearComb k σ a =
      ∑ τ : Equiv.Perm (Fin (2 * k)), cosetCoeff σ a τ • limitGen k τ := by
  classical
  have hsum : (∑ η₁, ∑ η₂, a (η₁, η₂) • limitGen k (permGluing η₁ η₂ * σ)) =
      ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        a p • limitGen k (permGluing p.1 p.2 * σ) :=
    (Fintype.sum_prod_type (fun p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) ↦
      a p • limitGen k (permGluing p.1 p.2 * σ))).symm
  rw [limitLinearComb_def, hsum]
  simp_rw [cosetCoeff, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ by simp

private lemma isSkCentered_fintype_sum {k : ℕ} {A J I : Type*} [Ring A] [Algebra ℂ A]
    [StarRing A] [StarModule ℂ A] [Fintype J] {S : SkProbSpace k A} {m : J → A}
    (hcent : IsSkCentered S m) (coeff : I → J → ℂ) :
    IsSkCentered S (fun i ↦ ∑ j : J, coeff i j • m j) := by
  rw [isSkCentered_iff] at hcent ⊢
  intro i
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hcent j, smul_zero]

private lemma isSkCircular_fintype_sum {k : ℕ} {A J I : Type*} [Ring A] [Algebra ℂ A]
    [StarRing A] [StarModule ℂ A] [Fintype J] {S : SkProbSpace k A} {m : J → A}
    (hcirc : IsSkCircular S m) (coeff : I → J → ℂ) :
    IsSkCircular S (fun i ↦ ∑ j : J, coeff i j • m j) := by
  rw [isSkCircular_iff] at hcirc ⊢
  intro L hL x b
  let t : I → A := fun i ↦ ∑ j : J, coeff i j • m j
  let cStar : Bool → ℂ → ℂ := fun ε z ↦ if ε then star z else z
  have hslot (ℓ : Fin L) :
      StarPolynomial.withStar t (x ℓ) * S.incl (b ℓ) =
        ∑ j : J, cStar (x ℓ).2 (coeff (x ℓ).1 j) •
          (StarPolynomial.withStar m (j, (x ℓ).2) * S.incl (b ℓ)) := by
    cases hε : (x ℓ).2
    · rw [show x ℓ = ((x ℓ).1, false) from Prod.ext rfl hε, StarPolynomial.withStar_mk_false]
      simp [t, cStar, Finset.sum_mul]
    · rw [show x ℓ = ((x ℓ).1, true) from Prod.ext rfl hε, StarPolynomial.withStar_mk_true]
      simp [t, cStar, star_sum, star_smul, Finset.sum_mul]
  have hind : ∀ r : ℕ, r ≤ L → ∀ g : Fin L → A,
      (∀ ℓ : Fin L, ℓ.val < r → g ℓ = StarPolynomial.withStar t (x ℓ) * S.incl (b ℓ)) →
      (∀ ℓ : Fin L, r ≤ ℓ.val → ∃ j : J,
        g ℓ = StarPolynomial.withStar m (j, (x ℓ).2) * S.incl (b ℓ)) →
      opValCumulant S L g = 0 := by
    intro r
    induction r with
    | zero =>
      intro _ g _ hm
      choose j hj using fun ℓ ↦ hm ℓ (Nat.zero_le _)
      have hge : g = fun ℓ ↦ StarPolynomial.withStar m (j ℓ, (x ℓ).2) * S.incl (b ℓ) :=
        funext hj
      rw [hge]
      exact hcirc L hL (fun ℓ ↦ (j ℓ, (x ℓ).2)) b
    | succ r ih =>
      intro hr g hlt hge
      let p : Fin L := ⟨r, hr⟩
      have hgp : g p = ∑ j : J, cStar (x p).2 (coeff (x p).1 j) •
          (StarPolynomial.withStar m (j, (x p).2) * S.incl (b p)) := by
        rw [hlt p (by simp [p]), hslot p]
      have hupd : g = Function.update g p (∑ j : J, cStar (x p).2 (coeff (x p).1 j) •
          (StarPolynomial.withStar m (j, (x p).2) * S.incl (b p))) := by
        rw [← hgp, Function.update_eq_self]
      rw [hupd]
      classical
      have hsum : ∀ (s : Finset J) (w : J → A),
          opValCumulant S L (Function.update g p (∑ j ∈ s, w j)) =
            ∑ j ∈ s, opValCumulant S L (Function.update g p (w j)) := by
        intro s w
        induction s using Finset.induction_on with
        | empty =>
          simpa using opValCumulant_update_smul S g p 0 0
        | @insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, opValCumulant_update_add, ihs]
      rw [hsum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [opValCumulant_update_smul, ih (by omega) _ (fun ℓ hℓ ↦ ?_) (fun ℓ hℓ ↦ ?_), smul_zero]
      · have hne : ℓ ≠ p := Fin.ne_of_val_ne (by simp [p]; omega)
        rw [Function.update_of_ne hne]
        exact hlt ℓ (by omega)
      · by_cases hlp : ℓ = p
        · subst hlp; exact ⟨j, Function.update_self _ _ _⟩
        · have : ℓ.val ≠ r := Fin.val_ne_of_ne hlp
          rw [Function.update_of_ne hlp]
          exact hge ℓ (by omega)
  exact hind L le_rfl (fun ℓ ↦ StarPolynomial.withStar t (x ℓ) * S.incl (b ℓ))
    (fun _ _ ↦ rfl) (fun ℓ hℓ ↦ absurd hℓ (not_le_of_gt ℓ.isLt))

/-- Any family of linear combinations `limitLinearComb k (σ i) (a i)` is $\mathfrak{S}_k$-centered
in `limitSkProbSpace`. -/
theorem isSkCentered_limitLinearComb
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') {I : Type*}
    (σ : I → Equiv.Perm (Fin (2 * k)))
    (a : I → Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ) :
    IsSkCentered (limitSkProbSpace hk hM) (fun i ↦ limitLinearComb k (σ i) (a i)) := by
  simp_rw [limitLinearComb_eq_sum_perm]
  exact isSkCentered_fintype_sum (isSkCentered_limitGen hk hM) (fun i τ ↦ cosetCoeff (σ i) (a i) τ)

/-- Any family of linear combinations `limitLinearComb k (σ i) (a i)` is $\mathfrak{S}_k$-circular
in `limitSkProbSpace`. -/
theorem isSkCircular_limitLinearComb
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') {I : Type*}
    (σ : I → Equiv.Perm (Fin (2 * k)))
    (a : I → Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ) :
    IsSkCircular (limitSkProbSpace hk hM) (fun i ↦ limitLinearComb k (σ i) (a i)) := by
  simp_rw [limitLinearComb_eq_sum_perm]
  exact isSkCircular_fintype_sum (isSkCircular_limitGen hk hM) (fun i τ ↦ cosetCoeff (σ i) (a i) τ)

section
open scoped LimitWordStar

private lemma convergesInSkDist_limitMk_evalTensor
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {k : ℕ} (hk : 1 ≤ k) {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') {I : Type*} (x : I → FreeWordAlg k)
    (T : ∀ N, Ω N → I → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) (m : I → LimitAlg k)
    (hT : ∀ N ω i, evalTensor N (M N ω) (x i) = T N ω i)
    (hm : ∀ i, limitMk k (x i) = m i) :
    ConvergesInSkDist μ T (limitSkProbSpace hk hM) m := by
  rw [convergesInSkDist_iff]
  intro L _ j ε η τ
  let W : FreeWordAlg k := (List.ofFn fun ℓ : Fin L ↦
    (if ε ℓ then star (x (j ℓ)) else x (j ℓ)) *
      MonoidAlgebra.single (FreeMonoid.of (Sum.inr (η ℓ))) 1).prod
  have hfin : ∀ N ω, evalTensor N (M N ω) W = (List.ofFn fun ℓ : Fin L ↦
      (if ε ℓ then (T N ω (j ℓ))ᴴ else T N ω (j ℓ)) * permMatrix N k (η ℓ)).prod :=
    fun N ω ↦ by
      simp only [W, map_list_prod, List.map_ofFn]
      congr 1; apply List.ext_getElem (by simp)
      intro r hr _; simp only [List.length_ofFn] at hr
      simp only [List.getElem_ofFn, Function.comp_apply, map_mul, evalTensor_single_inr]
      congr 1
      cases hε : ε ⟨r, hr⟩
      · simp [hT]
      · change evalTensor N (M N ω) (star (x (j ⟨r, hr⟩))) = (T N ω (j ⟨r, hr⟩))ᴴ
        rw [map_star, hT, Matrix.star_eq_conjTranspose]
  have halg : limitMk k W = (List.ofFn fun ℓ : Fin L ↦
      StarPolynomial.withStar m (j ℓ, ε ℓ) *
        (limitSkProbSpace hk hM).incl (groupAlgBasis k (η ℓ))).prod := by
    simp only [W, map_list_prod, List.map_ofFn, limitSkProbSpace_incl]
    congr 1; apply List.ext_getElem (by simp)
    intro r hr _; simp only [List.length_ofFn] at hr
    simp only [List.getElem_ofFn, Function.comp_apply, map_mul, limitIncl_groupAlgBasis]
    congr 1
    cases hε : ε ⟨r, hr⟩
    · simp [hm, StarPolynomial.withStar_mk_false]
    · change limitMk k (star (x (j ⟨r, hr⟩))) = StarPolynomial.withStar m (j ⟨r, hr⟩, true)
      rw [map_star, hm, StarPolynomial.withStar_mk_true]
  have hlim := tendsto_condExpCoeff_limitCondExp hk hM W τ
  rw [halg] at hlim; simp_rw [hfin] at hlim
  simpa only [limitSkProbSpace_condExp] using hlim

end

/-- Finite-$N$ linear combinations `finiteLinearComb` converge in $\mathfrak{S}_k^*$-distribution
to `limitLinearComb`. -/
theorem convergesInSkDist_finiteLinearComb
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') {I : Type*}
    (σ : I → Equiv.Perm (Fin (2 * k)))
    (a : I → Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ) :
    ConvergesInSkDist μ (fun N ω i ↦ finiteLinearComb (M N ω) (σ i) (a i))
      (limitSkProbSpace hk hM) (fun i ↦ limitLinearComb k (σ i) (a i)) :=
  convergesInSkDist_limitMk_evalTensor hk hM
    (fun i ↦ ∑ η₁ : Equiv.Perm (Fin k), ∑ η₂ : Equiv.Perm (Fin k),
      a i (η₁, η₂) •
        MonoidAlgebra.single (FreeMonoid.of (Sum.inl (permGluing η₁ η₂ * σ i, false))) 1)
    (fun N ω i ↦ finiteLinearComb (M N ω) (σ i) (a i))
    (fun i ↦ limitLinearComb k (σ i) (a i))
    (fun N ω i ↦ by
      rw [finiteLinearComb_def]
      simp_rw [map_sum, map_smul, evalTensor_single_inl_false])
    (fun i ↦ by
      rw [limitLinearComb_def]
      simp_rw [map_sum, map_smul, limitGen_def])

/-- Finite-$N$ linear combinations `finiteLinearComb` converge in scalar $*$-distribution to
`limitLinearComb`. -/
theorem convergesInStarDist_finiteLinearComb
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') {I : Type*}
    (σ : I → Equiv.Perm (Fin (2 * k)))
    (a : I → Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ) :
    ConvergesInStarDist μ (fun N ω i ↦ finiteLinearComb (M N ω) (σ i) (a i))
      (limitSkProbSpace hk hM).canonicalState (fun i ↦ limitLinearComb k (σ i) (a i)) :=
  (convergesInSkDist_finiteLinearComb hk hM σ a).convergesInStarDist

private lemma coeff_sum_groupAlgBasis {k : ℕ} (f : Equiv.Perm (Fin k) → ℂ)
    (η' : Equiv.Perm (Fin k)) :
    (∑ τ : Equiv.Perm (Fin k), f τ • groupAlgBasis k τ).coeff η' = f η' := by
  classical
  rw [MonoidAlgebra.coeff_sum]
  simp [groupAlgBasis_def, Finsupp.single_apply]

private lemma sum_shift_conj_eq_zero_swap {k : ℕ}
    {a a' : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ}
    (h : ∀ η₁ η₂ : Equiv.Perm (Fin k),
      ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a (η₁ * μ₁, η₂ * μ₂) * star (a' (μ₁, μ₂)) = 0)
    (η₁ η₂ : Equiv.Perm (Fin k)) :
    ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
      a' (η₁ * μ₁, η₂ * μ₂) * star (a (μ₁, μ₂)) = 0 := by
  have h1 := congrArg star (h η₁⁻¹ η₂⁻¹)
  simp only [star_zero, star_sum, star_mul, star_star] at h1
  calc ∑ μ₁, ∑ μ₂, a' (η₁ * μ₁, η₂ * μ₂) * star (a (μ₁, μ₂))
      = ∑ ν₁, ∑ μ₂, a' (ν₁, η₂ * μ₂) * star (a (η₁⁻¹ * ν₁, μ₂)) :=
        Fintype.sum_equiv (Equiv.mulLeft η₁) _ _ fun μ₁ ↦ by simp
    _ = ∑ ν₁, ∑ ν₂, a' (ν₁, ν₂) * star (a (η₁⁻¹ * ν₁, η₂⁻¹ * ν₂)) :=
        Finset.sum_congr rfl fun ν₁ _ ↦
          Fintype.sum_equiv (Equiv.mulLeft η₂) _ _ fun μ₂ ↦ by simp
    _ = 0 := h1

/-- Exact $\mathfrak{S}_k$-covariance $\mathcal{E}(s u_\eta {s'}^*)$ for two linear combinations in
the same right $\mathfrak{S}_{k,k}$-coset. -/
theorem condExp_limitLinearComb_mul_incl_mul_star
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (σ : Equiv.Perm (Fin (2 * k)))
    (a a' : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ) (η : Equiv.Perm (Fin k)) :
    (limitSkProbSpace hk hM).condExp
        (limitLinearComb k σ a * (limitSkProbSpace hk hM).incl (groupAlgBasis k η) *
          star (limitLinearComb k σ a')) =
      ∑ η' : Equiv.Perm (Fin k),
        ((c : ℂ) * ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
          a (η' * μ₁, η * μ₂) * star (a' (μ₁, μ₂))) • groupAlgBasis k η' := by
  simp only [limitSkProbSpace_condExp, limitSkProbSpace_incl, limitLinearComb_def, star_sum,
    star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul]
  apply MonoidAlgebra.coeff_injective; ext η'
  rw [coeff_sum_groupAlgBasis]
  have hterm (η₁ η₂ μ₁ μ₂ : Equiv.Perm (Fin k)) :
      (limitCondExp hk hM (limitGen k (permGluing η₁ η₂ * σ) * limitIncl k (groupAlgBasis k η) *
          star (limitGen k (permGluing μ₁ μ₂ * σ)))).coeff η' =
        if η₁ = η' * μ₁ ∧ η₂ = η * μ₂ then (c : ℂ) else 0 := by
    have hc := limitCondExp_withStar_mul_incl_mul_withStar hk hM (permGluing η₁ η₂ * σ)
      (permGluing μ₁ μ₂ * σ) false true η
    simp only [StarPolynomial.withStar_mk_false, StarPolynomial.withStar_mk_true,
      Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at hc
    rw [hc, coeff_sum_groupAlgBasis]
    have heq : (permGluing η₁ η₂ * σ = permGluing η' η * (permGluing μ₁ μ₂ * σ)) ↔
        (η₁ = η' * μ₁ ∧ η₂ = η * μ₂) := by
      rw [← mul_assoc, mul_right_cancel_iff, permGluing_mul]
      refine ⟨fun h ↦ Prod.ext_iff.1 (@permGluingHom_injective k (η₁, η₂) (η' * μ₁, η * μ₂)
        (by simp only [permGluingHom_apply]; exact h)), fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
    rw [if_congr heq rfl rfl]
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, hterm]
  refine Finset.sum_congr rfl fun μ₁ _ ↦ Finset.sum_congr rfl fun μ₂ _ ↦ ?_
  rw [Finset.sum_eq_single (η' * μ₁) (fun η₁ _ h1 ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [h1]) (by simp),
    Finset.sum_eq_single (η * μ₂) (fun η₂ _ h2 ↦ by simp [h2]) (by simp)]
  simp only [and_self, ↓reduceIte]; ring

/-- Exact $\mathfrak{S}_k$-covariance $\mathcal{E}(s^* u_\eta s')$ for two linear combinations in
the same right $\mathfrak{S}_{k,k}$-coset. -/
theorem condExp_limitLinearComb_star_mul_incl_mul
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (σ : Equiv.Perm (Fin (2 * k)))
    (a a' : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ) (η : Equiv.Perm (Fin k)) :
    (limitSkProbSpace hk hM).condExp
        (star (limitLinearComb k σ a) * (limitSkProbSpace hk hM).incl (groupAlgBasis k η) *
          limitLinearComb k σ a') =
      ∑ η' : Equiv.Perm (Fin k),
        ((c : ℂ) * ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
          star (a (η * μ₁, η' * μ₂)) * a' (μ₁, μ₂)) • groupAlgBasis k η' := by
  simp only [limitSkProbSpace_condExp, limitSkProbSpace_incl, limitLinearComb_def, star_sum,
    star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul]
  apply MonoidAlgebra.coeff_injective; ext η'
  rw [coeff_sum_groupAlgBasis]
  have hterm (μ₁ μ₂ η₁ η₂ : Equiv.Perm (Fin k)) :
      (limitCondExp hk hM (star (limitGen k (permGluing μ₁ μ₂ * σ)) *
          limitIncl k (groupAlgBasis k η) * limitGen k (permGluing η₁ η₂ * σ))).coeff η' =
        if μ₁ = η * η₁ ∧ μ₂ = η' * η₂ then (c : ℂ) else 0 := by
    have hc := limitCondExp_withStar_mul_incl_mul_withStar hk hM (permGluing μ₁ μ₂ * σ)
      (permGluing η₁ η₂ * σ) true false η
    simp only [StarPolynomial.withStar_mk_true, StarPolynomial.withStar_mk_false, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false] at hc
    rw [hc, coeff_sum_groupAlgBasis]
    have heq : (swapPerm k * (permGluing μ₁ μ₂ * σ) =
          permGluing η' η * swapPerm k * (permGluing η₁ η₂ * σ)) ↔
        (μ₁ = η * η₁ ∧ μ₂ = η' * η₂) := by
      rw [← swapPerm_conj_permGluing η η', mul_assoc (swapPerm k), ← mul_assoc _ _ σ,
        mul_assoc (swapPerm k), mul_left_cancel_iff, ← mul_assoc, mul_right_cancel_iff,
        permGluing_mul]
      refine ⟨fun h ↦ Prod.ext_iff.1 (@permGluingHom_injective k (μ₁, μ₂) (η * η₁, η' * η₂)
        (by simp only [permGluingHom_apply]; exact h)), fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
    rw [if_congr heq rfl rfl]
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, hterm]
  refine Finset.sum_congr rfl fun η₁ _ ↦ Finset.sum_congr rfl fun η₂ _ ↦ ?_
  rw [Finset.sum_eq_single (η * η₁) (fun μ₁ _ h1 ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [h1]) (by simp),
    Finset.sum_eq_single (η' * η₂) (fun μ₂ _ h2 ↦ by simp [h2]) (by simp)]
  simp only [and_self, ↓reduceIte]; ring

/-- Same-variance vanishing ($s u_b s'$ and $s^* u_b {s'}^*$) when $c' = 0$. -/
theorem condExp_limitLinearComb_same_bool_eq_zero
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    (σ : Equiv.Perm (Fin (2 * k)))
    (a a' : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ)
    (ε : Bool) (b : SkAlg k) :
    (limitSkProbSpace hk hM).condExp
        ((if ε then star (limitLinearComb k σ a) else limitLinearComb k σ a) *
          (limitSkProbSpace hk hM).incl b *
          (if ε then star (limitLinearComb k σ a') else limitLinearComb k σ a')) = 0 := by
  refine condExp_mul_groupAlg_mul_eq_zero_of_basis (limitSkProbSpace hk hM)
    _ _ (fun η ↦ ?_) b
  cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte, limitSkProbSpace_condExp, limitSkProbSpace_incl,
      limitLinearComb_def]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul]
    refine Finset.sum_eq_zero fun η₁ _ ↦ Finset.sum_eq_zero fun η₂ _ ↦
      Finset.sum_eq_zero fun μ₁ _ ↦ Finset.sum_eq_zero fun μ₂ _ ↦ ?_
    change a (η₁, η₂) • a' (μ₁, μ₂) • limitCondExp hk hM (limitGen k (permGluing η₁ η₂ * σ) *
      limitIncl k (groupAlgBasis k η) * limitGen k (permGluing μ₁ μ₂ * σ)) = 0
    rw [limitCondExp_mul_incl_mul, hc']
    simp
  · simp only [↓reduceIte, limitSkProbSpace_condExp, limitSkProbSpace_incl, limitLinearComb_def,
      star_sum, star_smul]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul]
    refine Finset.sum_eq_zero fun η₁ _ ↦ Finset.sum_eq_zero fun η₂ _ ↦
      Finset.sum_eq_zero fun μ₁ _ ↦ Finset.sum_eq_zero fun μ₂ _ ↦ ?_
    change star (a (η₁, η₂)) • star (a' (μ₁, μ₂)) • limitCondExp hk hM
      (star (limitGen k (permGluing η₁ η₂ * σ)) * limitIncl k (groupAlgBasis k η) *
        star (limitGen k (permGluing μ₁ μ₂ * σ))) = 0
    rw [limitCondExp_star_mul_incl_mul_star, hc']
    simp

/-- Off-diagonal $\mathfrak{S}_k$-covariance vanishing under shifted cross-convolution vanishing
when $c' = 0$. -/
theorem condExp_limitLinearComb_off_diag_eq_zero
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    (σ : Equiv.Perm (Fin (2 * k)))
    (a a' : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ)
    (hoff : ∀ η₁ η₂ : Equiv.Perm (Fin k),
      ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a (η₁ * μ₁, η₂ * μ₂) * star (a' (μ₁, μ₂)) = 0)
    (ε₁ ε₂ : Bool) (b : SkAlg k) :
    (limitSkProbSpace hk hM).condExp
        ((if ε₁ then star (limitLinearComb k σ a) else limitLinearComb k σ a) *
          (limitSkProbSpace hk hM).incl b *
          (if ε₂ then star (limitLinearComb k σ a') else limitLinearComb k σ a')) = 0 := by
  cases ε₁ <;> cases ε₂
  · simpa using condExp_limitLinearComb_same_bool_eq_zero hk hM hc' σ a a' false b
  · refine condExp_mul_groupAlg_mul_eq_zero_of_basis (limitSkProbSpace hk hM)
      _ _ (fun η ↦ ?_) b
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [condExp_limitLinearComb_mul_incl_mul_star hk hM σ a a' η]
    exact Finset.sum_eq_zero fun η' _ ↦ by rw [hoff η' η, mul_zero, zero_smul]
  · refine condExp_mul_groupAlg_mul_eq_zero_of_basis (limitSkProbSpace hk hM)
      _ _ (fun η ↦ ?_) b
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [condExp_limitLinearComb_star_mul_incl_mul hk hM σ a a' η]
    refine Finset.sum_eq_zero fun η' _ ↦ ?_
    have hs := congrArg star (hoff η η')
    simp only [star_zero, star_sum, star_mul, star_star] at hs
    simp_rw [mul_comm (star (a (η * _, η' * _))) _]
    rw [hs, mul_zero, zero_smul]
  · simpa using condExp_limitLinearComb_same_bool_eq_zero hk hM hc' σ a a' true b

/-- General $\mathfrak{S}_k$-freeness criterion for any family of linear combinations within a
single right $\mathfrak{S}_{k,k}$-coset when $c' = 0$. -/
theorem isSkFree_linearComb_of_forall
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    (σ : Equiv.Perm (Fin (2 * k))) {I : Type*}
    (a : I → Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ)
    (hoff : ∀ ⦃i j : I⦄, i ≠ j → ∀ η₁ η₂ : Equiv.Perm (Fin k),
      ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a i (η₁ * μ₁, η₂ * μ₂) * star (a j (μ₁, μ₂)) = 0) :
    IsSkFree (limitSkProbSpace hk hM) (fun i ↦ {limitLinearComb k σ (a i)}) := by
  refine (isSkFree_iff_cov_eq_zero (isSkCentered_limitLinearComb hk hM (fun _ ↦ σ) a)
    (isSkCircular_limitLinearComb hk hM (fun _ ↦ σ) a)
    (fun i x hx ↦ (Set.mem_singleton_iff.1 hx) ▸ Set.mem_range_self i)).2 ?_
  rintro i₁ i₂ hij _ _ rfl rfl ε₁ ε₂ b
  exact condExp_limitLinearComb_off_diag_eq_zero hk hM hc' σ (a i₁) (a i₂)
    (hoff hij) ε₁ ε₂ b

/-- Lemma `\label{lem:free-with-coeff-SN}` (item 1, `\eqref{ConditionLinearComb}`): for $c' = 0$,
two linear combinations within the same right $\mathfrak{S}_{k,k}$-coset are $\mathfrak{S}_k$-free
if and only if their shifted cross-convolutions vanish identically. -/
theorem isSkFree_pair_linearComb_iff
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    (σ : Equiv.Perm (Fin (2 * k)))
    (a a' : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ) :
    IsSkFree (limitSkProbSpace hk hM) ![{limitLinearComb k σ a}, {limitLinearComb k σ a'}] ↔
      ∀ η₁ η₂ : Equiv.Perm (Fin k),
        ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
          a (η₁ * μ₁, η₂ * μ₂) * star (a' (μ₁, μ₂)) = 0 := by
  let m : Fin 2 → LimitAlg k := fun i ↦ if i = 0 then limitLinearComb k σ a
    else limitLinearComb k σ a'
  let coeff : Fin 2 → Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ := fun i ↦
    if i = 0 then a else a'
  have hm : m = fun i ↦ limitLinearComb k σ (coeff i) := funext fun i ↦ by fin_cases i <;> rfl
  have hcent : IsSkCentered (limitSkProbSpace hk hM) m := by
    rw [hm]; exact isSkCentered_limitLinearComb hk hM (fun _ ↦ σ) coeff
  have hcirc : IsSkCircular (limitSkProbSpace hk hM) m := by
    rw [hm]; exact isSkCircular_limitLinearComb hk hM (fun _ ↦ σ) coeff
  have hsub : ∀ i : Fin 2,
      (![({limitLinearComb k σ a} : Set (LimitAlg k)), {limitLinearComb k σ a'}] i) ⊆
        Set.range m := fun i x hx ↦ by
    fin_cases i
    · refine ⟨0, ?_⟩; simpa [m] using hx.symm
    · refine ⟨1, ?_⟩; simpa [m] using hx.symm
  constructor
  · intro hfree η₁ η₂
    have hcov := ((isSkFree_iff_cov_eq_zero hcent hcirc hsub).1 hfree)
      (i₁ := 0) (i₂ := 1) (by decide) rfl rfl false true (groupAlgBasis k η₂)
    simp only [Bool.false_eq_true, ↓reduceIte] at hcov
    rw [condExp_limitLinearComb_mul_incl_mul_star hk hM σ a a' η₂] at hcov
    have hc := congrArg (fun b : SkAlg k ↦ b.coeff η₁) hcov
    rw [coeff_sum_groupAlgBasis, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact (mul_eq_zero.1 hc).resolve_left (Complex.ofReal_ne_zero.mpr hM.hc_pos.ne')
  · intro hcond
    rw [isSkFree_iff_cov_eq_zero hcent hcirc hsub]
    rintro i₁ i₂ hij x₁ x₂ hx₁ hx₂ ε₁ ε₂ b
    fin_cases i₁ <;> fin_cases i₂
    · exact absurd rfl hij
    · simp only at hx₁ hx₂
      subst hx₁; subst hx₂
      exact condExp_limitLinearComb_off_diag_eq_zero hk hM hc' σ a a' hcond ε₁ ε₂ b
    · simp only at hx₁ hx₂
      subst hx₁; subst hx₂
      exact condExp_limitLinearComb_off_diag_eq_zero hk hM hc' σ a' a
        (sum_shift_conj_eq_zero_swap hcond) ε₁ ε₂ b
    · exact absurd rfl hij

end LinearCombinations

end Papers.arxiv_2307_11439
