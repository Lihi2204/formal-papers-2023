module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.ContractionEquiv
public import Papers.arxiv_2307_11439.HypergraphExamples
public import Papers.arxiv_2307_11439.LimitSpace
public import Papers.arxiv_2307_11439.SkCircularFreeness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The $\mathfrak{S}_k$-Circular Limit of Random Tensor Flattenings

Limiting $\mathfrak{S}_k$-covariances (`\eqref{Formule0}`–`\eqref{Formule3}`), centeredness,
the full noncrossing pairing reduction, asymptotic
$\mathfrak{S}_k$-circularity of random tensor flattenings, and the main convergence theorem.

## Main declarations

- `condExp_withStar_mul_incl_mul_withStar_of_convergesInSkDist`,
  `limitCondExp_mul_incl_mul_star`, `limitCondExp_star_mul_incl_mul`,
  `limitCondExp_mul_incl_mul`, `limitCondExp_star_mul_incl_mul_star`: $\mathfrak{S}_k$-covariance
  formulas (`\eqref{Formule1}`–`\eqref{Formule3}` and the `(star, star)` case).
- `limitCanonicalState_withStar_mul`: limiting scalar covariance (`\eqref{Formule0}`).
- `isSkCentered_of_convergesInSkDist`, `isSkCentered_limitGen`: centeredness ($L = 1$).
- `pairingContribWeight`, `pairingContribWeight_eq_unitCoeff_ncExtension`,
  `loomLemma_canonicalState`, `loomLemma_limitCondExp`: full pairing expansion.
- `isSkCircular_limitGen`, `isSkCircular_of_convergesInSkDist`: $\mathfrak{S}_k$-circularity.
- `mainTh1_skCircularLimit`: main limit theorem.

## Source correspondence

Formalizes Section `\ref{Sec:ProofCov}`, Lemma `\label{LoomLemma}`, the conclusion of
Section `\ref{Sec:ProofCirc}`, and Theorem `\label{MainTh1}`
(`\eqref{Formule0}`–`\eqref{Formule3}`) of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory TauCeti
open scoped ComplexConjugate Matrix Topology SkGroupAlgStar

namespace Papers.arxiv_2307_11439

local notation3 "SkAlg " k:arg => MonoidAlgebra ℂ (Equiv.Perm (Fin k))
local notation3 "NCFin " n:arg => NoncrossingPartition (univ : Finset (Fin n))

section CovarianceAndCentering

/-- Coefficient formula for the limiting $\mathfrak{S}_k$-covariance of any `(S, m)` satisfying
`ConvergesInSkDist` for a random tensor model `hM`. -/
theorem coeff_condExp_withStar_mul_incl_mul_withStar_of_convergesInSkDist
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {k : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    {S : SkProbSpace k A} {m : Equiv.Perm (Fin (2 * k)) → A}
    (hconv : ConvergesInSkDist μ (fun N ω ↦ flattening (M N ω)) S m)
    (σ σ' : Equiv.Perm (Fin (2 * k))) (ε ε' : Bool) (η η' : Equiv.Perm (Fin k)) :
    (S.condExp (StarPolynomial.withStar m (σ, ε) * S.incl (groupAlgBasis k η) *
        StarPolynomial.withStar m (σ', ε'))).coeff η' =
      if (if ε then swapPerm k else 1) * σ =
          permGluing η' η * (if ε' then 1 else swapPerm k) * σ' then
        if ε = ε' then (if ε then star c' else c') else (c : ℂ)
      else 0 := by
  have h1 := (convergesInSkDist_iff _ _ _ _).mp hconv 2 (by decide)
    ![σ, σ'] ![ε, ε'] ![η, 1] η'
  have h2 := tendsto_phiN_flat_mul_perm_flat hM σ σ' ε ε' η η'
  have hrhs :
      (S.condExp (List.ofFn fun ℓ : Fin 2 ↦
        StarPolynomial.withStar m (![σ, σ'] ℓ, ![ε, ε'] ℓ) *
          S.incl (groupAlgBasis k (![η, 1] ℓ))).prod).coeff η' =
      (S.condExp (StarPolynomial.withStar m (σ, ε) * S.incl (groupAlgBasis k η) *
        StarPolynomial.withStar m (σ', ε'))).coeff η' := by
    simp [List.ofFn_succ, List.ofFn_zero, mul_assoc]
  have hlhs : ∀ N,
      (condExpCoeff (μ N) N k fun ω ↦ (List.ofFn fun ℓ : Fin 2 ↦
        (if (![ε, ε'] : Fin 2 → Bool) ℓ then
          (flattening (M N ω) (![σ, σ'] ℓ))ᴴ else flattening (M N ω) (![σ, σ'] ℓ)) *
          permMatrix N k (![η, 1] ℓ)).prod).coeff η' =
      phiN (μ N) N k (fun ω ↦
        (if ε then (flattening (M N ω) σ)ᴴ else flattening (M N ω) σ) *
          (permMatrix N k η *
            (if ε' then (flattening (M N ω) σ')ᴴ else flattening (M N ω) σ') *
            (permMatrix N k η')ᴴ)) := fun N ↦ by
    rw [condExpCoeff_coeff]
    congr 1; funext ω
    cases ε <;> cases ε' <;> simp [List.ofFn_succ, List.ofFn_zero, Matrix.mul_assoc]
  rw [hrhs] at h1
  simp_rw [hlhs] at h1
  exact tendsto_nhds_unique h1 h2

/-- Unified $\mathfrak{S}_k$-covariance formula in $\mathbb{C}[\mathfrak{S}_k]$ for any `(S, m)`
satisfying `ConvergesInSkDist`. -/
theorem condExp_withStar_mul_incl_mul_withStar_of_convergesInSkDist
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {k : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    {S : SkProbSpace k A} {m : Equiv.Perm (Fin (2 * k)) → A}
    (hconv : ConvergesInSkDist μ (fun N ω ↦ flattening (M N ω)) S m)
    (σ σ' : Equiv.Perm (Fin (2 * k))) (ε ε' : Bool) (η : Equiv.Perm (Fin k)) :
    S.condExp (StarPolynomial.withStar m (σ, ε) * S.incl (groupAlgBasis k η) *
        StarPolynomial.withStar m (σ', ε')) =
      ∑ η' : Equiv.Perm (Fin k),
        (if (if ε then swapPerm k else 1) * σ =
            permGluing η' η * (if ε' then 1 else swapPerm k) * σ' then
          if ε = ε' then (if ε then star c' else c') else (c : ℂ) else 0) •
          groupAlgBasis k η' := by
  conv_lhs => rw [groupAlg_eq_sum_basis (S.condExp _)]
  refine Finset.sum_congr rfl fun η' _ ↦ ?_
  rw [coeff_condExp_withStar_mul_incl_mul_withStar_of_convergesInSkDist hM hconv σ σ' ε ε' η η']

/-- Unified $\mathfrak{S}_k$-covariance formula in `limitSkProbSpace hk hM`
(`\eqref{Formule1}`–`\eqref{Formule3}` and the `(star, star)` case). -/
theorem limitCondExp_withStar_mul_incl_mul_withStar
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {k : ℕ} (hk : 1 ≤ k) {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    (σ σ' : Equiv.Perm (Fin (2 * k))) (ε ε' : Bool) (η : Equiv.Perm (Fin k)) :
    limitCondExp hk hM (StarPolynomial.withStar (limitGen k) (σ, ε) *
        limitIncl k (groupAlgBasis k η) * StarPolynomial.withStar (limitGen k) (σ', ε')) =
      ∑ η' : Equiv.Perm (Fin k),
        (if (if ε then swapPerm k else 1) * σ =
            permGluing η' η * (if ε' then 1 else swapPerm k) * σ' then
          if ε = ε' then (if ε then star c' else c') else (c : ℂ) else 0) •
          groupAlgBasis k η' := by
  simpa only [limitSkProbSpace_condExp, limitSkProbSpace_incl] using
    condExp_withStar_mul_incl_mul_withStar_of_convergesInSkDist hM
      (convergesInSkDist_limitSkProbSpace hk hM) σ σ' ε ε' η

private lemma sum_permGluing_left_eq_dite {k : ℕ} (σ τ : Equiv.Perm (Fin (2 * k)))
    (η : Equiv.Perm (Fin k)) (val : ℂ) :
    (∑ η' : Equiv.Perm (Fin k), (if σ = permGluing η' η * τ then val else 0) •
        groupAlgBasis k η') =
      if h : ∃ η' : Equiv.Perm (Fin k), σ = permGluing η' η * τ then
        val • groupAlgBasis k h.choose
      else 0 := by
  classical
  by_cases h : ∃ η' : Equiv.Perm (Fin k), σ = permGluing η' η * τ
  · simp only [h, ↓reduceDIte]
    have huniq : ∀ η' : Equiv.Perm (Fin k), σ = permGluing η' η * τ ↔ η' = h.choose := by
      intro η'
      refine ⟨fun hη ↦ ?_, fun hη ↦ hη ▸ h.choose_spec⟩
      have hgl : permGluingHom k (η', η) = permGluingHom k (h.choose, η) := by
        simpa [permGluingHom_apply] using mul_right_cancel (hη.symm.trans h.choose_spec)
      exact (Prod.ext_iff.1 (permGluingHom_injective k hgl)).1
    rw [Finset.sum_eq_single h.choose
      (fun η' _ hne ↦ by simp [(huniq η').not.2 hne]) (by simp),
      ite_eq_left h.choose_spec]
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun η' _ ↦ ?_
    have hne : σ ≠ permGluing η' η * τ := fun hσ ↦ h ⟨η', hσ⟩
    simp [hne]

private lemma sum_permGluing_right_eq_dite {k : ℕ} (σ τ : Equiv.Perm (Fin (2 * k)))
    (η : Equiv.Perm (Fin k)) (val : ℂ) :
    (∑ η' : Equiv.Perm (Fin k), (if σ = permGluing η η' * τ then val else 0) •
        groupAlgBasis k η') =
      if h : ∃ η' : Equiv.Perm (Fin k), σ = permGluing η η' * τ then
        val • groupAlgBasis k h.choose
      else 0 := by
  classical
  by_cases h : ∃ η' : Equiv.Perm (Fin k), σ = permGluing η η' * τ
  · simp only [h, ↓reduceDIte]
    have huniq : ∀ η' : Equiv.Perm (Fin k), σ = permGluing η η' * τ ↔ η' = h.choose := by
      intro η'
      refine ⟨fun hη ↦ ?_, fun hη ↦ hη ▸ h.choose_spec⟩
      have hgl : permGluingHom k (η, η') = permGluingHom k (η, h.choose) := by
        simpa [permGluingHom_apply] using mul_right_cancel (hη.symm.trans h.choose_spec)
      exact (Prod.ext_iff.1 (permGluingHom_injective k hgl)).2
    rw [Finset.sum_eq_single h.choose
      (fun η' _ hne ↦ by simp [(huniq η').not.2 hne]) (by simp),
      ite_eq_left h.choose_spec]
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun η' _ ↦ ?_
    have hne : σ ≠ permGluing η η' * τ := fun hσ ↦ h ⟨η', hσ⟩
    simp [hne]

/-- $\mathfrak{S}_k$-covariance formula `\eqref{Formule1}`:
$\mathcal{E}(m_\sigma u_\eta m_{\sigma'}^*) = c u_{\eta'}$ when
$\sigma = (\eta' \sqcup \eta)\sigma'$ and $0$ otherwise. -/
theorem limitCondExp_mul_incl_mul_star {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    (σ σ' : Equiv.Perm (Fin (2 * k))) (η : Equiv.Perm (Fin k)) :
    limitCondExp hk hM (limitGen k σ * limitIncl k (groupAlgBasis k η) * star (limitGen k σ')) =
      if h : ∃ η' : Equiv.Perm (Fin k), σ = permGluing η' η * σ' then
        (c : ℂ) • groupAlgBasis k h.choose
      else 0 := by
  have hcov := limitCondExp_withStar_mul_incl_mul_withStar hk hM σ σ' false true η
  simp only [StarPolynomial.withStar_mk_false, StarPolynomial.withStar_mk_true,
    Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at hcov
  rw [hcov, sum_permGluing_left_eq_dite]

/-- $\mathfrak{S}_k$-covariance formula `\eqref{Formule2}`:
$\mathcal{E}(m_\sigma^* u_\eta m_{\sigma'}) = c u_{\eta'}$ when
$\sigma = (\eta \sqcup \eta')\sigma'$ and $0$ otherwise. -/
theorem limitCondExp_star_mul_incl_mul {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    (σ σ' : Equiv.Perm (Fin (2 * k))) (η : Equiv.Perm (Fin k)) :
    limitCondExp hk hM (star (limitGen k σ) * limitIncl k (groupAlgBasis k η) * limitGen k σ') =
      if h : ∃ η' : Equiv.Perm (Fin k), σ = permGluing η η' * σ' then
        (c : ℂ) • groupAlgBasis k h.choose
      else 0 := by
  have hcov := limitCondExp_withStar_mul_incl_mul_withStar hk hM σ σ' true false η
  simp only [StarPolynomial.withStar_mk_true, StarPolynomial.withStar_mk_false, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false] at hcov
  have hcond : ∀ η' : Equiv.Perm (Fin k),
      (swapPerm k * σ = permGluing η' η * swapPerm k * σ') ↔
        (σ = permGluing η η' * σ') := fun η' ↦ by
    rw [← swapPerm_conj_permGluing η η', mul_assoc (swapPerm k)]
    exact ⟨fun h ↦ mul_left_cancel h, fun h ↦ by rw [h]⟩
  simp_rw [hcond] at hcov
  rw [hcov, sum_permGluing_right_eq_dite]

private lemma swapPerm_mul_eq_iff {k : ℕ} (σ τ : Equiv.Perm (Fin (2 * k))) :
    swapPerm k * σ = τ ↔ σ = swapPerm k * τ :=
  ⟨fun h ↦ by rw [← h, ← mul_assoc, swapPerm_mul_self, one_mul],
   fun h ↦ by rw [h, ← mul_assoc, swapPerm_mul_self, one_mul]⟩

/-- $\mathfrak{S}_k$-covariance formula `\eqref{Formule3}`:
$\mathcal{E}(m_\sigma u_\eta m_{\sigma'}) = c' u_{\eta'}$ if
$\sigma = \tau(\eta \sqcup \eta')\sigma'$ and $0$ otherwise. -/
theorem limitCondExp_mul_incl_mul {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    (σ σ' : Equiv.Perm (Fin (2 * k))) (η : Equiv.Perm (Fin k)) :
    limitCondExp hk hM (limitGen k σ * limitIncl k (groupAlgBasis k η) * limitGen k σ') =
      if h : ∃ η' : Equiv.Perm (Fin k), σ = swapPerm k * permGluing η η' * σ' then
        c' • groupAlgBasis k h.choose
      else 0 := by
  have hcov := limitCondExp_withStar_mul_incl_mul_withStar hk hM σ σ' false false η
  simp only [StarPolynomial.withStar_mk_false, Bool.false_eq_true, ↓reduceIte, one_mul] at hcov
  have hcond : ∀ η' : Equiv.Perm (Fin k),
      (σ = permGluing η' η * swapPerm k * σ') ↔
        (σ = swapPerm k * permGluing η η' * σ') := fun η' ↦ by
    rw [← swapPerm_conj_permGluing η η']
  simp_rw [hcond, mul_assoc (swapPerm k)] at hcov
  have hres := sum_permGluing_right_eq_dite (swapPerm k * σ) σ' η c'
  simp_rw [swapPerm_mul_eq_iff] at hres
  rw [hcov]
  simpa only [mul_assoc] using hres

/-- Fourth $\mathfrak{S}_k$-covariance sign:
$\mathcal{E}(m_\sigma^* u_\eta m_{\sigma'}^*) = \overline{c'} u_{\eta'}$ if
$\sigma = \tau(\eta' \sqcup \eta)\sigma'$ and $0$ otherwise. -/
theorem limitCondExp_star_mul_incl_mul_star {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    (σ σ' : Equiv.Perm (Fin (2 * k))) (η : Equiv.Perm (Fin k)) :
    limitCondExp hk hM
        (star (limitGen k σ) * limitIncl k (groupAlgBasis k η) * star (limitGen k σ')) =
      if h : ∃ η' : Equiv.Perm (Fin k), σ = swapPerm k * permGluing η' η * σ' then
        star c' • groupAlgBasis k h.choose
      else 0 := by
  have hcov := limitCondExp_withStar_mul_incl_mul_withStar hk hM σ σ' true true η
  simp only [StarPolynomial.withStar_mk_true, ↓reduceIte, mul_one] at hcov
  simp_rw [swapPerm_mul_eq_iff] at hcov
  have hres := sum_permGluing_left_eq_dite (swapPerm k * σ) σ' η (star c')
  simp_rw [swapPerm_mul_eq_iff] at hres
  rw [hcov]
  simpa only [mul_assoc] using hres

/-- Limiting scalar covariance (`\eqref{Formule0}`, all 4 signs) for any `(S, m)` satisfying
`ConvergesInSkDist`. -/
theorem canonicalState_withStar_mul_of_convergesInSkDist
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {k : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    {S : SkProbSpace k A} {m : Equiv.Perm (Fin (2 * k)) → A}
    (hconv : ConvergesInSkDist μ (fun N ω ↦ flattening (M N ω)) S m)
    (σ σ' : Equiv.Perm (Fin (2 * k))) (ε ε' : Bool) :
    S.canonicalState (StarPolynomial.withStar m (σ, ε) * StarPolynomial.withStar m (σ', ε')) =
      if pairTwistMatch k σ ε σ' ε' 1 then
        if ε = ε' then (if ε then star c' else c') else (c : ℂ)
      else 0 := by
  have h :=
    coeff_condExp_withStar_mul_incl_mul_withStar_of_convergesInSkDist hM hconv σ σ' ε ε' 1 1
  simp only [groupAlgBasis_one, map_one, mul_one, permGluing_one, one_mul] at h
  rw [SkProbSpace.canonicalState_def, unitCoeff_def, h]
  simp only [pairTwistMatch_iff, permGluing_one, one_mul]

/-- Limiting scalar covariance (`\eqref{Formule0}`) in `limitSkProbSpace hk hM`. -/
theorem limitCanonicalState_withStar_mul {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    (σ σ' : Equiv.Perm (Fin (2 * k))) (ε ε' : Bool) :
    (limitSkProbSpace hk hM).canonicalState
        (StarPolynomial.withStar (limitGen k) (σ, ε) *
          StarPolynomial.withStar (limitGen k) (σ', ε')) =
      if pairTwistMatch k σ ε σ' ε' 1 then
        if ε = ε' then (if ε then star c' else c') else (c : ℂ)
      else 0 :=
  canonicalState_withStar_mul_of_convergesInSkDist hM
    (convergesInSkDist_limitSkProbSpace hk hM) σ σ' ε ε'

/-- Centeredness of any `(S, m)` satisfying `ConvergesInSkDist` for a random tensor model `hM`
($L = 1$ injective-trace vanishing). -/
theorem isSkCentered_of_convergesInSkDist {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k) {A : Type*} [Ring A] [Algebra ℂ A]
    [StarRing A] [StarModule ℂ A] {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    {S : SkProbSpace k A} {m : Equiv.Perm (Fin (2 * k)) → A}
    (hconv : ConvergesInSkDist μ (fun N ω ↦ flattening (M N ω)) S m) :
    IsSkCentered S m := by
  rw [isSkCentered_iff]
  intro σ
  apply MonoidAlgebra.coeff_injective; ext τ
  rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hlim := (convergesInSkDist_iff _ _ _ _).mp hconv 1 le_rfl (fun _ ↦ σ) (fun _ ↦ false)
    (fun _ ↦ 1) τ
  have hrhs :
      (S.condExp (List.ofFn fun _ : Fin 1 ↦
        StarPolynomial.withStar m (σ, false) * S.incl (groupAlgBasis k 1)).prod).coeff τ =
      (S.condExp (m σ)).coeff τ := by
    simp [List.ofFn_succ, List.ofFn_zero]
  have hzero : ∀ N : ℕ,
      (condExpCoeff (μ N) N k fun ω ↦ (List.ofFn fun _ : Fin 1 ↦
        (if (false : Bool) then (flattening (M N ω) σ)ᴴ else flattening (M N ω) σ) *
          permMatrix N k 1).prod).coeff τ = 0 := fun N ↦ by
    rw [condExpCoeff_coeff]
    have hprod : (fun ω ↦ (List.ofFn fun _ : Fin 1 ↦
          (if (false : Bool) then (flattening (M N ω) σ)ᴴ else flattening (M N ω) σ) *
            permMatrix N k 1).prod * (permMatrix N k τ)ᴴ) =
        fun ω ↦ (List.ofFn fun _ : Fin 1 ↦
          if (false : Bool) then (flattening (M N ω) (permGluing 1 τ * σ))ᴴ
          else flattening (M N ω) (permGluing 1 τ * σ)).prod := funext fun ω ↦ by
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one,
        Bool.false_eq_true, ↓reduceIte, permMatrix_one]
      simpa using permMatrix_mul_flattening_mul_conjTranspose (M N ω) σ 1 τ
    rw [hprod, hM.phiN_prod_flattening_eq_sum_tauZero N 1 (fun _ ↦ permGluing 1 τ * σ)
      (fun _ ↦ false)]
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    have : Nonempty (Fin k × Fin 1) := ⟨(⟨0, hk⟩, 0)⟩
    have : Nonempty π.parts := ⟨⟨π.part (⟨0, hk⟩, 0), π.part_mem.2 (Finset.mem_univ _)⟩⟩
    set T := (stripHypergraph k 1 (fun _ ↦ permGluing 1 τ * σ) (fun _ ↦ false)).quotient π
    refine tauZero_eq_zero_of_card_one hM T ⟨entryTuple T 0, (mem_depClasses_iff T _).2 ⟨0, rfl⟩,
      ?_⟩ N
    have hall : depClassEdges T (entryTuple T 0) = {0} := by
      ext e; simp only [mem_depClassEdges_iff, Finset.mem_singleton]
      fin_cases e; simp
    rw [hall, Finset.card_singleton]
  rw [hrhs] at hlim
  simp_rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Centeredness of the limiting flattenings `limitGen k` in `limitSkProbSpace hk hM`. -/
theorem isSkCentered_limitGen {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    IsSkCentered (limitSkProbSpace hk hM) (limitGen k) :=
  isSkCentered_of_convergesInSkDist hk hM (convergesInSkDist_limitSkProbSpace hk hM)

end CovarianceAndCentering

section LoomLemmaSection

/-- Sum of limiting hypergraph weights $\omega_\infty[T^\pi]$ over all contributing vertex
partitions $\pi$ of `stripHypergraph k L σ ε` whose induced edge partition equals `ξ`. -/
noncomputable def pairingContribWeight (k : ℕ) {L : ℕ} [NeZero L]
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (ξ : NCFin L) (c : ℝ) (c' : ℂ) : ℂ :=
  ∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin k × Fin L)))).filter
      (fun π ↦ IsContributingPartition (stripHypergraph k L σ ε) π ∧
        inducedEdgePartition ((stripHypergraph k L σ ε).quotient π) = ξ.1),
    hypergraphWeightLimit ((stripHypergraph k L σ ε).quotient π) c c'

theorem pairingContribWeight_def (k : ℕ) {L : ℕ} [NeZero L]
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (ξ : NCFin L) (c : ℝ) (c' : ℂ) :
    pairingContribWeight k σ ε ξ c c' =
      ∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin k × Fin L)))).filter
          (fun π ↦ IsContributingPartition (stripHypergraph k L σ ε) π ∧
            inducedEdgePartition ((stripHypergraph k L σ ε).quotient π) = ξ.1),
        hypergraphWeightLimit ((stripHypergraph k L σ ε).quotient π) c c' := by
  rw [pairingContribWeight]

/-- Non-pairing edge partitions carry zero weight in `pairingContribWeight`. -/
theorem pairingContribWeight_eq_zero_of_not_isPairing (k : ℕ) {L : ℕ} [NeZero L]
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    {ξ : NCFin L} (hξ : ¬ ξ.1.IsPairing) (c : ℝ) (c' : ℂ) :
    pairingContribWeight k σ ε ξ c c' = 0 := by
  rw [pairingContribWeight_def]
  refine Finset.sum_eq_zero fun π hπ ↦ ?_
  obtain ⟨hcontrib, hinduced⟩ := (Finset.mem_filter.1 hπ).2
  have hpair := (isPairing_inducedEdgePartition_iff _).2
    ((isContributingPartition_iff _ π).1 hcontrib).2
  exact absurd (hinduced ▸ hpair) hξ

/-- Decomposition of the limiting scalar state
$\phi(\prod_\ell m_{\sigma_\ell}^{\varepsilon_\ell})$ over noncrossing pair partitions
$\mathrm{NC}_2(L)$ (`\label{LoomLemma}`, fiberwise reduction). -/
theorem canonicalState_prod_eq_sum_pairingContribWeight {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k L : ℕ} [NeZero L] (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool) :
    (limitSkProbSpace hk hM).canonicalState
        (List.ofFn fun ℓ : Fin L ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ)).prod =
      ∑ ξ ∈ (Finset.univ : Finset (NCFin L)).filter (fun ξ ↦ ξ.1.IsPairing),
        pairingContribWeight k σ ε ξ c c' := by
  set T := stripHypergraph k L σ ε
  have hL : 1 ≤ L := NeZero.one_le
  have h1 := (convergesInStarDist_iff _ _ _ _).mp
    (convergesInSkDist_limitSkProbSpace hk hM).convergesInStarDist L hL σ ε
  have h2 := tendsto_phiN_prod_flattening_eq_sum hk hM σ ε
  have hstate : (limitSkProbSpace hk hM).canonicalState
        (List.ofFn fun ℓ : Fin L ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ)).prod =
      ∑ π ∈ Finset.univ.filter (IsContributingPartition T),
        hypergraphWeightLimit (T.quotient π) c c' := tendsto_nhds_unique h1 h2
  rw [hstate]
  let g : Finpartition (Finset.univ : Finset (Fin k × Fin L)) → NCFin L := fun π ↦
    if hπ : IsContributingPartition T π then
      ⟨inducedEdgePartition (T.quotient π), (isNoncrossing_inducedEdgePartition hk hπ).1⟩
    else ⊤
  have hmaps : ∀ π ∈ Finset.univ.filter (IsContributingPartition T),
      g π ∈ (Finset.univ : Finset (NCFin L)).filter (fun ξ ↦ ξ.1.IsPairing) := fun π hπ ↦ by
    have hπc := (Finset.mem_filter.1 hπ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simpa [g, hπc] using (isNoncrossing_inducedEdgePartition hk hπc).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [pairingContribWeight_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hπc, hg⟩
    refine ⟨hπc, ?_⟩
    simpa [g, hπc] using congrArg Subtype.val hg
  · rintro ⟨hπc, heq⟩
    refine ⟨hπc, ?_⟩
    apply Subtype.ext
    dsimp only [g]
    rw [dite_eq_left hπc]
    exact heq

/-- Odd moments of `limitGen k` vanish under `(limitSkProbSpace hk hM).canonicalState`. -/
theorem canonicalState_prod_eq_zero_of_odd {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k L : ℕ} [NeZero L] (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hodd : ¬ Even L)
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool) :
    (limitSkProbSpace hk hM).canonicalState
        (List.ofFn fun ℓ : Fin L ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ)).prod = 0 := by
  rw [canonicalState_prod_eq_sum_pairingContribWeight hk hM σ ε]
  refine Finset.sum_eq_zero fun ξ hξ ↦ ?_
  have hpair := (Finset.mem_filter.1 hξ).2
  have hcard := hpair.card_eq_two_mul
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  exact absurd ⟨ξ.1.parts.card, by omega⟩ hodd

private lemma hypergraphWeightLimit_contract_eq {k m : ℕ} [NeZero m]
    (σ : Fin (m + 2) → Equiv.Perm (Fin (2 * k))) (ε : Fin (m + 2) → Bool)
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin (m + 2))))
    (ξ : Finpartition (Finset.univ : Finset (Fin (m + 2))))
    (i : ℕ) (hi : i + 1 < m + 2)
    (hB : ({⟨i, by omega⟩, ⟨i + 1, hi⟩} : Finset (Fin (m + 2))) ∈ ξ.parts)
    (η : Equiv.Perm (Fin k))
    (hglue : ∀ r : Fin k,
      π.part (r, ⟨(i + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩) = π.part (η r, ⟨i, by omega⟩))
    (hξ_eq : inducedEdgePartition ((stripHypergraph k (m + 2) σ ε).quotient π) = ξ)
    (c : ℝ) (c' : ℂ) :
    hypergraphWeightLimit ((stripHypergraph k (m + 2) σ ε).quotient π) c c' =
      (if ε ⟨i, by omega⟩ = ε ⟨i + 1, hi⟩ then
         if ε ⟨i, by omega⟩ then star c' else c'
       else (c : ℂ)) *
        hypergraphWeightLimit
          ((stripHypergraph k m (contractPerm σ ε i η) (contractAdj ε i)).quotient
            (contractVertPart π i)) c c' := by
  set T := stripHypergraph k (m + 2) σ ε
  set T' := stripHypergraph k m (contractPerm σ ε i η) (contractAdj ε i)
  set π' := contractVertPart π i
  obtain ⟨hφ_inj, hφ_eq⟩ := contract_entryTuple_correspondence σ ε π i hi η hglue
  let φ : π'.parts → π.parts := fun B ↦
    ⟨π.part (contractVertMap k m i (π'.nonempty_of_mem_parts B.2).choose),
      π.part_mem.2 (Finset.mem_univ _)⟩
  change Function.Injective φ at hφ_inj
  change ∀ x : Fin m, φ ∘ entryTuple (T'.quotient π') x =
    entryTuple (T.quotient π) (skipPairEmb i x) at hφ_eq
  let ψ : (Fin (2 * k) → π'.parts) → (Fin (2 * k) → π.parts) := fun cls ↦ φ ∘ cls
  have hψ_inj : Function.Injective ψ := fun c₁ c₂ hc ↦
    funext fun r ↦ hφ_inj (congrFun hc r)
  let e₀ : Fin (m + 2) := ⟨i, by omega⟩
  let e₁ : Fin (m + 2) := ⟨i + 1, hi⟩
  have hne₀₁ : e₀ ≠ e₁ := Fin.ne_of_val_ne (by simp [e₀, e₁])
  let cls₀ : Fin (2 * k) → π.parts := entryTuple (T.quotient π) e₀
  have hξ_part : ξ.part e₀ = {e₀, e₁} := ξ.part_eq_of_mem hB (Finset.mem_insert_self _ _)
  have hcls₀_edges : depClassEdges (T.quotient π) cls₀ = {e₀, e₁} := by
    ext e
    rw [mem_depClassEdges_iff, eq_comm, ← mem_part_inducedEdgePartition_iff, hξ_eq, hξ_part]
  have hcls₀_notMem : cls₀ ∉ (depClasses (T'.quotient π')).image ψ := by
    intro hmem
    obtain ⟨cls', hcls', hceq⟩ := Finset.mem_image.1 hmem
    obtain ⟨x, rfl⟩ := (mem_depClasses_iff _ _).1 hcls'
    have he_eq : entryTuple (T.quotient π) (skipPairEmb i x) = cls₀ := by
      dsimp only [ψ] at hceq; rwa [hφ_eq x] at hceq
    have hx_mem : skipPairEmb i x ∈ ({e₀, e₁} : Finset (Fin (m + 2))) := by
      rw [← hcls₀_edges, mem_depClassEdges_iff]; exact he_eq
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, e₀, e₁] at hx_mem
    have := skipPairEmb_ne_pair i x
    omega
  have hdeps : depClasses (T.quotient π) =
      insert cls₀ ((depClasses (T'.quotient π')).image ψ) := by
    ext cls
    simp only [Finset.mem_insert, Finset.mem_image, mem_depClasses_iff]
    constructor
    · rintro ⟨e, rfl⟩
      by_cases he : e = e₀ ∨ e = e₁
      · refine Or.inl ?_
        have hmem : e ∈ ({e₀, e₁} : Finset (Fin (m + 2))) := by
          rcases he with rfl | rfl <;> simp
        rw [← hcls₀_edges, mem_depClassEdges_iff] at hmem
        exact hmem
      · simp only [not_or, Fin.ext_iff] at he
        obtain ⟨x, rfl⟩ := exists_skipPairEmb_eq i hi he
        exact Or.inr ⟨entryTuple (T'.quotient π') x, ⟨x, rfl⟩, hφ_eq x⟩
    · rintro (rfl | ⟨cls', ⟨x, rfl⟩, rfl⟩)
      · exact ⟨e₀, rfl⟩
      · exact ⟨skipPairEmb i x, (hφ_eq x).symm⟩
  rw [hypergraphWeightLimit_def, hypergraphWeightLimit_def, hdeps,
    Finset.prod_insert hcls₀_notMem, Finset.prod_image (fun a _ b _ h ↦ hψ_inj h)]
  congr 1
  · have hfac := pair_depClass_factor_eq (T.quotient π) c c' cls₀ e₀ e₁ hne₀₁ hcls₀_edges
    simpa [T] using hfac
  · refine Finset.prod_congr rfl fun cls' hcls' ↦ ?_
    obtain ⟨x₀, rfl⟩ := (mem_depClasses_iff _ _).1 hcls'
    have h_edges : depClassEdges (T.quotient π) (ψ (entryTuple (T'.quotient π') x₀)) =
        (depClassEdges (T'.quotient π') (entryTuple (T'.quotient π') x₀)).image
          (skipPairEmb i) := by
      ext e
      simp only [Finset.mem_image, mem_depClassEdges_iff]
      constructor
      · intro he
        by_cases hep : e.val = i ∨ e.val = i + 1
        · have he_mem : e ∈ ({e₀, e₁} : Finset (Fin (m + 2))) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hep with h | h <;> [left; right] <;> exact Fin.ext h
          rw [← hcls₀_edges, mem_depClassEdges_iff] at he_mem
          exact absurd (he_mem.symm.trans he) fun h ↦
            hcls₀_notMem (Finset.mem_image.2 ⟨_, hcls', h.symm⟩)
        · simp only [not_or] at hep
          obtain ⟨x, rfl⟩ := exists_skipPairEmb_eq i hi hep
          refine ⟨x, ?_, rfl⟩
          apply hψ_inj
          dsimp only [ψ] at he ⊢
          rwa [hφ_eq x]
      · rintro ⟨x, hx, rfl⟩
        rw [← hφ_eq x]
        exact congrArg ψ hx
    have hcard_eq :
        (depClassEdges (T.quotient π) (ψ (entryTuple (T'.quotient π') x₀))).card =
          (depClassEdges (T'.quotient π') (entryTuple (T'.quotient π') x₀)).card := by
      rw [h_edges, Finset.card_image_of_injective _ (skipPairEmb i).injective]
    have hpos_eq :
        depClassPosCount (T.quotient π) (ψ (entryTuple (T'.quotient π') x₀)) =
          depClassPosCount (T'.quotient π') (entryTuple (T'.quotient π') x₀) := by
      rw [depClassPosCount_def, depClassPosCount_def, h_edges, Finset.filter_image,
        Finset.card_image_of_injective _ (skipPairEmb i).injective]
      simp only [quotient_adj, T, T', stripHypergraph_adj, contractAdj_apply]
    rw [hcard_eq, hpos_eq]

/-- Shift permutation absorbing right multiplication by `groupAlgBasis k η` into `σ` while
preserving the adjoint flag `ε`. -/
def absorbRightPerm {k : ℕ} (σ : Equiv.Perm (Fin (2 * k))) (ε : Bool)
    (η : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2 * k)) :=
  (if ε then permGluing η⁻¹ 1 else permGluing 1 η⁻¹) * σ

theorem absorbRightPerm_def {k : ℕ} (σ : Equiv.Perm (Fin (2 * k))) (ε : Bool)
    (η : Equiv.Perm (Fin k)) :
    absorbRightPerm σ ε η = (if ε then permGluing η⁻¹ 1 else permGluing 1 η⁻¹) * σ := by
  rw [absorbRightPerm]

theorem withStar_limitGen_mul_limitIncl (k : ℕ) (σ : Equiv.Perm (Fin (2 * k)))
    (ε : Bool) (η : Equiv.Perm (Fin k)) :
    StarPolynomial.withStar (limitGen k) (σ, ε) * limitIncl k (groupAlgBasis k η) =
      StarPolynomial.withStar (limitGen k) (absorbRightPerm σ ε η, ε) := by
  cases ε
  · have h := limitIncl_mul_limitGen_mul_star k 1 η⁻¹ σ
    rw [groupAlgBasis_one, map_one, one_mul, ← map_star, groupAlgBasis_star, inv_inv] at h
    simpa [absorbRightPerm_def] using h
  · have h := limitIncl_mul_star_limitGen_mul_star k 1 η⁻¹ σ
    rw [groupAlgBasis_one, map_one, one_mul, ← map_star, groupAlgBasis_star, inv_inv] at h
    simpa [absorbRightPerm_def] using h

private lemma ncExtension_opValCumulant_update_sum {k n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    [StarRing A] [StarModule ℂ A] (S : SkProbSpace k A) (ξ : NCFin n) (a : Fin n → A)
    (p : Fin n) {ι : Type*} (s : Finset ι) (g : ι → A) :
    ncExtension S.incl (opValCumulant S) ξ (Function.update a p (∑ i ∈ s, g i)) =
      ∑ i ∈ s, ncExtension S.incl (opValCumulant S) ξ (Function.update a p (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using ncExtension_opValCumulant_update_smul S ξ a p 0 0
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx,
      ncExtension_opValCumulant_update_add, ih]

/-- Full `\label{LoomLemma}` identity for `pairingContribWeight`: for all $L \ge 1$ and every
noncrossing pairing $\xi \in \mathrm{NC}_2(L)$, `pairingContribWeight k σ ε ξ c c'` equals
$\phi(\mathcal{K}_\xi(m_{\sigma_1}^{\varepsilon_1}, \dots, m_{\sigma_L}^{\varepsilon_L}))$. -/
theorem pairingContribWeight_eq_unitCoeff_ncExtension {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    ∀ (L : ℕ) [NeZero L] (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
      (ξ : NCFin L), ξ.1.IsPairing →
      pairingContribWeight k σ ε ξ c c' =
        unitCoeff (ncExtension (limitIncl k) (opValCumulant (limitSkProbSpace hk hM)) ξ
          (fun ℓ ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ))) := by
  intro L
  induction L using Nat.strong_induction_on with | _ L ih =>
  intro _ σ ε ξ hpair
  set S := limitSkProbSpace hk hM
  have hcard_L : L = 2 * ξ.1.parts.card := by
    simpa [Finset.card_univ, Fintype.card_fin] using hpair.card_eq_two_mul
  have hL_pos : 0 < L := NeZero.pos L
  rcases show L = 2 ∨ 4 ≤ L by omega with rfl | hL4
  · obtain rfl : ξ = ⊤ := Subtype.ext <|
      (Finpartition.card_parts_eq_one_iff Finset.univ_nonempty.ne_empty).1 (by omega)
    rw [ncExtension_top Nat.two_pos, opValCumulant_two]
    have hcent0 : S.condExp (StarPolynomial.withStar (limitGen k) (σ 0, ε 0)) = 0 := by
      simpa [S] using (isSkCentered_limitGen hk hM).condExp_withStar_eq_zero (σ 0, ε 0) 1 1
    rw [hcent0, zero_mul, sub_zero, ← SkProbSpace.canonicalState_def,
      limitCanonicalState_withStar_mul hk hM (σ 0) (σ 1) (ε 0) (ε 1)]
    rw [pairingContribWeight_def]
    set T := stripHypergraph k 2 σ ε
    by_cases hm : pairTwistMatch k (σ 0) (ε 0) (σ 1) (ε 1) 1
    · simp only [hm, ↓reduceIte]
      have hπ_bot : IsContributingPartition T ⊥ :=
        (isContributingPartition_two_iff hk σ ε ⊥).2 ⟨rfl, hm⟩
      have hT_top : inducedEdgePartition (T.quotient ⊥) = (⊤ : NCFin 2).1 := by
        have hcard1 : (inducedEdgePartition (T.quotient ⊥)).parts.card = 1 := by
          have := ((isPairing_inducedEdgePartition_iff (T.quotient ⊥)).2
            ((isContributingPartition_iff T ⊥).1 hπ_bot).2).card_eq_two_mul
          simp only [Finset.card_univ, Fintype.card_fin] at this
          omega
        exact (Finpartition.card_parts_eq_one_iff Finset.univ_nonempty.ne_empty).1 hcard1
      have hfilt : (Finset.univ.filter fun π ↦ IsContributingPartition T π ∧
          inducedEdgePartition (T.quotient π) = (⊤ : NCFin 2).1) = {⊥} := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨hπ, _⟩ ↦ ((isContributingPartition_two_iff hk σ ε π).1 hπ).1,
          fun h ↦ h ▸ ⟨hπ_bot, hT_top⟩⟩
      rw [hfilt, Finset.sum_singleton]
      have heq01 : entryTuple (T.quotient ⊥) 0 = entryTuple (T.quotient ⊥) 1 := by
        rw [← mem_part_inducedEdgePartition_iff, hT_top, NoncrossingPartition.coe_top,
          Finpartition.part_top (Finset.mem_univ _)]
        exact Finset.mem_univ _
      have hdeps : depClasses (T.quotient ⊥) = {entryTuple (T.quotient ⊥) 0} := by
        ext cls; simp only [mem_depClasses_iff, Finset.mem_singleton]
        exact ⟨fun ⟨e, he⟩ ↦ by fin_cases e <;> simp [← he, heq01], fun h ↦ ⟨0, h.symm⟩⟩
      have hedges : depClassEdges (T.quotient ⊥) (entryTuple (T.quotient ⊥) 0) = {0, 1} := by
        ext e; simp only [mem_depClassEdges_iff, Finset.mem_insert, Finset.mem_singleton]
        fin_cases e <;> simp [heq01]
      have hne01 : (0 : Fin 2) ≠ 1 := Fin.ne_of_val_ne Nat.zero_ne_one
      rw [hypergraphWeightLimit_def, hdeps, Finset.prod_singleton]
      simpa [T] using pair_depClass_factor_eq (T.quotient ⊥) c c'
        (entryTuple (T.quotient ⊥) 0) 0 1 hne01 hedges
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun π hπ ↦ ?_
      exact absurd ((isContributingPartition_two_iff hk σ ε π).1
        (Finset.mem_filter.1 hπ).2.1).2 hm
  · obtain ⟨m, rfl⟩ : ∃ m, L = m + 4 := ⟨L - 4, by omega⟩
    let a : Fin (m + 4) → LimitAlg k :=
      fun ℓ ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ)
    obtain ⟨i, hi, ξ', hB, hmin, hξ'_pair, hξ'_part, hnc⟩ :=
      exists_min_adjacent_pair_and_ncExtension_isPairing (limitIncl k) (opValCumulant S) hpair
    have hf_skip : ∀ r : Fin (m + 2),
        (if r.val < i then (⟨r.val, by omega⟩ : Fin (m + 4)) else ⟨r.val + 2, by omega⟩) =
          skipPairEmb i r := fun r ↦ Fin.ext (by
      change (if r.val < i then (⟨r.val, by omega⟩ : Fin (m + 4))
        else ⟨r.val + 2, by omega⟩).val = (skipPairEmb i r).val
      rw [skipPairEmb_val]; split_ifs <;> rfl)
    have hξ'_eq : ξ'.1 = contractEdgePartition ξ.1 i := by
      apply Finpartition.ext_of_part; intro x _; ext y
      rw [mem_part_contractEdgePartition_iff]
      simpa [hf_skip x, hf_skip y] using hξ'_part x y
    let e₀ : Fin (m + 4) := ⟨i, by omega⟩
    let e₁ : Fin (m + 4) := ⟨i + 1, hi⟩
    set T := stripHypergraph k (m + 4) σ ε
    let P_orig := Finset.univ.filter
      (fun π : Finpartition (Finset.univ : Finset (Fin k × Fin (m + 4))) ↦
        IsContributingPartition T π ∧ inducedEdgePartition (T.quotient π) = ξ.1)
    let P_eta := (Finset.univ : Finset (Equiv.Perm (Fin k))).filter
      (fun η ↦ pairTwistMatch k (σ e₀) (ε e₀) (σ e₁) (ε e₁) η)
    let P_cont (η : Equiv.Perm (Fin k)) :=
      Finset.univ.filter (fun π' : Finpartition (Finset.univ : Finset (Fin k × Fin (m + 2))) ↦
        IsContributingPartition (stripHypergraph k (m + 2) (contractPerm σ ε i η)
          (contractAdj ε i)) π' ∧
        inducedEdgePartition ((stripHypergraph k (m + 2) (contractPerm σ ε i η)
          (contractAdj ε i)).quotient π') = ξ'.1)
    let pairFactor : ℂ :=
      if ε e₀ = ε e₁ then (if ε e₀ then star c' else c') else (c : ℂ)
    have hbij : pairingContribWeight k σ ε ξ c c' =
        ∑ η ∈ P_eta, pairFactor * pairingContribWeight k (contractPerm σ ε i η)
          (contractAdj ε i) ξ' c c' := by
      rw [pairingContribWeight_def]
      change (∑ π ∈ P_orig, hypergraphWeightLimit (T.quotient π) c c') =
        ∑ η ∈ P_eta, pairFactor * pairingContribWeight k (contractPerm σ ε i η)
          (contractAdj ε i) ξ' c c'
      have hsig : (∑ η ∈ P_eta, pairFactor * pairingContribWeight k (contractPerm σ ε i η)
          (contractAdj ε i) ξ' c c') =
          ∑ p ∈ P_eta.sigma P_cont,
            pairFactor * hypergraphWeightLimit ((stripHypergraph k (m + 2)
              (contractPerm σ ε i p.1) (contractAdj ε i)).quotient p.2) c c' := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [pairingContribWeight_def, Finset.mul_sum]
      rw [hsig]
      refine Finset.sum_bij
        (fun π hπ ↦
          let hπc := (Finset.mem_filter.1 hπ).2.1
          ⟨firstBacktrackTwist hk σ ε π hπc, contractVertPart π i⟩)
        (fun π hπ ↦ ?_) (fun π₁ hπ₁ π₂ hπ₂ heq ↦ ?_) (fun p hp ↦ ?_) (fun π hπ ↦ ?_)
      · obtain ⟨hπc, hπξ⟩ := (Finset.mem_filter.1 hπ).2
        have hb := firstBacktrack_eq_of_first_adjacent_block hk hπc i hi
          (hπξ ▸ hB) (fun j hj h ↦ hmin j hj (hπξ ▸ h))
        have hc := firstBacktrack_col_props hk hπc i hi hb
        have hct := contract_isContributingPartition hπc i hi
          (firstBacktrackTwist hk σ ε π hπc) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
        have hmatch := firstBacktrackTwist_pairTwistMatch hk hπc
        simp only [hb] at hmatch
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hmatch⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hct.1, by rw [hct.2, hπξ, hξ'_eq]⟩⟩
      · obtain ⟨hπ₁c, hπ₁ξ⟩ := (Finset.mem_filter.1 hπ₁).2
        obtain ⟨hπ₂c, hπ₂ξ⟩ := (Finset.mem_filter.1 hπ₂).2
        have hb₁ := firstBacktrack_eq_of_first_adjacent_block hk hπ₁c i hi
          (hπ₁ξ ▸ hB) (fun j hj h ↦ hmin j hj (hπ₁ξ ▸ h))
        have hb₂ := firstBacktrack_eq_of_first_adjacent_block hk hπ₂c i hi
          (hπ₂ξ ▸ hB) (fun j hj h ↦ hmin j hj (hπ₂ξ ▸ h))
        have hc₁ := firstBacktrack_col_props hk hπ₁c i hi hb₁
        have hc₂ := firstBacktrack_col_props hk hπ₂c i hi hb₂
        have hη : firstBacktrackTwist hk σ ε π₁ hπ₁c = firstBacktrackTwist hk σ ε π₂ hπ₂c :=
          congrArg Sigma.fst heq
        have hct : contractVertPart π₁ i = contractVertPart π₂ i := by
          have := congrArg Sigma.snd heq
          simpa using this
        rw [← expandVertPart_contractVertPart π₁ i hi _ hc₁.2.1 hc₁.2.2.1 hc₁.2.2.2,
          ← expandVertPart_contractVertPart π₂ i hi _ hc₂.2.1 hc₂.2.2.1 hc₂.2.2.2, hη, hct]
      · obtain ⟨η, π'⟩ := p
        obtain ⟨hη, hπ'⟩ := Finset.mem_sigma.1 hp
        have hmatch := (Finset.mem_filter.1 hη).2
        obtain ⟨hπ'c, hπ'ξ⟩ := (Finset.mem_filter.1 hπ').2
        have hexp := expand_isContributingPartition hk ξ.1 i hi hB hmatch hπ'c
          (hπ'ξ.trans hξ'_eq)
        set π := expandVertPart π' i hi η
        have hb := firstBacktrack_eq_of_first_adjacent_block hk hexp.1 i hi
          (hexp.2.1 ▸ hB) (fun j hj h ↦ hmin j hj (hexp.2.1 ▸ h))
        have hη_eq : firstBacktrackTwist hk σ ε π hexp.1 = η :=
          (firstBacktrack_pairs_pred hk hexp.1).2.2.1.unique (firstBacktrackTwist_spec hk hexp.1)
            (fun r ↦ by simpa [hb] using hexp.2.2 r)
        refine ⟨π, Finset.mem_filter.2 ⟨Finset.mem_univ _, hexp.1, hexp.2.1⟩, ?_⟩
        refine Sigma.ext hη_eq ?_
        exact heq_of_eq (contractVertPart_expandVertPart π' i hi η)
      · obtain ⟨hπc, hπξ⟩ := (Finset.mem_filter.1 hπ).2
        have hb := firstBacktrack_eq_of_first_adjacent_block hk hπc i hi
          (hπξ ▸ hB) (fun j hj h ↦ hmin j hj (hπξ ▸ h))
        have hc := firstBacktrack_col_props hk hπc i hi hb
        exact hypergraphWeightLimit_contract_eq (m := m + 2) σ ε π ξ.1 i hi hB
          (firstBacktrackTwist hk σ ε π hπc) hc.2.1 hπξ c c'
    have hsum_eta : pairingContribWeight k σ ε ξ c c' =
        ∑ η : Equiv.Perm (Fin k),
          (if pairTwistMatch k (σ e₀) (ε e₀) (σ e₁) (ε e₁) η then pairFactor else 0) *
            pairingContribWeight k (contractPerm σ ε i η) (contractAdj ε i) ξ' c c' := by
      rw [hbij]
      conv_rhs => arg 2; ext η; rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
    have hIH : ∀ η : Equiv.Perm (Fin k),
        pairingContribWeight k (contractPerm σ ε i η) (contractAdj ε i) ξ' c c' =
          unitCoeff (ncExtension (limitIncl k) (opValCumulant S) ξ'
            (fun ℓ ↦ StarPolynomial.withStar (limitGen k)
              (contractPerm σ ε i η ℓ, contractAdj ε i ℓ))) := fun η ↦
      ih (m + 2) (by omega) (contractPerm σ ε i η) (contractAdj ε i) ξ' hξ'_pair
    simp_rw [hIH] at hsum_eta
    have hbVal_eq :
        opValCumulant S 2 ![a e₀, a e₁] =
          ∑ η : Equiv.Perm (Fin k),
            (if pairTwistMatch k (σ e₀) (ε e₀) (σ e₁) (ε e₁) η then pairFactor else 0) •
              groupAlgBasis k η := by
      rw [opValCumulant_two]
      have hcent0 : S.condExp (a e₀) = 0 := by
        simpa [S, a] using (isSkCentered_limitGen hk hM).condExp_withStar_eq_zero (σ e₀, ε e₀) 1 1
      rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hcent0, zero_mul,
        sub_zero]
      have hcov := limitCondExp_withStar_mul_incl_mul_withStar hk hM (σ e₀) (σ e₁) (ε e₀) (ε e₁) 1
      simp only [groupAlgBasis_one, map_one, mul_one] at hcov
      rw [show S.condExp (a e₀ * a e₁) = limitCondExp hk hM
          (StarPolynomial.withStar (limitGen k) (σ e₀, ε e₀) *
            StarPolynomial.withStar (limitGen k) (σ e₁, ε e₁)) by
        simp [S, a, limitSkProbSpace_condExp], hcov]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      simp [pairTwistMatch_iff, pairFactor]
    have hnc_a := hnc a
    have hcomp : (a ∘ fun r : Fin (m + 2) ↦
        if r.val < i then (⟨r.val, by omega⟩ : Fin (m + 4)) else ⟨r.val + 2, by omega⟩) =
        a ∘ skipPairEmb i := funext fun r ↦ congrArg a (hf_skip r)
    dsimp only at hnc_a
    rw [hcomp] at hnc_a
    rw [hsum_eta, hnc_a]
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceIte]
      have hupd_eq :
          Function.update (a ∘ skipPairEmb i) ⟨i - 1, by omega⟩
              (a ⟨i - 1, by omega⟩ * limitIncl k (opValCumulant S 2 ![a e₀, a e₁])) =
            Function.update (a ∘ skipPairEmb i) ⟨i - 1, by omega⟩
              (∑ η : Equiv.Perm (Fin k),
                (if pairTwistMatch k (σ e₀) (ε e₀) (σ e₁) (ε e₁) η then pairFactor else 0) •
                  (a ⟨i - 1, by omega⟩ * limitIncl k (groupAlgBasis k η))) := by
        rw [hbVal_eq, map_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [map_smul, mul_smul_comm]
      have hincl : S.incl = limitIncl k := limitSkProbSpace_incl hk hM
      have hsum_upd := ncExtension_opValCumulant_update_sum S ξ' (a ∘ skipPairEmb i)
        ⟨i - 1, by omega⟩ Finset.univ (fun η ↦
          (if pairTwistMatch k (σ e₀) (ε e₀) (σ e₁) (ε e₁) η then pairFactor else 0) •
            (a ⟨i - 1, by omega⟩ * limitIncl k (groupAlgBasis k η)))
      rw [hincl] at hsum_upd
      rw [hupd_eq, hsum_upd, map_sum]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      have hsmul_upd := ncExtension_opValCumulant_update_smul S ξ' (a ∘ skipPairEmb i)
        ⟨i - 1, by omega⟩
        (if pairTwistMatch k (σ e₀) (ε e₀) (σ e₁) (ε e₁) η then pairFactor else 0)
        (a ⟨i - 1, by omega⟩ * limitIncl k (groupAlgBasis k η))
      rw [hincl] at hsmul_upd
      rw [hsmul_upd, map_smul, smul_eq_mul]
      congr 2
      have hfun_eq :
          Function.update (a ∘ skipPairEmb i) ⟨i - 1, by omega⟩
              (a ⟨i - 1, by omega⟩ * limitIncl k (groupAlgBasis k η)) =
            fun ℓ ↦ StarPolynomial.withStar (limitGen k)
              (contractPerm σ ε i η ℓ, contractAdj ε i ℓ) := by
        funext ℓ
        by_cases hℓ : ℓ = ⟨i - 1, by omega⟩
        · subst hℓ
          have hval : (⟨i - 1, by omega⟩ : Fin (m + 2)).val =
              if i = 0 then m + 2 - 1 else i - 1 := by simp [show i ≠ 0 by omega]
          have hskip_val :
              (skipPairEmb i ⟨i - 1, by omega⟩ : Fin (m + 4)) = ⟨i - 1, by omega⟩ :=
            Fin.ext (by rw [skipPairEmb_val, ite_eq_left (by change i - 1 < i; omega)])
          rw [Function.update_self, contractPerm_def, contractAdj_apply,
            ite_eq_left hval, hskip_val]
          change StarPolynomial.withStar (limitGen k) (σ ⟨i - 1, by omega⟩, ε ⟨i - 1, by omega⟩) *
              limitIncl k (groupAlgBasis k η) = _
          rw [withStar_limitGen_mul_limitIncl, absorbRightPerm_def]
        · have hval : ℓ.val ≠ if i = 0 then m + 2 - 1 else i - 1 := fun h ↦ hℓ <| by
            apply Fin.ext; simpa [show i ≠ 0 by omega] using h
          rw [Function.update_of_ne hℓ, Function.comp_apply, contractPerm_def, contractAdj_apply,
            ite_eq_right hval]
      rw [hfun_eq]
    · have hi_zero : i = 0 := by omega
      simp only [hi0, ↓reduceIte]
      have ha2 : a ⟨2, by omega⟩ = (a ∘ skipPairEmb i) ⟨0, by omega⟩ := by
        have hs : (skipPairEmb i ⟨0, by omega⟩ : Fin (m + 4)) = ⟨2, by omega⟩ := Fin.ext (by
          rw [skipPairEmb_val, hi_zero, ite_eq_right (by change ¬ (0 : ℕ) < 0; omega)])
        rw [Function.comp_apply, hs]
      rw [ha2]
      have ho1 := isBimoduleMultilinear_mul_left
        ((isBimoduleMultilinear_all S (m + 2) (by omega)).2 ξ') (by omega)
        (a ∘ skipPairEmb i) (opValCumulant S 2 ![a e₀, a e₁])
      dsimp only [e₀, e₁] at ho1
      rw [limitSkProbSpace_incl hk hM] at ho1
      rw [ho1, hbVal_eq, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul]
      congr 1
      rw [unitCoeff_mul_comm]
      have ho2 := isBimoduleMultilinear_mul_right
        ((isBimoduleMultilinear_all S (m + 2) (by omega)).2 ξ') (by omega)
        (a ∘ skipPairEmb i) (groupAlgBasis k η)
      have hlast : (⟨m + 2 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin (m + 2)) =
          Fin.last (m + 1) := rfl
      rw [limitSkProbSpace_incl hk hM, hlast] at ho2
      rw [ho2.symm]
      congr 1
      have hfun_eq :
          Function.update (a ∘ skipPairEmb i) (Fin.last (m + 1))
              ((a ∘ skipPairEmb i) (Fin.last (m + 1)) * limitIncl k (groupAlgBasis k η)) =
            fun ℓ ↦ StarPolynomial.withStar (limitGen k)
              (contractPerm σ ε i η ℓ, contractAdj ε i ℓ) := by
        funext ℓ
        by_cases hℓ : ℓ = Fin.last (m + 1)
        · subst hℓ
          have hval : (Fin.last (m + 1) : Fin (m + 2)).val =
              if i = 0 then m + 2 - 1 else i - 1 := by simp [hi_zero]
          rw [Function.update_self, contractPerm_def, contractAdj_apply, ite_eq_left hval,
            Function.comp_apply]
          change StarPolynomial.withStar (limitGen k)
              (σ (skipPairEmb i (Fin.last (m + 1))), ε (skipPairEmb i (Fin.last (m + 1)))) *
              limitIncl k (groupAlgBasis k η) = _
          rw [withStar_limitGen_mul_limitIncl, absorbRightPerm_def]
        · have hval : ℓ.val ≠ if i = 0 then m + 2 - 1 else i - 1 := fun h ↦ hℓ <| by
            apply Fin.ext; simpa [hi_zero] using h
          rw [Function.update_of_ne hℓ, Function.comp_apply, contractPerm_def, contractAdj_apply,
            ite_eq_right hval]
      rw [hfun_eq]

/-- Scalar pairing expansion: for all $L \ge 1$,
$\phi(\prod_\ell m_{\sigma_\ell}^{\varepsilon_\ell}) =
\sum_{\xi \in \mathrm{NC}_2(L)} \phi(\mathcal{K}_\xi(m_{\sigma_1}^{\varepsilon_1}, \dots,
m_{\sigma_L}^{\varepsilon_L}))$. -/
theorem loomLemma_canonicalState {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k L : ℕ} [NeZero L] (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool) :
    (limitSkProbSpace hk hM).canonicalState
        (List.ofFn fun ℓ : Fin L ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ)).prod =
      ∑ ξ ∈ (Finset.univ : Finset (NCFin L)).filter (fun ξ ↦ ξ.1.IsPairing),
        unitCoeff (ncExtension (limitIncl k) (opValCumulant (limitSkProbSpace hk hM)) ξ
          (fun ℓ ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ))) := by
  rw [canonicalState_prod_eq_sum_pairingContribWeight hk hM σ ε]
  refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
  exact pairingContribWeight_eq_unitCoeff_ncExtension hk hM L σ ε ξ (Finset.mem_filter.1 hξ).2

private lemma list_ofFn_mul_last {n : ℕ} {A : Type*} [Monoid A] (a : Fin (n + 1) → A) (z : A) :
    (List.ofFn a).prod * z =
      (List.ofFn (Function.update a (Fin.last n) (a (Fin.last n) * z))).prod := by
  induction n with
  | zero => simp [List.ofFn_succ]
  | succ m ih =>
    have h0 : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := Fin.last_pos.ne'
    have htail : (fun j : Fin (m + 1) ↦
        Function.update a (Fin.last (m + 1)) (a (Fin.last (m + 1)) * z) j.succ) =
        Function.update (a ∘ Fin.succ) (Fin.last m) ((a ∘ Fin.succ) (Fin.last m) * z) := by
      funext j
      by_cases hj : j = Fin.last m
      · subst hj
        change Function.update a (Fin.last (m + 1)) (a (Fin.last (m + 1)) * z)
            (Fin.last (m + 1)) = _
        rw [Function.update_self, Function.update_self]; rfl
      · have hs : j.succ ≠ Fin.last (m + 1) := fun h ↦ hj (Fin.succ_inj.1 h)
        rw [Function.update_of_ne hs, Function.update_of_ne hj, Function.comp_apply]
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, ih (fun j ↦ a j.succ)]
    conv_rhs => rw [List.ofFn_succ, List.prod_cons, Function.update_of_ne h0.symm]
    exact congrArg (a 0 * ·) (congrArg List.prod (congrArg List.ofFn htail.symm))

/-- Operator-valued pairing expansion: for all $L \ge 1$ and all
$(\sigma_\ell, \varepsilon_\ell, \eta_\ell)$,
$\mathcal{E}(\prod_\ell m_{\sigma_\ell}^{\varepsilon_\ell} u_{\eta_\ell}) =
\sum_{\xi \in \mathrm{NC}_2(L)} \mathcal{K}_\xi(\dots)$. -/
theorem loomLemma_limitCondExp {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k L : ℕ} [NeZero L] (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (η : Fin L → Equiv.Perm (Fin k)) :
    limitCondExp hk hM (List.ofFn fun ℓ : Fin L ↦
        StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) *
          limitIncl k (groupAlgBasis k (η ℓ))).prod =
      ∑ ξ ∈ (Finset.univ : Finset (NCFin L)).filter (fun ξ ↦ ξ.1.IsPairing),
        ncExtension (limitIncl k) (opValCumulant (limitSkProbSpace hk hM)) ξ
          (fun ℓ ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) *
            limitIncl k (groupAlgBasis k (η ℓ))) := by
  set S := limitSkProbSpace hk hM
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  subst hn
  let σ' : Fin (n + 1) → Equiv.Perm (Fin (2 * k)) := fun ℓ ↦ absorbRightPerm (σ ℓ) (ε ℓ) (η ℓ)
  let a : Fin (n + 1) → LimitAlg k := fun ℓ ↦ StarPolynomial.withStar (limitGen k) (σ' ℓ, ε ℓ)
  have ha_eq : (fun ℓ : Fin (n + 1) ↦
      StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) *
        limitIncl k (groupAlgBasis k (η ℓ))) = a :=
    funext fun ℓ ↦ withStar_limitGen_mul_limitIncl k (σ ℓ) (ε ℓ) (η ℓ)
  rw [ha_eq, ← limitSkProbSpace_condExp hk hM, S.condExp_eq_sum_canonicalState]
  have hterm : ∀ μ : Equiv.Perm (Fin k),
      S.canonicalState ((List.ofFn a).prod * S.incl (star (groupAlgBasis k μ))) =
        ∑ ξ ∈ (Finset.univ : Finset (NCFin (n + 1))).filter (fun ξ ↦ ξ.1.IsPairing),
          unitCoeff
            (ncExtension (limitIncl k) (opValCumulant S) ξ a * star (groupAlgBasis k μ)) := by
    intro μ
    let σ'' : Fin (n + 1) → Equiv.Perm (Fin (2 * k)) :=
      Function.update σ' (Fin.last n) (absorbRightPerm (σ' (Fin.last n)) (ε (Fin.last n)) μ⁻¹)
    have ha_upd :
        (fun ℓ : Fin (n + 1) ↦ StarPolynomial.withStar (limitGen k) (σ'' ℓ, ε ℓ)) =
          Function.update a (Fin.last n)
            (a (Fin.last n) * limitIncl k (star (groupAlgBasis k μ))) := by
      funext ℓ
      by_cases hℓ : ℓ = Fin.last n
      · subst hℓ
        rw [Function.update_self]
        dsimp only [a, σ'']
        rw [Function.update_self, groupAlgBasis_star, withStar_limitGen_mul_limitIncl]
      · rw [Function.update_of_ne hℓ]
        dsimp only [a, σ'']
        rw [Function.update_of_ne hℓ]
    have hprod_eq : (List.ofFn a).prod * S.incl (star (groupAlgBasis k μ)) =
        (List.ofFn fun ℓ : Fin (n + 1) ↦
          StarPolynomial.withStar (limitGen k) (σ'' ℓ, ε ℓ)).prod := by
      rw [list_ofFn_mul_last, ha_upd, limitSkProbSpace_incl]
    rw [hprod_eq]
    change (limitSkProbSpace hk hM).canonicalState _ = _
    rw [loomLemma_canonicalState hk hM σ'' ε]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [ha_upd]
    have ho := isBimoduleMultilinear_mul_right
      ((isBimoduleMultilinear_all S (n + 1) (Nat.succ_pos n)).2 ξ) (Nat.succ_pos n) a
      (star (groupAlgBasis k μ))
    have hlast : (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ : Fin (n + 1)) =
        Fin.last n := rfl
    rw [hlast, limitSkProbSpace_incl hk hM] at ho
    exact congrArg unitCoeff ho
  simp_rw [hterm, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hsum := Finset.sum_congr rfl fun μ (_ : μ ∈ Finset.univ) ↦
    congrArg (· • groupAlgBasis k μ)
      (unitCoeff_mul_star_groupAlgBasis (ncExtension (limitIncl k) (opValCumulant S) ξ a) μ)
  exact hsum.trans (groupAlg_eq_sum_basis _).symm

end LoomLemmaSection

section SkCircularityAndMainTh1

private lemma list_ofFn_prod_update {n : ℕ} {A : Type*} [Monoid A] (a : Fin n → A) (p : Fin n) :
    ∃ l r : A, ∀ z : A, (List.ofFn (Function.update a p z)).prod = l * z * r := by
  induction n with
  | zero => exact p.elim0
  | succ m ih =>
    refine Fin.cases ⟨1, (List.ofFn (a ∘ Fin.succ)).prod, fun z ↦ ?_⟩ (fun q ↦ ?_) p
    · rw [List.ofFn_succ, List.prod_cons, Function.update_self, one_mul]
      exact congrArg (z * ·) (congrArg List.prod (congrArg List.ofFn
        (funext fun j ↦ Function.update_of_ne (Fin.succ_ne_zero j) _ _)))
    · obtain ⟨l, r, hlr⟩ := ih (a ∘ Fin.succ) q; refine ⟨a 0 * l, r, fun z ↦ ?_⟩
      rw [List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero q).symm,
        show (fun i : Fin m ↦ Function.update a q.succ z i.succ) =
          Function.update (a ∘ Fin.succ) q z from funext fun j ↦ by
          by_cases hj : j = q; · subst hj; simp
          simp [Function.comp_apply, hj, Fin.succ_inj.not.2 hj], hlr z]
      simp only [mul_assoc]

private lemma multilinear_update_sum {n : ℕ} {C B : Type*} [Ring C] [Algebra ℂ C]
    [AddCommMonoid B] [Module ℂ B] (F : (Fin n → C) → B)
    (hadd : ∀ a p x y,
      F (Function.update a p (x + y)) = F (Function.update a p x) + F (Function.update a p y))
    (hsmul : ∀ a p (z : ℂ) x, F (Function.update a p (z • x)) = z • F (Function.update a p x))
    (a : Fin n → C) (p : Fin n) {ι : Type*} (s : Finset ι) (g : ι → C) :
    F (Function.update a p (∑ i ∈ s, g i)) = ∑ i ∈ s, F (Function.update a p (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hsmul a p 0 0
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hadd, ih]

private lemma multilinear_expand_slot {k n : ℕ} {C B : Type*} [Ring C] [Algebra ℂ C]
    [StarRing C] [AddCommMonoid B] [Module ℂ B] (F : (Fin n → C) → B)
    (hadd : ∀ a p x y,
      F (Function.update a p (x + y)) = F (Function.update a p x) + F (Function.update a p y))
    (hsmul : ∀ a p (z : ℂ) x, F (Function.update a p (z • x)) = z • F (Function.update a p x))
    (incl : SkAlg k →⋆ₐ[ℂ] C) (u : Fin n → C) (b' : Fin n → SkAlg k) (p : Fin n) :
    F (fun ℓ ↦ u ℓ * incl (b' ℓ)) = ∑ η : Equiv.Perm (Fin k),
      (b' p).coeff η • F (fun ℓ ↦ u ℓ * incl (Function.update b' p (groupAlgBasis k η) ℓ)) := by
  have harg : (fun ℓ ↦ u ℓ * incl (b' ℓ)) =
      Function.update (fun ℓ ↦ u ℓ * incl (b' ℓ)) p
        (∑ η : Equiv.Perm (Fin k), (b' p).coeff η • (u p * incl (groupAlgBasis k η))) := by
    refine (Function.update_eq_self p (fun ℓ ↦ u ℓ * incl (b' ℓ))).symm.trans <|
      congrArg (Function.update (fun ℓ ↦ u ℓ * incl (b' ℓ)) p) ?_
    conv_lhs => rw [groupAlg_eq_sum_basis (b' p), map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun η _ ↦ by rw [map_smul, mul_smul_comm]
  rw [harg, multilinear_update_sum F hadd hsmul]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [hsmul]
  refine congrArg ((b' p).coeff η • F ·) (funext fun ℓ ↦ ?_)
  by_cases ht : ℓ = p <;> simp [ht]

private lemma multilinear_eq_of_basis {k n : ℕ} {A₁ A₂ B : Type*}
    [Ring A₁] [Algebra ℂ A₁] [StarRing A₁] [Ring A₂] [Algebra ℂ A₂] [StarRing A₂]
    [AddCommMonoid B] [Module ℂ B] (F₁ : (Fin n → A₁) → B) (F₂ : (Fin n → A₂) → B)
    (hadd₁ : ∀ a p x y,
      F₁ (Function.update a p (x + y)) = F₁ (Function.update a p x) + F₁ (Function.update a p y))
    (hsmul₁ : ∀ a p (z : ℂ) x, F₁ (Function.update a p (z • x)) = z • F₁ (Function.update a p x))
    (hadd₂ : ∀ a p x y,
      F₂ (Function.update a p (x + y)) = F₂ (Function.update a p x) + F₂ (Function.update a p y))
    (hsmul₂ : ∀ a p (z : ℂ) x, F₂ (Function.update a p (z • x)) = z • F₂ (Function.update a p x))
    (incl₁ : SkAlg k →⋆ₐ[ℂ] A₁) (incl₂ : SkAlg k →⋆ₐ[ℂ] A₂) (u₁ : Fin n → A₁) (u₂ : Fin n → A₂)
    (hbasis : ∀ η : Fin n → Equiv.Perm (Fin k),
      F₁ (fun ℓ ↦ u₁ ℓ * incl₁ (groupAlgBasis k (η ℓ))) =
        F₂ (fun ℓ ↦ u₂ ℓ * incl₂ (groupAlgBasis k (η ℓ))))
    (b : Fin n → SkAlg k) :
    F₁ (fun ℓ ↦ u₁ ℓ * incl₁ (b ℓ)) = F₂ (fun ℓ ↦ u₂ ℓ * incl₂ (b ℓ)) := by
  have hind : ∀ r : ℕ, r ≤ n → ∀ b' : Fin n → SkAlg k,
      (∀ t : Fin n, r ≤ t.val → ∃ η : Equiv.Perm (Fin k), b' t = groupAlgBasis k η) →
      F₁ (fun ℓ ↦ u₁ ℓ * incl₁ (b' ℓ)) = F₂ (fun ℓ ↦ u₂ ℓ * incl₂ (b' ℓ)) := by
    intro r; induction r with
    | zero =>
      intro _ b' hb'
      choose η hη using fun t ↦ hb' t (Nat.zero_le _)
      simpa only [hη] using hbasis η
    | succ r ih =>
      intro hr b' hb'
      let p : Fin n := ⟨r, hr⟩
      rw [multilinear_expand_slot F₁ hadd₁ hsmul₁ incl₁ u₁ b' p,
        multilinear_expand_slot F₂ hadd₂ hsmul₂ incl₂ u₂ b' p]
      refine Finset.sum_congr rfl fun η _ ↦ congrArg _ <|
        ih (by omega) (Function.update b' p (groupAlgBasis k η)) fun t ht ↦ ?_
      by_cases ht' : t = p
      · subst ht'; exact ⟨η, Function.update_self _ _ _⟩
      · rw [Function.update_of_ne ht']
        exact hb' t (by have := Fin.ext_iff.not.1 ht'; dsimp [p] at this; omega)
  exact hind n le_rfl b (fun t ht ↦ absurd ht (not_le_of_gt t.isLt))

private lemma opValCumulant_eq_zero_of_basis {k n : ℕ} {J A : Type*} [Ring A] [Algebra ℂ A]
    [StarRing A] [StarModule ℂ A] (S : SkProbSpace k A) (m : J → A) (x : Fin n → J × Bool)
    (hbasis : ∀ η : Fin n → Equiv.Perm (Fin k),
      opValCumulant S n
        (fun t ↦ StarPolynomial.withStar m (x t) * S.incl (groupAlgBasis k (η t))) = 0)
    (b : Fin n → SkAlg k) :
    opValCumulant S n (fun t ↦ StarPolynomial.withStar m (x t) * S.incl (b t)) = 0 :=
  multilinear_eq_of_basis (opValCumulant S n) (fun _ : Fin n → A ↦ (0 : SkAlg k))
    (opValCumulant_update_add S) (opValCumulant_update_smul S)
    (fun _ _ _ _ ↦ (add_zero 0).symm) (fun _ _ z _ ↦ (smul_zero z).symm)
    S.incl S.incl (fun t ↦ StarPolynomial.withStar m (x t))
    (fun t ↦ StarPolynomial.withStar m (x t)) hbasis b

private lemma opValCumulant_limitGen_basis_eq_zero {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    ∀ (L : ℕ), 3 ≤ L → ∀ (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
      (η : Fin L → Equiv.Perm (Fin k)),
      opValCumulant (limitSkProbSpace hk hM) L (fun ℓ ↦
        StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) *
          limitIncl k (groupAlgBasis k (η ℓ))) = 0 := by
  intro L; induction L using Nat.strong_induction_on with | _ L ih =>
  intro hL σ ε η
  set S := limitSkProbSpace hk hM
  have hLpos : 0 < L := by omega
  have : NeZero L := ⟨hLpos.ne'⟩
  let a : Fin L → LimitAlg k := fun ℓ ↦
    StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) * S.incl (groupAlgBasis k (η ℓ))
  have hmom := condExp_listProd_eq_sum_opValCumulant S hLpos a
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⊤ : NCFin L)),
    ncExtension_top hLpos] at hmom
  have htop_not : ¬ ((⊤ : NCFin L).1.IsPairing) := by
    intro hp
    have hc := Finpartition.isPairing_iff.1 hp Finset.univ <| by
      rw [NoncrossingPartition.coe_top,
        Finpartition.parts_top (Finset.univ_nonempty (α := Fin L)).ne_empty]
      exact Finset.mem_singleton_self _
    rw [Finset.card_univ, Fintype.card_fin] at hc; omega
  have hsub : (Finset.univ : Finset (NCFin L)).filter (fun ξ ↦ ξ.1.IsPairing) ⊆
      Finset.univ.erase (⊤ : NCFin L) := fun ξ hξ ↦
    Finset.mem_erase.2 ⟨fun htop ↦ htop_not (htop ▸ (Finset.mem_filter.1 hξ).2),
      Finset.mem_univ ξ⟩
  have hvan : ∀ ξ ∈ Finset.univ.erase (⊤ : NCFin L),
      ξ ∉ (Finset.univ : Finset (NCFin L)).filter (fun ξ ↦ ξ.1.IsPairing) →
      ncExtension S.incl (opValCumulant S) ξ a = 0 := by
    intro ξ hξ hnot
    have hnotP : ¬ ξ.1.IsPairing := fun hp ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ ξ, hp⟩)
    rw [Finpartition.isPairing_iff] at hnotP; push Not at hnotP
    obtain ⟨B, hB, hBcard⟩ := hnotP
    have hBpos : 0 < B.card := (ξ.1.nonempty_of_mem_parts hB).card_pos
    have hBlt : B.card < L := by
      refine lt_of_le_of_ne (B.card_le_univ.trans_eq (Fintype.card_fin L)) fun hBL ↦ ?_
      have hBu : B = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by simp [hBL])
      exact (Finset.mem_erase.1 hξ).1 (Subtype.ext (Finpartition.eq_top_of_mem_parts (hBu ▸ hB)))
    refine ncExtension_opValCumulant_eq_zero_of_block S ξ a hB fun c₀ c' ↦ ?_
    rcases eq_or_ne B.card 1 with h1 | hne1
    · have h1' : ∀ d (hd : d = 1) (f : Fin d → LimitAlg k),
          (∀ t : Fin d, f t = S.incl c₀ *
            StarPolynomial.withStar (limitGen k)
              (σ (B.orderEmbOfFin rfl ⟨0, hBpos⟩), ε (B.orderEmbOfFin rfl ⟨0, hBpos⟩)) *
            S.incl (groupAlgBasis k (η (B.orderEmbOfFin rfl ⟨0, hBpos⟩)) * c' ⟨0, hBpos⟩)) →
          opValCumulant S d f = 0 := by
        rintro _ rfl f hf; rw [opValCumulant_one, hf 0]
        exact (isSkCentered_limitGen hk hM).condExp_withStar_eq_zero _ _ _
      exact h1' B.card h1 _ fun t ↦ by
        have ht0 : t.val = 0 := by omega
        rw [ite_eq_left ht0, show t = ⟨0, hBpos⟩ from Fin.ext ht0, map_mul]
        simp only [a, mul_assoc]
    · set w : Fin B.card → LimitAlg k := fun t ↦
        StarPolynomial.withStar (limitGen k)
          (σ (B.orderEmbOfFin rfl t), ε (B.orderEmbOfFin rfl t)) *
          S.incl (groupAlgBasis k (η (B.orderEmbOfFin rfl t)) * c' t)
      have hrew : (fun t : Fin B.card ↦
          (if t.val = 0 then S.incl c₀ * a (B.orderEmbOfFin rfl t)
            else a (B.orderEmbOfFin rfl t)) * S.incl (c' t)) =
          Function.update w ⟨0, hBpos⟩ (S.incl c₀ * w ⟨0, hBpos⟩) := funext fun t ↦ by
        by_cases ht : t.val = 0
        · obtain rfl : t = ⟨0, hBpos⟩ := Fin.ext ht
          rw [ite_eq_left rfl, Function.update_self]; simp only [a, w, map_mul, mul_assoc]
        · rw [ite_eq_right ht, Function.update_of_ne (fun h ↦ ht (congrArg Fin.val h))]
          simp only [a, w, map_mul, mul_assoc]
      rw [hrew,
        isBimoduleMultilinear_mul_left (isBimoduleMultilinear_all S B.card hBpos).1 hBpos w c₀]
      have hw0 : opValCumulant S B.card w = 0 :=
        opValCumulant_eq_zero_of_basis S (limitGen k)
          (fun t ↦ (σ (B.orderEmbOfFin rfl t), ε (B.orderEmbOfFin rfl t)))
          (fun μ ↦ by rw [limitSkProbSpace_incl]; exact ih B.card hBlt (by omega) _ _ μ) _
      rw [hw0, mul_zero]
  have hsum_eq :
      ∑ ξ ∈ Finset.univ.erase (⊤ : NCFin L), ncExtension S.incl (opValCumulant S) ξ a =
        ∑ ξ ∈ (Finset.univ : Finset (NCFin L)).filter (fun ξ ↦ ξ.1.IsPairing),
          ncExtension S.incl (opValCumulant S) ξ a :=
    (Finset.sum_subset hsub hvan).symm
  have hloom := loomLemma_limitCondExp hk hM σ ε η
  simp only [← limitSkProbSpace_incl hk hM, ← limitSkProbSpace_condExp hk hM] at hloom
  rw [hsum_eq, ← hloom] at hmom
  have hres := add_right_cancel (hmom.symm.trans (zero_add _).symm)
  simpa only [S, a, limitSkProbSpace_incl] using hres

/-- Asymptotic $\mathfrak{S}_k$-circularity of `limitGen k` in `limitSkProbSpace hk hM`. -/
theorem isSkCircular_limitGen {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    IsSkCircular (limitSkProbSpace hk hM) (limitGen k) := by
  rw [isSkCircular_iff]; intro L hL x b
  exact opValCumulant_eq_zero_of_basis (limitSkProbSpace hk hM) (limitGen k) x
    (fun η ↦ by
      rw [limitSkProbSpace_incl]
      exact opValCumulant_limitGen_basis_eq_zero hk hM L hL
        (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ (x ℓ).2) η) b

private lemma condExp_listProd_update_add {k L : ℕ} {C : Type*} [Ring C] [Algebra ℂ C]
    [StarRing C] [StarModule ℂ C] (S' : SkProbSpace k C) (a : Fin L → C) (p : Fin L) (x y : C) :
    S'.condExp (List.ofFn (Function.update a p (x + y))).prod =
      S'.condExp (List.ofFn (Function.update a p x)).prod +
        S'.condExp (List.ofFn (Function.update a p y)).prod := by
  obtain ⟨l, r, hlr⟩ := list_ofFn_prod_update a p
  rw [hlr, hlr, hlr, mul_add, add_mul, map_add]

private lemma condExp_listProd_update_smul {k L : ℕ} {C : Type*} [Ring C] [Algebra ℂ C]
    [StarRing C] [StarModule ℂ C] (S' : SkProbSpace k C) (a : Fin L → C) (p : Fin L) (z : ℂ)
    (x : C) :
    S'.condExp (List.ofFn (Function.update a p (z • x))).prod =
      z • S'.condExp (List.ofFn (Function.update a p x)).prod := by
  obtain ⟨l, r, hlr⟩ := list_ofFn_prod_update a p
  rw [hlr, hlr, mul_smul_comm, smul_mul_assoc, map_smul]

/-- Transfer of conditional-expectation moments from any `(S, m)` satisfying `ConvergesInSkDist`
to `limitSkProbSpace hk hM`. -/
theorem condExp_listProd_eq_of_convergesInSkDist {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    {S : SkProbSpace k A} {m : Equiv.Perm (Fin (2 * k)) → A}
    (hconv : ConvergesInSkDist μ (fun N ω ↦ flattening (M N ω)) S m)
    {L : ℕ} (hL : 1 ≤ L) (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (b : Fin L → SkAlg k) :
    S.condExp (List.ofFn fun ℓ ↦ StarPolynomial.withStar m (σ ℓ, ε ℓ) * S.incl (b ℓ)).prod =
      (limitSkProbSpace hk hM).condExp (List.ofFn fun ℓ ↦
        StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) * limitIncl k (b ℓ)).prod := by
  set S₀ := limitSkProbSpace hk hM
  have hbasis : ∀ η : Fin L → Equiv.Perm (Fin k),
      S.condExp (List.ofFn fun ℓ ↦
        StarPolynomial.withStar m (σ ℓ, ε ℓ) * S.incl (groupAlgBasis k (η ℓ))).prod =
      S₀.condExp (List.ofFn fun ℓ ↦
        StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) *
          S₀.incl (groupAlgBasis k (η ℓ))).prod := fun η ↦ by
    apply MonoidAlgebra.coeff_injective; ext τ
    exact tendsto_nhds_unique ((convergesInSkDist_iff _ _ _ _).mp hconv L hL σ ε η τ)
      ((convergesInSkDist_iff _ _ _ _).mp (convergesInSkDist_limitSkProbSpace hk hM) L hL σ ε η τ)
  simpa only [← limitSkProbSpace_incl hk hM] using multilinear_eq_of_basis
    (fun a ↦ S.condExp (List.ofFn a).prod) (fun a ↦ S₀.condExp (List.ofFn a).prod)
    (condExp_listProd_update_add S) (condExp_listProd_update_smul S)
    (condExp_listProd_update_add S₀) (condExp_listProd_update_smul S₀) S.incl S₀.incl
    (fun ℓ ↦ StarPolynomial.withStar m (σ ℓ, ε ℓ))
    (fun ℓ ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ)) hbasis b

/-- Transfer of operator-valued free cumulants from any `(S, m)` satisfying `ConvergesInSkDist` to
`limitSkProbSpace hk hM`. -/
theorem opValCumulant_eq_of_convergesInSkDist {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    {S : SkProbSpace k A} {m : Equiv.Perm (Fin (2 * k)) → A}
    (hconv : ConvergesInSkDist μ (fun N ω ↦ flattening (M N ω)) S m) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (σ : Fin n → Equiv.Perm (Fin (2 * k))) (ε : Fin n → Bool)
      (b : Fin n → SkAlg k),
      opValCumulant S n (fun ℓ ↦ StarPolynomial.withStar m (σ ℓ, ε ℓ) * S.incl (b ℓ)) =
        opValCumulant (limitSkProbSpace hk hM) n
          (fun ℓ ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) * limitIncl k (b ℓ)) := by
  set S₀ := limitSkProbSpace hk hM
  have hjoint : ∀ n : ℕ, 1 ≤ n →
      (∀ (σ : Fin n → Equiv.Perm (Fin (2 * k))) (ε : Fin n → Bool) (b : Fin n → SkAlg k),
        opValCumulant S n (fun ℓ ↦ StarPolynomial.withStar m (σ ℓ, ε ℓ) * S.incl (b ℓ)) =
          opValCumulant S₀ n
            (fun ℓ ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) * S₀.incl (b ℓ))) ∧
      (∀ (ξ : NCFin n) (σ : Fin n → Equiv.Perm (Fin (2 * k))) (ε : Fin n → Bool)
        (b : Fin n → SkAlg k),
        ncExtension S.incl (opValCumulant S) ξ
            (fun ℓ ↦ StarPolynomial.withStar m (σ ℓ, ε ℓ) * S.incl (b ℓ)) =
          ncExtension S₀.incl (opValCumulant S₀) ξ
            (fun ℓ ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) * S₀.incl (b ℓ))) := by
    intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro hn; obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hne : ∀ (ξ : NCFin (m' + 1)), ξ ≠ ⊤ →
        ∀ (σ : Fin (m' + 1) → Equiv.Perm (Fin (2 * k))) (ε : Fin (m' + 1) → Bool)
          (b : Fin (m' + 1) → SkAlg k),
          ncExtension S.incl (opValCumulant S) ξ
              (fun ℓ ↦ StarPolynomial.withStar m (σ ℓ, ε ℓ) * S.incl (b ℓ)) =
            ncExtension S₀.incl (opValCumulant S₀) ξ
              (fun ℓ ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) * S₀.incl (b ℓ)) := by
      intro ξ hξ σ ε b
      set i := ncFirstStart (Nat.succ_pos m') ξ
      set B := ncFirstBlock (Nat.succ_pos m') ξ
      set hm_le : i.val + B.card ≤ m' + 1 := ncFirstBlock_add_le (Nat.succ_pos m') ξ
      set e := ncSkipEmb hm_le
      have hm_pos : 0 < B.card :=
        Finset.card_pos.2 (ξ.1.nonempty_of_mem_parts (ncFirstBlock_mem _ ξ))
      have hm_lt : B.card < m' + 1 := lt_of_le_of_ne
        (B.card_le_univ.trans_eq (Fintype.card_fin _)) ((ncFirstBlock_card_eq_iff _ ξ).not.2 hξ)
      have hrem_pos : 0 < m' + 1 - B.card := Nat.sub_pos_of_lt hm_lt
      have hrem_lt : m' + 1 - B.card < m' + 1 := Nat.sub_lt (Nat.succ_pos m') hm_pos
      let a : Fin (m' + 1) → A := fun ℓ ↦ StarPolynomial.withStar m (σ ℓ, ε ℓ) * S.incl (b ℓ)
      let a₀ : Fin (m' + 1) → LimitAlg k :=
        fun ℓ ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) * S₀.incl (b ℓ)
      set bVal := opValCumulant S B.card (a ∘ ncBlockEmb i.val B.card hm_le)
      have hbVal : bVal = opValCumulant S₀ B.card (a₀ ∘ ncBlockEmb i.val B.card hm_le) :=
        (ih B.card hm_lt hm_pos).1 (σ ∘ ncBlockEmb i.val B.card hm_le)
          (ε ∘ ncBlockEmb i.val B.card hm_le) (b ∘ ncBlockEmb i.val B.card hm_le)
      rw [ncExtension_eq_stepWord S.incl (opValCumulant S) hξ,
        ncExtension_eq_stepWord S₀.incl (opValCumulant S₀) hξ]
      by_cases hi : 0 < i.val
      · have hsw1 : ncStepWord S.incl (opValCumulant S) hξ a = fun r ↦
            StarPolynomial.withStar m (σ (e r), ε (e r)) *
              S.incl (Function.update (b ∘ e) (ncStepIdx hξ)
                (b (e (ncStepIdx hξ)) * bVal) r) := funext fun r ↦ by
          by_cases hr : r = ncStepIdx hξ
          · subst hr; rw [ncStepWord_apply_idx]; dsimp only
            rw [ite_eq_left hi, Function.update_self, map_mul]
            simp only [a, e, bVal, i, B, mul_assoc]
          · rw [ncStepWord_apply_of_ne _ _ _ _ hr, Function.update_of_ne hr]; rfl
        have hsw2 : ncStepWord S₀.incl (opValCumulant S₀) hξ a₀ = fun r ↦
            StarPolynomial.withStar (limitGen k) (σ (e r), ε (e r)) *
              S₀.incl (Function.update (b ∘ e) (ncStepIdx hξ)
                (b (e (ncStepIdx hξ)) * bVal) r) := funext fun r ↦ by
          by_cases hr : r = ncStepIdx hξ
          · subst hr; rw [ncStepWord_apply_idx]; dsimp only
            rw [ite_eq_left hi, Function.update_self,
              show opValCumulant S₀ _ _ = bVal from hbVal.symm, map_mul]
            simp only [a₀, e, i, B, mul_assoc]
          · rw [ncStepWord_apply_of_ne _ _ _ _ hr, Function.update_of_ne hr]; rfl
        rw [hsw1, hsw2]
        exact (ih (m' + 1 - B.card) hrem_lt hrem_pos).2 _ (σ ∘ e) (ε ∘ e) _
      · have hidx0 : ncStepIdx hξ = ⟨0, hrem_pos⟩ := Fin.ext (by
          rw [ncStepIdx_val]; change (ncFirstStart (Nat.succ_pos m') ξ).val - 1 = 0
          dsimp only [i] at hi; omega)
        have hsw1 : ncStepWord S.incl (opValCumulant S) hξ a =
            Function.update (a ∘ e) ⟨0, hrem_pos⟩ (S.incl bVal * (a ∘ e) ⟨0, hrem_pos⟩) := by
          rw [ncStepWord_def]; dsimp only; rw [ite_eq_right hi, ← hidx0]
          dsimp only [bVal, e, i, B, hm_le]; rfl
        have hsw2 : ncStepWord S₀.incl (opValCumulant S₀) hξ a₀ =
            Function.update (a₀ ∘ e) ⟨0, hrem_pos⟩
              (S₀.incl bVal * (a₀ ∘ e) ⟨0, hrem_pos⟩) := by
          rw [ncStepWord_def]; dsimp only
          rw [ite_eq_right hi, ← hidx0, show opValCumulant S₀ _ _ = bVal from hbVal.symm]
          dsimp only [bVal, e, i, B, hm_le]; rfl
        rw [hsw1, hsw2,
          isBimoduleMultilinear_mul_left ((isBimoduleMultilinear_all S _ hrem_pos).2 _)
            hrem_pos (a ∘ e) bVal,
          isBimoduleMultilinear_mul_left ((isBimoduleMultilinear_all S₀ _ hrem_pos).2 _)
            hrem_pos (a₀ ∘ e) bVal]
        exact congrArg (bVal * ·)
          ((ih (m' + 1 - B.card) hrem_lt hrem_pos).2 _ (σ ∘ e) (ε ∘ e) (b ∘ e))
    have hK_eq : ∀ (σ : Fin (m' + 1) → Equiv.Perm (Fin (2 * k))) (ε : Fin (m' + 1) → Bool)
        (b : Fin (m' + 1) → SkAlg k),
        opValCumulant S (m' + 1) (fun ℓ ↦ StarPolynomial.withStar m (σ ℓ, ε ℓ) * S.incl (b ℓ)) =
          opValCumulant S₀ (m' + 1)
            (fun ℓ ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) * S₀.incl (b ℓ)) := by
      intro σ ε b
      have h1 := condExp_listProd_eq_sum_opValCumulant S (Nat.succ_pos m')
        (fun ℓ ↦ StarPolynomial.withStar m (σ ℓ, ε ℓ) * S.incl (b ℓ))
      have h2 := condExp_listProd_eq_sum_opValCumulant S₀ (Nat.succ_pos m')
        (fun ℓ ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) * S₀.incl (b ℓ))
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⊤ : NCFin (m' + 1))),
        ncExtension_top (Nat.succ_pos m')] at h1 h2
      have heq_cond := condExp_listProd_eq_of_convergesInSkDist hk hM hconv
        (Nat.succ_pos m') σ ε b
      rw [← limitSkProbSpace_incl hk hM] at heq_cond
      rw [heq_cond, h2] at h1
      have hsum_eq :
          (∑ ξ ∈ Finset.univ.erase (⊤ : NCFin (m' + 1)), ncExtension S.incl (opValCumulant S) ξ
              (fun ℓ ↦ StarPolynomial.withStar m (σ ℓ, ε ℓ) * S.incl (b ℓ))) =
            ∑ ξ ∈ Finset.univ.erase (⊤ : NCFin (m' + 1)), ncExtension S₀.incl (opValCumulant S₀) ξ
              (fun ℓ ↦ StarPolynomial.withStar (limitGen k) (σ ℓ, ε ℓ) * S₀.incl (b ℓ)) :=
        Finset.sum_congr rfl fun ξ hξ ↦ hne ξ (Finset.mem_erase.1 hξ).1 σ ε b
      rw [hsum_eq] at h1; exact add_right_cancel h1.symm
    refine ⟨hK_eq, fun ξ σ ε b ↦ ?_⟩
    by_cases hξ : ξ = ⊤
    · subst hξ; rw [ncExtension_top (Nat.succ_pos m'), ncExtension_top (Nat.succ_pos m')]
      exact hK_eq σ ε b
    · exact hne ξ hξ σ ε b
  intro n hn σ ε b; rw [← limitSkProbSpace_incl hk hM]; exact (hjoint n hn).1 σ ε b

/-- Transfer of $\mathfrak{S}_k$-circularity to any `(S, m)` satisfying `ConvergesInSkDist`
for a random tensor model `hM`. -/
theorem isSkCircular_of_convergesInSkDist {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k) {A : Type*} [Ring A] [Algebra ℂ A]
    [StarRing A] [StarModule ℂ A] {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    {S : SkProbSpace k A} {m : Equiv.Perm (Fin (2 * k)) → A}
    (hconv : ConvergesInSkDist μ (fun N ω ↦ flattening (M N ω)) S m) :
    IsSkCircular S m := by
  rw [isSkCircular_iff]; intro L hL x b
  rw [opValCumulant_eq_of_convergesInSkDist hk hM hconv L (by omega)
    (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ (x ℓ).2) b, ← limitSkProbSpace_incl hk hM]
  exact (isSkCircular_iff _ _).1 (isSkCircular_limitGen hk hM) L hL x b

/-- Main theorem (`\label{MainTh1}` of `arXiv:2307.11439v1`): under `IsRandomTensorModel`, the
tensor flattenings converge in $\mathfrak{S}_k^*$-distribution to a centered
$\mathfrak{S}_k$-circular family `limitGen k` in `limitSkProbSpace hk hM`, satisfying the
exact $\mathfrak{S}_k$-covariance and scalar covariance formulas `\eqref{Formule0}`–
`\eqref{Formule3}`. -/
theorem mainTh1_skCircularLimit {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    let S := limitSkProbSpace hk hM
    let m := limitGen k
    ConvergesInSkDist μ (fun N ω ↦ flattening (M N ω)) S m ∧
      IsSkCentered S m ∧
      IsSkCircular S m ∧
      (∀ σ σ' : Equiv.Perm (Fin (2 * k)), ∀ η : Equiv.Perm (Fin k),
        (S.condExp (m σ * S.incl (groupAlgBasis k η) * star (m σ')) =
          if h : ∃ η' : Equiv.Perm (Fin k), σ = permGluing η' η * σ' then
            (c : ℂ) • groupAlgBasis k h.choose
          else 0) ∧
        (S.condExp (star (m σ) * S.incl (groupAlgBasis k η) * m σ') =
          if h : ∃ η' : Equiv.Perm (Fin k), σ = permGluing η η' * σ' then
            (c : ℂ) • groupAlgBasis k h.choose
          else 0) ∧
        (S.condExp (m σ * S.incl (groupAlgBasis k η) * m σ') =
          if h : ∃ η' : Equiv.Perm (Fin k), σ = swapPerm k * permGluing η η' * σ' then
            c' • groupAlgBasis k h.choose
          else 0) ∧
        (S.condExp (star (m σ) * S.incl (groupAlgBasis k η) * star (m σ')) =
          if h : ∃ η' : Equiv.Perm (Fin k), σ = swapPerm k * permGluing η' η * σ' then
            star c' • groupAlgBasis k h.choose
          else 0)) ∧
      (∀ σ σ' : Equiv.Perm (Fin (2 * k)),
        S.canonicalState (m σ * star (m σ')) = (if σ = σ' then (c : ℂ) else 0) ∧
        S.canonicalState (star (m σ) * m σ') = (if σ = σ' then (c : ℂ) else 0) ∧
        S.canonicalState (m σ * m σ') = (if σ = swapPerm k * σ' then c' else 0) ∧
        S.canonicalState (star (m σ) * star (m σ')) =
          (if σ = swapPerm k * σ' then star c' else 0)) := by
  refine ⟨convergesInSkDist_limitSkProbSpace hk hM, isSkCentered_limitGen hk hM,
    isSkCircular_limitGen hk hM, fun σ σ' η ↦ ?_, fun σ σ' ↦ ?_⟩
  · simp only [limitSkProbSpace_condExp, limitSkProbSpace_incl]
    exact ⟨limitCondExp_mul_incl_mul_star hk hM σ σ' η,
      limitCondExp_star_mul_incl_mul hk hM σ σ' η,
      limitCondExp_mul_incl_mul hk hM σ σ' η,
      limitCondExp_star_mul_incl_mul_star hk hM σ σ' η⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [pairTwistMatch_iff] using limitCanonicalState_withStar_mul hk hM σ σ' false true
    · simpa [pairTwistMatch_iff] using limitCanonicalState_withStar_mul hk hM σ σ' true false
    · simpa [pairTwistMatch_iff] using limitCanonicalState_withStar_mul hk hM σ σ' false false
    · simpa [pairTwistMatch_iff, swapPerm_mul_eq_iff] using
        limitCanonicalState_withStar_mul hk hM σ σ' true true

end SkCircularityAndMainTh1

end Papers.arxiv_2307_11439
