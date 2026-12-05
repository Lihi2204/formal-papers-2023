module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.CircularLimit
public import TauCeti.Probability.FreeProbability.Circular

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mathfrak{S}_k$-Free Cosets and Scalar Circular Subcollections

Right cosets of $\mathfrak{S}_{k,k}$ and $\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle$,
together with scalar circular and $*$-free subcollections indexed by distinct
$(\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle)$-cosets.

## Main declarations

- `SameYoungCoset`, `YoungCoset`, `youngCosetEnsemble`, `SameYoungSwapCoset`, `YoungSwapCoset`,
  `youngSwapCosetEnsemble`: right-coset equivalences, quotients, and coset ensembles.
- `condExp_mul_groupAlg_mul_eq_zero_of_basis`: basis reduction for $\mathfrak{S}_k$-covariance.
- `isSkFree_youngSubgroup_cosets_of_c'_eq_zero`, `isSkFree_youngSwapSubgroup_cosets`,
  `not_isSkFree_same_youngCoset`, `not_isSkFree_same_youngSwapCoset`: `\label{MainTh3}`.
- `isSemicircularSystem_of_distinct_youngSwapCosets`, `isCircular_of_distinct_youngSwapCosets`,
  `isStarFreelyIndependent_of_distinct_youngSwapCosets`,
  `convergesInStarDist_of_distinct_youngSwapCosets`, `repWithTranspose`:
  `\label{cor:Cfree-general}` (and `c' = 0` transpose extension).

## Source correspondence

Formalizes Section `\ref{Sec:MainTh}` Corollaries `\label{MainTh3}` and `\label{cor:Cfree-general}`
of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory TauCeti
open scoped ComplexConjugate Matrix Topology SkGroupAlgStar

namespace Papers.arxiv_2307_11439

local notation3 "SkAlg " k:arg => MonoidAlgebra ℂ (Equiv.Perm (Fin k))

section CosetsAndMainTh3

/-- Right-coset equivalence relation for the Young subgroup $\mathfrak{S}_{k,k} \le
\mathfrak{S}_{2k}$: `σ₁ * σ₂⁻¹ ∈ youngSubgroup k`. -/
def SameYoungCoset (k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin (2 * k))) : Prop :=
  σ₁ * σ₂⁻¹ ∈ youngSubgroup k

theorem sameYoungCoset_def (k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin (2 * k))) :
    SameYoungCoset k σ₁ σ₂ ↔ σ₁ * σ₂⁻¹ ∈ youngSubgroup k :=
  Iff.rfl

theorem sameYoungCoset_iff (k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin (2 * k))) :
    SameYoungCoset k σ₁ σ₂ ↔
      ∃ η₁ η₂ : Equiv.Perm (Fin k), σ₁ = permGluing η₁ η₂ * σ₂ := by
  rw [sameYoungCoset_def, mem_youngSubgroup_iff]
  refine ⟨fun ⟨η₁, η₂, h⟩ ↦ ⟨η₁, η₂, eq_mul_of_mul_inv_eq h.symm⟩,
    fun ⟨η₁, η₂, h⟩ ↦ ⟨η₁, η₂, (mul_inv_eq_of_eq_mul h).symm⟩⟩

theorem equivalence_sameYoungCoset (k : ℕ) : Equivalence (SameYoungCoset k) where
  refl σ := by simp [sameYoungCoset_def]
  symm h := by
    rw [sameYoungCoset_def] at h ⊢
    simpa [mul_inv_rev, inv_inv] using (youngSubgroup k).inv_mem h
  trans h₁ h₂ := by
    rw [sameYoungCoset_def] at h₁ h₂ ⊢
    simpa [mul_assoc] using (youngSubgroup k).mul_mem h₁ h₂

/-- Setoid of right $\mathfrak{S}_{k,k}$-cosets on $\mathfrak{S}_{2k}$. -/
def youngCosetSetoid (k : ℕ) : Setoid (Equiv.Perm (Fin (2 * k))) :=
  ⟨SameYoungCoset k, equivalence_sameYoungCoset k⟩

/-- Quotient type of right $\mathfrak{S}_{k,k}$-cosets $\mathfrak{S}_{k,k} \backslash
\mathfrak{S}_{2k}$. -/
abbrev YoungCoset (k : ℕ) : Type := Quotient (youngCosetSetoid k)

theorem youngCoset_mk_eq_iff {k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin (2 * k))) :
    Quotient.mk (youngCosetSetoid k) σ₁ = Quotient.mk (youngCosetSetoid k) σ₂ ↔
      SameYoungCoset k σ₁ σ₂ :=
  Quotient.eq (r := youngCosetSetoid k)

/-- Bijection between right $\mathfrak{S}_{k,k}$-cosets and left cosets via inversion. -/
noncomputable def youngCosetEquivQuotientGroup (k : ℕ) :
    YoungCoset k ≃ Equiv.Perm (Fin (2 * k)) ⧸ youngSubgroup k where
  toFun := Quotient.lift (fun σ ↦ QuotientGroup.mk σ⁻¹) fun σ₁ σ₂ h ↦ by
    apply QuotientGroup.eq.2
    change SameYoungCoset k σ₁ σ₂ at h
    rw [sameYoungCoset_def] at h
    simpa using h
  invFun := Quotient.lift (fun σ ↦ Quotient.mk (youngCosetSetoid k) σ⁻¹) fun σ₁ σ₂ h ↦ by
    apply Quotient.sound
    change σ₁⁻¹ * (σ₂⁻¹)⁻¹ ∈ youngSubgroup k
    simpa [QuotientGroup.leftRel_apply] using h
  left_inv q := Quotient.inductionOn q fun σ ↦ by simp
  right_inv q := QuotientGroup.induction_on q fun σ ↦ by simp

theorem card_youngCoset (k : ℕ) :
    Nat.card (YoungCoset k) = (2 * k).factorial / (k.factorial) ^ 2 := by
  rw [Nat.card_congr (youngCosetEquivQuotientGroup k), ← index_youngSubgroup k]
  exact (youngSubgroup k).index_eq_card.symm

/-- Ensemble of algebra elements indexed by a right $\mathfrak{S}_{k,k}$-coset. -/
def youngCosetEnsemble (k : ℕ) {A : Type*} (m : Equiv.Perm (Fin (2 * k)) → A)
    (q : YoungCoset k) : Set A :=
  {x : A | ∃ σ : Equiv.Perm (Fin (2 * k)), Quotient.mk (youngCosetSetoid k) σ = q ∧ x = m σ}

theorem mem_youngCosetEnsemble_iff {k : ℕ} {A : Type*} (m : Equiv.Perm (Fin (2 * k)) → A)
    (q : YoungCoset k) (x : A) :
    x ∈ youngCosetEnsemble k m q ↔
      ∃ σ : Equiv.Perm (Fin (2 * k)), Quotient.mk (youngCosetSetoid k) σ = q ∧ x = m σ :=
  Iff.rfl

/-- Right-coset equivalence relation for the semidirect product $\mathfrak{S}_{k,k} \rtimes
\langle \tau \rangle \le \mathfrak{S}_{2k}$: `σ₁ * σ₂⁻¹ ∈ youngSwapSubgroup k`. -/
def SameYoungSwapCoset (k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin (2 * k))) : Prop :=
  σ₁ * σ₂⁻¹ ∈ youngSwapSubgroup k

theorem sameYoungSwapCoset_def (k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin (2 * k))) :
    SameYoungSwapCoset k σ₁ σ₂ ↔ σ₁ * σ₂⁻¹ ∈ youngSwapSubgroup k :=
  Iff.rfl

theorem sameYoungSwapCoset_iff (k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin (2 * k))) :
    SameYoungSwapCoset k σ₁ σ₂ ↔
      ∃ (η₁ η₂ : Equiv.Perm (Fin k)) (b : Bool),
        σ₁ = permGluing η₁ η₂ * (if b then swapPerm k else 1) * σ₂ := by
  rw [sameYoungSwapCoset_def, mem_youngSwapSubgroup_iff]
  refine ⟨fun ⟨η₁, η₂, b, h⟩ ↦ ⟨η₁, η₂, b, eq_mul_of_mul_inv_eq h⟩,
    fun ⟨η₁, η₂, b, h⟩ ↦ ⟨η₁, η₂, b, mul_inv_eq_of_eq_mul h⟩⟩

theorem equivalence_sameYoungSwapCoset (k : ℕ) : Equivalence (SameYoungSwapCoset k) where
  refl σ := by simp [sameYoungSwapCoset_def]
  symm h := by
    rw [sameYoungSwapCoset_def] at h ⊢
    simpa [mul_inv_rev, inv_inv] using (youngSwapSubgroup k).inv_mem h
  trans h₁ h₂ := by
    rw [sameYoungSwapCoset_def] at h₁ h₂ ⊢
    simpa [mul_assoc] using (youngSwapSubgroup k).mul_mem h₁ h₂

/-- Setoid of right $\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle$-cosets on
$\mathfrak{S}_{2k}$. -/
def youngSwapCosetSetoid (k : ℕ) : Setoid (Equiv.Perm (Fin (2 * k))) :=
  ⟨SameYoungSwapCoset k, equivalence_sameYoungSwapCoset k⟩

/-- Quotient type of right $(\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle)$-cosets. -/
abbrev YoungSwapCoset (k : ℕ) : Type := Quotient (youngSwapCosetSetoid k)

theorem youngSwapCoset_mk_eq_iff {k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin (2 * k))) :
    Quotient.mk (youngSwapCosetSetoid k) σ₁ = Quotient.mk (youngSwapCosetSetoid k) σ₂ ↔
      SameYoungSwapCoset k σ₁ σ₂ :=
  Quotient.eq (r := youngSwapCosetSetoid k)

/-- Bijection between right $(\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle)$-cosets and left
cosets via inversion. -/
noncomputable def youngSwapCosetEquivQuotientGroup (k : ℕ) :
    YoungSwapCoset k ≃ Equiv.Perm (Fin (2 * k)) ⧸ youngSwapSubgroup k where
  toFun := Quotient.lift (fun σ ↦ QuotientGroup.mk σ⁻¹) fun σ₁ σ₂ h ↦ by
    apply QuotientGroup.eq.2
    change SameYoungSwapCoset k σ₁ σ₂ at h
    rw [sameYoungSwapCoset_def] at h
    simpa using h
  invFun := Quotient.lift (fun σ ↦ Quotient.mk (youngSwapCosetSetoid k) σ⁻¹) fun σ₁ σ₂ h ↦ by
    apply Quotient.sound
    change σ₁⁻¹ * (σ₂⁻¹)⁻¹ ∈ youngSwapSubgroup k
    simpa [QuotientGroup.leftRel_apply] using h
  left_inv q := Quotient.inductionOn q fun σ ↦ by simp
  right_inv q := QuotientGroup.induction_on q fun σ ↦ by simp

theorem card_youngSwapCoset {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (YoungSwapCoset k) = (2 * k).factorial / (2 * (k.factorial) ^ 2) := by
  rw [Nat.card_congr (youngSwapCosetEquivQuotientGroup k), ← index_youngSwapSubgroup hk]
  exact (youngSwapSubgroup k).index_eq_card.symm

/-- Ensemble of algebra elements indexed by a right
$(\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle)$-coset. -/
def youngSwapCosetEnsemble (k : ℕ) {A : Type*} (m : Equiv.Perm (Fin (2 * k)) → A)
    (q : YoungSwapCoset k) : Set A :=
  {x : A | ∃ σ : Equiv.Perm (Fin (2 * k)), Quotient.mk (youngSwapCosetSetoid k) σ = q ∧ x = m σ}

theorem mem_youngSwapCosetEnsemble_iff {k : ℕ} {A : Type*} (m : Equiv.Perm (Fin (2 * k)) → A)
    (q : YoungSwapCoset k) (x : A) :
    x ∈ youngSwapCosetEnsemble k m q ↔
      ∃ σ : Equiv.Perm (Fin (2 * k)), Quotient.mk (youngSwapCosetSetoid k) σ = q ∧ x = m σ :=
  Iff.rfl

/-- Reduction of `S.condExp (x * S.incl b * y) = 0` to the group-algebra basis `groupAlgBasis k η`.
-/
theorem condExp_mul_groupAlg_mul_eq_zero_of_basis {k : ℕ} {A : Type*}
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] (S : SkProbSpace k A)
    (x y : A) (hbasis : ∀ η : Equiv.Perm (Fin k),
      S.condExp (x * S.incl (groupAlgBasis k η) * y) = 0) (b : SkAlg k) :
    S.condExp (x * S.incl b * y) = 0 := by
  conv_lhs => rw [groupAlg_eq_sum_basis b, map_sum, Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun η _ ↦ ?_
  rw [map_smul, mul_smul_comm, smul_mul_assoc, map_smul, hbasis η, smul_zero]

private lemma sameYoungCoset_of_withStar_match {k : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin (2 * k))}
    {ε₁ ε₂ : Bool} (hne : ε₁ ≠ ε₂) {η η' : Equiv.Perm (Fin k)}
    (heq : (if ε₁ then swapPerm k else 1) * σ₁ =
      permGluing η' η * (if ε₂ then 1 else swapPerm k) * σ₂) :
    SameYoungCoset k σ₁ σ₂ := by
  rw [sameYoungCoset_iff]
  cases ε₁ <;> cases ε₂
  · exact absurd rfl hne
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at heq
    exact ⟨η', η, heq⟩
  · simp only [↓reduceIte, Bool.false_eq_true] at heq
    rw [← swapPerm_conj_permGluing η η', mul_assoc (swapPerm k)] at heq
    exact ⟨η, η', mul_left_cancel heq⟩
  · exact absurd rfl hne

private lemma sameYoungSwapCoset_of_withStar_match {k : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin (2 * k))}
    {ε₁ ε₂ : Bool} {η η' : Equiv.Perm (Fin k)}
    (heq : (if ε₁ then swapPerm k else 1) * σ₁ =
      permGluing η' η * (if ε₂ then 1 else swapPerm k) * σ₂) :
    SameYoungSwapCoset k σ₁ σ₂ := by
  rw [sameYoungSwapCoset_def]
  have hL : (if ε₁ then swapPerm k else 1) ∈ youngSwapSubgroup k := by
    cases ε₁
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact one_mem _
    · simp only [↓reduceIte]; exact (mem_youngSwapSubgroup_iff k _).mpr ⟨1, 1, true, by simp⟩
  have hM : permGluing η' η ∈ youngSwapSubgroup k :=
    (mem_youngSwapSubgroup_iff k _).mpr ⟨η', η, false, by simp⟩
  have hR : (if ε₂ then 1 else swapPerm k) ∈ youngSwapSubgroup k := by
    cases ε₂
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (mem_youngSwapSubgroup_iff k _).mpr ⟨1, 1, true, by simp⟩
    · simp only [↓reduceIte]; exact one_mem _
  have hmul : σ₁ * σ₂⁻¹ =
      (if ε₁ then swapPerm k else 1)⁻¹ *
        (permGluing η' η * (if ε₂ then 1 else swapPerm k)) := by
    calc σ₁ * σ₂⁻¹
        = ((if ε₁ then swapPerm k else 1)⁻¹ * ((if ε₁ then swapPerm k else 1) * σ₁)) * σ₂⁻¹ := by
          rw [inv_mul_cancel_left]
      _ = ((if ε₁ then swapPerm k else 1)⁻¹ *
            ((permGluing η' η * if ε₂ then 1 else swapPerm k) * σ₂)) * σ₂⁻¹ := by rw [heq]
      _ = (if ε₁ then swapPerm k else 1)⁻¹ *
            (permGluing η' η * (if ε₂ then 1 else swapPerm k)) := by
          rw [mul_assoc (if ε₁ then swapPerm k else 1)⁻¹, mul_inv_cancel_right]
  rw [hmul]
  exact (youngSwapSubgroup k).mul_mem ((youngSwapSubgroup k).inv_mem hL)
    ((youngSwapSubgroup k).mul_mem hM hR)

private lemma if_bool_eq_withStar {B K : Type*} [Star B] (m : K → B) (j : K) (ε : Bool) :
    (if ε = true then star (m j) else m j) = StarPolynomial.withStar m (j, ε) := by
  cases ε <;> simp

/-- Corollary `\label{MainTh3}` (item 1, general $\mathfrak{S}_k^*$-limit): when $c' = 0$, the
ensembles indexed by distinct right $\mathfrak{S}_{k,k}$-cosets are $\mathfrak{S}_k$-free. -/
theorem isSkFree_youngSubgroup_cosets_of_c'_eq_zero_of_convergesInSkDist
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    {S : SkProbSpace k A} {m : Equiv.Perm (Fin (2 * k)) → A}
    (hconv : ConvergesInSkDist μ (fun N ω ↦ flattening (M N ω)) S m) :
    IsSkFree S (youngCosetEnsemble k m) := by
  refine (isSkFree_iff_cov_eq_zero (isSkCentered_of_convergesInSkDist hk hM hconv)
    (isSkCircular_of_convergesInSkDist hk hM hconv)
    (fun q a ha ↦ let ⟨σ, _, hσ⟩ := (mem_youngCosetEnsemble_iff m q a).1 ha
      hσ ▸ Set.mem_range_self σ)).2 ?_
  rintro q₁ q₂ hq a₁ a₂ ha₁ ha₂ ε₁ ε₂ b
  obtain ⟨σ₁, rfl, rfl⟩ := (mem_youngCosetEnsemble_iff m q₁ a₁).1 ha₁
  obtain ⟨σ₂, rfl, rfl⟩ := (mem_youngCosetEnsemble_iff m q₂ a₂).1 ha₂
  refine condExp_mul_groupAlg_mul_eq_zero_of_basis S _ _ (fun η ↦ ?_) b
  rw [if_bool_eq_withStar, if_bool_eq_withStar,
    condExp_withStar_mul_incl_mul_withStar_of_convergesInSkDist hM hconv σ₁ σ₂ ε₁ ε₂ η]
  refine Finset.sum_eq_zero fun η' _ ↦ ?_
  by_cases hε : ε₁ = ε₂
  · subst hε; simp [hc']
  · by_cases heq : (if ε₁ then swapPerm k else 1) * σ₁ =
        (permGluing η' η * if ε₂ then 1 else swapPerm k) * σ₂
    · exact absurd ((youngCoset_mk_eq_iff σ₁ σ₂).2
        (sameYoungCoset_of_withStar_match hε heq)) hq
    · rw [ite_eq_right heq, zero_smul]

/-- Corollary `\label{MainTh3}` (item 1): when $c' = 0$, the limiting flattenings indexed by
distinct right $\mathfrak{S}_{k,k}$-cosets are $\mathfrak{S}_k$-free in `limitSkProbSpace`. -/
theorem isSkFree_youngSubgroup_cosets_of_c'_eq_zero
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0) :
    IsSkFree (limitSkProbSpace hk hM) (youngCosetEnsemble k (limitGen k)) :=
  isSkFree_youngSubgroup_cosets_of_c'_eq_zero_of_convergesInSkDist hk hM hc'
    (convergesInSkDist_limitSkProbSpace hk hM)

/-- Corollary `\label{MainTh3}` (item 2, general $\mathfrak{S}_k^*$-limit): for arbitrary
$(c, c')$, ensembles indexed by distinct right $(\mathfrak{S}_{k,k} \rtimes
\langle \tau \rangle)$-cosets are $\mathfrak{S}_k$-free. -/
theorem isSkFree_youngSwapSubgroup_cosets_of_convergesInSkDist
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    {S : SkProbSpace k A} {m : Equiv.Perm (Fin (2 * k)) → A}
    (hconv : ConvergesInSkDist μ (fun N ω ↦ flattening (M N ω)) S m) :
    IsSkFree S (youngSwapCosetEnsemble k m) := by
  refine (isSkFree_iff_cov_eq_zero (isSkCentered_of_convergesInSkDist hk hM hconv)
    (isSkCircular_of_convergesInSkDist hk hM hconv)
    (fun q a ha ↦ let ⟨σ, _, hσ⟩ := (mem_youngSwapCosetEnsemble_iff m q a).1 ha
      hσ ▸ Set.mem_range_self σ)).2 ?_
  rintro q₁ q₂ hq a₁ a₂ ha₁ ha₂ ε₁ ε₂ b
  obtain ⟨σ₁, rfl, rfl⟩ := (mem_youngSwapCosetEnsemble_iff m q₁ a₁).1 ha₁
  obtain ⟨σ₂, rfl, rfl⟩ := (mem_youngSwapCosetEnsemble_iff m q₂ a₂).1 ha₂
  refine condExp_mul_groupAlg_mul_eq_zero_of_basis S _ _ (fun η ↦ ?_) b
  rw [if_bool_eq_withStar, if_bool_eq_withStar,
    condExp_withStar_mul_incl_mul_withStar_of_convergesInSkDist hM hconv σ₁ σ₂ ε₁ ε₂ η]
  refine Finset.sum_eq_zero fun η' _ ↦ ?_
  by_cases heq : (if ε₁ then swapPerm k else 1) * σ₁ =
      (permGluing η' η * if ε₂ then 1 else swapPerm k) * σ₂
  · exact absurd ((youngSwapCoset_mk_eq_iff σ₁ σ₂).2
      (sameYoungSwapCoset_of_withStar_match heq)) hq
  · rw [ite_eq_right heq, zero_smul]

/-- Corollary `\label{MainTh3}` (item 2): for arbitrary $(c, c')$, the limiting flattenings indexed
by distinct right $(\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle)$-cosets are
$\mathfrak{S}_k$-free in `limitSkProbSpace`. -/
theorem isSkFree_youngSwapSubgroup_cosets
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    IsSkFree (limitSkProbSpace hk hM) (youngSwapCosetEnsemble k (limitGen k)) :=
  isSkFree_youngSwapSubgroup_cosets_of_convergesInSkDist hk hM
    (convergesInSkDist_limitSkProbSpace hk hM)

/-- Sharpness of `\label{MainTh3}` (general limit): two flattenings in the same right
$\mathfrak{S}_{k,k}$-coset are not $\mathfrak{S}_k$-free (since $c > 0$). -/
theorem not_isSkFree_same_youngCoset_of_convergesInSkDist
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    {S : SkProbSpace k A} {m : Equiv.Perm (Fin (2 * k)) → A}
    (hconv : ConvergesInSkDist μ (fun N ω ↦ flattening (M N ω)) S m)
    {σ σ' : Equiv.Perm (Fin (2 * k))} (hcos : SameYoungCoset k σ σ') :
    ¬ IsSkFree S ![{m σ}, {m σ'}] := by
  obtain ⟨η₁, η₂, hσ⟩ := (sameYoungCoset_iff k σ σ').1 hcos
  intro hfree
  have hcov := ((isSkFree_iff_cov_eq_zero (isSkCentered_of_convergesInSkDist hk hM hconv)
    (isSkCircular_of_convergesInSkDist hk hM hconv)
    (fun i _ hi ↦ by fin_cases i <;> simp_all)).1 hfree)
    (i₁ := 0) (i₂ := 1) (by decide) rfl rfl false true (groupAlgBasis k η₂)
  simp only [Bool.false_eq_true, ↓reduceIte] at hcov
  have hcoeff := coeff_condExp_withStar_mul_incl_mul_withStar_of_convergesInSkDist
    hM hconv σ σ' false true η₂ η₁
  simp only [StarPolynomial.withStar_mk_false, StarPolynomial.withStar_mk_true,
    Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, hcov, MonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hcoeff
  rw [ite_eq_left hσ] at hcoeff
  exact Complex.ofReal_ne_zero.mpr hM.hc_pos.ne' hcoeff.symm

/-- Sharpness of `\label{MainTh3}` (item 1): flattenings in the same right
$\mathfrak{S}_{k,k}$-coset are not $\mathfrak{S}_k$-free in `limitSkProbSpace`. -/
theorem not_isSkFree_same_youngCoset
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    {σ σ' : Equiv.Perm (Fin (2 * k))} (hcos : SameYoungCoset k σ σ') :
    ¬ IsSkFree (limitSkProbSpace hk hM) ![{limitGen k σ}, {limitGen k σ'}] :=
  not_isSkFree_same_youngCoset_of_convergesInSkDist hk hM
    (convergesInSkDist_limitSkProbSpace hk hM) hcos

/-- Sharpness of `\label{MainTh3}` (general limit, $c' \ne 0$): two flattenings in the same
right $(\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle)$-coset are not $\mathfrak{S}_k$-free. -/
theorem not_isSkFree_same_youngSwapCoset_of_convergesInSkDist
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' ≠ 0)
    {S : SkProbSpace k A} {m : Equiv.Perm (Fin (2 * k)) → A}
    (hconv : ConvergesInSkDist μ (fun N ω ↦ flattening (M N ω)) S m)
    {σ σ' : Equiv.Perm (Fin (2 * k))} (hcos : SameYoungSwapCoset k σ σ') :
    ¬ IsSkFree S ![{m σ}, {m σ'}] := by
  obtain ⟨η₁, η₂, b, hσ⟩ := (sameYoungSwapCoset_iff k σ σ').1 hcos
  cases b
  · exact not_isSkFree_same_youngCoset_of_convergesInSkDist hk hM hconv
      ((sameYoungCoset_iff k σ σ').2 ⟨η₁, η₂, by simpa using hσ⟩)
  · intro hfree
    have hcov := ((isSkFree_iff_cov_eq_zero (isSkCentered_of_convergesInSkDist hk hM hconv)
      (isSkCircular_of_convergesInSkDist hk hM hconv)
      (fun i _ hi ↦ by fin_cases i <;> simp_all)).1 hfree)
      (i₁ := 0) (i₂ := 1) (by decide) rfl rfl false false (groupAlgBasis k η₂)
    simp only [Bool.false_eq_true, ↓reduceIte] at hcov
    have hcoeff := coeff_condExp_withStar_mul_incl_mul_withStar_of_convergesInSkDist
      hM hconv σ σ' false false η₂ η₁
    simp only [StarPolynomial.withStar_mk_false, Bool.false_eq_true, ↓reduceIte, one_mul, hcov,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    have hσ' : σ = permGluing η₁ η₂ * swapPerm k * σ' := by simpa using hσ
    rw [ite_eq_left hσ'] at hcoeff
    exact hc' hcoeff.symm

/-- Sharpness of `\label{MainTh3}` (item 2): when $c' \ne 0$, flattenings in the same right
$(\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle)$-coset are not $\mathfrak{S}_k$-free in
`limitSkProbSpace`. -/
theorem not_isSkFree_same_youngSwapCoset
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' ≠ 0)
    {σ σ' : Equiv.Perm (Fin (2 * k))} (hcos : SameYoungSwapCoset k σ σ') :
    ¬ IsSkFree (limitSkProbSpace hk hM) ![{limitGen k σ}, {limitGen k σ'}] :=
  not_isSkFree_same_youngSwapCoset_of_convergesInSkDist hk hM hc'
    (convergesInSkDist_limitSkProbSpace hk hM) hcos

end CosetsAndMainTh3

section ScalarCircularSubcollections

private lemma isSkCentered_comp {k : ℕ} {A J I : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] {S : SkProbSpace k A} {m : J → A} (hcent : IsSkCentered S m) (f : I → J) :
    IsSkCentered S (m ∘ f) := by
  rw [isSkCentered_iff] at hcent ⊢
  intro i
  exact hcent (f i)

private lemma isSkCircular_comp {k : ℕ} {A J I : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] {S : SkProbSpace k A} {m : J → A} (hcirc : IsSkCircular S m) (f : I → J) :
    IsSkCircular S (m ∘ f) := by
  rw [isSkCircular_iff] at hcirc ⊢
  intro L hL x b
  rw [StarPolynomial.withStar_comp]
  exact hcirc L hL (fun ℓ ↦ (f (x ℓ).1, (x ℓ).2)) b

private lemma convergesInStarDist_comp {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {J I A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    {M : ∀ N, Ω N → J → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ}
    {φ : A →ₗ[ℂ] ℂ} {m : J → A} (hconv : ConvergesInStarDist μ M φ m) (f : I → J) :
    ConvergesInStarDist μ (fun N ω i ↦ M N ω (f i)) φ (m ∘ f) := by
  rw [convergesInStarDist_iff] at hconv ⊢
  intro L hL j ε
  simpa only [StarPolynomial.withStar_comp, Function.comp_apply, Prod.map_apply, id_eq] using
    hconv L hL (f ∘ j) ε

private lemma sum_permGluing_diag_ne_bool {k : ℕ} (r : Equiv.Perm (Fin (2 * k)))
    {ε₁ ε₂ : Bool} (hε : ε₁ ≠ ε₂) (c : ℝ) (c' : ℂ) :
    (∑ η' : Equiv.Perm (Fin k),
      (if (if ε₁ then swapPerm k else 1) * r =
          (permGluing η' 1 * if ε₂ then 1 else swapPerm k) * r then
        if ε₁ = ε₂ then (if ε₁ then star c' else c') else (c : ℂ) else 0) •
        groupAlgBasis k η') = (c : ℂ) • 1 := by
  have hperm : (if ε₁ then swapPerm k else 1) = if ε₂ then 1 else swapPerm k := by
    cases ε₁ <;> cases ε₂ <;> simp_all
  have hmatch : ∀ η' : Equiv.Perm (Fin k),
      ((if ε₁ then swapPerm k else 1) * r =
        (permGluing η' 1 * if ε₂ then 1 else swapPerm k) * r) ↔ η' = 1 := fun η' ↦ by
    rw [mul_right_cancel_iff, hperm]
    constructor
    · intro h
      have h1 : permGluing η' (1 : Equiv.Perm (Fin k)) = permGluing 1 1 := by
        rw [permGluing_one]
        calc permGluing η' 1
            = (permGluing η' 1 * (if ε₂ then 1 else swapPerm k)) *
                (if ε₂ then 1 else swapPerm k)⁻¹ := (mul_inv_cancel_right _ _).symm
          _ = (if ε₂ then 1 else swapPerm k) * (if ε₂ then 1 else swapPerm k)⁻¹ := by rw [← h]
          _ = 1 := mul_inv_cancel _
      have hgl : permGluingHom k (η', 1) = permGluingHom k (1, 1) := by
        rw [permGluingHom_apply, permGluingHom_apply]; exact h1
      exact (Prod.ext_iff.1 (permGluingHom_injective k hgl)).1
    · rintro rfl; simp
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))
    (fun η' _ hη ↦ by rw [ite_eq_right ((hmatch η').not.2 hη), zero_smul]) (by simp),
    ite_eq_left ((hmatch 1).2 rfl), ite_eq_right hε, groupAlgBasis_one]

private lemma condExp_withStar_distinct_youngSwapCosets_any_c'
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {A I : Type*} [DecidableEq I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    {S : SkProbSpace k A} {m : Equiv.Perm (Fin (2 * k)) → A}
    (hconv : ConvergesInSkDist μ (fun N ω ↦ flattening (M N ω)) S m)
    {rep : I → Equiv.Perm (Fin (2 * k))}
    (hrep : Pairwise fun i j ↦ ¬ SameYoungSwapCoset k (rep i) (rep j))
    (x y : I × Bool) :
    S.condExp (StarPolynomial.withStar (m ∘ rep) x * StarPolynomial.withStar (m ∘ rep) y) =
      (if x.1 = y.1 ∧ x.2 ≠ y.2 then (c : ℂ) else 0) • 1 := by
  rcases x with ⟨i, ε₁⟩; rcases y with ⟨j, ε₂⟩
  simp only [StarPolynomial.withStar_comp, Function.comp_apply, Prod.map_apply, id_eq]
  have hc := condExp_withStar_mul_incl_mul_withStar_of_convergesInSkDist hM hconv
    (rep i) (rep j) ε₁ ε₂ 1
  simp only [groupAlgBasis_one, map_one, mul_one] at hc
  rw [hc]
  by_cases hij : i = j
  · subst hij
    by_cases hε : ε₁ = ε₂
    · subst hε
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_smul]
      refine Finset.sum_eq_zero fun η' _ ↦ ?_
      by_cases heq : (if ε₁ then swapPerm k else 1) * rep i =
          (permGluing η' 1 * if ε₁ then 1 else swapPerm k) * rep i
      · simp only [heq, ↓reduceIte]
        rw [mul_right_cancel_iff] at heq
        have hswap : swapPerm k ∈ youngSubgroup k := by
          cases ε₁
          · simp only [Bool.false_eq_true, ↓reduceIte] at heq
            have h1 : swapPerm k = (permGluing η' 1)⁻¹ := eq_inv_of_mul_eq_one_right heq.symm
            rw [h1, permGluing_inv]; exact (mem_youngSubgroup_iff _).mpr ⟨η'⁻¹, 1, by simp⟩
          · simp only [↓reduceIte, mul_one] at heq
            exact (mem_youngSubgroup_iff _).mpr ⟨η', 1, heq.symm⟩
        exact absurd hswap (swapPerm_notMem_youngSubgroup hk)
      · rw [ite_eq_right heq, zero_smul]
    · rw [sum_permGluing_diag_ne_bool (rep i) hε c c', ite_eq_left ⟨rfl, hε⟩]
  · rw [show (if i = j ∧ ε₁ ≠ ε₂ then (c : ℂ) else 0) = 0 from
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hij, zero_smul]
    refine Finset.sum_eq_zero fun η' _ ↦ ?_
    by_cases heq : (if ε₁ then swapPerm k else 1) * rep i =
        (permGluing η' 1 * if ε₂ then 1 else swapPerm k) * rep j
    · exact absurd (sameYoungSwapCoset_of_withStar_match heq) (hrep hij)
    · rw [ite_eq_right heq, zero_smul]

/-- Corollary `\label{cor:Cfree-general}` (part 1a): for any representative map `rep` landing in
pairwise distinct $(\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle)$-cosets and arbitrary
$(c, c')$, `(StarPolynomial.withStar (limitGen k ∘ rep))` is a scalar semicircular system with
variance-$c$ circular covariance. -/
theorem isSemicircularSystem_of_distinct_youngSwapCosets
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') {I : Type*} [DecidableEq I]
    (rep : I → Equiv.Perm (Fin (2 * k)))
    (hrep : Pairwise fun i j ↦ ¬ SameYoungSwapCoset k (rep i) (rep j)) :
    IsSemicircularSystem (limitSkProbSpace hk hM).canonicalState
      (StarPolynomial.withStar (limitGen k ∘ rep))
      (Matrix.of fun x y : I × Bool ↦ if x.1 = y.1 ∧ x.2 ≠ y.2 then (c : ℂ) else 0) := by
  have hconv := convergesInSkDist_limitSkProbSpace hk hM
  have hscal : ∀ x y : I × Bool,
      (limitSkProbSpace hk hM).condExp
        (StarPolynomial.withStar (limitGen k ∘ rep) x *
          StarPolynomial.withStar (limitGen k ∘ rep) y) =
        (if x.1 = y.1 ∧ x.2 ≠ y.2 then (c : ℂ) else 0) • 1 :=
    condExp_withStar_distinct_youngSwapCosets_any_c' hk hM hconv hrep
  have hsemi := isSemicircularSystem_of_isSkCircular
    (isSkCentered_comp (isSkCentered_limitGen hk hM) rep)
    (isSkCircular_comp (isSkCircular_limitGen hk hM) rep)
    (fun x y ↦ ⟨_, hscal x y⟩)
  convert hsemi using 2
  ext x y
  rw [SkProbSpace.canonicalState_def, hscal x y, map_smul, unitCoeff_one, smul_eq_mul, mul_one]

/-- Corollary `\label{cor:Cfree-general}` (part 1b): each scaled coordinate
$c^{-1/2} m_{\mathrm{rep}(i)}$ is a standard circular variable in `limitSkProbSpace`. -/
theorem isCircular_of_distinct_youngSwapCosets
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') {I : Type*} (rep : I → Equiv.Perm (Fin (2 * k)))
    (hrep : Pairwise fun i j ↦ ¬ SameYoungSwapCoset k (rep i) (rep j)) (i : I) :
    IsCircular (limitSkProbSpace hk hM).canonicalState
      (((Real.sqrt c : ℂ)⁻¹) • limitGen k (rep i)) := by
  classical
  have hsemi := isSemicircularSystem_of_distinct_youngSwapCosets hk hM rep hrep
  have hsub := hsemi.comp (fun b : Fin 2 ↦ if b = 0 then (i, false) else (i, true))
  let q : ℂ := (Real.sqrt c : ℂ)⁻¹
  have hqstar : star q = q := by simp [q]
  have hqsq : q ^ 2 * (c : ℂ) = 1 := by
    have hcpos : (0 : ℝ) < c := hM.hc_pos
    have hsq : (Real.sqrt c : ℂ) ^ 2 = (c : ℂ) := by
      norm_cast; exact Real.sq_sqrt hcpos.le
    have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcpos.ne'
    have hrtne : (Real.sqrt c : ℂ) ≠ 0 := by
      intro h; rw [h, zero_pow two_ne_zero] at hsq; exact hcne hsq.symm
    dsimp only [q]
    rw [inv_pow, hsq, inv_mul_cancel₀ hcne]
  have hscaled := hsub.sum_smul (Matrix.diagonal fun _ : Fin 2 ↦ q)
  have hvec : (fun r : Fin 2 ↦ ∑ a : Fin 2, Matrix.diagonal (fun _ ↦ q) a r •
      (StarPolynomial.withStar (limitGen k ∘ rep) ∘
        fun b : Fin 2 ↦ if b = 0 then (i, false) else (i, true)) a) =
      ![q • limitGen k (rep i), star (q • limitGen k (rep i))] := by
    ext r
    fin_cases r <;> simp [Fin.sum_univ_two, star_smul, hqstar]
  have hcov : (Matrix.diagonal fun _ : Fin 2 ↦ q)ᵀ *
      (Matrix.of fun x y : I × Bool ↦ if x.1 = y.1 ∧ x.2 ≠ y.2 then (c : ℂ) else 0).submatrix
        (fun b : Fin 2 ↦ if b = 0 then (i, false) else (i, true))
        (fun b : Fin 2 ↦ if b = 0 then (i, false) else (i, true)) *
      Matrix.diagonal (fun _ : Fin 2 ↦ q) = !![0, 1; 1, 0] := by
    have hqsq' : q * (c : ℂ) * q = 1 := by linear_combination hqsq
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hqsq']
  rw [hvec, hcov] at hscaled
  exact hscaled

/-- Corollary `\label{cor:Cfree-general}` (part 1c): `fun i ↦ limitGen k (rep i)` is $*$-freely
independent in `limitSkProbSpace`. -/
theorem isStarFreelyIndependent_of_distinct_youngSwapCosets
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') {I : Type*} (rep : I → Equiv.Perm (Fin (2 * k)))
    (hrep : Pairwise fun i j ↦ ¬ SameYoungSwapCoset k (rep i) (rep j)) :
    IsStarFreelyIndependentElements (limitSkProbSpace hk hM).canonicalState
      (limitGen k ∘ rep) := by
  classical
  have hconv := convergesInSkDist_limitSkProbSpace hk hM
  have hscal := condExp_withStar_distinct_youngSwapCosets_any_c' hk hM hconv hrep
  refine isStarFreelyIndependentElements_of_isSkCircular
    (isSkCentered_comp (isSkCentered_limitGen hk hM) rep)
    (isSkCircular_comp (isSkCircular_limitGen hk hM) rep)
    (fun x y ↦ ⟨_, hscal x y⟩) ?_
  intro j₁ j₂ hj ε₁ ε₂
  rw [SkProbSpace.canonicalState_def, hscal (j₁, ε₁) (j₂, ε₂), ite_eq_right (by simp [hj]),
    zero_smul, map_zero]

/-- Corollary `\label{cor:Cfree-general}` (part 1d): the finite-$N$ flattenings
`fun N ω i ↦ flattening (M N ω) (rep i)` converge in $*$-distribution to `limitGen k ∘ rep`. -/
theorem convergesInStarDist_of_distinct_youngSwapCosets
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') {I : Type*} (rep : I → Equiv.Perm (Fin (2 * k))) :
    ConvergesInStarDist μ (fun N ω i ↦ flattening (M N ω) (rep i))
      (limitSkProbSpace hk hM).canonicalState (limitGen k ∘ rep) :=
  convergesInStarDist_comp (convergesInSkDist_limitSkProbSpace hk hM).convergesInStarDist rep

/-- Representative map extended with transposes `(i, b) ↦ (if b then swapPerm k else 1) * rep i`. -/
def repWithTranspose {k : ℕ} {I : Type*} (rep : I → Equiv.Perm (Fin (2 * k))) :
    I × Bool → Equiv.Perm (Fin (2 * k)) :=
  fun p ↦ (if p.2 then swapPerm k else 1) * rep p.1

theorem repWithTranspose_def {k : ℕ} {I : Type*} (rep : I → Equiv.Perm (Fin (2 * k)))
    (p : I × Bool) :
    repWithTranspose rep p = (if p.2 then swapPerm k else 1) * rep p.1 := by
  rw [repWithTranspose]

private lemma pairwise_not_sameYoungCoset_repWithTranspose {k : ℕ} (hk : 1 ≤ k) {I : Type*}
    {rep : I → Equiv.Perm (Fin (2 * k))}
    (hrep : Pairwise fun i j ↦ ¬ SameYoungSwapCoset k (rep i) (rep j)) :
    Pairwise fun p q : I × Bool ↦ ¬ SameYoungCoset k (repWithTranspose rep p)
      (repWithTranspose rep q) := by
  rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hne hcos
  rw [repWithTranspose_def, repWithTranspose_def] at hcos
  have hswap : SameYoungSwapCoset k (rep i) (rep j) := by
    rw [sameYoungSwapCoset_def]
    obtain ⟨η₁, η₂, hη⟩ := (mem_youngSubgroup_iff _).1 hcos
    have h1 : (if b₁ then swapPerm k else 1) * rep i *
        ((if b₂ then swapPerm k else 1) * rep j)⁻¹ ∈ youngSwapSubgroup k :=
      (mem_youngSwapSubgroup_iff k _).2 ⟨η₁, η₂, false, by simpa using hη.symm⟩
    have hb₁ : (if b₁ then swapPerm k else 1) ∈ youngSwapSubgroup k := by
      cases b₁
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact one_mem _
      · simp only [↓reduceIte]; exact (mem_youngSwapSubgroup_iff k _).mpr ⟨1, 1, true, by simp⟩
    have hb₂ : (if b₂ then swapPerm k else 1) ∈ youngSwapSubgroup k := by
      cases b₂
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact one_mem _
      · simp only [↓reduceIte]; exact (mem_youngSwapSubgroup_iff k _).mpr ⟨1, 1, true, by simp⟩
    have hid : rep i * (rep j)⁻¹ = (if b₁ then swapPerm k else 1)⁻¹ *
        ((if b₁ then swapPerm k else 1) * rep i * ((if b₂ then swapPerm k else 1) * rep j)⁻¹) *
        (if b₂ then swapPerm k else 1) := by group
    rw [hid]
    exact (youngSwapSubgroup k).mul_mem ((youngSwapSubgroup k).mul_mem
      ((youngSwapSubgroup k).inv_mem hb₁) h1) hb₂
  by_cases hij : i = j
  · subst hij
    have hbne : b₁ ≠ b₂ := fun hb ↦ hne (Prod.ext rfl hb)
    rw [sameYoungCoset_def] at hcos
    refine swapPerm_notMem_youngSubgroup hk ?_
    cases b₁ <;> cases b₂
    · exact absurd rfl hbne
    · simpa [mul_inv_rev, mul_assoc] using hcos
    · simpa [mul_inv_rev, mul_assoc] using hcos
    · exact absurd rfl hbne
  · exact hrep hij hswap

private lemma condExp_withStar_repWithTranspose {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k) {A I : Type*} [DecidableEq I]
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    {S : SkProbSpace k A} {m : Equiv.Perm (Fin (2 * k)) → A}
    (hconv : ConvergesInSkDist μ (fun N ω ↦ flattening (M N ω)) S m)
    {rep : I → Equiv.Perm (Fin (2 * k))}
    (hrep : Pairwise fun i j ↦ ¬ SameYoungSwapCoset k (rep i) (rep j))
    (x y : (I × Bool) × Bool) :
    S.condExp (StarPolynomial.withStar (m ∘ repWithTranspose rep) x *
        StarPolynomial.withStar (m ∘ repWithTranspose rep) y) =
      (if x.1 = y.1 ∧ x.2 ≠ y.2 then (c : ℂ) else 0) • 1 := by
  rcases x with ⟨p, ε₁⟩; rcases y with ⟨q, ε₂⟩
  simp only [StarPolynomial.withStar_comp, Function.comp_apply, Prod.map_apply, id_eq]
  have hc := condExp_withStar_mul_incl_mul_withStar_of_convergesInSkDist hM hconv
    (repWithTranspose rep p) (repWithTranspose rep q) ε₁ ε₂ 1
  simp only [groupAlgBasis_one, map_one, mul_one] at hc
  rw [hc]
  by_cases hpq : p = q
  · subst hpq
    by_cases hε : ε₁ = ε₂
    · subst hε; simp [hc']
    · rw [sum_permGluing_diag_ne_bool (repWithTranspose rep p) hε c c', ite_eq_left ⟨rfl, hε⟩]
  · rw [show (if p = q ∧ ε₁ ≠ ε₂ then (c : ℂ) else 0) = 0 from
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hpq, zero_smul]
    refine Finset.sum_eq_zero fun η' _ ↦ ?_
    by_cases hε : ε₁ = ε₂
    · subst hε; simp [hc']
    · by_cases heq : (if ε₁ then swapPerm k else 1) * repWithTranspose rep p =
          (permGluing η' 1 * if ε₂ then 1 else swapPerm k) * repWithTranspose rep q
      · exact absurd (sameYoungCoset_of_withStar_match hε heq)
          (pairwise_not_sameYoungCoset_repWithTranspose hk hrep hpq)
      · rw [ite_eq_right heq, zero_smul]

/-- Corollary `\label{cor:Cfree-general}` (part 2a, $c' = 0$): adjoining the transposes via
`repWithTranspose rep` still yields a scalar semicircular system. -/
theorem isSemicircularSystem_of_distinct_youngSwapCosets_withTranspose
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    {I : Type*} [DecidableEq I] (rep : I → Equiv.Perm (Fin (2 * k)))
    (hrep : Pairwise fun i j ↦ ¬ SameYoungSwapCoset k (rep i) (rep j)) :
    IsSemicircularSystem (limitSkProbSpace hk hM).canonicalState
      (StarPolynomial.withStar (limitGen k ∘ repWithTranspose rep))
      (Matrix.of fun x y : (I × Bool) × Bool ↦
        if x.1 = y.1 ∧ x.2 ≠ y.2 then (c : ℂ) else 0) := by
  have hconv := convergesInSkDist_limitSkProbSpace hk hM
  have hscal := condExp_withStar_repWithTranspose hk hM hc' hconv hrep
  have hsemi := isSemicircularSystem_of_isSkCircular
    (isSkCentered_comp (isSkCentered_limitGen hk hM) (repWithTranspose rep))
    (isSkCircular_comp (isSkCircular_limitGen hk hM) (repWithTranspose rep))
    (fun x y ↦ ⟨_, hscal x y⟩)
  convert hsemi using 2
  ext x y
  rw [SkProbSpace.canonicalState_def, hscal x y, map_smul, unitCoeff_one, smul_eq_mul, mul_one]

/-- Corollary `\label{cor:Cfree-general}` (part 2b, $c' = 0$): `limitGen k ∘ repWithTranspose rep`
is $*$-freely independent in `limitSkProbSpace`. -/
theorem isStarFreelyIndependent_of_distinct_youngSwapCosets_withTranspose
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    {I : Type*} (rep : I → Equiv.Perm (Fin (2 * k)))
    (hrep : Pairwise fun i j ↦ ¬ SameYoungSwapCoset k (rep i) (rep j)) :
    IsStarFreelyIndependentElements (limitSkProbSpace hk hM).canonicalState
      (limitGen k ∘ repWithTranspose rep) := by
  classical
  have hconv := convergesInSkDist_limitSkProbSpace hk hM
  have hscal := condExp_withStar_repWithTranspose hk hM hc' hconv hrep
  refine isStarFreelyIndependentElements_of_isSkCircular
    (isSkCentered_comp (isSkCentered_limitGen hk hM) (repWithTranspose rep))
    (isSkCircular_comp (isSkCircular_limitGen hk hM) (repWithTranspose rep))
    (fun x y ↦ ⟨_, hscal x y⟩) ?_
  intro p q hpq ε₁ ε₂
  rw [SkProbSpace.canonicalState_def, hscal (p, ε₁) (q, ε₂), ite_eq_right (by simp [hpq]),
    zero_smul, map_zero]

/-- Corollary `\label{cor:Cfree-general}` (part 2c): the flattenings together with their
transposes converge in $*$-distribution to `limitGen k ∘ repWithTranspose rep`. -/
theorem convergesInStarDist_of_distinct_youngSwapCosets_withTranspose
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') {I : Type*} (rep : I → Equiv.Perm (Fin (2 * k))) :
    ConvergesInStarDist μ
      (fun N ω (p : I × Bool) ↦
        if p.2 then (flattening (M N ω) (rep p.1))ᵀ else flattening (M N ω) (rep p.1))
      (limitSkProbSpace hk hM).canonicalState (limitGen k ∘ repWithTranspose rep) := by
  have hrew : (fun N ω (p : I × Bool) ↦
      if p.2 then (flattening (M N ω) (rep p.1))ᵀ else flattening (M N ω) (rep p.1)) =
      fun N ω p ↦ flattening (M N ω) (repWithTranspose rep p) := by
    funext N ω ⟨i, b⟩
    cases b <;> simp [repWithTranspose_def, flattening_swapPerm_mul]
  rw [hrew]
  exact convergesInStarDist_comp (convergesInSkDist_limitSkProbSpace hk hM).convergesInStarDist
    (repWithTranspose rep)

end ScalarCircularSubcollections

end Papers.arxiv_2307_11439
