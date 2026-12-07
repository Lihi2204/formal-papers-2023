module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v3, https://arxiv.org/abs/2309.07956v3, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.ExteriorPower.Complex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.StdBasis
public import Papers.arxiv_2309_07956.ShuffleSigns
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import Mathlib.Analysis.Complex.Norm

/-!
# Fermionic Fock Space, Creation/Annihilation Algebra, and Canonical Bridges

Formalization of the $l$-mode fermionic Fock space $\mathcal{H}$, the $n$-particle sector
$\mathcal{H}_n$, creation and annihilation operators $\psi^\dagger_j, \psi_j$ and monomials
$\Psi^\dagger_B, \Psi_B$, mode and total particle-number operators $n_j, N$, excitation
commutation laws, and canonical bridges to `EuclideanSpace`, `ExteriorAlgebra`, and `⋀[ℂ]^n`
from *Classifying fermionic states via many-body correlation measures* (`arXiv:2309.07956v3`).
All results are proved under standard Lean axioms.

## Main declarations

* `FockSpace`, `fockBasis`, `fockVacuum`, `fockExpand`, `fockInner`, `fockNormSq`: occupation
  basis $\ket{S}$, vacuum $\ket{\varnothing}$, and Hermitian inner product on $\mathcal{H}$.
* `IsNParticleState`, `nParticleSubspace`: the $n$-fermion sector $\mathcal{H}_{l,n}$.
* `create`, `annih`, `createMonomial`, `annihMonomial`: single-mode and multi-mode creation and
  annihilation operators, CAR, and Hermitian adjointness.
* `modeNumberOp`, `totalNumberOp`: mode and total particle-number operators $n_j, N$.
* `createMonomial_comp_annihMonomial_fockBasis`, `createMonomial_comp_annihMonomial_comm`:
  excitation actions on Slater basis states and commutation/composition rules.
* `fockEquivEuclideanSpace`, `fockEquivExteriorAlgebra`,
  `nParticleSubspaceEquivExteriorPower`: canonical bridges to `EuclideanSpace`,
  `ExteriorAlgebra`, and `⋀[ℂ]^n`.
-/

public section

namespace Papers.arxiv_2309_07956

open scoped BigOperators InnerProductSpace

/-! ### 1. Fermionic Fock space, inner product, and $n$-particle sector -/

section FockSpace

/-- The fermionic Fock space on `l` modes, represented as amplitudes `Finset (Fin l) → ℂ`. -/
abbrev FockSpace (l : ℕ) : Type := Finset (Fin l) → ℂ

/-- The occupation-number basis state $\ket{S}$ for a subset of modes `S : Finset (Fin l)`. -/
def fockBasis {l : ℕ} (S : Finset (Fin l)) : FockSpace l := Pi.single S 1

theorem fockBasis_def {l : ℕ} (S : Finset (Fin l)) :
    fockBasis S = Pi.single S (1 : ℂ) := by rfl

@[simp] theorem fockBasis_apply {l : ℕ} (S T : Finset (Fin l)) :
    fockBasis S T = if T = S then 1 else 0 := by simp [fockBasis_def, Pi.single_apply]

/-- The Fock vacuum state $\ket{\varnothing}$ on `l` modes. -/
def fockVacuum (l : ℕ) : FockSpace l := fockBasis ∅

theorem fockVacuum_def (l : ℕ) : fockVacuum l = fockBasis ∅ := by rfl

@[simp] theorem fockVacuum_apply (l : ℕ) (S : Finset (Fin l)) :
    fockVacuum l S = if S = ∅ then 1 else 0 := by simp [fockVacuum_def]

/-- Expansion of $\ket{v}$ in the occupation basis: $\ket{v} = \sum_S v(S)\ket{S}$. -/
theorem fockExpand {l : ℕ} (v : FockSpace l) :
    v = ∑ S : Finset (Fin l), v S • fockBasis S := by
  ext T; simp [Finset.sum_apply, fockBasis_apply]

/-- Two linear operators on `FockSpace l` agree if they agree at every state and index. -/
theorem fockLinearMap_ext {l : ℕ} {f g : FockSpace l →ₗ[ℂ] FockSpace l}
    (h : ∀ (v : FockSpace l) (S : Finset (Fin l)), f v S = g v S) : f = g :=
  LinearMap.ext fun v ↦ funext (h v)

/-- Two linear operators on `FockSpace l` agree if they agree on all `fockBasis S`. -/
theorem linearMap_ext_of_fockBasis {l : ℕ} {f g : FockSpace l →ₗ[ℂ] FockSpace l}
    (h : ∀ S : Finset (Fin l), f (fockBasis S) = g (fockBasis S)) : f = g :=
  LinearMap.ext fun v ↦ by rw [fockExpand v, map_sum, map_sum]; simp only [map_smul, h]

/-- Standard Hermitian inner product $\langle u | v \rangle = \sum_S u(S)^* v(S)$. -/
def fockInner {l : ℕ} (u v : FockSpace l) : ℂ := ∑ S : Finset (Fin l), star (u S) * v S

theorem fockInner_def {l : ℕ} (u v : FockSpace l) :
    fockInner u v = ∑ S : Finset (Fin l), star (u S) * v S := by rfl

/-- Squared norm $\|v\|^2 = \sum_S |v(S)|^2$ on `FockSpace l`. -/
def fockNormSq {l : ℕ} (v : FockSpace l) : ℝ := ∑ S : Finset (Fin l), Complex.normSq (v S)

theorem fockNormSq_def {l : ℕ} (v : FockSpace l) :
    fockNormSq v = ∑ S : Finset (Fin l), Complex.normSq (v S) := by rfl

@[simp] theorem fockInner_fockBasis {l : ℕ} (S T : Finset (Fin l)) :
    fockInner (fockBasis S) (fockBasis T) = if S = T then 1 else 0 := by
  simp only [fockInner_def, fockBasis_apply]; rw [Finset.sum_eq_single S]
  · by_cases h : T = S <;> [subst h; have h' : S ≠ T := Ne.symm h] <;> simp [*]
  · intro R _ hRS; simp [hRS]
  · intro hS; exact False.elim (hS (Finset.mem_univ S))

@[simp] theorem fockInner_zero_left {l : ℕ} (v : FockSpace l) : fockInner 0 v = 0 := by
  simp [fockInner_def]

@[simp] theorem fockInner_zero_right {l : ℕ} (u : FockSpace l) : fockInner u 0 = 0 := by
  simp [fockInner_def]

theorem fockInner_add_left {l : ℕ} (u₁ u₂ v : FockSpace l) :
    fockInner (u₁ + u₂) v = fockInner u₁ v + fockInner u₂ v := by
  simp only [fockInner_def, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

theorem fockInner_add_right {l : ℕ} (u v₁ v₂ : FockSpace l) :
    fockInner u (v₁ + v₂) = fockInner u v₁ + fockInner u v₂ := by
  simp only [fockInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem fockInner_smul_left {l : ℕ} (c : ℂ) (u v : FockSpace l) :
    fockInner (c • u) v = star c * fockInner u v := by
  simp only [fockInner_def, Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, ← Finset.mul_sum]

theorem fockInner_smul_right {l : ℕ} (c : ℂ) (u v : FockSpace l) :
    fockInner u (c • v) = c * fockInner u v := by
  simp only [fockInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by ring

theorem star_fockInner {l : ℕ} (u v : FockSpace l) : star (fockInner u v) = fockInner v u := by
  simp only [fockInner_def, star_sum, star_mul', star_star, mul_comm]

theorem fockInner_sum_left {l : ℕ} {α : Type*} (s : Finset α) (f : α → FockSpace l)
    (v : FockSpace l) : fockInner (∑ a ∈ s, f a) v = ∑ a ∈ s, fockInner (f a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fockInner_def]
  | @insert a s ha ih => rw [Finset.sum_insert ha, fockInner_add_left, ih, Finset.sum_insert ha]

theorem fockInner_sum_right {l : ℕ} {α : Type*} (u : FockSpace l) (s : Finset α)
    (f : α → FockSpace l) : fockInner u (∑ a ∈ s, f a) = ∑ a ∈ s, fockInner u (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fockInner_def]
  | @insert a s ha ih => rw [Finset.sum_insert ha, fockInner_add_right, ih, Finset.sum_insert ha]

/-- Adjointness of linear maps `A` and `B` with respect to `fockInner` reduces to basis states. -/
theorem fockInner_map_eq_of_fockBasis {l : ℕ} {A B : FockSpace l →ₗ[ℂ] FockSpace l}
    (h : ∀ S T : Finset (Fin l),
      fockInner (A (fockBasis S)) (fockBasis T) = fockInner (fockBasis S) (B (fockBasis T)))
    (u v : FockSpace l) : fockInner (A u) v = fockInner u (B v) := by
  conv_lhs => rw [fockExpand u, fockExpand v]
  conv_rhs => rw [fockExpand u, fockExpand v]
  simp only [map_sum, map_smul, fockInner_sum_left, fockInner_sum_right,
    fockInner_smul_left, fockInner_smul_right, h]

/-- Inner product of a state with itself equals its squared norm cast to `ℂ`. -/
theorem fockInner_self_eq_fockNormSq {l : ℕ} (v : FockSpace l) :
    fockInner v v = (fockNormSq v : ℂ) := by
  simp only [fockInner_def, fockNormSq_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [mul_comm, Complex.star_def, Complex.mul_conj]

/-- Squared Fock norm of any state is non-negative. -/
theorem fockNormSq_nonneg {l : ℕ} (v : FockSpace l) : 0 ≤ fockNormSq v :=
  Finset.sum_nonneg fun S _ ↦ Complex.normSq_nonneg (v S)

@[simp] theorem fockNormSq_eq_zero_iff {l : ℕ} (v : FockSpace l) : fockNormSq v = 0 ↔ v = 0 := by
  rw [fockNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun S _ ↦ Complex.normSq_nonneg (v S))]
  simp [funext_iff]

/-- Predicate characterizing $n$-fermion states in `FockSpace l`. -/
def IsNParticleState {l : ℕ} (n : ℕ) (v : FockSpace l) : Prop :=
  ∀ S : Finset (Fin l), v S ≠ 0 → S.card = n

@[simp, grind =] theorem isNParticleState_iff {l : ℕ} (n : ℕ) (v : FockSpace l) :
    IsNParticleState n v ↔ ∀ S : Finset (Fin l), v S ≠ 0 → S.card = n := Iff.rfl

/-- The $n$-particle Hilbert subspace $\mathcal{H}_n \subset \mathrm{FockSpace}(l)$. -/
def nParticleSubspace (l n : ℕ) : Submodule ℂ (FockSpace l) where
  carrier := {v | IsNParticleState n v}
  add_mem' {u v} hu hv S hS := by
    by_cases huS : u S = 0
    · refine hv S ?_; simpa [huS] using hS
    · exact hu S huS
  zero_mem' _ hS := False.elim (hS rfl)
  smul_mem' _ {v} hv S hS := hv S (right_ne_zero_of_mul hS)

@[simp] theorem mem_nParticleSubspace_iff {l n : ℕ} {v : FockSpace l} :
    v ∈ nParticleSubspace l n ↔ IsNParticleState n v := Iff.rfl

theorem isNParticleState_fockBasis {l : ℕ} (S : Finset (Fin l)) :
    IsNParticleState S.card (fockBasis S) := fun T hT ↦ by
  simp only [fockBasis_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    Decidable.not_not] at hT
  rw [hT]

end FockSpace

/-! ### 2. Creation and annihilation operators, monomials, and CAR -/

section CreationAnnihilation

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- Single-mode fermionic creation operator $\psi^\dagger_j$ on `FockSpace l`. -/
def create {l : ℕ} (j : Fin l) : FockSpace l →ₗ[ℂ] FockSpace l where
  toFun v S := if j ∈ S then (shuffleSign (S.erase j) {j} : ℂ) * v (S.erase j) else 0
  map_add' _ _ := by ext; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp] theorem create_apply {l : ℕ} (j : Fin l) (v : FockSpace l) (S : Finset (Fin l)) :
    create j v S =
      if j ∈ S then (shuffleSign (S.erase j) {j} : ℂ) * v (S.erase j) else 0 := by rfl

/-- Single-mode fermionic annihilation operator $\psi_j$ on `FockSpace l`. -/
def annih {l : ℕ} (j : Fin l) : FockSpace l →ₗ[ℂ] FockSpace l where
  toFun v S := if j ∉ S then (shuffleSign S {j} : ℂ) * v (insert j S) else 0
  map_add' _ _ := by ext; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp] theorem annih_apply {l : ℕ} (j : Fin l) (v : FockSpace l) (S : Finset (Fin l)) :
    annih j v S = if j ∉ S then (shuffleSign S {j} : ℂ) * v (insert j S) else 0 := by rfl

/-- Multi-mode creation operator monomial $\Psi^\dagger_B$ on `FockSpace l`. -/
def createMonomial {l : ℕ} (B : Finset (Fin l)) : FockSpace l →ₗ[ℂ] FockSpace l where
  toFun v S := if B ⊆ S then (shuffleSign (S \ B) B : ℂ) * v (S \ B) else 0
  map_add' _ _ := by ext; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp] theorem createMonomial_apply {l : ℕ} (B : Finset (Fin l)) (v : FockSpace l)
    (S : Finset (Fin l)) :
    createMonomial B v S = if B ⊆ S then (shuffleSign (S \ B) B : ℂ) * v (S \ B) else 0 := by
  rfl

/-- Multi-mode annihilation operator monomial $\Psi_B$ on `FockSpace l`. -/
def annihMonomial {l : ℕ} (B : Finset (Fin l)) : FockSpace l →ₗ[ℂ] FockSpace l where
  toFun v S := if Disjoint S B then (shuffleSign S B : ℂ) * v (S ∪ B) else 0
  map_add' _ _ := by ext; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp] theorem annihMonomial_apply {l : ℕ} (B : Finset (Fin l)) (v : FockSpace l)
    (S : Finset (Fin l)) :
    annihMonomial B v S =
      if Disjoint S B then (shuffleSign S B : ℂ) * v (S ∪ B) else 0 := by rfl

@[simp] theorem createMonomial_empty {l : ℕ} :
    createMonomial (∅ : Finset (Fin l)) = LinearMap.id :=
  fockLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem annihMonomial_empty {l : ℕ} :
    annihMonomial (∅ : Finset (Fin l)) = LinearMap.id :=
  fockLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem createMonomial_singleton {l : ℕ} (j : Fin l) :
    createMonomial ({j} : Finset (Fin l)) = create j :=
  fockLinearMap_ext fun _ _ ↦ by simp [Finset.sdiff_singleton_eq_erase]

@[simp] theorem annihMonomial_singleton {l : ℕ} (j : Fin l) :
    annihMonomial ({j} : Finset (Fin l)) = annih j :=
  fockLinearMap_ext fun _ _ ↦ by simp [Finset.union_singleton]

/-- Action of $\Psi^\dagger_B$ on $\ket{A}$: $\sigma(A, B)\ket{A \cup B}$ for
$A \cap B = \varnothing$, else `0`. -/
@[simp] theorem createMonomial_fockBasis {l : ℕ} (B A : Finset (Fin l)) :
    createMonomial B (fockBasis A) =
      if Disjoint A B then (shuffleSign A B : ℂ) • fockBasis (A ∪ B) else 0 := by
  ext S; simp only [createMonomial_apply, fockBasis_apply, mul_ite, mul_one, mul_zero]
  by_cases hAB : Disjoint A B <;> by_cases hBS : B ⊆ S
  · have hiff : S \ B = A ↔ S = A ∪ B :=
      ⟨fun h ↦ by rw [← h, Finset.sdiff_union_of_subset hBS],
        fun h ↦ by rw [h, Finset.union_sdiff_cancel_right hAB]⟩
    by_cases hSA : S \ B = A
    · have h' := hiff.mp hSA; subst h'; simp [hAB, hBS, hSA]
    · simp [hAB, hBS, hSA, mt hiff.mpr hSA]
  · simp [hAB, hBS, show S ≠ A ∪ B from fun h ↦ hBS (h ▸ Finset.subset_union_right)]
  · simp [hAB, hBS, show S \ B ≠ A from fun h ↦ hAB (h ▸ Finset.sdiff_disjoint)]
  · simp [hAB, hBS]

/-- Action of $\Psi_B$ on $\ket{A}$: $\sigma(A \setminus B, B)\ket{A \setminus B}$ for
$B \subseteq A$, else `0`. -/
@[simp] theorem annihMonomial_fockBasis {l : ℕ} (B A : Finset (Fin l)) :
    annihMonomial B (fockBasis A) =
      if B ⊆ A then (shuffleSign (A \ B) B : ℂ) • fockBasis (A \ B) else 0 := by
  ext S; simp only [annihMonomial_apply, fockBasis_apply, mul_ite, mul_one, mul_zero]
  by_cases hBA : B ⊆ A <;> by_cases hSB : Disjoint S B
  · have hiff : S ∪ B = A ↔ S = A \ B :=
      ⟨fun h ↦ by rw [← h, Finset.union_sdiff_cancel_right hSB],
        fun h ↦ by rw [h, Finset.sdiff_union_of_subset hBA]⟩
    by_cases hSA : S ∪ B = A
    · have h' := hiff.mp hSA; subst h'; simp [hBA, hSB, hSA]
    · simp [hBA, hSB, hSA, mt hiff.mpr hSA]
  · simp [hBA, hSB, show S ≠ A \ B from fun h ↦ hSB (h ▸ Finset.sdiff_disjoint)]
  · simp [hBA, hSB, show S ∪ B ≠ A from fun h ↦ hBA (h ▸ Finset.subset_union_right)]
  · simp [hBA, hSB]

/-- Action of the single-mode creation operator $\psi^\dagger_j$ on a basis state $\ket{S}$. -/
@[simp] theorem create_fockBasis {l : ℕ} (j : Fin l) (S : Finset (Fin l)) :
    create j (fockBasis S) =
      if j ∈ S then 0 else (shuffleSign S {j} : ℂ) • fockBasis (S ∪ {j}) := by
  rw [← createMonomial_singleton j, createMonomial_fockBasis]
  by_cases hj : j ∈ S <;> simp [hj]

/-- Action of the single-mode annihilation operator $\psi_j$ on a basis state $\ket{S}$. -/
@[simp] theorem annih_fockBasis {l : ℕ} (j : Fin l) (S : Finset (Fin l)) :
    annih j (fockBasis S) =
      if j ∈ S then (shuffleSign (S \ {j}) {j} : ℂ) • fockBasis (S \ {j}) else 0 := by
  rw [← annihMonomial_singleton j, annihMonomial_fockBasis]; simp

/-- Creating modes in `S` from the vacuum yields $\ket{S} = \Psi^\dagger_S \ket{\varnothing}$. -/
@[simp] theorem createMonomial_fockVacuum {l : ℕ} (S : Finset (Fin l)) :
    createMonomial S (fockVacuum l) = fockBasis S := by rw [fockVacuum_def]; simp

/-- Product rule for annihilation monomials: $\Psi_A \Psi_B = \sigma(A, B)\Psi_{A \cup B}$. -/
theorem annihMonomial_comp_annihMonomial {l : ℕ} {A B : Finset (Fin l)} (hAB : Disjoint A B) :
    annihMonomial A ∘ₗ annihMonomial B = (shuffleSign A B : ℂ) • annihMonomial (A ∪ B) := by
  refine linearMap_ext_of_fockBasis fun S ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, annihMonomial_fockBasis]
  by_cases hBS : B ⊆ S
  · have hiff : A ⊆ S \ B ↔ A ∪ B ⊆ S := by
      rw [Finset.subset_sdiff, and_iff_left hAB, Finset.union_subset_iff]
      exact ⟨fun h ↦ ⟨h, hBS⟩, fun h ↦ h.1⟩
    by_cases hAS : A ⊆ S \ B
    · have hsdiff : (S \ B) \ A = S \ (A ∪ B) := by ext x; simp [and_assoc, and_comm]
      have hdisj : Disjoint (S \ (A ∪ B)) A := Disjoint.mono_left
        (Finset.sdiff_subset_sdiff (Finset.Subset.refl S) Finset.subset_union_left)
        Finset.sdiff_disjoint
      have hdecomp : S \ B = (S \ (A ∪ B)) ∪ A := by
        rw [← hsdiff, Finset.sdiff_union_of_subset hAS]
      simp only [hBS, hAS, hiff.mp hAS, ite_true, map_smul, annihMonomial_fockBasis, smul_smul,
        hsdiff]
      congr 1; exact_mod_cast (by
        rw [hdecomp, shuffleSign_union_left hdisj B, shuffleSign_union_right _ hAB]; ring :
        shuffleSign (S \ B) B * shuffleSign (S \ (A ∪ B)) A =
          shuffleSign A B * shuffleSign (S \ (A ∪ B)) (A ∪ B))
    · simp [hBS, hAS, mt hiff.mpr hAS]
  · simp [hBS, show ¬ A ∪ B ⊆ S from
      fun h ↦ hBS (Finset.Subset.trans Finset.subset_union_right h)]

/-- Product rule for creation monomials:
$\Psi^\dagger_B \Psi^\dagger_A = \sigma(A, B)\Psi^\dagger_{A \cup B}$. -/
theorem createMonomial_comp_createMonomial {l : ℕ} {A B : Finset (Fin l)} (hAB : Disjoint A B) :
    createMonomial B ∘ₗ createMonomial A = (shuffleSign A B : ℂ) • createMonomial (A ∪ B) := by
  refine linearMap_ext_of_fockBasis fun S ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, createMonomial_fockBasis]
  by_cases hSA : Disjoint S A
  · have hiff : Disjoint (S ∪ A) B ↔ Disjoint S (A ∪ B) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, and_iff_left hAB,
        and_iff_right hSA]
    by_cases hSB : Disjoint (S ∪ A) B
    · simp only [hSA, hSB, hiff.mp hSB, ite_true, map_smul, createMonomial_fockBasis, smul_smul,
        Finset.union_assoc]
      congr 1; exact_mod_cast (by
        rw [shuffleSign_union_left hSA B, shuffleSign_union_right S hAB]; ring :
        shuffleSign S A * shuffleSign (S ∪ A) B = shuffleSign A B * shuffleSign S (A ∪ B))
    · simp [hSA, hSB, mt hiff.mpr hSB]
  · simp [hSA]

/-- Product of two annihilation monomials with overlapping mode sets vanishes. -/
theorem annihMonomial_comp_annihMonomial_of_not_disjoint {l : ℕ} {A B : Finset (Fin l)}
    (hAB : ¬ Disjoint A B) : annihMonomial A ∘ₗ annihMonomial B = 0 :=
  linearMap_ext_of_fockBasis fun S ↦ by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, annihMonomial_fockBasis]
    split_ifs with hBS
    · simp [show ¬ A ⊆ S \ B from fun h ↦ hAB (Disjoint.mono_left h Finset.sdiff_disjoint)]
    · exact map_zero _

/-- Product of two creation monomials with overlapping mode sets vanishes. -/
theorem createMonomial_comp_createMonomial_of_not_disjoint {l : ℕ} {A B : Finset (Fin l)}
    (hAB : ¬ Disjoint A B) : createMonomial A ∘ₗ createMonomial B = 0 :=
  linearMap_ext_of_fockBasis fun S ↦ by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, createMonomial_fockBasis]
    split_ifs with hSB
    · simp [show ¬ Disjoint (S ∪ B) A from fun h ↦ hAB (Finset.disjoint_union_left.mp h).2.symm]
    · exact map_zero _

private lemma foldr_comp_append {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (L₁ L₂ : List (M →ₗ[ℂ] M)) :
    (L₁ ++ L₂).foldr LinearMap.comp LinearMap.id =
      (L₁.foldr LinearMap.comp LinearMap.id) ∘ₗ (L₂.foldr LinearMap.comp LinearMap.id) := by
  induction L₁ with | nil => ext; simp | cons f L₁ ih => ext; simp [ih]

private lemma head_disjoint_and_sign {l : ℕ} {b : Fin l} {L : List (Fin l)}
    (hb : ∀ c ∈ L, b < c) :
    Disjoint ({b} : Finset (Fin l)) L.toFinset ∧
      shuffleSign ({b} : Finset (Fin l)) L.toFinset = 1 :=
  ⟨Finset.disjoint_singleton_left.mpr fun h ↦ lt_irrefl b (hb b (List.mem_toFinset.mp h)),
   shuffleSign_eq_one_of_lt fun _ ha c hc ↦
     (Finset.mem_singleton.mp ha) ▸ hb c (List.mem_toFinset.mp hc)⟩

private lemma annihMonomial_toFinset_of_pairwise_lt {l : ℕ} {L : List (Fin l)}
    (hL : L.Pairwise (· < ·)) :
    annihMonomial L.toFinset = (L.map annih).foldr LinearMap.comp LinearMap.id := by
  induction L with
  | nil => simp
  | cons b L' ih =>
    rw [List.pairwise_cons] at hL; obtain ⟨hdisj, hsign⟩ := head_disjoint_and_sign hL.1
    have hunion : (b :: L').toFinset = {b} ∪ L'.toFinset := by ext x; simp
    simp only [List.map_cons, List.foldr_cons, ← ih hL.2, ← annihMonomial_singleton,
      annihMonomial_comp_annihMonomial hdisj, hsign, Int.cast_one, one_smul, hunion]

private lemma createMonomial_toFinset_of_pairwise_lt {l : ℕ} {L : List (Fin l)}
    (hL : L.Pairwise (· < ·)) :
    createMonomial L.toFinset = ((L.reverse).map create).foldr LinearMap.comp LinearMap.id := by
  induction L with
  | nil => simp
  | cons b L' ih =>
    rw [List.pairwise_cons] at hL; obtain ⟨hdisj, hsign⟩ := head_disjoint_and_sign hL.1
    have hunion : (b :: L').toFinset = {b} ∪ L'.toFinset := by ext x; simp
    simp only [List.reverse_cons, List.map_append, foldr_comp_append, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil, LinearMap.comp_id, ← ih hL.2,
      ← createMonomial_singleton, createMonomial_comp_createMonomial hdisj, hsign, Int.cast_one,
      one_smul, hunion]

/-- $\Psi_B = \psi_{b_1} \cdots \psi_{b_m}$ for $B = \{b_1 < \dots < b_m\}$. -/
theorem annihMonomial_eq_foldr_sort {l : ℕ} (B : Finset (Fin l)) :
    annihMonomial B = ((B.sort (· ≤ ·)).map annih).foldr LinearMap.comp LinearMap.id := by
  have h := annihMonomial_toFinset_of_pairwise_lt B.sortedLT_sort.pairwise
  rwa [B.sort_toFinset (· ≤ ·)] at h

/-- $\Psi^\dagger_B = \psi^\dagger_{b_m} \cdots \psi^\dagger_{b_1}$ for
$B = \{b_1 < \dots < b_m\}$. -/
theorem createMonomial_eq_foldr_reverse_sort {l : ℕ} (B : Finset (Fin l)) :
    createMonomial B =
      (((B.sort (· ≤ ·)).reverse).map create).foldr LinearMap.comp LinearMap.id := by
  have h := createMonomial_toFinset_of_pairwise_lt B.sortedLT_sort.pairwise
  rwa [B.sort_toFinset (· ≤ ·)] at h

/-- Hermitian adjointness:
$\langle \Psi^\dagger_B u | v \rangle = \langle u | \Psi_B v \rangle$. -/
theorem fockInner_createMonomial_left {l : ℕ} (B : Finset (Fin l)) (u v : FockSpace l) :
    fockInner (createMonomial B u) v = fockInner u (annihMonomial B v) := by
  refine fockInner_map_eq_of_fockBasis (fun S T ↦ ?_) u v
  simp only [createMonomial_fockBasis, annihMonomial_fockBasis]
  by_cases hSB : Disjoint S B <;> by_cases hBT : B ⊆ T
  · have hiff : S ∪ B = T ↔ S = T \ B :=
      ⟨fun h ↦ by rw [← h, Finset.union_sdiff_cancel_right hSB],
        fun h ↦ by rw [h, Finset.sdiff_union_of_subset hBT]⟩
    by_cases hST : S ∪ B = T
    · have h' := hiff.mp hST; subst h'
      simp [hSB, hBT, hST, fockInner_smul_left, fockInner_smul_right]
    · simp [hSB, hBT, hST, mt hiff.mpr hST, fockInner_smul_left, fockInner_smul_right]
  · simp [hSB, hBT, fockInner_smul_left,
      show S ∪ B ≠ T from fun h ↦ hBT (h ▸ Finset.subset_union_right)]
  · simp [hSB, hBT, fockInner_smul_right,
      show S ≠ T \ B from fun h ↦ hSB (h ▸ Finset.sdiff_disjoint)]
  · simp [hSB, hBT]

/-- Hermitian adjointness:
$\langle \Psi_B u | v \rangle = \langle u | \Psi^\dagger_B v \rangle$. -/
theorem fockInner_annihMonomial_left {l : ℕ} (B : Finset (Fin l)) (u v : FockSpace l) :
    fockInner (annihMonomial B u) v = fockInner u (createMonomial B v) := by
  rw [← star_fockInner v (annihMonomial B u), ← fockInner_createMonomial_left, star_fockInner]

/-- Canonical anticommutation relation $\psi_{j_1} \psi_{j_2} = -\psi_{j_2} \psi_{j_1}$. -/
theorem annih_comp_annih {l : ℕ} (j₁ j₂ : Fin l) :
    annih j₁ ∘ₗ annih j₂ = - (annih j₂ ∘ₗ annih j₁) := by
  rw [← annihMonomial_singleton j₁, ← annihMonomial_singleton j₂]
  by_cases h : j₁ = j₂
  · subst h; rw [annihMonomial_comp_annihMonomial_of_not_disjoint (by simp), neg_zero]
  · have hd : Disjoint ({j₁} : Finset (Fin l)) {j₂} := Finset.disjoint_singleton.mpr h
    rw [annihMonomial_comp_annihMonomial hd, annihMonomial_comp_annihMonomial hd.symm,
      shuffleSign_singleton_comm h, Finset.union_comm ({j₁} : Finset (Fin l)),
      Int.cast_neg, neg_smul]

/-- Canonical anticommutation relation
$\psi^\dagger_{j_1} \psi^\dagger_{j_2} = -\psi^\dagger_{j_2} \psi^\dagger_{j_1}$. -/
theorem create_comp_create {l : ℕ} (j₁ j₂ : Fin l) :
    create j₁ ∘ₗ create j₂ = - (create j₂ ∘ₗ create j₁) := by
  rw [← createMonomial_singleton j₁, ← createMonomial_singleton j₂]
  by_cases h : j₁ = j₂
  · subst h; rw [createMonomial_comp_createMonomial_of_not_disjoint (by simp), neg_zero]
  · have hd : Disjoint ({j₁} : Finset (Fin l)) {j₂} := Finset.disjoint_singleton.mpr h
    rw [createMonomial_comp_createMonomial hd.symm, createMonomial_comp_createMonomial hd,
      shuffleSign_singleton_comm (Ne.symm h), Finset.union_comm ({j₂} : Finset (Fin l)),
      Int.cast_neg, neg_smul]

/-- Canonical anticommutation relation
$\psi_{j_1}\psi^\dagger_{j_2} + \psi^\dagger_{j_2}\psi_{j_1} = \delta_{j_1 j_2}$. -/
theorem annih_create_anticomm {l : ℕ} (j₁ j₂ : Fin l) :
    annih j₁ ∘ₗ create j₂ + create j₂ ∘ₗ annih j₁ =
      if j₁ = j₂ then LinearMap.id else 0 := by
  refine linearMap_ext_of_fockBasis fun S ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  by_cases h : j₁ = j₂
  · subst h; simp only [ite_true, LinearMap.id_apply, create_fockBasis, annih_fockBasis]
    by_cases hj : j₁ ∈ S
    · simp [hj, smul_smul, Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hj)]
    · simp [hj, Finset.union_singleton, Finset.sdiff_singleton_eq_erase,
        Finset.erase_insert hj, smul_smul]
  · simp only [h, ite_false, LinearMap.zero_apply, create_fockBasis, annih_fockBasis]
    by_cases hj₂ : j₂ ∈ S
    · by_cases hj₁ : j₁ ∈ S
      · simp [hj₁, hj₂, Finset.mem_sdiff.mpr ⟨hj₂, Finset.notMem_singleton.mpr (Ne.symm h)⟩]
      · simp [hj₁, hj₂]
    · by_cases hj₁ : j₁ ∈ S
      · have hj₁' : j₁ ∈ S ∪ {j₂} := Finset.mem_union_left _ hj₁
        have hj₂' : j₂ ∉ S \ {j₁} := fun hm ↦ hj₂ (Finset.mem_sdiff.mp hm).1
        have hset : (S ∪ {j₂}) \ {j₁} = (S \ {j₁}) ∪ {j₂} := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
          rcases eq_or_ne x j₂ with rfl | hx <;> simp [Ne.symm h, *]
        have hS₂ : shuffleSign S {j₂} = shuffleSign (S \ {j₁}) {j₂} * shuffleSign {j₁} {j₂} := by
          conv_lhs =>
            rw [(Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hj₁)).symm]
          exact shuffleSign_union_left Finset.sdiff_disjoint {j₂}
        have hsign : (shuffleSign S {j₂} : ℂ) * (shuffleSign ((S \ {j₁}) ∪ {j₂}) {j₁} : ℂ) +
            (shuffleSign (S \ {j₁}) {j₁} : ℂ) * (shuffleSign (S \ {j₁}) {j₂} : ℂ) = 0 := by
          exact_mod_cast (by
            rw [hS₂, shuffleSign_union_left (Finset.disjoint_singleton_right.mpr hj₂') {j₁},
              shuffleSign_singleton_comm h]
            calc _ = - (shuffleSign (S \ {j₁}) {j₁} * shuffleSign (S \ {j₁}) {j₂} *
                  (shuffleSign {j₂} {j₁} * shuffleSign {j₂} {j₁})) +
                shuffleSign (S \ {j₁}) {j₁} * shuffleSign (S \ {j₁}) {j₂} := by ring
              _ = 0 := by rw [shuffleSign_mul_self, mul_one, neg_add_cancel] :
            shuffleSign S {j₂} * shuffleSign ((S \ {j₁}) ∪ {j₂}) {j₁} +
              shuffleSign (S \ {j₁}) {j₁} * shuffleSign (S \ {j₁}) {j₂} = 0)
        simp only [hj₁, hj₁', hj₂, hj₂', ite_true, ite_false, map_smul, annih_fockBasis,
          create_fockBasis, smul_smul, hset, ← add_smul, hsign, zero_smul]
      · simp [hj₁, hj₂, h]

/-- Adjointness $\langle \psi^\dagger_j u | v \rangle = \langle u | \psi_j v \rangle$. -/
theorem fockInner_create_left {l : ℕ} (j : Fin l) (u v : FockSpace l) :
    fockInner (create j u) v = fockInner u (annih j v) := by
  rw [← createMonomial_singleton, ← annihMonomial_singleton]
  exact fockInner_createMonomial_left {j} u v

/-- Adjointness $\langle \psi_j u | v \rangle = \langle u | \psi^\dagger_j v \rangle$. -/
theorem fockInner_annih_left {l : ℕ} (j : Fin l) (u v : FockSpace l) :
    fockInner (annih j u) v = fockInner u (create j v) := by
  rw [← createMonomial_singleton, ← annihMonomial_singleton]
  exact fockInner_annihMonomial_left {j} u v

end CreationAnnihilation

/-! ### 3. Mode and total particle-number operators -/

section NumberOperators

/-- Single-mode occupation number operator $n_j = \psi^\dagger_j \psi_j$. -/
def modeNumberOp {l : ℕ} (j : Fin l) : FockSpace l →ₗ[ℂ] FockSpace l := create j ∘ₗ annih j

theorem modeNumberOp_def {l : ℕ} (j : Fin l) : modeNumberOp j = create j ∘ₗ annih j := by rfl

/-- Total particle-number operator $N = \sum_{j=1}^l n_j$. -/
def totalNumberOp (l : ℕ) : FockSpace l →ₗ[ℂ] FockSpace l := ∑ j : Fin l, modeNumberOp j

theorem totalNumberOp_def (l : ℕ) : totalNumberOp l = ∑ j : Fin l, modeNumberOp j := by rfl

@[simp] theorem modeNumberOp_apply {l : ℕ} (j : Fin l) (v : FockSpace l) (S : Finset (Fin l)) :
    modeNumberOp j v S = if j ∈ S then v S else 0 := by
  simp only [modeNumberOp_def, LinearMap.comp_apply, create_apply, annih_apply]
  by_cases hj : j ∈ S
  · simp [hj, Finset.notMem_erase j S, Finset.insert_erase hj, ← mul_assoc]
  · simp [hj]

/-- Action of the single-mode number operator $n_j$ on $\ket{S}$. -/
@[simp] theorem modeNumberOp_fockBasis {l : ℕ} (j : Fin l) (S : Finset (Fin l)) :
    modeNumberOp j (fockBasis S) = if j ∈ S then fockBasis S else 0 := by
  ext T; simp only [modeNumberOp_apply, fockBasis_apply]
  by_cases hjS : j ∈ S <;> by_cases hTS : T = S <;> simp [hjS, hTS]

/-- Idempotence of the single-mode number operator: $n_j^2 = n_j$. -/
@[simp] theorem modeNumberOp_idem {l : ℕ} (j : Fin l) :
    modeNumberOp j ∘ₗ modeNumberOp j = modeNumberOp j :=
  fockLinearMap_ext fun _ S ↦ by
    simp only [LinearMap.comp_apply, modeNumberOp_apply]; by_cases hj : j ∈ S <;> simp [hj]

@[simp] theorem totalNumberOp_apply {l : ℕ} (v : FockSpace l) (S : Finset (Fin l)) :
    totalNumberOp l v S = (S.card : ℂ) * v S := by
  simp only [totalNumberOp_def, LinearMap.sum_apply, Finset.sum_apply, modeNumberOp_apply]
  rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]

/-- Action of the total number operator $N$ on $\ket{S}$: $N \ket{S} = |S| \ket{S}$. -/
@[simp] theorem totalNumberOp_fockBasis {l : ℕ} (S : Finset (Fin l)) :
    totalNumberOp l (fockBasis S) = (S.card : ℂ) • fockBasis S := by
  ext T; by_cases h : T = S <;> simp [h]

/-- Any $n$-particle state $\ket{v}$ satisfies $N \ket{v} = n \ket{v}$. -/
theorem totalNumberOp_apply_of_isNParticleState {l n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) : totalNumberOp l v = (n : ℂ) • v := by
  ext S; simp only [totalNumberOp_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hS : v S = 0 <;> [simp [hS]; rw [hv S hS]]

/-- Ladder commutation relation $N \psi^\dagger_j = \psi^\dagger_j (N + I)$. -/
theorem totalNumberOp_comp_create {l : ℕ} (j : Fin l) :
    totalNumberOp l ∘ₗ create j = create j ∘ₗ (totalNumberOp l + LinearMap.id) :=
  fockLinearMap_ext fun _ S ↦ by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      totalNumberOp_apply, create_apply, Pi.add_apply]
    by_cases hj : j ∈ S
    · have hcard : (S.card : ℂ) = ((S.erase j).card : ℂ) + 1 := by
        exact_mod_cast (Finset.card_erase_add_one hj).symm
      simp only [hj, ite_true]; rw [hcard]; ring
    · simp [hj]

/-- Ladder commutation relation $\psi_j N = (N + I) \psi_j$. -/
theorem annih_comp_totalNumberOp {l : ℕ} (j : Fin l) :
    annih j ∘ₗ totalNumberOp l = (totalNumberOp l + LinearMap.id) ∘ₗ annih j :=
  fockLinearMap_ext fun _ S ↦ by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      totalNumberOp_apply, annih_apply, Pi.add_apply]
    by_cases hj : j ∈ S
    · simp [hj]
    · simp only [hj, not_false_eq_true, ite_true, Finset.card_insert_of_notMem hj,
        Nat.cast_add, Nat.cast_one]; ring

/-- Quadratic hopping operator $\psi^\dagger_p \psi_q$ commutes with $N$. -/
theorem create_comp_annih_comp_totalNumberOp {l : ℕ} (p q : Fin l) :
    (create p ∘ₗ annih q) ∘ₗ totalNumberOp l = totalNumberOp l ∘ₗ (create p ∘ₗ annih q) := by
  rw [LinearMap.comp_assoc, annih_comp_totalNumberOp, ← LinearMap.comp_assoc,
    ← totalNumberOp_comp_create, LinearMap.comp_assoc]

/-- Each single-mode number operator $n_j$ commutes with $N$. -/
theorem modeNumberOp_comp_totalNumberOp {l : ℕ} (j : Fin l) :
    modeNumberOp j ∘ₗ totalNumberOp l = totalNumberOp l ∘ₗ modeNumberOp j :=
  create_comp_annih_comp_totalNumberOp j j

/-- Each single-mode number operator $n_j$ is Hermitian with respect to `fockInner`. -/
theorem fockInner_modeNumberOp_left {l : ℕ} (j : Fin l) (u v : FockSpace l) :
    fockInner (modeNumberOp j u) v = fockInner u (modeNumberOp j v) := by
  simp only [modeNumberOp_def, LinearMap.comp_apply, fockInner_create_left, fockInner_annih_left]

/-- Any quartic operator $\psi^\dagger_a \psi^\dagger_b \psi_c \psi_d$ commutes with $N$. -/
theorem quarticTerm_comp_totalNumberOp {l : ℕ} (a b c d : Fin l) :
    (create a ∘ₗ create b ∘ₗ annih c ∘ₗ annih d) ∘ₗ totalNumberOp l =
      totalNumberOp l ∘ₗ (create a ∘ₗ create b ∘ₗ annih c ∘ₗ annih d) :=
  LinearMap.ext fun v ↦ by
    have hd := LinearMap.congr_fun (annih_comp_totalNumberOp d) v
    have hbc := LinearMap.congr_fun (create_comp_annih_comp_totalNumberOp b c) (annih d v)
    have ha := LinearMap.congr_fun (totalNumberOp_comp_create a) (create b (annih c (annih d v)))
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add]
      at hd hbc ha ⊢
    rw [hd, map_add, map_add, map_add, hbc, ha]

end NumberOperators

/-! ### 4. Sector preservation and excitation monomial commutation lemmas -/

section ExcitationLemmas

/-- `createMonomial B` maps `nParticleSubspace l n` into `nParticleSubspace l (n + B.card)`. -/
theorem createMonomial_mem_nParticleSubspace {l n : ℕ} (B : Finset (Fin l))
    {v : FockSpace l} (hv : v ∈ nParticleSubspace l n) :
    createMonomial B v ∈ nParticleSubspace l (n + B.card) := fun S hS ↦ by
  simp only [createMonomial_apply] at hS; split_ifs at hS with hBS
  · rw [← Finset.card_sdiff_add_card_eq_card hBS, hv (S \ B) (right_ne_zero_of_mul hS)]
  · exact False.elim (hS rfl)

/-- `annihMonomial B` maps `nParticleSubspace l n` into `nParticleSubspace l (n - B.card)`. -/
theorem annihMonomial_mem_nParticleSubspace {l n : ℕ} (B : Finset (Fin l))
    {v : FockSpace l} (hv : v ∈ nParticleSubspace l n) :
    annihMonomial B v ∈ nParticleSubspace l (n - B.card) := fun S hS ↦ by
  simp only [annihMonomial_apply] at hS; split_ifs at hS with hSB
  · have hcard := hv (S ∪ B) (right_ne_zero_of_mul hS)
    rw [Finset.card_union_of_disjoint hSB] at hcard; omega
  · exact False.elim (hS rfl)

/-- Single-mode creation maps `nParticleSubspace l n` into `nParticleSubspace l (n + 1)`. -/
theorem create_mem_nParticleSubspace {l n : ℕ} (j : Fin l) {v : FockSpace l}
    (hv : v ∈ nParticleSubspace l n) : create j v ∈ nParticleSubspace l (n + 1) := by
  rw [← createMonomial_singleton j]
  simpa using createMonomial_mem_nParticleSubspace ({j} : Finset (Fin l)) hv

/-- Single-mode annihilation maps `nParticleSubspace l n` into `nParticleSubspace l (n - 1)`. -/
theorem annih_mem_nParticleSubspace {l n : ℕ} (j : Fin l) {v : FockSpace l}
    (hv : v ∈ nParticleSubspace l n) : annih j v ∈ nParticleSubspace l (n - 1) := by
  rw [← annihMonomial_singleton j]
  simpa using annihMonomial_mem_nParticleSubspace ({j} : Finset (Fin l)) hv

/-- Excitation action $\Psi^\dagger_Q \Psi_P \ket{G}$ when `P ⊆ G` and `Disjoint Q G`. -/
theorem createMonomial_comp_annihMonomial_fockBasis {l : ℕ} {G P Q : Finset (Fin l)}
    (hPG : P ⊆ G) (hQG : Disjoint Q G) :
    createMonomial Q (annihMonomial P (fockBasis G)) =
      ((shuffleSign (G \ P) P * shuffleSign (G \ P) Q : ℤ) : ℂ) • fockBasis ((G \ P) ∪ Q) := by
  simp only [annihMonomial_fockBasis, hPG, ite_true, map_smul, createMonomial_fockBasis,
    Disjoint.mono_left Finset.sdiff_subset hQG.symm, smul_smul, Int.cast_mul]

/-- When `¬ P ⊆ G`, `createMonomial Q (annihMonomial P (fockBasis G)) = 0`. -/
theorem createMonomial_comp_annihMonomial_fockBasis_eq_zero_of_not_subset {l : ℕ}
    {G P Q : Finset (Fin l)} (hPG : ¬ P ⊆ G) :
    createMonomial Q (annihMonomial P (fockBasis G)) = 0 := by
  simp [annihMonomial_fockBasis, hPG]

/-- When `¬ Disjoint Q (G \ P)`, `createMonomial Q (annihMonomial P (fockBasis G)) = 0`. -/
theorem createMonomial_comp_annihMonomial_fockBasis_eq_zero_of_not_disjoint {l : ℕ}
    {G P Q : Finset (Fin l)} (hQG : ¬ Disjoint Q (G \ P)) :
    createMonomial Q (annihMonomial P (fockBasis G)) = 0 := by
  simp only [annihMonomial_fockBasis]; split_ifs with hPG
  · simp [createMonomial_fockBasis, show ¬ Disjoint (G \ P) Q from fun h ↦ hQG h.symm]
  · simp

/-- Simplified excitation action when `P ⊆ G` and all modes of `Q` lie strictly above `G`. -/
theorem createMonomial_comp_annihMonomial_fockBasis_of_lt {l : ℕ} {G P Q : Finset (Fin l)}
    (hPG : P ⊆ G) (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q) :
    createMonomial Q (annihMonomial P (fockBasis G)) =
      (shuffleSign (G \ P) P : ℂ) • fockBasis ((G \ P) ∪ Q) := by
  rw [createMonomial_comp_annihMonomial_fockBasis hPG
      (Finset.disjoint_left.mpr fun q hqQ hqG ↦ lt_irrefl q (hlt q hqG q hqQ)),
    shuffleSign_eq_one_of_lt fun g hg q hq ↦ hlt g (Finset.sdiff_subset hg) q hq, mul_one]

/-- Commuting an annihilation monomial past a disjoint creation monomial picks up
$(-1)^{|P|\,|Q|}$. -/
theorem annihMonomial_comp_createMonomial {l : ℕ} {P Q : Finset (Fin l)} (hPQ : Disjoint P Q) :
    annihMonomial P ∘ₗ createMonomial Q =
      ((-1 : ℤ) ^ (P.card * Q.card) : ℂ) • (createMonomial Q ∘ₗ annihMonomial P) := by
  refine linearMap_ext_of_fockBasis fun S ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, createMonomial_fockBasis,
    annihMonomial_fockBasis]
  have hsub : P ⊆ S ∪ Q ↔ P ⊆ S :=
    ⟨fun h x hx ↦ (Finset.mem_union.mp (h hx)).elim id
      (fun hxQ ↦ False.elim (Finset.disjoint_left.mp hPQ hx hxQ)),
      fun h ↦ Finset.Subset.trans h Finset.subset_union_left⟩
  have hdisj : Disjoint (S \ P) Q ↔ Disjoint S Q :=
    ⟨fun h ↦ Finset.disjoint_left.mpr fun x hxS hxQ ↦ Finset.disjoint_left.mp h
      (Finset.mem_sdiff.mpr ⟨hxS, fun hxP ↦ Finset.disjoint_left.mp hPQ hxP hxQ⟩) hxQ,
      fun h ↦ Disjoint.mono_left Finset.sdiff_subset h⟩
  by_cases hSQ : Disjoint S Q <;> by_cases hPS : P ⊆ S
  · have hSPQ := hdisj.mpr hSQ
    have hset : (S ∪ Q) \ P = (S \ P) ∪ Q := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hs ↦ Or.inl ⟨hs, h2⟩) Or.inr, fun h1 ↦ h1.elim
        (fun ⟨hs, hp⟩ ↦ ⟨Or.inl hs, hp⟩) (fun hq ↦ ⟨Or.inr hq, Finset.disjoint_right.mp hPQ hq⟩)⟩
    have h1 : shuffleSign S Q = shuffleSign (S \ P) Q * shuffleSign P Q := by
      conv_lhs => rw [(Finset.sdiff_union_of_subset hPS).symm]
      exact shuffleSign_union_left Finset.sdiff_disjoint Q
    simp only [hSQ, hPS, hsub.mpr hPS, hSPQ, ite_true, map_smul, annihMonomial_fockBasis,
      createMonomial_fockBasis, smul_smul, hset]
    congr 1; exact_mod_cast (by
      rw [h1, shuffleSign_union_left hSPQ P, shuffleSign_comm hPQ]
      calc _ = (-1 : ℤ) ^ (P.card * Q.card) * (shuffleSign (S \ P) P * shuffleSign (S \ P) Q) *
              (shuffleSign Q P * shuffleSign Q P) := by ring
        _ = _ := by rw [shuffleSign_mul_self, mul_one] :
      shuffleSign S Q * shuffleSign ((S \ P) ∪ Q) P =
        (-1 : ℤ) ^ (P.card * Q.card) * (shuffleSign (S \ P) P * shuffleSign (S \ P) Q))
  · simp [hSQ, hPS, mt hsub.mp hPS]
  · simp [hSQ, hPS, mt hdisj.mp hSQ]
  · simp [hSQ, hPS]

/-- Symmetry of the paired shuffle sign when $|P| = |Q|$ and $|P'| = |Q'|$. -/
theorem shuffleSign_pair_comm {ι : Type*} [LinearOrder ι] {P P' Q Q' : Finset ι}
    (hPP' : Disjoint P P') (hQQ' : Disjoint Q Q') (hc : P.card = Q.card)
    (hc' : P'.card = Q'.card) :
    shuffleSign P' P * shuffleSign Q' Q = shuffleSign P P' * shuffleSign Q Q' := by
  rw [shuffleSign_comm hPP'.symm, shuffleSign_comm hQQ'.symm, hc, hc', Nat.mul_comm Q'.card]
  calc _ = (-1 : ℤ) ^ (Q.card * Q'.card) * (-1 : ℤ) ^ (Q.card * Q'.card) *
        (shuffleSign P P' * shuffleSign Q Q') := by ring
    _ = shuffleSign P P' * shuffleSign Q Q' := by rw [neg_one_pow_mul_self, one_mul]

private lemma excitation_comp_rearrange {l : ℕ} {P P' Q Q' : Finset (Fin l)}
    (hPQ' : Disjoint P Q') :
    (createMonomial Q ∘ₗ annihMonomial P) ∘ₗ (createMonomial Q' ∘ₗ annihMonomial P') =
      ((-1 : ℤ) ^ (P.card * Q'.card) : ℂ) •
        ((createMonomial Q ∘ₗ createMonomial Q') ∘ₗ (annihMonomial P ∘ₗ annihMonomial P')) := by
  calc _ = createMonomial Q ∘ₗ (annihMonomial P ∘ₗ createMonomial Q') ∘ₗ annihMonomial P' := by
        simp only [LinearMap.comp_assoc]
    _ = _ := by
        rw [annihMonomial_comp_createMonomial hPQ', LinearMap.smul_comp, LinearMap.comp_smul]
        simp only [LinearMap.comp_assoc]

/-- Product of two disjoint excitation operators `createMonomial Q ∘ₗ annihMonomial P` and
`createMonomial Q' ∘ₗ annihMonomial P'` when `Disjoint P P'` and `Disjoint Q Q'`. -/
theorem createMonomial_comp_annihMonomial_comp {l : ℕ} {P P' Q Q' : Finset (Fin l)}
    (hPQ' : Disjoint P Q') (hc' : P'.card = Q'.card)
    (hPP' : Disjoint P P') (hQQ' : Disjoint Q Q') :
    (createMonomial Q ∘ₗ annihMonomial P) ∘ₗ (createMonomial Q' ∘ₗ annihMonomial P') =
      ((shuffleSign P' P * shuffleSign Q' Q : ℤ) : ℂ) •
        (createMonomial (Q ∪ Q') ∘ₗ annihMonomial (P ∪ P')) := by
  rw [excitation_comp_rearrange hPQ', createMonomial_comp_createMonomial hQQ'.symm,
    annihMonomial_comp_annihMonomial hPP', Finset.union_comm Q' Q, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul, smul_smul]
  congr 1; exact_mod_cast (by
    rw [shuffleSign_comm hPP', hc']
    calc _ = (-1 : ℤ) ^ (P.card * Q'.card) * (-1 : ℤ) ^ (P.card * Q'.card) *
          (shuffleSign P' P * shuffleSign Q' Q) := by ring
      _ = shuffleSign P' P * shuffleSign Q' Q := by rw [neg_one_pow_mul_self, one_mul] :
    (-1 : ℤ) ^ (P.card * Q'.card) * shuffleSign Q' Q * shuffleSign P P' =
      shuffleSign P' P * shuffleSign Q' Q)

/-- Product of two excitation operators vanishes if either hole or particle sets overlap. -/
theorem createMonomial_comp_annihMonomial_comp_of_not_disjoint {l : ℕ}
    {P P' Q Q' : Finset (Fin l)} (hPQ' : Disjoint P Q') (h : ¬ Disjoint P P' ∨ ¬ Disjoint Q Q') :
    (createMonomial Q ∘ₗ annihMonomial P) ∘ₗ (createMonomial Q' ∘ₗ annihMonomial P') = 0 := by
  rw [excitation_comp_rearrange hPQ']; rcases h with hPP' | hQQ'
  · rw [annihMonomial_comp_annihMonomial_of_not_disjoint hPP', LinearMap.comp_zero, smul_zero]
  · rw [createMonomial_comp_createMonomial_of_not_disjoint hQQ', LinearMap.zero_comp, smul_zero]

/-- Two excitation operators `createMonomial Q ∘ₗ annihMonomial P` and
`createMonomial Q' ∘ₗ annihMonomial P'` commute when `Disjoint P Q'`, `Disjoint P' Q`,
`|P| = |Q|`, and `|P'| = |Q'|`. -/
theorem createMonomial_comp_annihMonomial_comm {l : ℕ} {P P' Q Q' : Finset (Fin l)}
    (hPQ' : Disjoint P Q') (hP'Q : Disjoint P' Q) (hc : P.card = Q.card)
    (hc' : P'.card = Q'.card) :
    Commute (createMonomial Q ∘ₗ annihMonomial P) (createMonomial Q' ∘ₗ annihMonomial P') := by
  change (createMonomial Q ∘ₗ annihMonomial P) ∘ₗ (createMonomial Q' ∘ₗ annihMonomial P') =
      (createMonomial Q' ∘ₗ annihMonomial P') ∘ₗ (createMonomial Q ∘ₗ annihMonomial P)
  by_cases hdisj : Disjoint P P' ∧ Disjoint Q Q'
  · rw [createMonomial_comp_annihMonomial_comp hPQ' hc' hdisj.1 hdisj.2,
      createMonomial_comp_annihMonomial_comp hP'Q hc hdisj.1.symm hdisj.2.symm,
      shuffleSign_pair_comm hdisj.1 hdisj.2 hc hc', Finset.union_comm Q Q',
      Finset.union_comm P P']
  · rw [not_and_or] at hdisj
    rw [createMonomial_comp_annihMonomial_comp_of_not_disjoint hPQ' hdisj,
      createMonomial_comp_annihMonomial_comp_of_not_disjoint hP'Q
        (hdisj.imp (fun h h1 ↦ h h1.symm) (fun h h1 ↦ h h1.symm))]

end ExcitationLemmas

/-! ### 5. Canonical bridges to `EuclideanSpace`, `ExteriorAlgebra`, and `⋀[ℂ]^n` -/

section CanonicalBridges
/-- Canonical linear equivalence `FockSpace l ≃ₗ[ℂ] EuclideanSpace ℂ (Finset (Fin l))`. -/
def fockEquivEuclideanSpace (l : ℕ) : FockSpace l ≃ₗ[ℂ] EuclideanSpace ℂ (Finset (Fin l)) :=
  (WithLp.linearEquiv 2 ℂ (Finset (Fin l) → ℂ)).symm
@[simp] theorem fockEquivEuclideanSpace_apply (l : ℕ) (v : FockSpace l) (S : Finset (Fin l)) :
    fockEquivEuclideanSpace l v S = v S := by rfl
@[simp] theorem fockEquivEuclideanSpace_symm_apply (l : ℕ)
    (x : EuclideanSpace ℂ (Finset (Fin l))) (S : Finset (Fin l)) :
    (fockEquivEuclideanSpace l).symm x S = x S := by rfl
theorem fockInner_eq_inner_fockEquivEuclideanSpace (l : ℕ) (u v : FockSpace l) :
    fockInner u v = ⟪fockEquivEuclideanSpace l u, fockEquivEuclideanSpace l v⟫_ℂ := by
  rw [fockInner_def, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]
theorem fockNormSq_eq_norm_sq_fockEquivEuclideanSpace (l : ℕ) (v : FockSpace l) :
    fockNormSq v = ‖fockEquivEuclideanSpace l v‖ ^ 2 := by
  rw [fockNormSq_def, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.normSq_eq_norm_sq]
private def fockSignInvolution (l : ℕ) : FockSpace l ≃ₗ[ℂ] FockSpace l where
  toFun v S := (-1 : ℂ) ^ (S.card * (S.card - 1) / 2) * v S
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  invFun v S := (-1 : ℂ) ^ (S.card * (S.card - 1) / 2) * v S
  left_inv _ := by
    ext; dsimp; rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  right_inv _ := by
    ext; dsimp; rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
/-- Canonical linear equivalence `FockSpace l ≃ₗ[ℂ] ExteriorAlgebra ℂ (EuclideanSpace ℂ (Fin l))`.
-/
noncomputable def fockEquivExteriorAlgebra (l : ℕ) :
    FockSpace l ≃ₗ[ℂ] ExteriorAlgebra ℂ (EuclideanSpace ℂ (Fin l)) :=
  (fockSignInvolution l).trans
    (EuclideanSpace.basisFun (Fin l) ℂ).toBasis.ExteriorAlgebra.equivFun.symm
@[simp] theorem fockEquivExteriorAlgebra_fockBasis (l : ℕ) (S : Finset (Fin l)) :
    fockEquivExteriorAlgebra l (fockBasis S) = ((-1 : ℤ) ^ (S.card * (S.card - 1) / 2) : ℂ) •
      (EuclideanSpace.basisFun (Fin l) ℂ).toBasis.ExteriorAlgebra S := by
  rw [fockEquivExteriorAlgebra, LinearEquiv.trans_apply, Module.Basis.equivFun_symm_apply,
    Finset.sum_eq_single S]
  · simp [fockSignInvolution, fockBasis_apply]
  · intro T _ hTS; simp [fockSignInvolution, fockBasis_apply, hTS]
  · intro hS; exact False.elim (hS (Finset.mem_univ S))
@[simp] theorem fockEquivExteriorAlgebra_fockVacuum (l : ℕ) :
    fockEquivExteriorAlgebra l (fockVacuum l) = 1 := by
  rw [fockVacuum_def, fockEquivExteriorAlgebra_fockBasis]
  simp [(EuclideanSpace.basisFun (Fin l) ℂ).toBasis.exteriorAlgebra_eq_prod_map_sort]
private lemma shuffleSign_mul_fockExtSign {l : ℕ} (j : Fin l) {T : Finset (Fin l)} (hjT : j ∉ T) :
    shuffleSign T {j} * (-1 : ℤ) ^ ((insert j T).card * ((insert j T).card - 1) / 2) =
      (-1 : ℤ) ^ (T.card * (T.card - 1) / 2) *
        (TauCeti.ExteriorAlgebra.basisEraseSign j (insert j T) : ℤ) := by
  rw [shuffleSign_def, inversions_singleton_right,
    TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have htri : (T.card + 1) * ((T.card + 1) - 1) / 2 = T.card * (T.card - 1) / 2 + T.card := by
    cases hk : T.card with | zero => simp | succ m =>
      simp only [Nat.add_sub_cancel]; rw [show (m + 1 + 1) * (m + 1) =
        (m + 1) * m + 2 * (m + 1) by ring, Nat.add_mul_div_left _ _ (by decide)]
  have hpart : (T.filter (· < j)).card + (T.filter (j < ·)).card = T.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ ↦ lt_asymm)]
    congr 1; ext s; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hs ↦ (lt_or_gt_of_ne fun h : s = j ↦
      hjT (h ▸ hs)).elim (fun h ↦ Or.inl ⟨hs, h⟩) (fun h ↦ Or.inr ⟨hs, h⟩)⟩
  have hfilt : (insert j T).filter (· < j) = T.filter (· < j) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h1, hlt⟩ ↦ ⟨h1.resolve_left fun h ↦ lt_irrefl _ (h ▸ hlt), hlt⟩,
      fun ⟨hs, hlt⟩ ↦ ⟨Or.inr hs, hlt⟩⟩
  rw [Finset.card_insert_of_notMem hjT, htri, hfilt, ← pow_add, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, ← pow_add, show (T.filter (j < ·)).card +
      (T.card * (T.card - 1) / 2 + T.card) = T.card * (T.card - 1) / 2 +
      (T.filter (· < j)).card + 2 * (T.filter (j < ·)).card by omega,
    pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
theorem fockEquivExteriorAlgebra_create (l : ℕ) (j : Fin l) (v : FockSpace l) :
    fockEquivExteriorAlgebra l (create j v) = ExteriorAlgebra.ι ℂ
      (EuclideanSpace.basisFun (Fin l) ℂ j) * fockEquivExteriorAlgebra l v := by
  rw [fockExpand v]; simp only [map_sum, map_smul, Finset.mul_sum, Algebra.mul_smul_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_; congr 1
  rw [← OrthonormalBasis.coe_toBasis (EuclideanSpace.basisFun (Fin l) ℂ)]
  simp only [create_fockBasis, fockEquivExteriorAlgebra_fockBasis]
  rw [mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis]
  by_cases hjS : j ∈ S <;> [simp [hjS]; skip]
  simp only [hjS, ite_false, map_smul, fockEquivExteriorAlgebra_fockBasis, smul_smul,
    Finset.union_singleton, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  congr 1; exact_mod_cast shuffleSign_mul_fockExtSign j hjS
theorem fockEquivExteriorAlgebra_annih (l : ℕ) (j : Fin l) (v : FockSpace l) :
    fockEquivExteriorAlgebra l (annih j v) = CliffordAlgebra.contractLeft (Q := 0)
      ((EuclideanSpace.basisFun (Fin l) ℂ).toBasis.coord j) (fockEquivExteriorAlgebra l v) := by
  rw [fockExpand v]; simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1; simp only [annih_fockBasis, fockEquivExteriorAlgebra_fockBasis]
  rw [map_smul, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  by_cases hjS : j ∈ S <;> [skip; simp [hjS]]
  have hZ := shuffleSign_mul_fockExtSign j (Finset.notMem_erase j S)
  rw [Finset.insert_erase hjS] at hZ
  simp only [hjS, ite_true, map_smul, fockEquivExteriorAlgebra_fockBasis, smul_smul,
    Finset.sdiff_singleton_eq_erase, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  congr 1; exact_mod_cast (by
    calc _ = (shuffleSign (S.erase j) {j} * (-1 : ℤ) ^ (S.card * (S.card - 1) / 2)) *
          ((-1 : ℤ) ^ (S.card * (S.card - 1) / 2) *
            (-1 : ℤ) ^ ((S.erase j).card * ((S.erase j).card - 1) / 2)) := by
          rw [mul_assoc, ← mul_assoc ((-1 : ℤ) ^ _), neg_one_pow_mul_self, one_mul]
      _ = (-1 : ℤ) ^ (S.card * (S.card - 1) / 2) *
            (TauCeti.ExteriorAlgebra.basisEraseSign j S : ℤ) *
            ((-1 : ℤ) ^ ((S.erase j).card * ((S.erase j).card - 1) / 2) *
              (-1 : ℤ) ^ ((S.erase j).card * ((S.erase j).card - 1) / 2)) := by rw [hZ]; ring
      _ = _ := by rw [neg_one_pow_mul_self, mul_one] :
    shuffleSign (S.erase j) {j} * (-1 : ℤ) ^ ((S.erase j).card * ((S.erase j).card - 1) / 2) =
      (-1 : ℤ) ^ (S.card * (S.card - 1) / 2) * (TauCeti.ExteriorAlgebra.basisEraseSign j S : ℤ))
/-- Canonical linear equivalence `nParticleSubspace l n ≃ₗ[ℂ] ⋀[ℂ]^n (EuclideanSpace ℂ (Fin l))`.
-/
noncomputable def nParticleSubspaceEquivExteriorPower (l n : ℕ) :
    nParticleSubspace l n ≃ₗ[ℂ] ⋀[ℂ]^n (EuclideanSpace ℂ (Fin l)) :=
  let B := (EuclideanSpace.basisFun (Fin l) ℂ).exteriorPowerComplex n
  { toFun := fun u ↦ ∑ s : Set.powersetCard (Fin l) n, u.1 s.val • B s
    map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul]
    invFun := fun x ↦ ⟨fun S ↦ if h : S.card = n then B.repr x (Set.powersetCard.ofCard h) else 0,
      fun S hS ↦ by dsimp at hS; split_ifs at hS with h <;> [exact h; exact False.elim (hS rfl)]⟩
    left_inv := fun u ↦ by
      ext S; dsimp only; split_ifs with hS <;>
        [simp [Pi.single_apply]; exact Classical.byContradiction fun h ↦ hS (u.2 S (Ne.symm h))]
    right_inv := fun x ↦ by
      dsimp only; refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans (B.sum_repr x)
      split_ifs with h <;>
        [rw [Set.powersetCard.ofCard_coe]; exact absurd (Set.powersetCard.card_eq s) h] }
theorem nParticleSubspaceEquivExteriorPower_apply (l n : ℕ) (u : nParticleSubspace l n) :
    nParticleSubspaceEquivExteriorPower l n u = ∑ s : Set.powersetCard (Fin l) n,
      u.1 s.val • (EuclideanSpace.basisFun (Fin l) ℂ).exteriorPowerComplex n s := by rfl
@[simp] theorem repr_nParticleSubspaceEquivExteriorPower (l n : ℕ) (u : nParticleSubspace l n)
    (s : Set.powersetCard (Fin l) n) :
    ((EuclideanSpace.basisFun (Fin l) ℂ).exteriorPowerComplex n).repr
        (nParticleSubspaceEquivExteriorPower l n u) s = u.1 s.val := by
  rw [nParticleSubspaceEquivExteriorPower_apply]; simp [Pi.single_apply]
theorem inner_nParticleSubspaceEquivExteriorPower (l n : ℕ) (u v : nParticleSubspace l n) :
    ⟪nParticleSubspaceEquivExteriorPower l n u,
      nParticleSubspaceEquivExteriorPower l n v⟫_ℂ = fockInner u.1 v.1 := by
  let B := (EuclideanSpace.basisFun (Fin l) ℂ).exteriorPowerComplex n
  rw [← B.repr.inner_map_map, PiLp.inner_apply, fockInner_def]
  have hterm : ∑ x : Set.powersetCard (Fin l) n,
      inner ℂ (B.repr (nParticleSubspaceEquivExteriorPower l n u) x)
        (B.repr (nParticleSubspaceEquivExteriorPower l n v) x) =
      ∑ s : Set.powersetCard (Fin l) n, star (u.1 s.val) * v.1 s.val :=
    Finset.sum_congr rfl fun s _ ↦ by
      simp [B, repr_nParticleSubspaceEquivExteriorPower, RCLike.inner_apply, mul_comm]
  have hsub : ∑ s : Set.powersetCard (Fin l) n, star (u.1 s.val) * v.1 s.val =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin l))).filter (·.card = n), star (u.1 S) * v.1 S :=
    Finset.sum_bij (fun s _ ↦ s.val)
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.powersetCard.card_eq s⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨Set.powersetCard.ofCard (Finset.mem_filter.mp hS).2, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hterm, hsub, Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S.card = n <;>
    [simp [hS]; simp [hS, show u.1 S = 0 from Classical.byContradiction fun h ↦ hS (u.2 S h)]]
end CanonicalBridges

end Papers.arxiv_2309_07956
