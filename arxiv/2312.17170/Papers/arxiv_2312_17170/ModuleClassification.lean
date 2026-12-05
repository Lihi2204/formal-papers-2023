module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymyr Bavula, "Classification of
   multiplication modules over multiplication rings with finitely many minimal primes",
   arXiv:2312.17170, https://arxiv.org/abs/2312.17170v1, DOI:
   https://doi.org/10.1017/S0017089524000247. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.MultiplicationModule.LocalGlobal
public import PaperLib.RingTheory.Ideal.MultiplicationModule.MinimalPrimes
public import Papers.arxiv_2312_17170.DirectSumCriteria

import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Classification of Multiplication Modules over Multiplication Rings with Finitely Many Primes

This module formalizes Theorems `\label{C4May18}`, and
Corollaries `\label{a2Dec18}` and `\label{b2Dec18}` (along with all intermediate proof steps
(i)–(iv) in Section 2) of Volodymyr Bavula, *Classification of multiplication modules over
multiplication rings with finitely many minimal primes* (`arXiv:2312.17170`, Glasgow Math. J. 67
(2025), 67–71).

## Main declarations

- `theorem_C4May18`:
  structure theorem (`\label{C4May18}`, `\cite[Theorem 1.1]{Als-Bav-N1}`) characterizing
  commutative multiplication rings with finitely many minimal primes as finite direct products
  $\prod_{i=1}^n D_i$ of Dedekind domains and Artinian local principal ideal rings.
- `orthogonalIdempotent`, `idempotentSummand`, `idempotentDecompositionLinearEquiv`:
  the central orthogonal idempotents $e_1 + \cdots + e_n = 1$ associated to a product
  decomposition $R \simeq+* \prod_{i=1}^n D_i$ and the induced module decomposition
  $M \simeq_R \prod_{i=1}^n e_i M$.
- `isMultiplicationModule_iff_forall_idempotentSummand`,
  `moduleFinite_idempotentSummand`,
  `isMultiplicationModule_idempotentSummand_of_isDedekindDomain`,
  `isMultiplicationModule_idempotentSummand_of_isArtinian_isLocal_isPIR`:
  proof steps (i)–(iv) of Theorem `\label{2Dec18}`.
- `theorem_2Dec18`:
  classification of multiplication modules over a multiplication ring with
  finitely many minimal primes.
- `theorem_A9Dec18`:
  classification of faithful multiplication modules over a multiplication ring
  with finitely many minimal primes.
- `corollary_a2Dec18`:
  every multiplication module over an Artinian multiplication ring is an epimorphic image of $R$.
- `corollary_b2Dec18`:
  for a multiplication ring $R$ with finitely many minimal primes and a multiplication $R$-module
  $M$, $\mathrm{End}_R(M)$ is a multiplication ring, $\mathrm{End}_R(M) \simeq+* R /
  \mathrm{ann}_R(M)$, and $M$ is a faithful multiplication $\mathrm{End}_R(M)$-module.

## Source correspondence

- `main.tex`:
  - Theorem `\label{C4May18}` (lines 1011–1013): `theorem_C4May18`.
  - Theorem `\label{2Dec18}` (lines 1018–1022) and proof steps (i)–(iv) (lines 1120–1132):
    `orthogonalIdempotent`, `idempotentSummand`, `idempotentDecompositionLinearEquiv`,
    `isMultiplicationModule_iff_forall_idempotentSummand`, `moduleFinite_idempotentSummand`,
    `isMultiplicationModule_idempotentSummand_of_isDedekindDomain`,
    `isMultiplicationModule_idempotentSummand_of_isArtinian_isLocal_isPIR`, `theorem_2Dec18`.
  - Theorem `\label{A9Dec18}` (lines 1029–1034): `theorem_A9Dec18`.
  - Corollary `\label{a2Dec18}` (lines 1136–1140): `corollary_a2Dec18`.
  - Corollary `\label{b2Dec18}` (lines 1144–1153): `corollary_b2Dec18`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2312_17170

open PaperLib

universe u

public section

/-! ### Structure of multiplication rings with finitely many minimal primes -/

/-- **Theorem `\label{C4May18}` (`\cite[Theorem 1.1]{Als-Bav-N1}`)**: let $R$ be a commutative ring
with finitely many minimal prime ideals. Then $R$ is a multiplication ring if and only if
$R \cong \prod_{i=1}^n D_i$ is a finite direct product of rings where each $D_i$ is either a
Dedekind domain or an Artinian local principal ideal ring. -/
theorem theorem_C4May18 {R : Type u} [CommRing R] (hmin : (minimalPrimes R).Finite) :
    IsMultiplicationRing R ↔
      ∃ (n : ℕ) (D : Fin n → Type u) (_ : ∀ i, CommRing (D i)),
        (∀ i, IsDedekindDomain (D i) ∨
          (IsArtinianRing (D i) ∧ IsLocalRing (D i) ∧ IsPrincipalIdealRing (D i))) ∧
        Nonempty (R ≃+* ∀ i, D i) :=
  isMultiplicationRing_iff_exists_pi_dedekind_or_artinian_local_pir hmin

/-! ### Central orthogonal idempotents and coordinate submodules $M_i = e_i M$ -/

section IdempotentDecomposition

variable {R : Type*} [CommRing R] {n : ℕ} {D : Fin n → Type*} [∀ i, CommRing (D i)]

/-- The `i`-th central orthogonal idempotent $e_i \in R$ corresponding to a product isomorphism
`e : R ≃+* ∀ i : Fin n, D i`. -/
noncomputable def orthogonalIdempotent (e : R ≃+* ∀ i : Fin n, D i) (i : Fin n) : R :=
  e.symm (Pi.single i 1)

/-- Each `orthogonalIdempotent e i` is idempotent: $e_i^2 = e_i$. -/
@[simp]
theorem orthogonalIdempotent_mul_self (e : R ≃+* ∀ i : Fin n, D i) (i : Fin n) :
    orthogonalIdempotent e i * orthogonalIdempotent e i = orthogonalIdempotent e i := by
  apply e.injective
  rw [map_mul]
  ext j
  simp only [orthogonalIdempotent, RingEquiv.apply_symm_apply, Pi.mul_apply]
  rcases eq_or_ne j i with rfl | hne <;> simp [*]

/-- Distinct `orthogonalIdempotent` elements are orthogonal: $e_i e_j = 0$ for $i \ne j$. -/
theorem orthogonalIdempotent_mul_of_ne (e : R ≃+* ∀ i : Fin n, D i) {i j : Fin n} (hij : i ≠ j) :
    orthogonalIdempotent e i * orthogonalIdempotent e j = 0 := by
  apply e.injective
  rw [map_mul, map_zero]
  ext k
  simp only [orthogonalIdempotent, RingEquiv.apply_symm_apply, Pi.mul_apply, Pi.zero_apply]
  rcases eq_or_ne k i with rfl | hki
  · simp [hij]
  · simp [hki]

/-- The central orthogonal idempotents sum to `1`: $\sum_{i=1}^n e_i = 1$. -/
@[simp]
theorem sum_orthogonalIdempotent_eq_one (e : R ≃+* ∀ i : Fin n, D i) :
    ∑ i : Fin n, orthogonalIdempotent e i = 1 := by
  apply e.injective
  rw [map_sum, map_one]
  ext j
  rw [Finset.sum_apply, Fintype.sum_eq_single j]
  · simp [orthogonalIdempotent]
  · intro i hij
    simp [orthogonalIdempotent, hij]

/-- Multiplication by `orthogonalIdempotent e i` picks out the `i`-th coordinate under `e`. -/
theorem mul_orthogonalIdempotent_eq (e : R ≃+* ∀ i : Fin n, D i) (r : R) (i : Fin n) :
    r * orthogonalIdempotent e i = e.symm (Pi.single i (e r i)) := by
  apply e.injective
  rw [map_mul]
  ext j
  simp only [orthogonalIdempotent, RingEquiv.apply_symm_apply, Pi.mul_apply]
  rcases eq_or_ne j i with rfl | hne <;> simp [*]

/-- The `i`-th coordinate submodule $M_i := e_i M$ of an `R`-module `M`. -/
noncomputable def idempotentSummand (e : R ≃+* ∀ i : Fin n, D i) (M : Type*) [AddCommGroup M]
    [Module R M] (i : Fin n) : Submodule R M :=
  LinearMap.range (DistribSMul.toLinearMap R M (orthogonalIdempotent e i))

/-- Characterization of membership in $M_i = e_i M$ as $e_i \cdot x = x$. -/
@[simp]
theorem mem_idempotentSummand_iff (e : R ≃+* ∀ i : Fin n, D i) {M : Type*} [AddCommGroup M]
    [Module R M] {i : Fin n} {x : M} :
    x ∈ idempotentSummand e M i ↔ orthogonalIdempotent e i • x = x := by
  refine ⟨?_, fun hx ↦ ⟨x, hx⟩⟩
  rintro ⟨y, rfl⟩
  change orthogonalIdempotent e i • (orthogonalIdempotent e i • y) = orthogonalIdempotent e i • y
  rw [← mul_smul, orthogonalIdempotent_mul_self]

/-- Canonical `D i`-module action on $M_i = e_i M$ given by
$d \cdot x = e^{-1}(\mathrm{single}_i(d)) \cdot x$. -/
noncomputable instance instModuleIdempotentSummand (e : R ≃+* ∀ i : Fin n, D i) (M : Type*)
    [AddCommGroup M] [Module R M] (i : Fin n) :
    Module (D i) (idempotentSummand e M i) where
  smul d x := ⟨e.symm (Pi.single i d) • x.1, by
    rw [mem_idempotentSummand_iff, ← mul_smul]
    have hmul : orthogonalIdempotent e i * e.symm (Pi.single i d) = e.symm (Pi.single i d) := by
      apply e.injective
      rw [map_mul]
      ext j
      simp only [orthogonalIdempotent, RingEquiv.apply_symm_apply, Pi.mul_apply]
      rcases eq_or_ne j i with rfl | hne <;> simp [*]
    rw [hmul]⟩
  one_smul x := Subtype.ext <| by
    change orthogonalIdempotent e i • x.1 = x.1
    exact (mem_idempotentSummand_iff e).mp x.2
  mul_smul d₁ d₂ x := Subtype.ext <| by
    change e.symm (Pi.single i (d₁ * d₂)) • x.1 =
      e.symm (Pi.single i d₁) • (e.symm (Pi.single i d₂) • x.1)
    rw [← mul_smul, ← map_mul, Pi.single_mul]
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul d₁ d₂ x := Subtype.ext <| by
    change e.symm (Pi.single i (d₁ + d₂)) • x.1 =
      e.symm (Pi.single i d₁) • x.1 + e.symm (Pi.single i d₂) • x.1
    rw [Pi.single_add, map_add, add_smul]
  zero_smul x := Subtype.ext <| by
    change e.symm (Pi.single i 0) • x.1 = 0
    rw [Pi.single_zero, map_zero, zero_smul]

/-- Compatibility of the `R`-action and `D i`-action on $M_i = e_i M$: `r • x = (e r i) • x`. -/
theorem smul_idempotentSummand_eq (e : R ≃+* ∀ i : Fin n, D i) {M : Type*} [AddCommGroup M]
    [Module R M] (i : Fin n) (r : R) (x : idempotentSummand e M i) :
    r • x = (e r i) • x := by
  apply Subtype.ext
  change r • x.1 = e.symm (Pi.single i (e r i)) • x.1
  rw [← mul_orthogonalIdempotent_eq, mul_smul, (mem_idempotentSummand_iff e).mp x.2]

/-- Canonical `R`-linear decomposition $M \simeq_R \prod_{i=1}^n M_i$ sending $x \mapsto (e_i x)_i$
and $(x_i)_i \mapsto \sum_{i=1}^n x_i$, where `R` acts on the product via `e`. -/
noncomputable def idempotentDecompositionLinearEquiv (e : R ≃+* ∀ i : Fin n, D i) (M : Type*)
    [AddCommGroup M] [Module R M] :
    let _ : Module R (∀ i, idempotentSummand e M i) :=
      Module.compHom (∀ i, idempotentSummand e M i) e.toRingHom
    M ≃ₗ[R] ∀ i, idempotentSummand e M i := by
  let _ : Module R (∀ i, idempotentSummand e M i) :=
    Module.compHom (∀ i, idempotentSummand e M i) e.toRingHom
  refine
    { toFun := fun x i ↦ ⟨orthogonalIdempotent e i • x, LinearMap.mem_range_self _ x⟩
      invFun := fun g ↦ ∑ i : Fin n, (g i).1
      left_inv := fun x ↦ by
        dsimp only
        rw [← Finset.sum_smul, sum_orthogonalIdempotent_eq_one, one_smul]
      right_inv := fun g ↦ by
        ext i : 1
        apply Subtype.ext
        dsimp only
        rw [Finset.smul_sum, Fintype.sum_eq_single i]
        · exact (mem_idempotentSummand_iff e).mp (g i).2
        · intro j hij
          have hj := (mem_idempotentSummand_iff e).mp (g j).2
          rw [← hj, ← mul_smul, orthogonalIdempotent_mul_of_ne e hij.symm, zero_smul]
      map_add' := fun x y ↦ by
        ext i : 1
        exact Subtype.ext (smul_add _ x y)
      map_smul' := fun r x ↦ by
        ext i : 1
        apply Subtype.ext
        change orthogonalIdempotent e i • (r • x) =
          e.symm (Pi.single i (e r i)) • (orthogonalIdempotent e i • x)
        rw [← mul_smul, ← mul_smul, ← mul_orthogonalIdempotent_eq, mul_assoc,
          orthogonalIdempotent_mul_self, mul_comm] }

/-- Step (i) of Theorem `\label{2Dec18}`: $M$ is a multiplication $R$-module if and only if each
$M_i = e_i M$ is a multiplication $D_i$-module. -/
theorem isMultiplicationModule_iff_forall_idempotentSummand (e : R ≃+* ∀ i : Fin n, D i)
    (M : Type*) [AddCommGroup M] [Module R M] :
    IsMultiplicationModule R M ↔
      ∀ i : Fin n, IsMultiplicationModule (D i) (idempotentSummand e M i) := by
  let _ : Module R (∀ i, idempotentSummand e M i) :=
    Module.compHom (∀ i, idempotentSummand e M i) e.toRingHom
  rw [(idempotentDecompositionLinearEquiv e M).isMultiplicationModule_iff,
    RingHom.isMultiplicationModule_iff_of_surjective (f := e.toRingHom) e.surjective
      (fun _ _ ↦ rfl),
    isMultiplicationModule_pi_iff]

/-- Step (ii) of Theorem `\label{2Dec18}`: when $D_i$ is Noetherian and $M_i$ is a
multiplication $D_i$-module, $M_i$ is finitely generated over $D_i$ (via $M_i = \theta_{D_i}(M_i)
M_i$). -/
theorem moduleFinite_idempotentSummand (e : R ≃+* ∀ i : Fin n, D i)
    (M : Type*) [AddCommGroup M] [Module R M] (i : Fin n) [IsNoetherianRing (D i)]
    [IsMultiplicationModule (D i) (idempotentSummand e M i)] :
    Module.Finite (D i) (idempotentSummand e M i) :=
  IsMultiplicationModule.finite_of_isNoetherianRing

/-- Step (iii) of Theorem `\label{2Dec18}`: when $D_i$ is a Dedekind domain, $M_i$ is a
multiplication $D_i$-module if and only if $M_i \simeq D_i$, or $M_i \simeq D_i / I_i$ for a
nonzero ideal $I_i \ne 0$, or $M_i \simeq J_i$ for a nonzero ideal $J_i \ne 0$. -/
theorem isMultiplicationModule_idempotentSummand_of_isDedekindDomain
    (e : R ≃+* ∀ i : Fin n, D i) (M : Type*) [AddCommGroup M] [Module R M] (i : Fin n)
    [IsDedekindDomain (D i)] :
    IsMultiplicationModule (D i) (idempotentSummand e M i) ↔
      Nonempty (idempotentSummand e M i ≃ₗ[D i] D i) ∨
        (∃ I : Ideal (D i), I ≠ ⊥ ∧ Nonempty (idempotentSummand e M i ≃ₗ[D i] D i ⧸ I)) ∨
        ∃ J : Ideal (D i), J ≠ ⊥ ∧ Nonempty (idempotentSummand e M i ≃ₗ[D i] J) :=
  isMultiplicationModule_iff_of_isDedekindDomain

/-- Step (iv) of Theorem `\label{2Dec18}`: when $D_i$ is an Artinian local principal ideal ring,
$M_i$ is a multiplication $D_i$-module if and only if $M_i \simeq D_i$ or $M_i \simeq D_i / I_i$
for a nonzero ideal $I_i \ne 0$. -/
theorem isMultiplicationModule_idempotentSummand_of_isArtinian_isLocal_isPIR
    (e : R ≃+* ∀ i : Fin n, D i) (M : Type*) [AddCommGroup M] [Module R M] (i : Fin n)
    [IsLocalRing (D i)] :
    IsMultiplicationModule (D i) (idempotentSummand e M i) ↔
      Nonempty (idempotentSummand e M i ≃ₗ[D i] D i) ∨
        ∃ I : Ideal (D i), I ≠ ⊥ ∧ Nonempty (idempotentSummand e M i ≃ₗ[D i] D i ⧸ I) :=
  isMultiplicationModule_iff_of_isLocalRing

/-- **Theorem `\label{2Dec18}`**: let $R$ be a multiplication ring with finitely many minimal
primes, decomposed as $R \cong \prod_{i=1}^n D_i$ where each $D_i$ is either a Dedekind domain or
an Artinian local principal ideal ring, and let $M_i = e_i M$. Then $M$ is a multiplication
$R$-module if and only if for each $i = 1, \ldots, n$, $M_i$ is isomorphic as a $D_i$-module
either to $D_i$, or to $D_i / I_i$ for a nonzero ideal $I_i \ne 0$ of $D_i$, or (when $D_i$ is a
Dedekind domain) to a nonzero ideal $J_i \ne 0$ of $D_i$. -/
theorem theorem_2Dec18 (e : R ≃+* ∀ i : Fin n, D i)
    (hD : ∀ i : Fin n, IsDedekindDomain (D i) ∨
      (IsArtinianRing (D i) ∧ IsLocalRing (D i) ∧ IsPrincipalIdealRing (D i)))
    (M : Type*) [AddCommGroup M] [Module R M] :
    IsMultiplicationModule R M ↔
      ∀ i : Fin n,
        Nonempty (idempotentSummand e M i ≃ₗ[D i] D i) ∨
          (∃ I : Ideal (D i), I ≠ ⊥ ∧ Nonempty (idempotentSummand e M i ≃ₗ[D i] D i ⧸ I)) ∨
          (IsDedekindDomain (D i) ∧
            ∃ J : Ideal (D i), J ≠ ⊥ ∧ Nonempty (idempotentSummand e M i ≃ₗ[D i] J)) := by
  rw [isMultiplicationModule_iff_forall_idempotentSummand e M]
  refine forall_congr' fun i ↦ ?_
  rcases hD i with hded | ⟨_, hloc, _⟩
  · rw [isMultiplicationModule_idempotentSummand_of_isDedekindDomain e M i]
    exact ⟨fun h ↦ h.imp id (fun h' ↦ h'.imp id fun hJ ↦ ⟨hded, hJ⟩),
      fun h ↦ h.imp id (fun h' ↦ h'.imp id fun ⟨_, hJ⟩ ↦ hJ)⟩
  · refine ⟨fun hmult ↦ ?_, fun h ↦ ?_⟩
    · rcases (isMultiplicationModule_idempotentSummand_of_isArtinian_isLocal_isPIR e M i).mp
          hmult with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · rcases h with h1 | h2 | ⟨hded, hJ⟩
      · exact (isMultiplicationModule_idempotentSummand_of_isArtinian_isLocal_isPIR e M i).mpr
          (Or.inl h1)
      · exact (isMultiplicationModule_idempotentSummand_of_isArtinian_isLocal_isPIR e M i).mpr
          (Or.inr h2)
      · exact (isMultiplicationModule_idempotentSummand_of_isDedekindDomain e M i).mpr
          (Or.inr (Or.inr hJ))

/-- Faithfulness of `M` over `R` is equivalent to coordinatewise faithfulness of `M_i` over `D_i`
under `e : R ≃+* ∀ i : Fin n, D i`. -/
theorem faithfulSMul_iff_forall_idempotentSummand (e : R ≃+* ∀ i : Fin n, D i)
    (M : Type*) [AddCommGroup M] [Module R M] :
    FaithfulSMul R M ↔ ∀ i : Fin n, FaithfulSMul (D i) (idempotentSummand e M i) := by
  refine ⟨fun hfaith i ↦ ⟨fun {d₁ d₂} hd ↦ ?_⟩, fun hfaith ↦ ⟨fun {r₁ r₂} hr ↦ ?_⟩⟩
  · have hsingle : e.symm (Pi.single i d₁) = e.symm (Pi.single i d₂) := by
      refine eq_of_smul_eq_smul (α := M) fun x ↦ ?_
      have hx_eq := congrArg Subtype.val (hd ⟨orthogonalIdempotent e i • x,
        LinearMap.mem_range_self _ x⟩)
      change e.symm (Pi.single i d₁) • (orthogonalIdempotent e i • x) =
        e.symm (Pi.single i d₂) • (orthogonalIdempotent e i • x) at hx_eq
      have hmul : ∀ d : D i, e.symm (Pi.single i d) * orthogonalIdempotent e i =
          e.symm (Pi.single i d) := by
        intro d
        apply e.injective
        rw [map_mul]
        ext j
        simp only [orthogonalIdempotent, RingEquiv.apply_symm_apply, Pi.mul_apply]
        rcases eq_or_ne j i with rfl | hne <;> simp [*]
      rwa [← mul_smul, ← mul_smul, hmul d₁, hmul d₂] at hx_eq
    have hp := congrArg (fun r : R ↦ e r i) hsingle
    simpa using hp
  · apply e.injective
    ext i
    refine (hfaith i).eq_of_smul_eq_smul fun x ↦ ?_
    rw [← smul_idempotentSummand_eq, ← smul_idempotentSummand_eq]
    exact Subtype.ext (hr x.1)

/-- **Theorem `\label{A9Dec18}`**: keeping the notation of Theorem `\label{2Dec18}`
($R \cong \prod_{i=1}^n D_i$ and $M_i = e_i M$), $M$ is a faithful multiplication $R$-module if and
only if for each $i = 1, \ldots, n$, either $M_i \simeq_{D_i} D_i$ or $M_i \simeq_{D_i} I_i$ for
some nonzero ideal $I_i \ne 0$ of $D_i$ in the case when $D_i$ is a Dedekind domain. -/
theorem theorem_A9Dec18 (e : R ≃+* ∀ i : Fin n, D i)
    (hD : ∀ i : Fin n, IsDedekindDomain (D i) ∨
      (IsArtinianRing (D i) ∧ IsLocalRing (D i) ∧ IsPrincipalIdealRing (D i)))
    (M : Type*) [AddCommGroup M] [Module R M] :
    FaithfulSMul R M ∧ IsMultiplicationModule R M ↔
      ∀ i : Fin n,
        Nonempty (idempotentSummand e M i ≃ₗ[D i] D i) ∨
          (IsDedekindDomain (D i) ∧
            ∃ I : Ideal (D i), I ≠ ⊥ ∧ Nonempty (idempotentSummand e M i ≃ₗ[D i] I)) := by
  rw [faithfulSMul_iff_forall_idempotentSummand e M,
    isMultiplicationModule_iff_forall_idempotentSummand e M, ← forall_and]
  refine forall_congr' fun i ↦ ?_
  rcases hD i with hded | ⟨_, hloc, _⟩
  · rw [faithfulSMul_and_isMultiplicationModule_iff_of_isDedekindDomain]
    exact ⟨fun h ↦ h.imp id fun hI ↦ ⟨hded, hI⟩, fun h ↦ h.imp id fun ⟨_, hI⟩ ↦ hI⟩
  · refine ⟨fun hmult ↦ ?_, fun h ↦ ?_⟩
    · exact Or.inl
        ((faithfulSMul_and_isMultiplicationModule_iff_of_isLocalRing).mp hmult)
    · rcases h with h1 | ⟨hded, hI⟩
      · exact (faithfulSMul_and_isMultiplicationModule_iff_of_isLocalRing).mpr h1
      · exact (faithfulSMul_and_isMultiplicationModule_iff_of_isDedekindDomain).mpr
          (Or.inr hI)

end IdempotentDecomposition

/-! ### Corollaries `\label{a2Dec18}` and `\label{b2Dec18}` -/

/-- **Corollary `\label{a2Dec18}`**: let $R$ be an Artinian multiplication ring. Then every
multiplication $R$-module is an epimorphic image of the $R$-module $R$. -/
theorem corollary_a2Dec18 {R M : Type u} [CommRing R] [IsArtinianRing R] [IsMultiplicationRing R]
    [AddCommGroup M] [Module R M] [IsMultiplicationModule R M] :
    ∃ f : R →ₗ[R] M, Function.Surjective f := by
  have _ : IsNoetherianRing R :=
    ((isArtinianRing_iff_isNoetherianRing_krullDimLE_zero (R := R)).mp ‹_›).1
  have hmin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  obtain ⟨n, D, hcomm, hD, ⟨e⟩⟩ := (theorem_C4May18 hmin).mp ‹_›
  have hloc_all : ∀ i : Fin n, IsLocalRing (D i) := by
    intro i
    rcases hD i with hded | ⟨_, hloc, _⟩
    · let π : R →+* D i := (Pi.evalRingHom D i).comp e.toRingHom
      have hπ : Function.Surjective π := (Function.surjective_eval i).comp e.surjective
      let _ : Algebra R (D i) := RingHom.toAlgebra π
      have _ : IsArtinian R (D i) :=
        isArtinian_of_surjective R (Algebra.linearMap R (D i)) hπ
      have hart_i : IsArtinianRing (D i) := isArtinian_of_tower R (M := D i) inferInstance
      have hfield : IsField (D i) := IsArtinianRing.isField_of_isDomain (D i)
      let _ : Field (D i) := hfield.toField
      exact inferInstance
    · exact hloc
  have hsurj_i : ∀ i : Fin n, ∃ g : D i →ₗ[D i] idempotentSummand e M i, Function.Surjective g := by
    intro i
    have hmult_i : IsMultiplicationModule (D i) (idempotentSummand e M i) :=
      (isMultiplicationModule_iff_forall_idempotentSummand e M).mp ‹_› i
    rcases (isMultiplicationModule_idempotentSummand_of_isArtinian_isLocal_isPIR e M i).mp
        hmult_i with ⟨⟨φ⟩⟩ | ⟨I, _, ⟨φ⟩⟩
    · exact ⟨φ.symm.toLinearMap, φ.symm.surjective⟩
    · exact ⟨φ.symm.toLinearMap.comp (Submodule.mkQ I),
        φ.symm.surjective.comp (Submodule.mkQ_surjective I)⟩
  choose g hg using hsurj_i
  let _ : Module R (∀ i, D i) := Module.compHom (∀ i, D i) e.toRingHom
  let _ : Module R (∀ i, idempotentSummand e M i) :=
    Module.compHom (∀ i, idempotentSummand e M i) e.toRingHom
  let fR : R →ₗ[R] ∀ i, D i :=
    { toFun := e
      map_add' := map_add e
      map_smul' := fun r s ↦ by
        change e (r * s) = e r * e s
        exact map_mul e r s }
  let fPi : (∀ i, D i) →ₗ[R] ∀ i, idempotentSummand e M i :=
    { toFun := fun d i ↦ g i (d i)
      map_add' := fun d₁ d₂ ↦ funext fun i ↦ map_add (g i) (d₁ i) (d₂ i)
      map_smul' := fun r d ↦ funext fun i ↦ (g i).map_smul (e r i) (d i) }
  let f : R →ₗ[R] M :=
    (idempotentDecompositionLinearEquiv e M).symm.toLinearMap.comp (fPi.comp fR)
  refine ⟨f, ?_⟩
  have hfR : Function.Surjective fR := e.surjective
  have hfPi : Function.Surjective fPi := by
    intro y
    choose d hd using fun i ↦ hg i (y i)
    exact ⟨d, funext hd⟩
  exact (idempotentDecompositionLinearEquiv e M).symm.surjective.comp (hfPi.comp hfR)

/-- **Corollary `\label{b2Dec18}`**: let $R$ be a multiplication ring with finitely many minimal
primes and let $M$ be a multiplication $R$-module. Then:
1. $\mathrm{End}_R(M)$ is a multiplication ring;
2. $\mathrm{End}_R(M) \simeq+* R / \mathrm{ann}_R(M)$;
3. $M$ is a faithful multiplication $\mathrm{End}_R(M)$-module. -/
theorem corollary_b2Dec18 {R M : Type*} [CommRing R] [IsMultiplicationRing R]
    (hmin : (minimalPrimes R).Finite) [AddCommGroup M] [Module R M] [IsMultiplicationModule R M] :
    IsMultiplicationRing (Module.End R M) ∧
      Nonempty (Module.End R M ≃+* R ⧸ Module.annihilator R M) ∧
      FaithfulSMul (Module.End R M) M ∧
      IsMultiplicationModule (Module.End R M) M := by
  have _ : IsNoetherianRing R :=
    IsMultiplicationRing.minimalPrimes_finite_iff_isNoetherianRing.mp hmin
  have _ : Module.Finite R M := IsMultiplicationModule.finite_of_isNoetherianRing
  let eEnd : Module.End R M ≃+* R ⧸ Module.annihilator R M :=
    IsMultiplicationModule.endRingEquivQuotientAnnihilator R M
  have hmultEnd : IsMultiplicationRing (Module.End R M) := eEnd.symm.isMultiplicationRing
  refine ⟨hmultEnd, ⟨eEnd⟩, inferInstance,
    IsMultiplicationModule.isMultiplicationModule_end (R := R) (M := M)⟩

end

end Papers.arxiv_2312_17170
