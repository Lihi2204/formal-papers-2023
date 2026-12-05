module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andoni Zozaya, "A remark on Ado's Theorem
   for principal ideal domains", arXiv:2310.09867, https://arxiv.org/abs/2310.09867. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.Algebra.Lie.Nilradical
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Lie.BaseChange.Radical
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.RingTheory.Flat.FractionRing

/-!
# Preliminaries on Lie Lattices, Representation Degree, and Enveloping Algebras

This module formalizes the foundational definitions and preliminary results on Lie lattices over
commutative rings and principal ideal domains under standard Lean axioms, establishing the
representation-theoretic, module-theoretic, and base-change infrastructure used throughout the
quantitative proof of Ado's theorem for principal ideal domains.

## Main declarations

- `Papers.arxiv_2310_09867.HasFaithfulRepOfDegree` and `Papers.arxiv_2310_09867.lieDegree`:
  faithful finite free representations of rank `n` and minimal representation degree
  $\deg \mathfrak{L}$, coordinate (`hasFaithfulRepOfDegree_iff_fin_fun`) and matrix
  (`hasFaithfulRepOfDegree_iff_matrix`) characterizations, universe-polymorphic constructors
  (`hasFaithfulRepOfDegree_finrank_of_injective`, `lieDegree_le_finrank_of_injective`), and the
  converse that finite faithful matrix representability over a principal ideal domain implies a
  finite free Lie lattice (`free_and_finite_of_injective_matrix`,
  `free_and_finite_of_hasFaithfulRepOfDegree`).
- `Papers.arxiv_2310_09867.IsIsolatedSubmodule`: isolated submodules, equivalence with quotient
  torsion-freeness (`isIsolatedSubmodule_iff_isTorsionFree_quotient`), and freeness and direct-sum
  complements over principal ideal domains (`free_quotient_of_isIsolatedSubmodule`,
  `exists_isCompl_of_isIsolatedSubmodule`).
- `Papers.arxiv_2310_09867.ker_ad_eq_center`,
  `Papers.arxiv_2310_09867.lieDegree_le_finrank_of_no_abelian_ideals`, and
  `Papers.arxiv_2310_09867.lieRepProd`: kernel of `ad`, semisimple bound
  $\deg \mathfrak{L} \le \mathrm{rk}_R \mathfrak{L}$, and direct sums $\mathrm{Ad} \oplus \Phi$
  (`isNilpotent_lieRepProd_iff`, `lieRepProd_ad_injective`, `lieDegree_le_finrank_add_of_center`).
- `Papers.arxiv_2310_09867.envelopingIota_injective`, `pbw_monomial_basis`, `leftRegularRep`,
  `quotientRegularRep`, and `exists_hasFaithfulRepOfDegree_iff_isolated_ideal`: enveloping algebra
  embedding, Poincaré--Birkhoff--Witt basis, regular representations, and isolated-ideal criterion.
- `Papers.arxiv_2310_09867.scalarExtLieHom`,
  `Papers.arxiv_2310_09867.baseChange_nilradical_fractionRing`, and
  `Papers.arxiv_2310_09867.baseChange_radical_fractionRing`: scalar extension to `FractionRing R`
  and compatibility, membership reflection, isolatedness, and rank invariance for the nilpotent and
  solvable radicals (`finrank_nilradical_eq_fractionRing`, `finrank_radical_eq_fractionRing`).

## Source correspondence

- `main.tex`, Section 1 (lines 154--170,
  and lines 200--203): finite faithful representations, matricial representations, representation
  degree, and isolated submodules.
- `main.tex`, Section 2 (lines 206--251): adjoint representation, centre, $\mathrm{Ad} \oplus \Phi$,
  universal enveloping algebra, Poincaré--Birkhoff--Witt theorem, and isolated-ideal
  characterization.
- `main.tex`, Section 3 (lines 256, 264--266, 440--445):
  fraction-field extension $\mathfrak{L}_K$ and compatibility of $R_n(\mathfrak{L})$ and
  $R_s(\mathfrak{L})$.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct nonZeroDivisors

namespace Papers.arxiv_2310_09867

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-! ### Finite faithful representations and Lie algebra degree -/

section Degree

/-- A Lie algebra `L` over `R` admits a faithful representation of degree `n` if some finite free
`R`-module `V` of rank `n` carries an injective `R`-Lie homomorphism `L →ₗ⁅R⁆ Module.End R V`. -/
def HasFaithfulRepOfDegree (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    (n : ℕ) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module R V) (_ : Module.Free R V)
    (_ : Module.Finite R V) (Φ : L →ₗ⁅R⁆ Module.End R V),
    Function.Injective Φ ∧ Module.finrank R V = n

/-- Unfolding lemma for `HasFaithfulRepOfDegree`. -/
theorem hasFaithfulRepOfDegree_def (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] (n : ℕ) :
    HasFaithfulRepOfDegree R L n ↔
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module R V) (_ : Module.Free R V)
        (_ : Module.Finite R V) (Φ : L →ₗ⁅R⁆ Module.End R V),
        Function.Injective Φ ∧ Module.finrank R V = n := by rfl

private theorem exists_injective_fin_fun_of_injective {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [StrongRankCondition R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (Φ : L →ₗ⁅R⁆ Module.End R V) (hΦ : Function.Injective Φ) {n : ℕ}
    (hn : Module.finrank R V = n) :
    ∃ Ψ : L →ₗ⁅R⁆ Module.End R (Fin n → R), Function.Injective Ψ := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex R V) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex R V, hn]
  let e : V ≃ₗ[R] (Fin n → R) :=
    ((Module.Free.chooseBasis R V).reindex (Fintype.equivFinOfCardEq hcard)).equivFun
  exact ⟨e.lieConj.toLieHom.comp Φ, e.lieConj.injective.comp hΦ⟩

/-- Any injective Lie algebra representation on a finite free module `V` in an arbitrary universe
witnesses `HasFaithfulRepOfDegree R L (Module.finrank R V)`. -/
theorem hasFaithfulRepOfDegree_finrank_of_injective {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [StrongRankCondition R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (Φ : L →ₗ⁅R⁆ Module.End R V) (hΦ : Function.Injective Φ) :
    HasFaithfulRepOfDegree R L (Module.finrank R V) := by
  obtain ⟨Ψ, hΨ⟩ := exists_injective_fin_fun_of_injective Φ hΦ rfl
  exact ⟨Fin (Module.finrank R V) → R, inferInstance, inferInstance, inferInstance, inferInstance,
    Ψ, hΨ, Module.finrank_fin_fun R⟩

/-- Any injective Lie algebra representation on a finite free module `V` of rank `n` in an
arbitrary universe witnesses `HasFaithfulRepOfDegree R L n`. -/
theorem hasFaithfulRepOfDegree_of_injective {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [StrongRankCondition R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (Φ : L →ₗ⁅R⁆ Module.End R V) (hΦ : Function.Injective Φ) {n : ℕ}
    (hn : Module.finrank R V = n) :
    HasFaithfulRepOfDegree R L n :=
  hn ▸ hasFaithfulRepOfDegree_finrank_of_injective Φ hΦ

/-- Over a commutative ring satisfying the strong rank condition, `HasFaithfulRepOfDegree R L n` is
equivalent to having an injective representation on `Fin n → R`. -/
theorem hasFaithfulRepOfDegree_iff_fin_fun (R : Type u) (L : Type v) [CommRing R]
    [StrongRankCondition R] [LieRing L] [LieAlgebra R L] (n : ℕ) :
    HasFaithfulRepOfDegree R L n ↔
      ∃ Φ : L →ₗ⁅R⁆ Module.End R (Fin n → R), Function.Injective Φ :=
  ⟨fun ⟨_, _, _, _, _, Φ, hΦ, hn⟩ ↦ exists_injective_fin_fun_of_injective Φ hΦ hn,
    fun ⟨Φ, hΦ⟩ ↦ ⟨Fin n → R, inferInstance, inferInstance, inferInstance, inferInstance, Φ, hΦ,
      Module.finrank_fin_fun R⟩⟩

/-- Universe-polymorphic characterization of `HasFaithfulRepOfDegree` over `Type (max u w)`. -/
theorem hasFaithfulRepOfDegree_iff_ulift (R : Type u) (L : Type v) [CommRing R]
    [StrongRankCondition R] [LieRing L] [LieAlgebra R L] (n : ℕ) :
    HasFaithfulRepOfDegree R L n ↔
      ∃ (V : Type (max u w)) (_ : AddCommGroup V) (_ : Module R V) (_ : Module.Free R V)
        (_ : Module.Finite R V) (Φ : L →ₗ⁅R⁆ Module.End R V),
        Function.Injective Φ ∧ Module.finrank R V = n := by
  constructor
  · rw [hasFaithfulRepOfDegree_iff_fin_fun]
    rintro ⟨Φ, hΦ⟩
    let e : (Fin n → R) ≃ₗ[R] ULift.{w} (Fin n → R) := ULift.moduleEquiv.symm
    refine ⟨ULift.{w} (Fin n → R), inferInstance, inferInstance, inferInstance, inferInstance,
      e.lieConj.toLieHom.comp Φ, e.lieConj.injective.comp hΦ, ?_⟩
    rw [← e.finrank_eq, Module.finrank_fin_fun]
  · rintro ⟨V, _, _, _, _, Φ, hΦ, hn⟩
    exact hasFaithfulRepOfDegree_of_injective Φ hΦ hn

/-- Over a nontrivial commutative ring, `L` admits a faithful representation of degree `n` if and
only if `L` embeds as an `R`-Lie algebra into `Matrix (Fin n) (Fin n) R`. -/
theorem hasFaithfulRepOfDegree_iff_matrix (R : Type u) (L : Type v) [CommRing R] [Nontrivial R]
    [LieRing L] [LieAlgebra R L] (n : ℕ) :
    HasFaithfulRepOfDegree R L n ↔
      ∃ Φ : L →ₗ⁅R⁆ Matrix (Fin n) (Fin n) R, Function.Injective Φ := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  rw [hasFaithfulRepOfDegree_iff_fin_fun]
  let e : Module.End R (Fin n → R) ≃ₗ⁅R⁆ Matrix (Fin n) (Fin n) R :=
    (LinearMap.toMatrixAlgEquiv (Pi.basisFun R (Fin n))).toLieEquiv
  exact ⟨fun ⟨Φ, hΦ⟩ ↦ ⟨e.toLieHom.comp Φ, e.injective.comp hΦ⟩,
    fun ⟨Φ, hΦ⟩ ↦ ⟨e.symm.toLieHom.comp Φ, e.symm.injective.comp hΦ⟩⟩

/-- Over a principal ideal domain, any `R`-Lie algebra admitting an injective matricial
representation into `Matrix (Fin n) (Fin n) R` is a free `R`-module of finite rank. -/
theorem free_and_finite_of_injective_matrix {R : Type u} {L : Type v} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}
    (Φ : L →ₗ⁅R⁆ Matrix (Fin n) (Fin n) R) (hΦ : Function.Injective Φ) :
    Module.Free R L ∧ Module.Finite R L := by
  let bMat : Module.Basis (Fin n × Fin n) R (Matrix (Fin n) (Fin n) R) :=
    Matrix.stdBasis R (Fin n) (Fin n)
  obtain ⟨m, bRange⟩ := Submodule.basisOfPid bMat (LinearMap.range Φ.toLinearMap)
  let bL : Module.Basis (Fin m) R L :=
    bRange.map (LinearEquiv.ofInjective Φ.toLinearMap hΦ).symm
  exact ⟨Module.Free.of_basis bL, Module.Finite.of_basis bL⟩

/-- Over a principal ideal domain, any `R`-Lie algebra admitting a finite faithful representation
is an `R`-Lie lattice (a free `R`-module of finite rank). -/
theorem free_and_finite_of_hasFaithfulRepOfDegree {R : Type u} {L : Type v} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] [LieRing L] [LieAlgebra R L]
    (h : ∃ n, HasFaithfulRepOfDegree R L n) :
    Module.Free R L ∧ Module.Finite R L := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨Φ, hΦ⟩ := (hasFaithfulRepOfDegree_iff_matrix R L n).mp hn
  exact free_and_finite_of_injective_matrix Φ hΦ

/-- The representation degree $\deg \mathfrak{L}$ of an `R`-Lie algebra `L` (`0` when none exists).
-/
noncomputable def lieDegree (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] : ℕ :=
  sInf { n : ℕ | HasFaithfulRepOfDegree R L n }

/-- Unfolding lemma for `lieDegree`. -/
theorem lieDegree_def (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] :
    lieDegree R L = sInf { n : ℕ | HasFaithfulRepOfDegree R L n } := by rfl

/-- Every faithful representation of degree `n` bounds `lieDegree R L` from above. -/
theorem lieDegree_le_of_hasFaithfulRepOfDegree {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] {n : ℕ} (h : HasFaithfulRepOfDegree R L n) :
    lieDegree R L ≤ n :=
  Nat.sInf_le h

/-- Any injective representation on a finite free module `V` in an arbitrary universe bounds
`lieDegree R L` by `Module.finrank R V`. -/
theorem lieDegree_le_finrank_of_injective {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [StrongRankCondition R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (Φ : L →ₗ⁅R⁆ Module.End R V) (hΦ : Function.Injective Φ) :
    lieDegree R L ≤ Module.finrank R V :=
  lieDegree_le_of_hasFaithfulRepOfDegree (hasFaithfulRepOfDegree_finrank_of_injective Φ hΦ)

/-- When `L` admits at least one finite faithful representation, `lieDegree R L` is attained by a
faithful representation of degree `lieDegree R L`. -/
theorem hasFaithfulRepOfDegree_lieDegree {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (h : ∃ n, HasFaithfulRepOfDegree R L n) :
    HasFaithfulRepOfDegree R L (lieDegree R L) := by
  rw [lieDegree_def]
  exact Nat.sInf_mem (s := { n : ℕ | HasFaithfulRepOfDegree R L n }) h

/-- Over a nontrivial commutative ring, a subsingleton Lie algebra has representation degree `0`. -/
@[simp, grind =]
theorem lieDegree_eq_zero_of_subsingleton (R : Type u) (L : Type v) [CommRing R] [Nontrivial R]
    [LieRing L] [LieAlgebra R L] [Subsingleton L] :
    lieDegree R L = 0 := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  refine Nat.eq_zero_of_le_zero (lieDegree_le_of_hasFaithfulRepOfDegree ?_)
  exact ⟨Fin 0 → R, inferInstance, inferInstance, inferInstance, inferInstance, 0,
    Function.injective_of_subsingleton _, Module.finrank_fin_fun R⟩

/-- Over a nontrivial commutative ring, a nontrivial Lie algebra admitting a finite faithful
representation has strictly positive representation degree. -/
theorem lieDegree_pos_of_nontrivial {R : Type u} {L : Type v} [CommRing R] [Nontrivial R]
    [LieRing L] [LieAlgebra R L] [Nontrivial L] (h : ∃ n, HasFaithfulRepOfDegree R L n) :
    0 < lieDegree R L := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  by_contra hle
  have hzero : lieDegree R L = 0 := Nat.eq_zero_of_not_pos hle
  obtain ⟨V, _, _, _, _, Φ, hΦ, hrank⟩ := hzero ▸ hasFaithfulRepOfDegree_lieDegree h
  have : Subsingleton V := (Module.finrank_eq_zero_iff_of_free R V).mp hrank
  have : Subsingleton L := hΦ.subsingleton
  exact not_subsingleton L inferInstance

end Degree

/-! ### Isolated submodules -/

section IsolatedSubmodule

/-- An `R`-submodule `I` of `M` is isolated if `r • x ∈ I` with `r ≠ 0` implies `x ∈ I`. -/
def IsIsolatedSubmodule (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Submodule R M) : Prop :=
  ∀ ⦃r : R⦄, r ≠ 0 → ∀ ⦃x : M⦄, r • x ∈ I → x ∈ I

/-- Unfolding lemma for `IsIsolatedSubmodule`. -/
theorem isIsolatedSubmodule_def (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Submodule R M) :
    IsIsolatedSubmodule R I ↔ ∀ ⦃r : R⦄, r ≠ 0 → ∀ ⦃x : M⦄, r • x ∈ I → x ∈ I := by rfl

/-- Over an integral domain `R`, a submodule `I` of `M` is isolated if and only if `M ⧸ I` is
torsion-free. -/
theorem isIsolatedSubmodule_iff_isTorsionFree_quotient {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] (I : Submodule R M) :
    IsIsolatedSubmodule R I ↔ Module.IsTorsionFree R (M ⧸ I) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  constructor
  · intro hI r q hrq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I q
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hrq
      exact (Submodule.Quotient.mk_eq_zero I).mpr (hI hr hrq)
  · intro htf r hr x hrx
    have hzero : r • (Submodule.Quotient.mk x : M ⧸ I) = 0 := by
      rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    rcases htf r (Submodule.Quotient.mk x) hzero with rfl | hmk
    · exact absurd rfl hr
    · exact (Submodule.Quotient.mk_eq_zero I).mp hmk

/-- Over a principal ideal domain, the quotient of a finitely generated module by an isolated
submodule is free. -/
theorem free_quotient_of_isIsolatedSubmodule {R M : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    {I : Submodule R M} (hI : IsIsolatedSubmodule R I) :
    Module.Free R (M ⧸ I) := by
  have : Module.IsTorsionFree R (M ⧸ I) :=
    (isIsolatedSubmodule_iff_isTorsionFree_quotient I).mp hI
  exact Module.free_of_finite_type_torsion_free'

/-- Over a principal ideal domain, every isolated submodule of a finitely generated module has a
direct-sum complement. -/
theorem exists_isCompl_of_isIsolatedSubmodule {R M : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    {I : Submodule R M} (hI : IsIsolatedSubmodule R I) :
    ∃ C : Submodule R M, IsCompl I C := by
  have : Module.Free R (M ⧸ I) := free_quotient_of_isIsolatedSubmodule hI
  obtain ⟨s, hs⟩ :=
    Module.projective_lifting_property I.mkQ LinearMap.id (Submodule.mkQ_surjective I)
  refine ⟨LinearMap.range s, ⟨?_, ?_⟩⟩
  · rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot, LinearMap.mem_range]
    refine ⟨fun ⟨hxI, q, hq⟩ ↦ ?_, fun hx ↦ hx.symm ▸ ⟨I.zero_mem, 0, map_zero s⟩⟩
    have hq0 : q = 0 := by
      calc
        q = (I.mkQ.comp s) q := by rw [hs]; rfl
        _ = I.mkQ x := by simp [hq]
        _ = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hxI
    rw [← hq, hq0, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : x - s (I.mkQ x) ∈ I :=
      (Submodule.Quotient.mk_eq_zero I).mp <| by
        change I.mkQ (x - s (I.mkQ x)) = 0
        rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
    rw [show x = (x - s (I.mkQ x)) + s (I.mkQ x) from (sub_add_cancel x _).symm]
    exact Submodule.add_mem_sup hx ⟨I.mkQ x, rfl⟩

end IsolatedSubmodule

/-! ### Adjoint representation, centre, semisimple bound, and direct sum of representations -/

section AdjointAndDirectSum

/-- The kernel of the adjoint representation of `L` is the centre of `L`. -/
theorem ker_ad_eq_center (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] :
    (LieAlgebra.ad R L).ker = LieAlgebra.center R L := by simp

/-- If `L` has no nonzero abelian ideals, its centre is trivial. -/
theorem center_eq_bot_of_no_abelian_ideals {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (h : ∀ I : LieIdeal R L, IsLieAbelian I → I = ⊥) :
    LieAlgebra.center R L = ⊥ :=
  h (LieAlgebra.center R L) inferInstance

/-- If `L` has no nonzero abelian ideals, its adjoint representation is injective. -/
theorem ad_injective_of_no_abelian_ideals {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (h : ∀ I : LieIdeal R L, IsLieAbelian I → I = ⊥) :
    Function.Injective (LieAlgebra.ad R L) := by
  rw [← LieHom.ker_eq_bot, ker_ad_eq_center]
  exact center_eq_bot_of_no_abelian_ideals h

/-- A finite free Lie algebra without nonzero abelian ideals over a nontrivial commutative ring has
representation degree bounded by its rank. -/
theorem lieDegree_le_finrank_of_no_abelian_ideals {R : Type u} {L : Type v} [CommRing R]
    [Nontrivial R] [LieRing L] [LieAlgebra R L] [Module.Free R L] [Module.Finite R L]
    (h : ∀ I : LieIdeal R L, IsLieAbelian I → I = ⊥) :
    lieDegree R L ≤ Module.finrank R L := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  exact lieDegree_le_finrank_of_injective (LieAlgebra.ad R L) (ad_injective_of_no_abelian_ideals h)

/-- The direct sum `Φ₁ ⊕ Φ₂` of two `R`-Lie algebra representations on `V₁` and `V₂`, acting
componentwise on `V₁ × V₂`. -/
def lieRepProd {R L V₁ V₂ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (Φ₁ : L →ₗ⁅R⁆ Module.End R V₁) (Φ₂ : L →ₗ⁅R⁆ Module.End R V₂) :
    L →ₗ⁅R⁆ Module.End R (V₁ × V₂) where
  toFun x := (Φ₁ x).prodMap (Φ₂ x)
  map_add' x y := LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)
  map_smul' r x := LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)
  map_lie' {x y} := LinearMap.ext fun _ ↦
    Prod.ext (by simp [LieRing.of_associative_ring_bracket])
      (by simp [LieRing.of_associative_ring_bracket])

/-- Unfolding lemma for `lieRepProd`. -/
theorem lieRepProd_def {R L V₁ V₂ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (Φ₁ : L →ₗ⁅R⁆ Module.End R V₁) (Φ₂ : L →ₗ⁅R⁆ Module.End R V₂) (x : L) :
    lieRepProd Φ₁ Φ₂ x = (Φ₁ x).prodMap (Φ₂ x) := by
  rfl

/-- Evaluation of `lieRepProd` at an element `x : L`. -/
@[simp, grind =]
theorem lieRepProd_apply {R L V₁ V₂ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (Φ₁ : L →ₗ⁅R⁆ Module.End R V₁) (Φ₂ : L →ₗ⁅R⁆ Module.End R V₂) (x : L) :
    lieRepProd Φ₁ Φ₂ x = (Φ₁ x).prodMap (Φ₂ x) := by
  rfl

/-- Powers of `lieRepProd Φ₁ Φ₂ x` act componentwise as `(Φ₁ x ^ k).prodMap (Φ₂ x ^ k)`. -/
private theorem lieRepProd_pow {R L V₁ V₂ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (Φ₁ : L →ₗ⁅R⁆ Module.End R V₁) (Φ₂ : L →ₗ⁅R⁆ Module.End R V₂) (x : L) (k : ℕ) :
    lieRepProd Φ₁ Φ₂ x ^ k = (Φ₁ x ^ k).prodMap (Φ₂ x ^ k) := by
  induction k with
  | zero => exact LinearMap.ext fun _ ↦ Prod.ext rfl rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, lieRepProd_apply]
    exact LinearMap.ext fun _ ↦ Prod.ext rfl rfl

/-- The direct sum endomorphism `lieRepProd Φ₁ Φ₂ x` is nilpotent if and only if both components
`Φ₁ x` and `Φ₂ x` are nilpotent. -/
theorem isNilpotent_lieRepProd_iff {R L V₁ V₂ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (Φ₁ : L →ₗ⁅R⁆ Module.End R V₁) (Φ₂ : L →ₗ⁅R⁆ Module.End R V₂) (x : L) :
    IsNilpotent (lieRepProd Φ₁ Φ₂ x) ↔ IsNilpotent (Φ₁ x) ∧ IsNilpotent (Φ₂ x) := by
  constructor
  · rintro ⟨k, hk⟩
    rw [lieRepProd_pow] at hk
    refine ⟨⟨k, ?_⟩, ⟨k, ?_⟩⟩
    · ext v₁
      exact congrArg Prod.fst (LinearMap.congr_fun hk (v₁, 0))
    · ext v₂
      exact congrArg Prod.snd (LinearMap.congr_fun hk (0, v₂))
  · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    refine ⟨max k₁ k₂, ?_⟩
    rw [lieRepProd_pow, pow_eq_zero_of_le (le_max_left k₁ k₂) hk₁,
      pow_eq_zero_of_le (le_max_right k₁ k₂) hk₂]
    exact LinearMap.ext fun _ ↦ Prod.ext rfl rfl

/-- The kernel of `lieRepProd Φ₁ Φ₂` is the intersection of the kernels of `Φ₁` and `Φ₂`. -/
@[simp, grind =]
theorem ker_lieRepProd {R L V₁ V₂ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (Φ₁ : L →ₗ⁅R⁆ Module.End R V₁) (Φ₂ : L →ₗ⁅R⁆ Module.End R V₂) :
    (lieRepProd Φ₁ Φ₂).ker = Φ₁.ker ⊓ Φ₂.ker := by
  ext x
  simp only [LieHom.mem_ker, LieSubmodule.mem_inf, lieRepProd_apply, LinearMap.ext_iff, Prod.forall,
    LinearMap.prodMap_apply, LinearMap.zero_apply, Prod.mk_eq_zero]
  exact ⟨fun h ↦ ⟨fun v₁ ↦ (h v₁ 0).1, fun v₂ ↦ (h 0 v₂).2⟩, fun ⟨h₁, h₂⟩ v₁ v₂ ↦ ⟨h₁ v₁, h₂ v₂⟩⟩

/-- If a representation `Φ` is faithful on the centre of `L`, then `Ad ⊕ Φ` is injective on all of
`L`. -/
theorem lieRepProd_ad_injective {R : Type u} {L : Type v} {W : Type w} [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup W] [Module R W]
    (Φ : L →ₗ⁅R⁆ Module.End R W) (hZ : ∀ z ∈ LieAlgebra.center R L, Φ z = 0 → z = 0) :
    Function.Injective (lieRepProd (LieAlgebra.ad R L) Φ) := by
  rw [← LieHom.ker_eq_bot, ker_lieRepProd, ker_ad_eq_center, eq_bot_iff]
  intro z hz
  exact hZ z hz.1 hz.2

/-- If `L` and `W` are finite free `R`-modules over a nontrivial commutative ring and `Φ` is a
representation of `L` on `W` that is faithful on the centre of `L`, then `Ad ⊕ Φ` furnishes a
faithful representation of `L` of degree `finrank R L + finrank R W`. -/
theorem hasFaithfulRepOfDegree_finrank_add_of_center {R : Type u} {L : Type v} {W : Type w}
    [CommRing R] [Nontrivial R] [LieRing L] [LieAlgebra R L]
    [Module.Free R L] [Module.Finite R L]
    [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]
    (Φ : L →ₗ⁅R⁆ Module.End R W) (hZ : ∀ z ∈ LieAlgebra.center R L, Φ z = 0 → z = 0) :
    HasFaithfulRepOfDegree R L (Module.finrank R L + Module.finrank R W) := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  exact hasFaithfulRepOfDegree_of_injective (lieRepProd (LieAlgebra.ad R L) Φ)
    (lieRepProd_ad_injective Φ hZ) (Module.finrank_prod (R := R) (M := L) (M' := W))

/-- Under the hypotheses of `hasFaithfulRepOfDegree_finrank_add_of_center`, the degree of `L` is at
most `finrank R L + finrank R W`. -/
theorem lieDegree_le_finrank_add_of_center {R : Type u} {L : Type v} {W : Type w}
    [CommRing R] [Nontrivial R] [LieRing L] [LieAlgebra R L]
    [Module.Free R L] [Module.Finite R L]
    [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]
    (Φ : L →ₗ⁅R⁆ Module.End R W) (hZ : ∀ z ∈ LieAlgebra.center R L, Φ z = 0 → z = 0) :
    lieDegree R L ≤ Module.finrank R L + Module.finrank R W :=
  lieDegree_le_of_hasFaithfulRepOfDegree (hasFaithfulRepOfDegree_finrank_add_of_center Φ hZ)

end AdjointAndDirectSum

/-! ### Universal enveloping algebra, PBW theorem, and regular representations -/

section EnvelopingAndRegular

/-- When `L` is a free `R`-module, the canonical map `UniversalEnvelopingAlgebra.ι R` into the
universal enveloping algebra is injective. -/
theorem envelopingIota_injective (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] [Module.Free R L] :
    Function.Injective (UniversalEnvelopingAlgebra.ι R : L → UniversalEnvelopingAlgebra R L) :=
  TauCeti.UniversalEnvelopingAlgebra.ι_injective R L

/-- When `L` is a free `R`-module, its universal enveloping algebra is also a free `R`-module. -/
theorem envelopingAlgebra_free (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] [Module.Free R L] :
    Module.Free R (UniversalEnvelopingAlgebra R L) := by
  classical
  let : LinearOrder (Module.Free.ChooseBasisIndex R L) := linearOrderOfSTO WellOrderingRel
  exact Module.Free.of_basis (Module.Free.chooseBasis R L).pbwBasis

/-- Poincaré--Birkhoff--Witt basis formula for an `R`-Lie lattice with ordered basis
`b : Module.Basis (Fin r) R L`: the universal enveloping algebra is free over `R` with basis
`b.pbwBasis` sending `0` to `1` and each multi-index `α : Fin r →₀ ℕ` to the ordered product
`x₁^{α₁} ⋯ xᵣ^{αᵣ}`. -/
theorem pbw_monomial_basis {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
    {r : ℕ} (b : Module.Basis (Fin r) R L) :
    Module.Free R (UniversalEnvelopingAlgebra R L) ∧
      b.pbwBasis 0 = 1 ∧
      ∀ α : Fin r →₀ ℕ,
        b.pbwBasis α =
          (List.ofFn fun i : Fin r ↦ UniversalEnvelopingAlgebra.ι R (b i) ^ α i).prod := by
  refine ⟨Module.Free.of_basis b.pbwBasis, b.pbwBasis_zero, fun α ↦ ?_⟩
  have hα : Finsupp.equivFunOnFinite.symm (⇑α) = α :=
    Finsupp.equivFunOnFinite.symm_apply_apply α
  rw [← hα, b.pbwBasis_eq_prod_pow_fin (⇑α), List.ofFn_eq_map]
  simp only [hα]

/-- The left regular representation of `L` on `UniversalEnvelopingAlgebra R L`, sending `x : L` to
left multiplication by `ι R x`. -/
def leftRegularRep (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] :
    L →ₗ⁅R⁆ Module.End R (UniversalEnvelopingAlgebra R L) :=
  ((Algebra.lmul R (UniversalEnvelopingAlgebra R L)).toLieHom).comp
    (UniversalEnvelopingAlgebra.ι R)

/-- Unfolding lemma for `leftRegularRep`. -/
theorem leftRegularRep_def (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] :
    leftRegularRep R L =
      ((Algebra.lmul R (UniversalEnvelopingAlgebra R L)).toLieHom).comp
        (UniversalEnvelopingAlgebra.ι R) := by rfl

/-- Evaluation of the left regular representation on an element of the enveloping algebra. -/
@[simp, grind =]
theorem leftRegularRep_apply (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : L) (u : UniversalEnvelopingAlgebra R L) :
    leftRegularRep R L x u = UniversalEnvelopingAlgebra.ι R x * u := by rfl

/-- When `L` is a free `R`-module, the left regular representation is injective. -/
theorem leftRegularRep_injective (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] [Module.Free R L] :
    Function.Injective (leftRegularRep R L) := by
  intro x y hxy
  have h1 := LinearMap.congr_fun hxy 1
  simp only [leftRegularRep_apply, mul_one] at h1
  exact envelopingIota_injective R L h1

/-- The representation of `L` on `UniversalEnvelopingAlgebra R L ⧸ X` for a two-sided ideal `X`,
induced by left multiplication by `ι R x`. -/
def quotientRegularRep (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    (X : Ideal (UniversalEnvelopingAlgebra R L)) [X.IsTwoSided] :
    L →ₗ⁅R⁆ Module.End R (UniversalEnvelopingAlgebra R L ⧸ X) :=
  ((Algebra.lmul R (UniversalEnvelopingAlgebra R L ⧸ X)).toLieHom.comp
    (Ideal.Quotient.mkₐ R X).toLieHom).comp (UniversalEnvelopingAlgebra.ι R)

/-- Unfolding lemma for `quotientRegularRep`. -/
theorem quotientRegularRep_def (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    (X : Ideal (UniversalEnvelopingAlgebra R L)) [X.IsTwoSided] :
    quotientRegularRep R L X =
      ((Algebra.lmul R (UniversalEnvelopingAlgebra R L ⧸ X)).toLieHom.comp
        (Ideal.Quotient.mkₐ R X).toLieHom).comp (UniversalEnvelopingAlgebra.ι R) := by rfl

/-- Evaluation of `quotientRegularRep` on a quotient class `Ideal.Quotient.mk X u`. -/
@[simp, grind =]
theorem quotientRegularRep_apply_mk (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] (X : Ideal (UniversalEnvelopingAlgebra R L)) [X.IsTwoSided]
    (x : L) (u : UniversalEnvelopingAlgebra R L) :
    quotientRegularRep R L X x (Ideal.Quotient.mk X u) =
      Ideal.Quotient.mk X (UniversalEnvelopingAlgebra.ι R x * u) := by rfl

/-- An element `x : L` lies in `(quotientRegularRep R L X).ker` if and only if `ι R x ∈ X`. -/
theorem mem_ker_quotientRegularRep_iff (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] (X : Ideal (UniversalEnvelopingAlgebra R L)) [X.IsTwoSided] (x : L) :
    x ∈ (quotientRegularRep R L X).ker ↔ UniversalEnvelopingAlgebra.ι R x ∈ X := by
  rw [LieHom.mem_ker]
  constructor
  · intro hx
    have h1 := LinearMap.congr_fun hx (Ideal.Quotient.mk X 1)
    rw [quotientRegularRep_apply_mk, LinearMap.zero_apply, mul_one,
      Ideal.Quotient.eq_zero_iff_mem] at h1
    exact h1
  · intro hx
    ext q
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [quotientRegularRep_apply_mk, LinearMap.zero_apply, map_mul,
      (Ideal.Quotient.eq_zero_iff_mem).mpr hx, zero_mul]

/-- `quotientRegularRep R L X` is injective if and only if `X` separates `L` under `ι R`. -/
theorem quotientRegularRep_injective_iff (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] (X : Ideal (UniversalEnvelopingAlgebra R L)) [X.IsTwoSided] :
    Function.Injective (quotientRegularRep R L X) ↔
      ∀ x : L, UniversalEnvelopingAlgebra.ι R x ∈ X → x = 0 := by
  rw [← LieHom.ker_eq_bot, eq_bot_iff]
  refine ⟨fun h x hx ↦ h ((mem_ker_quotientRegularRep_iff R L X x).mpr hx),
    fun h x hx ↦ h x ((mem_ker_quotientRegularRep_iff R L X x).mp hx)⟩

/-- Torsion-freeness of `U ⧸ X` from `IsIsolatedSubmodule R (X.restrictScalars R)`. -/
private theorem isTorsionFree_quotient_of_isolated {R : Type u} {U : Type*} [CommRing R]
    [IsDomain R] [Ring U] [Algebra R U] (X : Ideal U) [X.IsTwoSided]
    (hiso : IsIsolatedSubmodule R (X.restrictScalars R)) :
    Module.IsTorsionFree R (U ⧸ X) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun r q hrq ↦ ?_
  by_cases hr : r = 0
  · exact Or.inl hr
  · right
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hiso hr (Ideal.Quotient.eq_zero_iff_mem.mp hrq))

/-- Given a cofinite isolated two-sided ideal `X` of `UniversalEnvelopingAlgebra R L` over a
principal ideal domain separating `L`, `UniversalEnvelopingAlgebra R L ⧸ X` bounds `lieDegree R L`.
-/
theorem lieDegree_le_finrank_quotient_of_isolated {R : Type u} {L : Type v} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] [LieRing L] [LieAlgebra R L]
    (X : Ideal (UniversalEnvelopingAlgebra R L)) [X.IsTwoSided]
    (hiso : IsIsolatedSubmodule R (X.restrictScalars R))
    [Module.Finite R (UniversalEnvelopingAlgebra R L ⧸ X)]
    (hinj : ∀ x : L, UniversalEnvelopingAlgebra.ι R x ∈ X → x = 0) :
    lieDegree R L ≤ Module.finrank R (UniversalEnvelopingAlgebra R L ⧸ X) := by
  have : Module.IsTorsionFree R (UniversalEnvelopingAlgebra R L ⧸ X) :=
    isTorsionFree_quotient_of_isolated X hiso
  have : Module.Free R (UniversalEnvelopingAlgebra R L ⧸ X) :=
    Module.free_of_finite_type_torsion_free'
  have : StrongRankCondition R := commRing_strongRankCondition R
  exact lieDegree_le_finrank_of_injective (quotientRegularRep R L X)
    ((quotientRegularRep_injective_iff R L X).mpr hinj)

/-- Over a principal ideal domain, `L` admits a finite faithful representation if and only if
`UniversalEnvelopingAlgebra R L` admits a cofinite isolated two-sided ideal separating `L`. -/
theorem exists_hasFaithfulRepOfDegree_iff_isolated_ideal (R : Type u) (L : Type v) [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] [LieRing L] [LieAlgebra R L] :
    (∃ n, HasFaithfulRepOfDegree R L n) ↔
      ∃ (X : Ideal (UniversalEnvelopingAlgebra R L)) (_ : X.IsTwoSided),
        IsIsolatedSubmodule R (X.restrictScalars R) ∧
          Module.Finite R (UniversalEnvelopingAlgebra R L ⧸ X) ∧
          ∀ x : L, UniversalEnvelopingAlgebra.ι R x ∈ X → x = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨Φ, hΦ⟩ := (hasFaithfulRepOfDegree_iff_matrix R L n).mp hn
    let Ψ : UniversalEnvelopingAlgebra R L →ₐ[R] Matrix (Fin n) (Fin n) R :=
      UniversalEnvelopingAlgebra.lift R Φ
    let X : Ideal (UniversalEnvelopingAlgebra R L) := RingHom.ker Ψ.toRingHom
    have hX2 : X.IsTwoSided := inferInstance
    let ψBar : (UniversalEnvelopingAlgebra R L ⧸ X) →ₐ[R] Matrix (Fin n) (Fin n) R :=
      Ideal.Quotient.liftₐ X Ψ (fun _ ha ↦ ha)
    have hψBar_inj : Function.Injective ψBar := by
      intro q₁ q₂ hq
      obtain ⟨u₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨u₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      rw [← sub_eq_zero, ← map_sub] at hq ⊢
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
    let bMat : Module.Basis (Fin n × Fin n) R (Matrix (Fin n) (Fin n) R) :=
      Matrix.stdBasis R (Fin n) (Fin n)
    obtain ⟨m, bRange⟩ := Submodule.basisOfPid bMat (LinearMap.range ψBar.toLinearMap)
    let e : (UniversalEnvelopingAlgebra R L ⧸ X) ≃ₗ[R] LinearMap.range ψBar.toLinearMap :=
      LinearEquiv.ofInjective ψBar.toLinearMap hψBar_inj
    have hQfin : Module.Finite R (UniversalEnvelopingAlgebra R L ⧸ X) :=
      Module.Finite.of_basis (bRange.map e.symm)
    have hiso : IsIsolatedSubmodule R (X.restrictScalars R) := by
      intro r hr u hru
      change Ψ u = 0
      have hsmul : r • Ψ u = 0 := by rw [← map_smul]; exact hru
      exact (smul_eq_zero.mp hsmul).resolve_left hr
    refine ⟨X, hX2, hiso, hQfin, fun x hx ↦ hΦ ?_⟩
    have hΨx : Ψ (UniversalEnvelopingAlgebra.ι R x) = 0 := hx
    rw [UniversalEnvelopingAlgebra.lift_ι_apply] at hΨx
    rwa [map_zero]
  · rintro ⟨X, hX2, hiso, hQfin, hinj⟩
    have : Module.IsTorsionFree R (UniversalEnvelopingAlgebra R L ⧸ X) :=
      isTorsionFree_quotient_of_isolated X hiso
    have : Module.Free R (UniversalEnvelopingAlgebra R L ⧸ X) :=
      Module.free_of_finite_type_torsion_free'
    have : StrongRankCondition R := commRing_strongRankCondition R
    exact ⟨Module.finrank R (UniversalEnvelopingAlgebra R L ⧸ X),
      hasFaithfulRepOfDegree_finrank_of_injective (quotientRegularRep R L X)
        ((quotientRegularRep_injective_iff R L X).mpr hinj)⟩

/-- Submodule-intersection form of `exists_hasFaithfulRepOfDegree_iff_isolated_ideal` for a free
`R`-Lie algebra `L`. -/
theorem exists_hasFaithfulRepOfDegree_iff_isolated_ideal_disjoint (R : Type u) (L : Type v)
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [LieRing L] [LieAlgebra R L]
    [Module.Free R L] :
    (∃ n, HasFaithfulRepOfDegree R L n) ↔
      ∃ (X : Ideal (UniversalEnvelopingAlgebra R L)) (_ : X.IsTwoSided),
        IsIsolatedSubmodule R (X.restrictScalars R) ∧
          Module.Finite R (UniversalEnvelopingAlgebra R L ⧸ X) ∧
          X.restrictScalars R ⊓
            LinearMap.range (UniversalEnvelopingAlgebra.ι R).toLinearMap = ⊥ := by
  rw [exists_hasFaithfulRepOfDegree_iff_isolated_ideal]
  refine exists_congr fun X ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [eq_bot_iff]
  constructor
  · rintro hinj u ⟨huX, x, rfl⟩
    rw [Submodule.mem_bot]
    change UniversalEnvelopingAlgebra.ι R x = 0
    rw [hinj x huX, map_zero]
  · intro hbot x hx
    apply envelopingIota_injective R L
    rw [map_zero]
    exact hbot ⟨hx, ⟨x, rfl⟩⟩

end EnvelopingAndRegular

/-! ### Fraction-field scalar extension for `nilradical` and `radical` -/

section FractionFieldBaseChange

private theorem one_tmul_smul_fractionRing {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (r : R) (x : M) :
    (1 : FractionRing R) ⊗ₜ[R] (r • x) =
      (algebraMap R (FractionRing R) r) • ((1 : FractionRing R) ⊗ₜ[R] x) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', IsScalarTower.algebraMap_smul]

/-- The canonical `R`-Lie algebra homomorphism `L →ₗ⁅R⁆ FractionRing R ⊗[R] L` (`x ↦ 1 ⊗ₜ[R] x`).
-/
def scalarExtLieHom (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] :
    L →ₗ⁅R⁆ FractionRing R ⊗[R] L where
  toFun x := (1 : FractionRing R) ⊗ₜ[R] x
  map_add' x y := TensorProduct.tmul_add 1 x y
  map_smul' r x := by
    change (1 : FractionRing R) ⊗ₜ[R] (r • x) = r • ((1 : FractionRing R) ⊗ₜ[R] x)
    rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul]
  map_lie' {x y} := by
    change (1 : FractionRing R) ⊗ₜ[R] ⁅x, y⁆ =
      ⁅(1 : FractionRing R) ⊗ₜ[R] x, (1 : FractionRing R) ⊗ₜ[R] y⁆
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]

/-- Unfolding lemma for `scalarExtLieHom`. -/
theorem scalarExtLieHom_def (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : L) :
    scalarExtLieHom R L x = (1 : FractionRing R) ⊗ₜ[R] x := by rfl

/-- Evaluation of `scalarExtLieHom` at `x : L`. -/
@[simp, grind =]
theorem scalarExtLieHom_apply (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : L) :
    scalarExtLieHom R L x = (1 : FractionRing R) ⊗ₜ[R] x := by rfl

/-- Over a commutative ring `R`, if `L` is torsion-free (in particular if `L` is free), the
canonical map `scalarExtLieHom R L : L →ₗ⁅R⁆ FractionRing R ⊗[R] L` is injective. -/
theorem scalarExtLieHom_injective (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] [Module.IsTorsionFree R L] :
    Function.Injective (scalarExtLieHom R L) := fun _ _ hxy ↦
  TauCeti.IsFractionRing.tmul_one_injective (R := R) (FractionRing R)
    (congrArg (TensorProduct.comm R (FractionRing R) L) hxy)

private theorem exists_nonzero_smul_eq_one_tmul {R : Type u} {M : Type v} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] (z : FractionRing R ⊗[R] M) :
    ∃ r : R, r ≠ 0 ∧ ∃ x : M,
      (algebraMap R (FractionRing R) r) • z = (1 : FractionRing R) ⊗ₜ[R] x := by
  induction z using TensorProduct.inductionOn with
  | tmul k m =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    have hb0 : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hbz : algebraMap R (FractionRing R) b ≠ 0 :=
      (map_ne_zero_iff (algebraMap R (FractionRing R))
        (IsFractionRing.injective R (FractionRing R))).mpr hb0
    refine ⟨b, hb0, a • m, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_div_cancel₀ _ hbz,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add z₁ z₂ ih₁ ih₂ =>
    obtain ⟨r₁, hr₁, x₁, hx₁⟩ := ih₁
    obtain ⟨r₂, hr₂, x₂, hx₂⟩ := ih₂
    refine ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, r₂ • x₁ + r₁ • x₂, ?_⟩
    rw [map_mul, smul_add, mul_comm (algebraMap R (FractionRing R) r₁), mul_smul, hx₁,
      mul_comm (algebraMap R (FractionRing R) r₂), mul_smul, hx₂, TensorProduct.tmul_add,
      ← one_tmul_smul_fractionRing, ← one_tmul_smul_fractionRing]

private def contractLieIdeal {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
    (J : LieIdeal (FractionRing R) (FractionRing R ⊗[R] L)) : LieIdeal R L where
  carrier := { x : L | (1 : FractionRing R) ⊗ₜ[R] x ∈ J }
  add_mem' {x y} hx hy := by
    change (1 : FractionRing R) ⊗ₜ[R] (x + y) ∈ J
    rw [TensorProduct.tmul_add]; exact J.add_mem hx hy
  zero_mem' := by
    change (1 : FractionRing R) ⊗ₜ[R] (0 : L) ∈ J
    rw [TensorProduct.tmul_zero]; exact J.zero_mem
  smul_mem' r {x} hx := by
    change (1 : FractionRing R) ⊗ₜ[R] (r • x) ∈ J
    rw [one_tmul_smul_fractionRing]; exact J.smul_mem (algebraMap R (FractionRing R) r) hx
  lie_mem {y x} hx := by
    change (1 : FractionRing R) ⊗ₜ[R] ⁅y, x⁆ ∈ J
    rw [← one_mul (1 : FractionRing R), ← LieAlgebra.ExtendScalars.bracket_tmul]
    exact J.lie_mem hx

@[simp]
private theorem mem_contractLieIdeal_iff {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (J : LieIdeal (FractionRing R) (FractionRing R ⊗[R] L)) (x : L) :
    x ∈ contractLieIdeal J ↔ (1 : FractionRing R) ⊗ₜ[R] x ∈ J := Iff.rfl

private theorem baseChange_contractLieIdeal {R : Type u} {L : Type v} [CommRing R] [IsDomain R]
    [LieRing L] [LieAlgebra R L]
    (J : LieIdeal (FractionRing R) (FractionRing R ⊗[R] L)) :
    (contractLieIdeal J).baseChange (FractionRing R) = J := by
  apply le_antisymm
  · rw [← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.coe_baseChange,
      Submodule.baseChange_le_iff_le_comap]
    exact fun _ hx ↦ hx
  · intro z hz
    obtain ⟨r, hr, x, hrz⟩ := exists_nonzero_smul_eq_one_tmul z
    have hrx : x ∈ contractLieIdeal J := by
      rw [mem_contractLieIdeal_iff, ← hrz]
      exact J.smul_mem (algebraMap R (FractionRing R) r) hz
    have hmem : (1 : FractionRing R) ⊗ₜ[R] x ∈
        (contractLieIdeal J).baseChange (FractionRing R) :=
      Submodule.tmul_mem_baseChange_of_mem 1 hrx
    have hrK : algebraMap R (FractionRing R) r ≠ 0 :=
      (map_ne_zero_iff (algebraMap R (FractionRing R))
        (IsFractionRing.injective R (FractionRing R))).mpr hr
    rw [show z = (algebraMap R (FractionRing R) r)⁻¹ • ((1 : FractionRing R) ⊗ₜ[R] x) by
      rw [← hrz, inv_smul_smul₀ hrK]]
    exact ((contractLieIdeal J).baseChange (FractionRing R)).smul_mem _ hmem

private def contractLieIdealHom {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
    (J : LieIdeal (FractionRing R) (FractionRing R ⊗[R] L)) :
    contractLieIdeal J →ₗ⁅ℤ⁆ J where
  toFun x := ⟨scalarExtLieHom R L x.1, x.2⟩
  map_add' x y := Subtype.ext (map_add (scalarExtLieHom R L) x.1 y.1)
  map_smul' n x := Subtype.ext (map_zsmul (scalarExtLieHom R L) n x.1)
  map_lie' {x y} := Subtype.ext ((scalarExtLieHom R L).map_lie x.1 y.1)

private theorem contractLieIdealHom_injective {R : Type u} {L : Type v} [CommRing R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L]
    (J : LieIdeal (FractionRing R) (FractionRing R ⊗[R] L)) :
    Function.Injective (contractLieIdealHom J) := fun _ _ hxy ↦
  Subtype.ext (scalarExtLieHom_injective R L (congrArg Subtype.val hxy))

/-- Over an integral domain `R`, if `L` is torsion-free (in particular if `L` is free), the
nilpotent radical of `L` commutes with base change to `FractionRing R`. -/
theorem baseChange_nilradical_fractionRing (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] :
    (TauCeti.LieAlgebra.nilradical R L).baseChange (FractionRing R) =
      TauCeti.LieAlgebra.nilradical (FractionRing R) (FractionRing R ⊗[R] L) := by
  apply le_antisymm (LieAlgebra.baseChange_nilradical_le R L (FractionRing R))
  rw [TauCeti.LieAlgebra.nilradical_le_iff]
  intro J hJ
  let _ : LieRing.IsNilpotent J := hJ
  have hnil : LieRing.IsNilpotent (contractLieIdeal J) :=
    (contractLieIdealHom_injective J).lieAlgebra_isNilpotent
  have hle : (contractLieIdeal J).toSubmodule ≤
      (TauCeti.LieAlgebra.nilradical R L).toSubmodule :=
    LieIdeal.le_nilradical R L (contractLieIdeal J) hnil
  rw [← baseChange_contractLieIdeal J, ← LieSubmodule.toSubmodule_le_toSubmodule,
    LieSubmodule.coe_baseChange, LieSubmodule.coe_baseChange]
  exact Submodule.baseChange_mono (FractionRing R) hle

/-- Membership in the nilpotent radical of a torsion-free Lie algebra over an integral domain is
preserved and reflected under `x ↦ (1 : FractionRing R) ⊗ₜ[R] x`. -/
theorem one_tmul_mem_nilradical_fractionRing_iff {R : Type u} {L : Type v} [CommRing R]
    [IsDomain R] [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] (x : L) :
    (1 : FractionRing R) ⊗ₜ[R] x ∈
        TauCeti.LieAlgebra.nilradical (FractionRing R) (FractionRing R ⊗[R] L) ↔
      x ∈ TauCeti.LieAlgebra.nilradical R L := by
  constructor
  · intro hx
    obtain ⟨J, hJ, hxJ⟩ := TauCeti.LieAlgebra.exists_isNilpotent_ideal_of_mem_nilradical hx
    let _ : LieRing.IsNilpotent J := hJ
    exact LieIdeal.le_nilradical R L (contractLieIdeal J)
      (contractLieIdealHom_injective J).lieAlgebra_isNilpotent hxJ
  · intro hx
    rw [← baseChange_nilradical_fractionRing R L]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hx

/-- Over an integral domain `R`, if `L` is torsion-free (in particular if `L` is free), the
solvable radical of `L` commutes with base change to `FractionRing R`. -/
theorem baseChange_radical_fractionRing (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] :
    (LieAlgebra.radical R L).baseChange (FractionRing R) =
      LieAlgebra.radical (FractionRing R) (FractionRing R ⊗[R] L) := by
  apply le_antisymm (LieAlgebra.baseChange_radical_le R L (FractionRing R))
  refine sSup_le fun J hJ ↦ ?_
  let _ : LieAlgebra.IsSolvable J := hJ
  have hle : contractLieIdeal J ≤ LieAlgebra.radical R L :=
    le_sSup (contractLieIdealHom_injective J).lieAlgebra_isSolvable
  rw [← baseChange_contractLieIdeal J, ← LieSubmodule.toSubmodule_le_toSubmodule,
    LieSubmodule.coe_baseChange, LieSubmodule.coe_baseChange]
  exact Submodule.baseChange_mono (FractionRing R) hle

private theorem exists_isSolvable_ideal_of_mem_radical {R : Type*} {L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] {x : L} (hx : x ∈ LieAlgebra.radical R L) :
    ∃ J : LieIdeal R L, LieAlgebra.IsSolvable J ∧ x ∈ J := by
  let S : Set (Submodule R L) :=
    { s | ∃ I : LieIdeal R L, LieAlgebra.IsSolvable I ∧ LieSubmodule.toSubmodule I = s }
  have hx' : x ∈ sSup S := hx
  have hdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩
    let _ : LieAlgebra.IsSolvable I := hI
    let _ : LieAlgebra.IsSolvable J := hJ
    exact ⟨LieSubmodule.toSubmodule (I + J), ⟨I + J, inferInstance, rfl⟩, sup_le_iff.mp le_rfl⟩
  have hne : S.Nonempty := ⟨_, ⊥, LieAlgebra.isSolvableBot R L, rfl⟩
  obtain ⟨_, ⟨J, hJ, rfl⟩, hxJ⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hx'
  exact ⟨J, hJ, hxJ⟩

/-- Membership in the solvable radical of a torsion-free Lie algebra over an integral domain is
preserved and reflected under `x ↦ (1 : FractionRing R) ⊗ₜ[R] x`. -/
theorem one_tmul_mem_radical_fractionRing_iff {R : Type u} {L : Type v} [CommRing R] [IsDomain R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] (x : L) :
    (1 : FractionRing R) ⊗ₜ[R] x ∈
        LieAlgebra.radical (FractionRing R) (FractionRing R ⊗[R] L) ↔
      x ∈ LieAlgebra.radical R L := by
  constructor
  · intro hx
    obtain ⟨J, hJ, hxJ⟩ := exists_isSolvable_ideal_of_mem_radical hx
    let _ : LieAlgebra.IsSolvable J := hJ
    have hle : contractLieIdeal J ≤ LieAlgebra.radical R L :=
      le_sSup (contractLieIdealHom_injective J).lieAlgebra_isSolvable
    exact hle hxJ
  · intro hx
    rw [← baseChange_radical_fractionRing R L]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hx

private theorem isIsolatedSubmodule_of_mem_fractionRing {R : Type u} {M : Type v} [CommRing R]
    [IsDomain R] [AddCommGroup M] [Module R M] (I : Submodule R M)
    (IK : Submodule (FractionRing R) (FractionRing R ⊗[R] M))
    (hmem : ∀ x : M, (1 : FractionRing R) ⊗ₜ[R] x ∈ IK ↔ x ∈ I) :
    IsIsolatedSubmodule R I := by
  intro r hr x hrx
  rw [← hmem] at hrx ⊢
  rw [one_tmul_smul_fractionRing] at hrx
  have hrK : algebraMap R (FractionRing R) r ≠ 0 :=
    (map_ne_zero_iff (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R))).mpr hr
  rw [show (1 : FractionRing R) ⊗ₜ[R] x =
      (algebraMap R (FractionRing R) r)⁻¹ •
        ((algebraMap R (FractionRing R) r) • ((1 : FractionRing R) ⊗ₜ[R] x)) from
    (inv_smul_smul₀ hrK _).symm]
  exact IK.smul_mem _ hrx

/-- The nilpotent radical of a torsion-free Lie algebra over an integral domain is an isolated
`R`-submodule. -/
theorem isIsolatedSubmodule_nilradical (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] :
    IsIsolatedSubmodule R (TauCeti.LieAlgebra.nilradical R L).toSubmodule :=
  isIsolatedSubmodule_of_mem_fractionRing (TauCeti.LieAlgebra.nilradical R L).toSubmodule
    (TauCeti.LieAlgebra.nilradical (FractionRing R) (FractionRing R ⊗[R] L)).toSubmodule
    one_tmul_mem_nilradical_fractionRing_iff

/-- The solvable radical of a torsion-free Lie algebra over an integral domain is an isolated
`R`-submodule. -/
theorem isIsolatedSubmodule_radical (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] :
    IsIsolatedSubmodule R (LieAlgebra.radical R L).toSubmodule :=
  isIsolatedSubmodule_of_mem_fractionRing (LieAlgebra.radical R L).toSubmodule
    (LieAlgebra.radical (FractionRing R) (FractionRing R ⊗[R] L)).toSubmodule
    one_tmul_mem_radical_fractionRing_iff

private theorem finrank_eq_finrank_baseChange_fractionRing {R : Type u} {M : Type v} [CommRing R]
    [IsDomain R] [AddCommGroup M] [Module R M] (I : Submodule R M) :
    Module.finrank R I =
      Module.finrank (FractionRing R) (I.baseChange (FractionRing R)) := by
  let f := I.subtype.baseChange (FractionRing R)
  have hf : Function.Injective f := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype
  have hrange : LinearMap.range f = I.baseChange (FractionRing R) := by
    rw [← LinearMap.baseChange_range, Submodule.range_subtype]
  let e : (FractionRing R ⊗[R] I) ≃ₗ[FractionRing R] (I.baseChange (FractionRing R)) :=
    (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hrange)
  rw [← e.finrank_eq, (TensorProduct.isBaseChange R I (FractionRing R)).finrank_eq]

/-- The `R`-rank of `L` equals the `FractionRing R`-dimension of `FractionRing R ⊗[R] L`. -/
theorem finrank_eq_finrank_fractionRing (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [AddCommGroup L] [Module R L] :
    Module.finrank R L = Module.finrank (FractionRing R) (FractionRing R ⊗[R] L) :=
  (TensorProduct.isBaseChange R L (FractionRing R)).finrank_eq.symm

/-- For a torsion-free Lie algebra `L` over an integral domain `R`, the `R`-rank of its nilpotent
radical equals the `FractionRing R`-dimension of the nilpotent radical of `FractionRing R ⊗[R] L`.
-/
theorem finrank_nilradical_eq_fractionRing (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] :
    Module.finrank R (TauCeti.LieAlgebra.nilradical R L) =
      Module.finrank (FractionRing R)
        (TauCeti.LieAlgebra.nilradical (FractionRing R) (FractionRing R ⊗[R] L)) := by
  rw [← baseChange_nilradical_fractionRing R L]
  exact finrank_eq_finrank_baseChange_fractionRing (TauCeti.LieAlgebra.nilradical R L).toSubmodule

/-- For a torsion-free Lie algebra `L` over an integral domain `R`, the `R`-rank of its solvable
radical equals the `FractionRing R`-dimension of the solvable radical of `FractionRing R ⊗[R] L`.
-/
theorem finrank_radical_eq_fractionRing (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] :
    Module.finrank R (LieAlgebra.radical R L) =
      Module.finrank (FractionRing R)
        (LieAlgebra.radical (FractionRing R) (FractionRing R ⊗[R] L)) := by
  rw [← baseChange_radical_fractionRing R L]
  exact finrank_eq_finrank_baseChange_fractionRing (LieAlgebra.radical R L).toSubmodule

end FractionFieldBaseChange

end Papers.arxiv_2310_09867
