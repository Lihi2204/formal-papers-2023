module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruiwen Dong, "Termination of linear loops under commutative updates", arXiv:2302.01003 (v2),
https://arxiv.org/abs/2302.01003v2. Original paper copyright (c) 2023 Ruiwen Dong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.RingTheory.Groebner.SubmoduleElimination
public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent
public import Papers.arxiv_2302_01003.Defs
public import Papers.arxiv_2302_01003.PolySemiring

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.EffectiveAlgebra.Basic
import PaperLib.ModelTheory.Algebra.IsRealClosed.BoxPositivity
import PaperLib.RingTheory.Groebner.ComputableElimination
import PaperLib.RingTheory.Groebner.RestrictedSubmoduleBasis
import PaperLib.RingTheory.MvPolynomial.PositiveLaurentPillar
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Computability.RE

/-!
# Positive Polynomial Membership in Submodules

This module formalizes Section 3 Proposition 4 and Section 6
(, Lemmas 6–9 and Proposition 10) of Ruiwen Dong, *Termination of linear loops
under commutative updates* (`arXiv:2302.01003v2`), reusing the canonical `PaperLib` carriers
`MvPolynomial.IsPosCoeff`, `AddMonoidAlgebra.IsPosLaurent`, `AddMonoidAlgebra.ExistPosOnBox`,
`MvPolynomial.restrictedSubmodule`, `MvPolynomial.computeRestrictedBasisLists`,
`FirstOrder.OrderedRing.computablePred_existPosOnBox_laurentSpanRealOfLists`, and the
Einsiedler–Mouat–Tuncel decidability pillar
`AddMonoidAlgebra.einsiedlerMouatTuncel_computablePred_exists_isPosLaurentTuple`.

All algebraic reductions (Lemmas 6–9), rational-witness extraction theorems, and the partial
recursive witness search `partFindPositivePolyTupleLists` use standard Lean axioms only. The total
computable decision and witness procedures (`computablePred_existsPosPolyTupleInLists`,
`exists_computable_decider_isPosPolyTuple`, `computablePred_existsNontrivialNonnegPolyTupleInLists`,
and `exists_computable_findPositivePolyTupleLists`) depend on the allowlisted external pillar
`AddMonoidAlgebra.einsiedlerMouatTuncel_computablePred_exists_isPosLaurentTuple`.

## Main declarations

* `extendFromSubset`, `restrictedSubmodule`, `IsPosPolyOn`,
  `exists_nontrivialNonnegPolyTuple_mem_iff_exists_nonempty_finset`:
  support-restricted submodules $\mathcal{M}_I$ and reduction to $(\mathbb{A}^{++})^I$.
* `LaurentPoly`, `IsNonnegLaurentPoly`, `IsPosLaurentPoly`, `IsPosLaurentPolyTuple`,
  `polyToLaurent`, `polyTupleToLaurent`, `polySpan`, `laurentSpan`,
  `exists_isPosPolyTuple_mem_polySpan_iff_exists_isPosLaurentPolyTuple_mem_laurentSpan`:
  Laurent embedding $\mathbb{A} \hookrightarrow \mathbb{B}$ and polynomial-to-Laurent reduction.
* `Papers.arxiv_2302_01003.evalLaurent`, `Papers.arxiv_2302_01003.ExistPosOnBox`,
  `Papers.arxiv_2302_01003.existPosOnBox_of_exists_isPosLaurentPolyTuple`,
  `Papers.arxiv_2302_01003.exists_mem_laurentSpan_eval_pos_iff_exists_real_comb`,
  `Papers.arxiv_2302_01003.existPosOnBox_laurentSpan_iff_firstOrderFormula`:
  Laurent evaluation on $\mathbb{R}_{>0}^k$, box positivity, and first-order characterization.
* `Papers.arxiv_2302_01003.exists_rat_polySpan_same_support_of_isNonnegPolyTuple`,
  `Papers.arxiv_2302_01003.exists_rat_isPosPolyTuple_mem_polySpan_iff`,
  `Papers.arxiv_2302_01003.exists_rat_isPosLaurentPolyTuple_mem_laurentSpan_iff`,
  `Papers.arxiv_2302_01003.exists_rat_isNontrivialNonnegPolyTuple_mem_polySpan_iff`:
  rational-coefficient positive witness existence.
* `Papers.arxiv_2302_01003.partFindPositivePolyTupleLists`,
  `Papers.arxiv_2302_01003.partrec_partFindPositivePolyTupleLists`,
  `Papers.arxiv_2302_01003.partFindPositivePolyTupleLists_dom_iff`,
  `Papers.arxiv_2302_01003.partFindPositivePolyTupleLists_mem_spec`:
  partial recursive witness search under standard Lean axioms.
* `Papers.arxiv_2302_01003.ExistsPosPolyTupleInLists`,
  `Papers.arxiv_2302_01003.computablePred_existsPosPolyTupleInLists`,
  `Papers.arxiv_2302_01003.exists_computable_decider_isPosPolyTuple`,
  `Papers.arxiv_2302_01003.ExistsNontrivialNonnegPolyTupleInLists`,
  `Papers.arxiv_2302_01003.computablePred_existsNontrivialNonnegPolyTupleInLists`,
  `Papers.arxiv_2302_01003.exists_computable_findPositivePolyTupleLists`:
  computable decidability and witness extraction.

## Source correspondence

Read against `main.tex` (`arXiv:2302.01003v2`):
* Section 3, Proposition 4 (, lines 328–331 & 663–667):
  `exists_rat_isNontrivialNonnegPolyTuple_mem_polySpan_iff`, `partFindPositivePolyTupleLists`,
  `partrec_partFindPositivePolyTupleLists`, `partFindPositivePolyTupleLists_dom_iff`,
  `partFindPositivePolyTupleLists_mem_spec`, `ExistsNontrivialNonnegPolyTupleInLists`,
  `computablePred_existsNontrivialNonnegPolyTupleInLists`,
  `exists_computable_findPositivePolyTupleLists`.
* Section 6, Lemma 6 (, lines 561–575):
  `extendFromSubset`, `restrictedSubmodule`, `IsPosPolyOn`,
  `exists_nontrivialNonnegPolyTuple_mem_iff_exists_nonempty_finset`.
* Section 6, Lemma 7 (, lines 580–595):
  `LaurentPoly`, `IsNonnegLaurentPoly`, `IsPosLaurentPoly`, `IsPosLaurentPolyTuple`,
  `polyToLaurent`, `polyTupleToLaurent`, `polySpan`, `laurentSpan`,
  `exists_isPosPolyTuple_mem_polySpan_iff_exists_isPosLaurentPolyTuple_mem_laurentSpan`.
* Section 6, Lemma 8 (, lines 600–616):
  `ExistPosOnBox`, `existPosOnBox_of_exists_isPosLaurentPolyTuple`,
  `exists_rat_isPosLaurentPolyTuple_mem_laurentSpan_iff`.
* Section 6, Lemma 9 (, lines 626–643):
  `exists_mem_laurentSpan_eval_pos_iff_exists_real_comb`.
* Section 6, Proposition 10 (, lines 645–659):
  `existPosOnBox_laurentSpan_iff_firstOrderFormula`, `exists_rat_isPosPolyTuple_mem_polySpan_iff`,
  `ExistsPosPolyTupleInLists`, `computablePred_existsPosPolyTupleInLists`,
  `exists_computable_decider_isPosPolyTuple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_01003

open BigOperators

/-! ### Section 1: Support-Restricted Submodule $\mathcal{M}_I$ and Lemma 6 -/

/-- The $\mathbb{A}$-linear extension map $\mathbb{A}^I \to \mathbb{A}^n$ sending
$(f_i)_{i \in I}$ to $\sum_{i \in I} f_i \boldsymbol{e}_i$ by extending with $0$ outside $I$. -/
noncomputable def extendFromSubset {k n : ℕ} {R : Type*} [CommSemiring R] (I : Finset (Fin n)) :
    (I → MvPolynomial (Fin k) R) →ₗ[MvPolynomial (Fin k) R] (Fin n → MvPolynomial (Fin k) R) where
  toFun f j := if hj : j ∈ I then f ⟨j, hj⟩ else 0
  map_add' f g := by funext j; by_cases hj : j ∈ I <;> simp [hj]
  map_smul' c f := by funext j; by_cases hj : j ∈ I <;> simp [hj]

theorem extendFromSubset_def {k n : ℕ} {R : Type*} [CommSemiring R]
    (I : Finset (Fin n)) (f : I → MvPolynomial (Fin k) R) :
    extendFromSubset I f = fun j ↦ if hj : j ∈ I then f ⟨j, hj⟩ else 0 := by rfl

@[simp, grind =]
theorem extendFromSubset_apply {k n : ℕ} {R : Type*} [CommSemiring R]
    (I : Finset (Fin n)) (f : I → MvPolynomial (Fin k) R) (j : Fin n) :
    extendFromSubset I f j = if hj : j ∈ I then f ⟨j, hj⟩ else 0 := by rfl

theorem extendFromSubset_apply_of_mem {k n : ℕ} {R : Type*} [CommSemiring R]
    (I : Finset (Fin n)) (f : I → MvPolynomial (Fin k) R) {j : Fin n} (hj : j ∈ I) :
    extendFromSubset I f j = f ⟨j, hj⟩ := by simp [hj]

theorem extendFromSubset_apply_of_notMem {k n : ℕ} {R : Type*} [CommSemiring R]
    (I : Finset (Fin n)) (f : I → MvPolynomial (Fin k) R) {j : Fin n} (hj : j ∉ I) :
    extendFromSubset I f j = 0 := by simp [hj]

/-- The extension map `extendFromSubset I f` equals $\sum_{i \in I} f_i \boldsymbol{e}_i$. -/
theorem extendFromSubset_eq_sum {k n : ℕ} {R : Type*} [CommSemiring R]
    (I : Finset (Fin n)) (f : I → MvPolynomial (Fin k) R) :
    extendFromSubset I f = ∑ i : I, f i • Pi.single (i : Fin n) 1 := by
  funext j
  rw [Finset.sum_apply]
  by_cases hj : j ∈ I
  · rw [extendFromSubset_apply_of_mem I f hj, Finset.sum_eq_single (⟨j, hj⟩ : I)]
    · simp
    · rintro ⟨i, hi⟩ _ hij; simp [Pi.single_eq_of_ne' (fun h ↦ hij (Subtype.ext h))]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · rw [extendFromSubset_apply_of_notMem I f hj, Finset.sum_eq_zero]
    rintro ⟨i, hi⟩ _
    have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [Pi.single_eq_of_ne' hne]

/-- Equivalence partitioning `Fin n` into the complement `{j // j ∉ I}` and the subset `I`. -/
def subsetPartitionEquiv {n : ℕ} (I : Finset (Fin n)) :
    Fin n ≃ {j : Fin n // j ∉ I} ⊕ I where
  toFun j := if hj : j ∈ I then Sum.inr ⟨j, hj⟩ else Sum.inl ⟨j, hj⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv j := by by_cases hj : j ∈ I <;> simp [hj]
  right_inv x := by cases x with | inl j => simp [j.2] | inr j => simp [j.2]

theorem subsetPartitionEquiv_apply {n : ℕ} (I : Finset (Fin n)) (j : Fin n) :
    subsetPartitionEquiv I j = if hj : j ∈ I then Sum.inr ⟨j, hj⟩ else Sum.inl ⟨j, hj⟩ := by rfl

/-- `extendFromSubset I` coincides with `MvPolynomial.extendByEquiv (subsetPartitionEquiv I)`. -/
theorem extendFromSubset_eq_extendByEquiv {k n : ℕ} {R : Type*} [CommSemiring R]
    (I : Finset (Fin n)) (f : I → MvPolynomial (Fin k) R) :
    extendFromSubset I f = MvPolynomial.extendByEquiv (subsetPartitionEquiv I) f := by
  funext j
  rw [MvPolynomial.extendByEquiv_apply, subsetPartitionEquiv_apply, extendFromSubset_apply]
  by_cases hj : j ∈ I <;> simp [hj]

/-- The support-restricted submodule
$\mathcal{M}_I = \{(f_i)_{i \in I} \mid \sum_{i \in I} f_i \boldsymbol{e}_i \in \mathcal{M}\}$. -/
noncomputable def restrictedSubmodule {k n : ℕ} {R : Type*} [CommSemiring R]
    (M : Submodule (MvPolynomial (Fin k) R) (Fin n → MvPolynomial (Fin k) R))
    (I : Finset (Fin n)) :
    Submodule (MvPolynomial (Fin k) R) (I → MvPolynomial (Fin k) R) :=
  M.comap (extendFromSubset I)

theorem restrictedSubmodule_def {k n : ℕ} {R : Type*} [CommSemiring R]
    (M : Submodule (MvPolynomial (Fin k) R) (Fin n → MvPolynomial (Fin k) R))
    (I : Finset (Fin n)) :
    restrictedSubmodule M I = M.comap (extendFromSubset I) := by rfl

@[simp, grind =]
theorem mem_restrictedSubmodule {k n : ℕ} {R : Type*} [CommSemiring R]
    {M : Submodule (MvPolynomial (Fin k) R) (Fin n → MvPolynomial (Fin k) R)}
    {I : Finset (Fin n)} {f : I → MvPolynomial (Fin k) R} :
    f ∈ restrictedSubmodule M I ↔ extendFromSubset I f ∈ M := Iff.rfl

/-- `restrictedSubmodule M I` equals `MvPolynomial.restrictedSubmodule (subsetPartitionEquiv I) M`.
-/
theorem restrictedSubmodule_eq_mvPolynomial_restrictedSubmodule {k n : ℕ} {R : Type*}
    [CommSemiring R]
    (M : Submodule (MvPolynomial (Fin k) R) (Fin n → MvPolynomial (Fin k) R))
    (I : Finset (Fin n)) :
    restrictedSubmodule M I = MvPolynomial.restrictedSubmodule (subsetPartitionEquiv I) M := by
  ext f
  rw [mem_restrictedSubmodule, MvPolynomial.mem_restrictedSubmodule_iff,
    extendFromSubset_eq_extendByEquiv]

/-- An $I$-indexed family of polynomials lies in $(\mathbb{A}^{++})^I$ if each component lies in
$\mathbb{A}^{++}$. -/
def IsPosPolyOn {k n : ℕ} (I : Finset (Fin n)) (f : I → MvPolynomial (Fin k) ℝ) : Prop :=
  ∀ i : I, IsPosPoly (f i)

theorem isPosPolyOn_def {k n : ℕ} (I : Finset (Fin n)) (f : I → MvPolynomial (Fin k) ℝ) :
    IsPosPolyOn I f ↔ ∀ i : I, IsPosPoly (f i) := Iff.rfl

/-- An $\mathbb{A}$-submodule $\mathcal{M} \le \mathbb{A}^n$ contains an element of
$(\mathbb{A}^+)^n \setminus \{0^n\}$ if and only if there exists a non-empty subset
$I \subseteq \{1, \dots, n\}$ such that $\mathcal{M}_I \cap (\mathbb{A}^{++})^I \ne \emptyset$. -/
theorem exists_nontrivialNonnegPolyTuple_mem_iff_exists_nonempty_finset {k n : ℕ}
    (M : Submodule (MvPolynomial (Fin k) ℝ) (Fin n → MvPolynomial (Fin k) ℝ)) :
    (∃ f ∈ M, IsNontrivialNonnegPolyTuple f) ↔
      ∃ I : Finset (Fin n), I.Nonempty ∧ ∃ f ∈ restrictedSubmodule M I, IsPosPolyOn I f := by
  classical
  constructor
  · rintro ⟨f, hfM, hf⟩
    rw [isNontrivialNonnegPolyTuple_iff_exists_isPosPoly] at hf
    obtain ⟨hf_nn, i₀, hi₀⟩ := hf
    let I : Finset (Fin n) := Finset.univ.filter (fun i ↦ f i ≠ 0)
    refine ⟨I, ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.ne_zero⟩⟩, fun i ↦ f i, ?_,
      fun ⟨i, hi⟩ ↦ ⟨hf_nn.apply i, (Finset.mem_filter.mp hi).2⟩⟩
    rw [mem_restrictedSubmodule]
    have hext : extendFromSubset I (fun i : I ↦ f i) = f := by
      funext j
      by_cases hj : j ∈ I
      · simp [hj]
      · rw [extendFromSubset_apply_of_notMem I _ hj]
        exact (not_ne_iff.mp fun hne ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)).symm
    exact hext.symm ▸ hfM
  · rintro ⟨I, ⟨i₀, hi₀⟩, f, hfM, hf⟩
    refine ⟨extendFromSubset I f, hfM, ?_⟩
    rw [isNontrivialNonnegPolyTuple_iff_exists_isPosPoly, isNonnegPolyTuple_def]
    refine ⟨fun j ↦ ?_, i₀, by rw [extendFromSubset_apply_of_mem I f hi₀]; exact hf ⟨i₀, hi₀⟩⟩
    by_cases hj : j ∈ I
    · rw [extendFromSubset_apply_of_mem I f hj]; exact (hf ⟨j, hj⟩).isNonnegPoly
    · rw [extendFromSubset_apply_of_notMem I f hj]; exact IsNonnegPoly.zero

/-! ### Section 2: Laurent Polynomial Ring $\mathbb{B}$, $\mathbb{B}^+$, $\mathbb{B}^{++}$ -/

/-- The Laurent polynomial ring $\mathbb{B} = R[X_1^{\pm 1}, \dots, X_k^{\pm 1}]$. -/
abbrev LaurentPoly (k : ℕ) (R : Type*) [CommSemiring R] := AddMonoidAlgebra R (Fin k →₀ ℤ)

/-- Non-negative Laurent polynomials $\mathbb{B}^+$. -/
abbrev IsNonnegLaurentPoly {k : ℕ} (f : LaurentPoly k ℝ) : Prop :=
  AddMonoidAlgebra.IsNonnegLaurent f

theorem isNonnegLaurentPoly_def {k : ℕ} (f : LaurentPoly k ℝ) :
    IsNonnegLaurentPoly f ↔ ∀ m : Fin k →₀ ℤ, 0 ≤ f.coeff m := Iff.rfl

/-- Positive Laurent polynomials $\mathbb{B}^{++} = \mathbb{B}^+ \setminus \{0\}$. -/
abbrev IsPosLaurentPoly {k : ℕ} (f : LaurentPoly k ℝ) : Prop :=
  AddMonoidAlgebra.IsPosLaurent f

theorem isPosLaurentPoly_def {k : ℕ} (f : LaurentPoly k ℝ) :
    IsPosLaurentPoly f ↔ IsNonnegLaurentPoly f ∧ f ≠ 0 := Iff.rfl

theorem IsPosLaurentPoly.isNonnegLaurentPoly {k : ℕ} {f : LaurentPoly k ℝ}
    (hf : IsPosLaurentPoly f) : IsNonnegLaurentPoly f := hf.1

theorem IsPosLaurentPoly.ne_zero {k : ℕ} {f : LaurentPoly k ℝ} (hf : IsPosLaurentPoly f) :
    f ≠ 0 := hf.2

/-- Positive Laurent polynomial tuples $(\mathbb{B}^{++})^n$. -/
abbrev IsPosLaurentPolyTuple {k n : ℕ} (f : Fin n → LaurentPoly k ℝ) : Prop :=
  AddMonoidAlgebra.IsPosLaurentTuple f

theorem isPosLaurentPolyTuple_def {k n : ℕ} (f : Fin n → LaurentPoly k ℝ) :
    IsPosLaurentPolyTuple f ↔ ∀ i : Fin n, IsPosLaurentPoly (f i) := Iff.rfl

/-- Canonical embedding $\mathbb{A} = R[X_1, \dots, X_k] \hookrightarrow \mathbb{B}$. -/
noncomputable abbrev polyToLaurent {k : ℕ} {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin k) R →+* LaurentPoly k R :=
  MvPolynomial.toLaurentHom

theorem polyToLaurent_def {k : ℕ} {R : Type*} [CommSemiring R] :
    (@polyToLaurent k R _ : MvPolynomial (Fin k) R →+* LaurentPoly k R) =
      AddMonoidAlgebra.mapDomainRingHom R
        (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)) := by rfl

/-- Embed an $n$-tuple of polynomials in $\mathbb{A}^n$ into $\mathbb{B}^n$. -/
noncomputable def polyTupleToLaurent {k n : ℕ} {R : Type*} [CommSemiring R]
    (f : Fin n → MvPolynomial (Fin k) R) : Fin n → LaurentPoly k R :=
  fun i ↦ polyToLaurent (f i)

theorem polyTupleToLaurent_def {k n : ℕ} {R : Type*} [CommSemiring R]
    (f : Fin n → MvPolynomial (Fin k) R) :
    polyTupleToLaurent f = fun i ↦ polyToLaurent (f i) := by rfl

@[simp, grind =]
theorem polyTupleToLaurent_apply {k n : ℕ} {R : Type*} [CommSemiring R]
    (f : Fin n → MvPolynomial (Fin k) R) (i : Fin n) :
    polyTupleToLaurent f i = polyToLaurent (f i) := by rfl

theorem polyToLaurent_injective {k : ℕ} {R : Type*} [CommSemiring R] :
    Function.Injective (@polyToLaurent k R _) :=
  MvPolynomial.toLaurentHom_injective

theorem polyToLaurent_eq_zero {k : ℕ} {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin k) R} : polyToLaurent f = 0 ↔ f = 0 :=
  MvPolynomial.toLaurentHom_eq_zero

theorem polyToLaurent_monomial {k : ℕ} {R : Type*} [CommSemiring R]
    (m : Fin k →₀ ℕ) (r : R) :
    polyToLaurent (MvPolynomial.monomial m r) =
      AddMonoidAlgebra.single (m.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) r :=
  MvPolynomial.toLaurentHom_monomial m r

theorem isNonnegLaurentPoly_polyToLaurent_iff {k : ℕ} {f : MvPolynomial (Fin k) ℝ} :
    IsNonnegLaurentPoly (polyToLaurent f) ↔ IsNonnegPoly f :=
  AddMonoidAlgebra.isNonnegLaurent_toLaurentHom_iff

theorem isPosLaurentPoly_polyToLaurent_iff {k : ℕ} {f : MvPolynomial (Fin k) ℝ} :
    IsPosLaurentPoly (polyToLaurent f) ↔ IsPosPoly f :=
  AddMonoidAlgebra.isPosLaurent_toLaurentHom_iff

@[simp]
theorem isPosLaurentPolyTuple_polyTupleToLaurent_iff {k n : ℕ}
    {f : Fin n → MvPolynomial (Fin k) ℝ} :
    IsPosLaurentPolyTuple (polyTupleToLaurent f) ↔ IsPosPolyTuple f := by
  rw [polyTupleToLaurent_def]
  exact AddMonoidAlgebra.isPosLaurentTuple_comp_toLaurentHom_iff

/-- Cast a rational Laurent polynomial to a real Laurent polynomial. -/
noncomputable def ratToRealLaurent {k : ℕ} : LaurentPoly k ℚ →+* LaurentPoly k ℝ :=
  AddMonoidAlgebra.mapRingHom (Fin k →₀ ℤ) (algebraMap ℚ ℝ)

theorem ratToRealLaurent_def {k : ℕ} :
    (@ratToRealLaurent k : LaurentPoly k ℚ →+* LaurentPoly k ℝ) =
      AddMonoidAlgebra.mapRingHom (Fin k →₀ ℤ) (algebraMap ℚ ℝ) := by rfl

@[simp]
theorem ratToRealLaurent_polyToLaurent {k : ℕ} (g : MvPolynomial (Fin k) ℚ) :
    ratToRealLaurent (polyToLaurent g) = polyToLaurent (ratToRealPoly g) := by
  rw [ratToRealLaurent_def, ratToRealPoly_def]
  exact MvPolynomial.mapRingHom_toLaurentHom (algebraMap ℚ ℝ) g

/-- Cast an $n$-tuple of rational Laurent polynomials to a real Laurent polynomial tuple. -/
noncomputable def ratToRealLaurentTuple {k n : ℕ}
    (f : Fin n → LaurentPoly k ℚ) : Fin n → LaurentPoly k ℝ :=
  fun i ↦ ratToRealLaurent (f i)

theorem ratToRealLaurentTuple_def {k n : ℕ} (f : Fin n → LaurentPoly k ℚ) :
    ratToRealLaurentTuple f = fun i ↦ ratToRealLaurent (f i) := by rfl

@[simp, grind =]
theorem ratToRealLaurentTuple_apply {k n : ℕ} (f : Fin n → LaurentPoly k ℚ) (i : Fin n) :
    ratToRealLaurentTuple f i = ratToRealLaurent (f i) := by rfl

@[simp]
theorem ratToRealLaurentTuple_polyTupleToLaurent {k n : ℕ} (g : Fin n → MvPolynomial (Fin k) ℚ) :
    ratToRealLaurentTuple (polyTupleToLaurent g) = polyTupleToLaurent (ratToRealPolyTuple g) := by
  funext i; simp

/-- The $\mathbb{A}$-submodule $\boldsymbol{g}_1 \mathbb{A} + \dots + \boldsymbol{g}_m \mathbb{A}$.
-/
noncomputable def polySpan {k m n : ℕ} {R : Type*} [CommSemiring R]
    (g : Fin m → Fin n → MvPolynomial (Fin k) R) :
    Submodule (MvPolynomial (Fin k) R) (Fin n → MvPolynomial (Fin k) R) :=
  Submodule.span (MvPolynomial (Fin k) R) (Set.range g)

theorem polySpan_def {k m n : ℕ} {R : Type*} [CommSemiring R]
    (g : Fin m → Fin n → MvPolynomial (Fin k) R) :
    polySpan g = Submodule.span (MvPolynomial (Fin k) R) (Set.range g) := by rfl

theorem polySpan_eq_polySpanOfList {k m n : ℕ} {R : Type*} [CommSemiring R]
    (g : Fin m → Fin n → MvPolynomial (Fin k) R) :
    polySpan g = MvPolynomial.polySpanOfList (List.ofFn g) := by
  rw [polySpan_def, MvPolynomial.polySpanOfList_def]
  congr 1; ext u; simp [Set.mem_range, List.mem_ofFn]

/-- The $\mathbb{B}$-submodule $\boldsymbol{g}_1 \mathbb{B} + \dots + \boldsymbol{g}_m \mathbb{B}$.
-/
noncomputable def laurentSpan {k m n : ℕ} {R : Type*} [CommSemiring R]
    (g : Fin m → Fin n → MvPolynomial (Fin k) R) :
    Submodule (LaurentPoly k R) (Fin n → LaurentPoly k R) :=
  Submodule.span (LaurentPoly k R) (Set.range (fun j ↦ polyTupleToLaurent (g j)))

theorem laurentSpan_def {k m n : ℕ} {R : Type*} [CommSemiring R]
    (g : Fin m → Fin n → MvPolynomial (Fin k) R) :
    laurentSpan g =
      Submodule.span (LaurentPoly k R) (Set.range (fun j ↦ polyTupleToLaurent (g j))) := by rfl

theorem laurentSpan_eq_laurentSpanOfList {k m n : ℕ} {R : Type*} [CommSemiring R]
    (g : Fin m → Fin n → MvPolynomial (Fin k) R) :
    laurentSpan g = AddMonoidAlgebra.laurentSpanOfList (List.ofFn g) := by
  rw [laurentSpan_def, AddMonoidAlgebra.laurentSpanOfList_def]
  congr 1; ext u
  simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_map, List.mem_ofFn]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨g j, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hu⟩ ↦ ⟨j, hu⟩⟩

theorem mem_polySpan_iff_exists_sum {k m n : ℕ} {R : Type*} [CommSemiring R]
    (g : Fin m → Fin n → MvPolynomial (Fin k) R) (f : Fin n → MvPolynomial (Fin k) R) :
    f ∈ polySpan g ↔ ∃ h : Fin m → MvPolynomial (Fin k) R, ∑ j : Fin m, h j • g j = f :=
  Submodule.mem_span_range_iff_exists_fun _

theorem mem_laurentSpan_iff_exists_sum {k m n : ℕ} {R : Type*} [CommSemiring R]
    (g : Fin m → Fin n → MvPolynomial (Fin k) R) (f : Fin n → LaurentPoly k R) :
    f ∈ laurentSpan g ↔
      ∃ h : Fin m → LaurentPoly k R, ∑ j : Fin m, h j • polyTupleToLaurent (g j) = f :=
  Submodule.mem_span_range_iff_exists_fun _

theorem polyTupleToLaurent_mem_laurentSpan {k m n : ℕ} {R : Type*} [CommSemiring R]
    {g : Fin m → Fin n → MvPolynomial (Fin k) R} {f : Fin n → MvPolynomial (Fin k) R}
    (hf : f ∈ polySpan g) : polyTupleToLaurent f ∈ laurentSpan g := by
  rw [mem_polySpan_iff_exists_sum] at hf; obtain ⟨h, rfl⟩ := hf
  rw [mem_laurentSpan_iff_exists_sum]
  exact ⟨fun j ↦ polyToLaurent (h j), funext fun i ↦ by simp [Finset.sum_apply]⟩

theorem ratToRealPolyTuple_mem_polySpan {k m n : ℕ}
    {g : Fin m → Fin n → MvPolynomial (Fin k) ℚ} {f : Fin n → MvPolynomial (Fin k) ℚ}
    (hf : f ∈ polySpan g) :
    ratToRealPolyTuple f ∈ polySpan (fun j ↦ ratToRealPolyTuple (g j)) := by
  rw [mem_polySpan_iff_exists_sum] at hf ⊢; obtain ⟨h, rfl⟩ := hf
  exact ⟨fun j ↦ ratToRealPoly (h j), funext fun i ↦ by simp [Finset.sum_apply]⟩

theorem ratToRealLaurentTuple_mem_laurentSpan {k m n : ℕ}
    {g : Fin m → Fin n → MvPolynomial (Fin k) ℚ} {f : Fin n → LaurentPoly k ℚ}
    (hf : f ∈ laurentSpan g) :
    ratToRealLaurentTuple f ∈ laurentSpan (fun j ↦ ratToRealPolyTuple (g j)) := by
  rw [mem_laurentSpan_iff_exists_sum] at hf ⊢; obtain ⟨h, rfl⟩ := hf
  exact ⟨fun j ↦ ratToRealLaurent (h j),
    funext fun i ↦ by simp [Finset.sum_apply, ← ratToRealLaurent_polyToLaurent]⟩

/-- For finitely generated $\mathcal{M} \le \mathbb{A}^n$ and $\mathcal{M}_{\mathbb{B}} \le
\mathbb{B}^n$, $\mathcal{M} \cap (\mathbb{A}^{++})^n \ne \emptyset$ if and only if
$\mathcal{M}_{\mathbb{B}} \cap (\mathbb{B}^{++})^n \ne \emptyset$. -/
theorem exists_isPosPolyTuple_mem_polySpan_iff_exists_isPosLaurentPolyTuple_mem_laurentSpan
    {k m n : ℕ} (g : Fin m → Fin n → MvPolynomial (Fin k) ℝ) :
    (∃ f ∈ polySpan g, IsPosPolyTuple f) ↔ (∃ f ∈ laurentSpan g, IsPosLaurentPolyTuple f) := by
  rw [polySpan_eq_polySpanOfList, laurentSpan_eq_laurentSpanOfList]
  exact AddMonoidAlgebra.exists_isPosCoeffTuple_mem_polySpan_iff_laurentSpan (List.ofFn g)

/-! ### Section 3: Laurent Evaluation, `ExistPos`, and Lemmas 8–9 -/

/-- Evaluate a real Laurent polynomial at $a \in \mathbb{R}^k$. -/
noncomputable abbrev evalLaurent {k : ℕ} (a : Fin k → ℝ) (f : LaurentPoly k ℝ) : ℝ :=
  AddMonoidAlgebra.evalLaurent a f

theorem evalLaurent_def {k : ℕ} (a : Fin k → ℝ) (f : LaurentPoly k ℝ) :
    evalLaurent a f = f.coeff.sum (fun m r ↦ r * ∏ j : Fin k, a j ^ (m j)) := by rfl

theorem evalLaurent_mul {k : ℕ} {a : Fin k → ℝ} (ha : ∀ j, a j ≠ 0) (f g : LaurentPoly k ℝ) :
    evalLaurent a (f * g) = evalLaurent a f * evalLaurent a g :=
  AddMonoidAlgebra.evalLaurent_mul ha f g

theorem evalLaurent_pos_of_isPosLaurentPoly {k : ℕ} {a : Fin k → ℝ} (ha : ∀ j, 0 < a j)
    {f : LaurentPoly k ℝ} (hf : IsPosLaurentPoly f) : 0 < evalLaurent a f :=
  AddMonoidAlgebra.evalLaurent_pos_of_isPosLaurent ha hf

/-- The problem **ExistPos** on the box $[p, q]^k \subset \mathbb{R}^k$. -/
abbrev ExistPosOnBox {k n : ℕ}
    (M_B : Submodule (LaurentPoly k ℝ) (Fin n → LaurentPoly k ℝ)) (p q : ℝ) : Prop :=
  AddMonoidAlgebra.ExistPosOnBox M_B p q

theorem existPosOnBox_def {k n : ℕ}
    (M_B : Submodule (LaurentPoly k ℝ) (Fin n → LaurentPoly k ℝ)) (p q : ℝ) :
    ExistPosOnBox M_B p q ↔
      ∀ a : Fin k → ℝ, (∀ j, a j ∈ Set.Icc p q) →
        ∃ f ∈ M_B, ∀ i : Fin n, 0 < evalLaurent a (f i) := Iff.rfl

/-- If $\mathcal{M}_{\mathbb{B}} \cap (\mathbb{B}^{++})^n \ne \emptyset$, then `ExistPosOnBox`
holds on every box $[p, q]^k$ with $p > 0$. -/
theorem existPosOnBox_of_exists_isPosLaurentPolyTuple {k n : ℕ}
    {M_B : Submodule (LaurentPoly k ℝ) (Fin n → LaurentPoly k ℝ)}
    (hM : ∃ f ∈ M_B, IsPosLaurentPolyTuple f) {p q : ℝ} (hp : 0 < p) :
    ExistPosOnBox M_B p q :=
  AddMonoidAlgebra.existPosOnBox_of_exists_isPosLaurentTuple hM hp

/-- For $a \in \mathbb{R}_{>0}^k$, there exists $f \in \mathcal{M}_{\mathbb{B}}$ with
$f(a) \in \mathbb{R}_{>0}^n$ if and only if there exist $r \in \mathbb{R}^m$ such that
$\sum_{j=1}^m r_j \boldsymbol{g}_j(a) \in \mathbb{R}_{>0}^n$. -/
theorem exists_mem_laurentSpan_eval_pos_iff_exists_real_comb {k m n : ℕ} {a : Fin k → ℝ}
    (ha : ∀ j, 0 < a j) (g : Fin m → Fin n → MvPolynomial (Fin k) ℝ) :
    (∃ f ∈ laurentSpan g, ∀ i : Fin n, 0 < evalLaurent a (f i)) ↔
      (∃ r : Fin m → ℝ, ∀ i : Fin n,
        0 < ∑ j : Fin m, r j * evalLaurent a (polyToLaurent (g j i))) := by
  have ha_ne : ∀ j, a j ≠ 0 := fun j ↦ ne_of_gt (ha j)
  constructor
  · rintro ⟨f, hfM, hf⟩
    rw [mem_laurentSpan_iff_exists_sum] at hfM; obtain ⟨h, rfl⟩ := hfM
    refine ⟨fun j ↦ evalLaurent a (h j), fun i ↦ ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, polyTupleToLaurent_apply,
      AddMonoidAlgebra.evalLaurent_finset_sum, evalLaurent_mul ha_ne] using hf i
  · rintro ⟨r, hr⟩
    let h : Fin m → LaurentPoly k ℝ := fun j ↦ AddMonoidAlgebra.single 0 (r j)
    refine ⟨∑ j : Fin m, h j • polyTupleToLaurent (g j),
      (mem_laurentSpan_iff_exists_sum g _).mpr ⟨h, rfl⟩, fun i ↦ ?_⟩
    simpa only [h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, polyTupleToLaurent_apply,
      AddMonoidAlgebra.evalLaurent_finset_sum, evalLaurent_mul ha_ne,
      AddMonoidAlgebra.evalLaurent_single, Finsupp.zero_apply, zpow_zero, Finset.prod_const_one,
      mul_one] using hr i

/-- For $p > 0$, `ExistPosOnBox (laurentSpan g) p q` is equivalent to the first-order real
formula $\forall a \in [p, q]^k, \exists r \in \mathbb{R}^m, \sum_{j=1}^m r_j \boldsymbol{g}_j(a)
\in \mathbb{R}_{>0}^n$. -/
theorem existPosOnBox_laurentSpan_iff_firstOrderFormula {k m n : ℕ}
    (g : Fin m → Fin n → MvPolynomial (Fin k) ℝ) {p q : ℝ} (hp : 0 < p) :
    ExistPosOnBox (laurentSpan g) p q ↔
      ∀ a : Fin k → ℝ, (∀ l, a l ∈ Set.Icc p q) →
        ∃ r : Fin m → ℝ, ∀ i : Fin n,
          0 < ∑ j : Fin m, r j * evalLaurent a (polyToLaurent (g j i)) := by
  rw [existPosOnBox_def]
  exact forall_congr' fun a ↦ imp_congr_right fun ha ↦
    exists_mem_laurentSpan_eval_pos_iff_exists_real_comb
      (fun l ↦ lt_of_lt_of_le hp (ha l).1) g

/-! ### Section 4: Rational-Coefficient Positive Witnesses (Standard Lean Axioms) -/

private theorem exists_rat_vec_pos_sum {p : ℕ} {ι : Type*} (s : Finset ι)
    (v : Fin p → ℝ) (c : ι → Fin p → ℝ)
    (hv : ∀ i ∈ s, 0 < ∑ r : Fin p, c i r * v r) :
    ∃ q : Fin p → ℚ, ∀ i ∈ s, 0 < ∑ r : Fin p, c i r * (q r : ℝ) := by
  by_cases hs : s.Nonempty
  · let S : ι → ℝ := fun i ↦ ∑ r : Fin p, c i r * v r
    let ε : ℝ := s.inf' hs S
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs).mpr hv
    let B : ℝ := 1 + ∑ i ∈ s, ∑ r : Fin p, |c i r|
    have hsum_nn : 0 ≤ ∑ i ∈ s, ∑ r : Fin p, |c i r| :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦ abs_nonneg _
    have hB_pos : 0 < B := by linarith
    let δ : ℝ := ε / (2 * B)
    have hδ_pos : 0 < δ := div_pos hε_pos (by linarith)
    choose q hq₁ hq₂ using fun r : Fin p ↦ exists_rat_btwn (show v r - δ < v r + δ by linarith)
    refine ⟨q, fun i hi ↦ ?_⟩
    have hterm : ∀ r : Fin p, -(|c i r| * δ) ≤ c i r * ((q r : ℝ) - v r) := fun r ↦ by
      have h1 : |(q r : ℝ) - v r| ≤ δ := abs_le.mpr ⟨by linarith [hq₁ r], by linarith [hq₂ r]⟩
      have h2 : |c i r * ((q r : ℝ) - v r)| ≤ |c i r| * δ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      exact (neg_le_neg h2).trans (neg_abs_le _)
    have hsum_ge : -((∑ r : Fin p, |c i r|) * δ) ≤ ∑ r : Fin p, c i r * ((q r : ℝ) - v r) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun r _ ↦ hterm r
    have hci_le : ∑ r : Fin p, |c i r| ≤ B := by
      have hle : ∑ r : Fin p, |c i r| ≤ ∑ i' ∈ s, ∑ r : Fin p, |c i' r| :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun r _ ↦ abs_nonneg (c i' r)) hi
      linarith
    have hmul_le : (∑ r : Fin p, |c i r|) * δ ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_right hci_le hδ_pos.le).trans_eq (by
        have hB_ne : B ≠ 0 := ne_of_gt hB_pos; dsimp only [δ]; field_simp)
    have hdecomp : ∑ r : Fin p, c i r * (q r : ℝ) =
        S i + ∑ r : Fin p, c i r * ((q r : ℝ) - v r) := by
      simp only [S, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hSi : ε ≤ S i := Finset.inf'_le S hi
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    exact ⟨0, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩

/-- If an element $f \in \mathrm{polySpan}(\mathrm{ratToRealPolyTuple} \circ g)$ has non-negative
coefficients, then there exists a rational-coefficient element $f_{\mathbb{Q}} \in
\mathrm{polySpan}(g)$ whose real cast has non-negative coefficients and the exact same support in
each coordinate as $f$. -/
theorem exists_rat_polySpan_same_support_of_isNonnegPolyTuple {k m n : ℕ}
    (g : Fin m → Fin n → MvPolynomial (Fin k) ℚ) {f : Fin n → MvPolynomial (Fin k) ℝ}
    (hf_mem : f ∈ polySpan (fun j ↦ ratToRealPolyTuple (g j)))
    (hf_nn : IsNonnegPolyTuple f) :
    ∃ f_rat ∈ polySpan g,
      IsNonnegPolyTuple (ratToRealPolyTuple f_rat) ∧
      ∀ i : Fin n, (ratToRealPolyTuple f_rat i).coeff.support = (f i).coeff.support := by
  classical
  rw [mem_polySpan_iff_exists_sum] at hf_mem
  obtain ⟨h, hf_eq⟩ := hf_mem
  let C : Finset ℝ :=
    Finset.univ.biUnion fun j : Fin m ↦ (h j).coeff.support.image fun α ↦ (h j).coeff α
  let V : Submodule ℚ ℝ := Submodule.span ℚ (C : Set ℝ)
  have hcoeff_mem : ∀ (j : Fin m) (α : Fin k →₀ ℕ), (h j).coeff α ∈ V := fun j α ↦ by
    by_cases hα : α ∈ (h j).coeff.support
    · exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hα⟩))
    · rw [Finsupp.notMem_support_iff.mp hα]; exact V.zero_mem
  let coeffV (j : Fin m) (α : Fin k →₀ ℕ) : V := ⟨(h j).coeff α, hcoeff_mem j α⟩
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ C.finite_toSet
  let p : ℕ := Module.finrank ℚ V
  let b : Module.Basis (Fin p) ℚ V := Module.finBasis ℚ V
  let h_rat (j : Fin m) (r : Fin p) : MvPolynomial (Fin k) ℚ :=
    ∑ α ∈ (h j).coeff.support, MvPolynomial.monomial α (b.repr (coeffV j α) r)
  have h_rat_coeff : ∀ (j : Fin m) (r : Fin p) (α : Fin k →₀ ℕ),
      (h_rat j r).coeff α = b.repr (coeffV j α) r := fun j r α ↦ by
    simp only [h_rat, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hα : α ∈ (h j).coeff.support
    · rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα; simp [hβα]
      · exact fun hnot ↦ (hnot hα).elim
    · rw [Finset.sum_eq_zero]
      · simp [show coeffV j α = 0 from Subtype.ext (Finsupp.notMem_support_iff.mp hα)]
      · intro β hβ; simp [show β ≠ α from fun hEq ↦ hα (hEq ▸ hβ)]
  have hh_decomp : ∀ j : Fin m,
      h j = ∑ r : Fin p, ((b r : V) : ℝ) • ratToRealPoly (h_rat j r) := fun j ↦ by
    ext α; rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, coeff_ratToRealPoly, h_rat_coeff, smul_eq_mul]
    have h1 := congrArg (Subtype.val : V → ℝ) (b.sum_repr (coeffV j α)).symm
    rw [Submodule.coe_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    change ((b.repr (coeffV j α) r : ℚ) : ℝ) * ((b r : V) : ℝ) = _; ring
  let f_r (r : Fin p) : Fin n → MvPolynomial (Fin k) ℚ := ∑ j : Fin m, h_rat j r • g j
  have hf_r_mem : ∀ r : Fin p, f_r r ∈ polySpan g :=
    fun r ↦ (mem_polySpan_iff_exists_sum g (f_r r)).mpr ⟨fun j ↦ h_rat j r, rfl⟩
  have hf_coeff : ∀ (i : Fin n) (α : Fin k →₀ ℕ),
      (f i).coeff α = ∑ r : Fin p, (((f_r r i).coeff α : ℚ) : ℝ) * ((b r : V) : ℝ) := fun i α ↦ by
    have hfi : f i = ∑ r : Fin p, ((b r : V) : ℝ) • ratToRealPoly (f_r r i) := by
      have h1 : f i = ∑ j : Fin m, h j * ratToRealPoly (g j i) := by
        rw [← hf_eq]; simp [Finset.sum_apply]
      rw [h1]; simp_rw [hh_decomp, Finset.sum_mul, Algebra.smul_mul_assoc]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.smul_sum]; congr 1; simp [f_r, Finset.sum_apply]
    rw [hfi, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [MvPolynomial.coeff_smul, coeff_ratToRealPoly, smul_eq_mul, mul_comm]
  have hzero_coeff : ∀ (i : Fin n) (α : Fin k →₀ ℕ),
      (f i).coeff α = 0 → ∀ r : Fin p, (f_r r i).coeff α = 0 := fun i α hzero ↦ by
    have hV : ∑ r : Fin p, ((f_r r i).coeff α) • b r = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum, Submodule.coe_zero]
      have hsum : (∑ x : Fin p, (((f_r x i).coeff α • b x : V) : ℝ)) =
          ∑ r : Fin p, (((f_r r i).coeff α : ℚ) : ℝ) * ((b r : V) : ℝ) :=
        Finset.sum_congr rfl fun r _ ↦ rfl
      rw [hsum, ← hf_coeff i α, hzero]
    exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hV
  let S_pos : Finset (Σ _ : Fin n, Fin k →₀ ℕ) :=
    Finset.univ.sigma fun i : Fin n ↦ (f i).coeff.support
  have hpos_on_S : ∀ s ∈ S_pos,
      0 < ∑ r : Fin p, (((f_r r s.1).coeff s.2 : ℚ) : ℝ) * ((b r : V) : ℝ) := by
    rintro ⟨i, α⟩ hs; rw [← hf_coeff i α]; rw [Finset.mem_sigma] at hs
    exact lt_of_le_of_ne (hf_nn.apply i α) (Finsupp.mem_support_iff.mp hs.2).symm
  obtain ⟨q, hq⟩ := exists_rat_vec_pos_sum S_pos (fun r ↦ ((b r : V) : ℝ))
    (fun s r ↦ (((f_r r s.1).coeff s.2 : ℚ) : ℝ)) hpos_on_S
  let f_rat : Fin n → MvPolynomial (Fin k) ℚ :=
    ∑ r : Fin p, (MvPolynomial.C (q r) : MvPolynomial (Fin k) ℚ) • f_r r
  have hf_rat_mem : f_rat ∈ polySpan g :=
    Submodule.sum_mem (polySpan g) fun r _ ↦ Submodule.smul_mem (polySpan g) _ (hf_r_mem r)
  have hf_rat_coeff : ∀ (i : Fin n) (α : Fin k →₀ ℕ),
      (ratToRealPolyTuple f_rat i).coeff α =
        ∑ r : Fin p, (((f_r r i).coeff α : ℚ) : ℝ) * (q r : ℝ) := fun i α ↦ by
    simp only [f_rat, ratToRealPolyTuple_apply, coeff_ratToRealPoly, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      Rat.cast_sum, Rat.cast_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  refine ⟨f_rat, hf_rat_mem, (isNonnegPolyTuple_def _).mpr fun i α ↦ ?_, fun i ↦ ?_⟩
  · rw [hf_rat_coeff]
    by_cases hα : α ∈ (f i).coeff.support
    · exact le_of_lt (hq ⟨i, α⟩ (Finset.mem_sigma.mpr ⟨Finset.mem_univ i, hα⟩))
    · simp [hzero_coeff i α (Finsupp.notMem_support_iff.mp hα)]
  · ext α; rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    constructor
    · intro hne h0; exact hne (by rw [hf_rat_coeff]; simp [hzero_coeff i α h0])
    · intro hne
      rw [hf_rat_coeff]
      exact ne_of_gt (hq ⟨i, α⟩
        (Finset.mem_sigma.mpr ⟨Finset.mem_univ i, Finsupp.mem_support_iff.mpr hne⟩))

/-- Rational witness existence for $(\mathbb{A}^{++})^n$ membership. -/
theorem exists_rat_isPosPolyTuple_mem_polySpan_iff {k m n : ℕ}
    (g : Fin m → Fin n → MvPolynomial (Fin k) ℚ) :
    (∃ f ∈ polySpan (fun j ↦ ratToRealPolyTuple (g j)), IsPosPolyTuple f) ↔
      (∃ f_rat ∈ polySpan g, IsPosPolyTuple (ratToRealPolyTuple f_rat)) := by
  have hreal : polySpan (fun j ↦ ratToRealPolyTuple (g j)) =
      MvPolynomial.polySpanOfList
        ((List.ofFn g).map fun t i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (t i)) := by
    rw [polySpan_eq_polySpanOfList, List.map_ofFn]
    congr 2; funext j i; rw [Function.comp_apply, ratToRealPolyTuple_apply, ratToRealPoly_def]
  rw [hreal, MvPolynomial.exists_rat_isPosCoeffTuple_mem_span_iff, ← polySpan_eq_polySpanOfList]
  refine exists_congr fun f_rat ↦ and_congr_right fun _ ↦ ?_
  simp only [MvPolynomial.isPosCoeffTuple_def, ratToRealPolyTuple_apply, isPosPolyRat_iff]

/-- Rational witness existence for $(\mathbb{B}^{++})^n$ membership. -/
theorem exists_rat_isPosLaurentPolyTuple_mem_laurentSpan_iff {k m n : ℕ}
    (g : Fin m → Fin n → MvPolynomial (Fin k) ℚ) :
    (∃ f ∈ laurentSpan (fun j ↦ ratToRealPolyTuple (g j)), IsPosLaurentPolyTuple f) ↔
      (∃ f_rat ∈ laurentSpan g, IsPosLaurentPolyTuple (ratToRealLaurentTuple f_rat)) := by
  have hreal : laurentSpan (fun j ↦ ratToRealPolyTuple (g j)) =
      AddMonoidAlgebra.laurentSpanOfList
        ((List.ofFn g).map fun t i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (t i)) := by
    rw [laurentSpan_eq_laurentSpanOfList, List.map_ofFn]
    congr 2; funext j i; rw [Function.comp_apply, ratToRealPolyTuple_apply, ratToRealPoly_def]
  rw [hreal, AddMonoidAlgebra.exists_rat_isPosLaurentTuple_mem_laurentSpan_iff,
    ← laurentSpan_eq_laurentSpanOfList]
  refine exists_congr fun f_rat ↦ and_congr_right fun _ ↦ ?_
  simp only [AddMonoidAlgebra.isPosLaurentTuple_def, ratToRealLaurentTuple_apply,
    ratToRealLaurent_def, AddMonoidAlgebra.isPosLaurent_mapRingHom_rat_real_iff]

/-- Rational witness existence for $(\mathbb{A}^+)^n \setminus \{0^n\}$ membership. -/
theorem exists_rat_isNontrivialNonnegPolyTuple_mem_polySpan_iff {k m n : ℕ}
    (g : Fin m → Fin n → MvPolynomial (Fin k) ℚ) :
    (∃ f ∈ polySpan (fun j ↦ ratToRealPolyTuple (g j)), IsNontrivialNonnegPolyTuple f) ↔
      (∃ f_rat ∈ polySpan g, IsNontrivialNonnegPolyTuple (ratToRealPolyTuple f_rat)) := by
  constructor
  · rintro ⟨f, hf_mem, hf⟩
    rw [isNontrivialNonnegPolyTuple_def] at hf
    obtain ⟨hf_nn, hf_ne⟩ := hf
    obtain ⟨f_rat, hf_rat_mem, hf_rat_nn, hsupp⟩ :=
      exists_rat_polySpan_same_support_of_isNonnegPolyTuple g hf_mem hf_nn
    refine ⟨f_rat, hf_rat_mem, (isNontrivialNonnegPolyTuple_def _).mpr
      ⟨hf_rat_nn, fun hzero ↦ hf_ne (funext fun i ↦ ?_)⟩⟩
    have hi : ratToRealPolyTuple f_rat i = 0 := congr_fun hzero i
    rw [Pi.zero_apply, ← AddMonoidAlgebra.coeff_eq_zero, ← Finsupp.support_eq_empty, ← hsupp i,
      Finsupp.support_eq_empty, AddMonoidAlgebra.coeff_eq_zero]
    exact hi
  · rintro ⟨f_rat, hf_rat_mem, hf_pos⟩
    exact ⟨ratToRealPolyTuple f_rat, ratToRealPolyTuple_mem_polySpan hf_rat_mem, hf_pos⟩

/-! ### Section 5: Partial Recursive Rational Witness Search (Standard Lean Axioms) -/

private noncomputable def ofExp (k : ℕ) (e : List ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ e.getD j.val 0

private def padExp (k : ℕ) (e : List ℕ) : List ℕ := (List.range k).map fun i ↦ e.getD i 0

private lemma ofExp_padExp (k : ℕ) (e : List ℕ) : ofExp k (padExp k e) = ofExp k e := by
  ext j; simp [ofExp, padExp, List.getD_eq_getElem?_getD]

private lemma padExp_eq_iff (k : ℕ) (u v : List ℕ) :
    padExp k u = padExp k v ↔ ofExp k u = ofExp k v := by
  refine ⟨fun h ↦ by rw [← ofExp_padExp, h, ofExp_padExp], fun h ↦
    List.ext_getElem (by simp [padExp]) fun i hi _ ↦ ?_⟩
  have hlt : i < k := by simpa [padExp] using hi
  simpa [ofExp, padExp, hlt] using congrArg (· ⟨i, hlt⟩) h

private def expAdd (k : ℕ) (u v : List ℕ) : List ℕ :=
  (List.range k).map fun i ↦ u.getD i 0 + v.getD i 0

private lemma ofExp_expAdd (k : ℕ) (u v : List ℕ) :
    ofExp k (expAdd k u v) = ofExp k u + ofExp k v := by
  ext j; simp [ofExp, expAdd, List.getD_eq_getElem?_getD]

private def polyCoeffList (k : ℕ) (p : List (List ℕ × ℚ)) (e : List ℕ) : ℚ :=
  (p.map fun t ↦ if padExp k t.1 = padExp k e then t.2 else 0).sum

private lemma polyCoeffList_eq_coeff (k : ℕ) (p : List (List ℕ × ℚ)) (e : List ℕ) :
    polyCoeffList k p e = (MvPolynomial.ofMonomialList k p).coeff (ofExp k e) := by
  induction p with
  | nil => simp [polyCoeffList]
  | cons t p ih =>
    simp only [polyCoeffList, List.map_cons, List.sum_cons, MvPolynomial.ofMonomialList_cons,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ih ⊢
    rw [ih, MvPolynomial.coeff_monomial]
    exact congrArg (· + _) (if_congr (padExp_eq_iff k t.1 e) rfl rfl)

private lemma coeff_ofMonomialList_eq_zero_of_forall_ne (k : ℕ) (p : List (List ℕ × ℚ))
    (d : Fin k →₀ ℕ) (h : ∀ t ∈ p, ofExp k t.1 ≠ d) :
    (MvPolynomial.ofMonomialList k p).coeff d = 0 := by
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [MvPolynomial.ofMonomialList_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial]
    change (if ofExp k t.1 = d then t.2 else 0) + (MvPolynomial.ofMonomialList k p).coeff d = 0
    rw [ite_eq_right_iff.mpr fun heq ↦ (h t List.mem_cons_self heq).elim, zero_add]
    exact ih fun s hs ↦ h s (List.mem_cons_of_mem t hs)

private def polyMulList (k : ℕ) (p q : List (List ℕ × ℚ)) : List (List ℕ × ℚ) :=
  (p.map fun t₁ ↦ q.map fun t₂ ↦ (expAdd k t₁.1 t₂.1, t₁.2 * t₂.2)).flatten

private lemma ofMonomialList_flatten (k : ℕ) (L : List (List (List ℕ × ℚ))) :
    MvPolynomial.ofMonomialList k L.flatten = (L.map (MvPolynomial.ofMonomialList k)).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]

private lemma ofMonomialList_polyMulList (k : ℕ) (p q : List (List ℕ × ℚ)) :
    MvPolynomial.ofMonomialList k (polyMulList k p q) =
      MvPolynomial.ofMonomialList k p * MvPolynomial.ofMonomialList k q := by
  induction p with
  | nil => simp [polyMulList]
  | cons t₁ p ih =>
    rw [polyMulList, List.map_cons, List.flatten_cons, MvPolynomial.ofMonomialList_append,
      ← polyMulList, ih, MvPolynomial.ofMonomialList_cons, add_mul]
    congr 1; clear ih
    induction q with
    | nil => simp
    | cons t₂ q ihq =>
      simp only [List.map_cons, MvPolynomial.ofMonomialList_cons, ihq, mul_add]
      congr 1; rw [MvPolynomial.monomial_mul_monomial]
      exact congrArg (fun d ↦ MvPolynomial.monomial d (t₁.2 * t₂.2)) (ofExp_expAdd k t₁.1 t₂.1)

/-- Computable polynomial linear combination of a list `G` of monomial-list tuples by a list `H` of
multiplier polynomials. -/
def polyTupleLinComb (k n : ℕ) (G : List (List (List (List ℕ × ℚ))))
    (H : List (List (List ℕ × ℚ))) : List (List (List ℕ × ℚ)) :=
  (List.range n).map fun i ↦
    ((List.range G.length).map fun j ↦
      polyMulList k (H.getD j []) ((G.getD j []).getD i [])).flatten

private lemma tupleOfMonomialLists_polyTupleLinComb (k n : ℕ)
    (G : List (List (List (List ℕ × ℚ)))) (H : List (List (List ℕ × ℚ))) :
    MvPolynomial.tupleOfMonomialLists k n (polyTupleLinComb k n G H) =
      ∑ j : Fin G.length,
        MvPolynomial.ofMonomialList k (H.getD j.val []) •
          MvPolynomial.tupleOfMonomialLists k n (G.get j) := by
  funext i
  rw [MvPolynomial.tupleOfMonomialLists_apply, polyTupleLinComb, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range i.isLt]
  simp only [Option.map_some, Option.getD_some, ofMonomialList_flatten, List.map_map,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MvPolynomial.tupleOfMonomialLists_apply]
  have hfun : (MvPolynomial.ofMonomialList k ∘ fun j ↦
      polyMulList k (H.getD j []) ((G.getD j []).getD i.val [])) =
      fun j ↦ MvPolynomial.ofMonomialList k (H.getD j []) *
        MvPolynomial.ofMonomialList k ((G.getD j []).getD i.val []) :=
    funext fun j ↦ ofMonomialList_polyMulList k _ _
  rw [hfun]
  have hrange : ∀ m : ℕ, (f : ℕ → MvPolynomial (Fin k) ℚ) →
      ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := fun m f ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]; simp
  rw [hrange G.length, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hGj : G.getD j.val [] = G.get j := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]; rfl
  rw [hGj]

private lemma tupleOfMonomialLists_polyTupleLinComb_mem_span (k n : ℕ)
    (G : List (List (List (List ℕ × ℚ)))) (H : List (List (List ℕ × ℚ))) :
    MvPolynomial.tupleOfMonomialLists k n (polyTupleLinComb k n G H) ∈
      MvPolynomial.polySpanOfList (G.map (MvPolynomial.tupleOfMonomialLists k n)) := by
  rw [MvPolynomial.mem_polySpanOfList_iff_exists_sum, tupleOfMonomialLists_polyTupleLinComb]
  have hlen : (G.map (MvPolynomial.tupleOfMonomialLists k n)).length = G.length :=
    List.length_map _
  refine ⟨fun j ↦ MvPolynomial.ofMonomialList k (H.getD j.val []), ?_⟩
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ by
    simp only [finCongr_apply, Fin.val_cast, List.get_eq_getElem, List.getElem_map]

private def isNonnegPolyList (k : ℕ) (p : List (List ℕ × ℚ)) : Bool :=
  p.all fun t ↦ decide (0 ≤ polyCoeffList k p t.1)

private lemma isNonnegPolyList_eq_true_iff (k : ℕ) (p : List (List ℕ × ℚ)) :
    isNonnegPolyList k p = true ↔ MvPolynomial.IsNonnegCoeff (MvPolynomial.ofMonomialList k p) := by
  rw [isNonnegPolyList, List.all_eq_true, MvPolynomial.isNonnegCoeff_def]
  constructor
  · intro h d
    by_cases hex : ∃ t ∈ p, ofExp k t.1 = d
    · rcases hex with ⟨t, ht, rfl⟩
      have h0 : 0 ≤ polyCoeffList k p t.1 := of_decide_eq_true (h t ht)
      rwa [polyCoeffList_eq_coeff] at h0
    · push Not at hex; rw [coeff_ofMonomialList_eq_zero_of_forall_ne k p d hex]
  · intro h t _; exact decide_eq_true (by rw [polyCoeffList_eq_coeff]; exact h (ofExp k t.1))

private def hasPosCoeffPolyList (k : ℕ) (p : List (List ℕ × ℚ)) : Bool :=
  p.any fun t ↦ decide (0 < polyCoeffList k p t.1)

private lemma hasPosCoeffPolyList_eq_true_iff (k : ℕ) (p : List (List ℕ × ℚ)) :
    hasPosCoeffPolyList k p = true ↔ ∃ d : Fin k →₀ ℕ, 0 < (MvPolynomial.ofMonomialList k p).coeff d
    := by
  rw [hasPosCoeffPolyList, List.any_eq_true]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨ofExp k t.1, by rw [← polyCoeffList_eq_coeff]; exact of_decide_eq_true ht⟩
  · rintro ⟨d, hd⟩
    by_cases hex : ∃ t ∈ p, ofExp k t.1 = d
    · rcases hex with ⟨t, ht, rfl⟩
      exact ⟨t, ht, decide_eq_true (by rwa [polyCoeffList_eq_coeff])⟩
    · push Not at hex
      rw [coeff_ofMonomialList_eq_zero_of_forall_ne k p d hex] at hd; exact (lt_irrefl 0 hd).elim

/-- Computable boolean test checking whether a monomial-list encoded rational polynomial tuple `P`
represents an element of $(\mathbb{A}^+)^n \setminus \{0^n\}$. -/
def isNontrivialNonnegTupleList (k n : ℕ) (P : List (List (List ℕ × ℚ))) : Bool :=
  ((List.range n).all fun i ↦ isNonnegPolyList k (P.getD i [])) &&
    ((List.range n).any fun i ↦ hasPosCoeffPolyList k (P.getD i []))

theorem isNontrivialNonnegTupleList_eq_true_iff (k n : ℕ) (P : List (List (List ℕ × ℚ))) :
    isNontrivialNonnegTupleList k n P = true ↔
      IsNontrivialNonnegPolyTuple (ratToRealPolyTuple (MvPolynomial.tupleOfMonomialLists k n P)) :=
  by
  rw [isNontrivialNonnegTupleList, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    isNontrivialNonnegPolyTuple_ratToRealPolyTuple_iff,
    isNontrivialNonnegPolyTupleRat_iff_exists_pos_coeff]
  constructor
  · rintro ⟨hnn, ⟨i, hi, hpos⟩⟩
    obtain ⟨d, hd⟩ := (hasPosCoeffPolyList_eq_true_iff k _).mp hpos
    exact ⟨fun j ↦ (isNonnegPolyList_eq_true_iff k _).mp (hnn j.val (List.mem_range.mpr j.isLt)),
      ⟨⟨i, List.mem_range.mp hi⟩, d, by simpa [MvPolynomial.tupleOfMonomialLists_apply] using hd⟩⟩
  · rintro ⟨hnn, ⟨i, d, hd⟩⟩
    exact ⟨fun j hj ↦ (isNonnegPolyList_eq_true_iff k _).mpr (hnn ⟨j, List.mem_range.mp hj⟩),
      ⟨i.val, List.mem_range.mpr i.isLt, (hasPosCoeffPolyList_eq_true_iff k _).mpr ⟨d, hd⟩⟩⟩

private lemma comp₂ {α β γ δ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Primcodable δ] {f : β → γ → δ} (hf : Computable₂ f)
    {g₁ : α → β} {g₂ : α → γ} (h₁ : Computable g₁) (h₂ : Computable g₂) :
    Computable fun a ↦ f (g₁ a) (g₂ a) :=
  Computable.of_eq (Computable₂.comp hf h₁ h₂) fun _ ↦ rfl

private lemma comp₃ {α β₁ β₂ β₃ δ : Type*} [Primcodable α] [Primcodable β₁] [Primcodable β₂]
    [Primcodable β₃] [Primcodable δ] {f : β₁ → β₂ → β₃ → δ}
    (hf : Computable fun p : (β₁ × β₂) × β₃ ↦ f p.1.1 p.1.2 p.2)
    {g₁ : α → β₁} {g₂ : α → β₂} {g₃ : α → β₃}
    (h₁ : Computable g₁) (h₂ : Computable g₂) (h₃ : Computable g₃) :
    Computable fun a ↦ f (g₁ a) (g₂ a) (g₃ a) :=
  Computable.of_eq (hf.comp ((h₁.pair h₂).pair h₃)) fun _ ↦ rfl

private lemma comp_getD {α β : Type*} [Primcodable α] [Primcodable β] (d : β)
    {l : α → List β} {i : α → ℕ} (hl : Computable l) (hi : Computable i) :
    Computable fun a ↦ (l a).getD (i a) d :=
  comp₂ (f := fun (x : List β) (n : ℕ) ↦ x.getD n d) (Primrec.list_getD d).to_comp hl hi

private lemma comp_list_map {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α → β → γ} (hl : Computable l)
    (hf : Computable fun p : α × β ↦ f p.1 p.2) :
    Computable fun a ↦ (l a).map (f a) :=
  Computable.list_map hl (Computable₂.mk hf)

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  obtain ⟨g, hg, hgp⟩ := ComputablePred.computable_iff.mp hp
  exact ComputablePred.computable_iff.mpr ⟨fun a ↦ g (f a), hg.comp hf,
    funext fun a ↦ congrFun hgp (f a)⟩

private lemma computable_padExp : Computable₂ padExp :=
  Computable₂.mk <|
    (comp_list_map (f := fun (p : ℕ × List ℕ) (i : ℕ) ↦ p.2.getD i 0)
      (Primrec.list_range.to_comp.comp Computable.fst)
      (comp_getD (0 : ℕ) (Computable.snd.comp Computable.fst) Computable.snd)).of_eq fun _ ↦ rfl

private lemma computable_expAdd :
    Computable fun p : (ℕ × List ℕ) × List ℕ ↦ expAdd p.1.1 p.1.2 p.2 :=
  (comp_list_map (f := fun (p : (ℕ × List ℕ) × List ℕ) (i : ℕ) ↦ p.1.2.getD i 0 + p.2.getD i 0)
    ((Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.fst)).of_eq fun _ ↦ rfl)
    (comp₂ Primrec.nat_add.to_comp
      (comp_getD (0 : ℕ) (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd)
      (comp_getD (0 : ℕ) (Computable.snd.comp Computable.fst) Computable.snd))).of_eq fun _ ↦ rfl

private lemma computable_polyCoeffList :
    Computable fun p : (ℕ × List (List ℕ × ℚ)) × List ℕ ↦ polyCoeffList p.1.1 p.1.2 p.2 := by
  classical
  have hterm : Computable fun q : ((ℕ × List (List ℕ × ℚ)) × List ℕ) × (List ℕ × ℚ) ↦
      if padExp q.1.1.1 q.2.1 = padExp q.1.1.1 q.1.2 then q.2.2 else (0 : ℚ) := by
    have heq : ComputablePred fun q : ((ℕ × List (List ℕ × ℚ)) × List ℕ) × (List ℕ × ℚ) ↦
        padExp q.1.1.1 q.2.1 = padExp q.1.1.1 q.1.2 :=
      Computable.computablePred_eq
        (comp₂ computable_padExp (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Computable.fst.comp Computable.snd))
        (comp₂ computable_padExp (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Computable.snd.comp Computable.fst))
    exact (Computable.cond (computablePred_iff_computable_decide.1 heq)
      (Computable.snd.comp Computable.snd) (Computable.const (0 : ℚ))).of_eq fun q ↦ by
        by_cases h : padExp q.1.1.1 q.2.1 = padExp q.1.1.1 q.1.2 <;> simp [h]
  exact (Computable.list_sum
    (comp_list_map (f := fun (p : (ℕ × List (List ℕ × ℚ)) × List ℕ) (t : List ℕ × ℚ) ↦
        if padExp p.1.1 t.1 = padExp p.1.1 p.2 then t.2 else (0 : ℚ))
      (Computable.snd.comp Computable.fst) hterm)).of_eq fun _ ↦ rfl

private lemma comp₁ {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : β → γ} {g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f (g a) :=
  Computable.of_eq (hf.comp hg) fun _ ↦ rfl

private lemma comp_flatten {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List (List β)} (hf : Computable f) :
    Computable fun a ↦ (f a).flatten :=
  (Primrec.list_flatten.to_comp.comp hf).of_eq fun _ ↦ rfl

private lemma comp_option_guard {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Bool} {f : α → β} (hp : Computable p) (hf : Computable f) :
    Computable fun a ↦ if p a then some (f a) else Option.none :=
  (Computable.cond hp (Computable.option_some.comp hf)
    (Computable.const (Option.none : Option β))).of_eq fun a ↦ by cases p a <;> rfl

private lemma comp_decode_bind {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {g : α → β → Option γ} (hg : Computable fun q : α × β ↦ g q.1 q.2) :
    Computable₂ fun (a : α) (s : ℕ) ↦
      (@Encodable.decode β Primcodable.toEncodable s).bind (g a) :=
  Computable₂.mk <|
    (Computable.option_bind (Computable.decode.comp Computable.snd)
      (Computable₂.mk (hg.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)))).of_eq
      fun _ ↦ rfl

private lemma computable_polyMulList :
    Computable fun p : (ℕ × List (List ℕ × ℚ)) × List (List ℕ × ℚ) ↦
      polyMulList p.1.1 p.1.2 p.2 := by
  have hinner : Computable₂ (fun (a : (ℕ × List (List ℕ × ℚ)) × List (List ℕ × ℚ))
      (t₁ : List ℕ × ℚ) ↦ a.2.map fun t₂ ↦ (expAdd a.1.1 t₁.1 t₂.1, t₁.2 * t₂.2)) :=
    Computable.list_map (Computable.snd.comp Computable.fst)
      (Computable.pair
        (comp₃ computable_expAdd
          (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
          (Computable.fst.comp (Computable.snd.comp Computable.fst))
          (Computable.fst.comp Computable.snd))
        (comp₂ Computability.computable_rat_mul
          (Computable.snd.comp (Computable.snd.comp Computable.fst))
          (Computable.snd.comp Computable.snd)))
  exact (comp_flatten (Computable.list_map (Computable.snd.comp Computable.fst) hinner)).of_eq
    fun _ ↦ rfl

private lemma computable_polyTupleLinComb :
    Computable fun p : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) ×
        List (List (List ℕ × ℚ)) ↦
      polyTupleLinComb p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  have hcoord : Computable fun q :
      (((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) × List (List (List ℕ × ℚ))) × ℕ ↦
      ((List.range q.1.1.2.length).map fun j ↦
        polyMulList q.1.1.1.1 (q.1.2.getD j []) ((q.1.1.2.getD j []).getD q.2 [])).flatten := by
    have hrange : Computable fun q :
        (((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) × List (List (List ℕ × ℚ))) × ℕ ↦
        List.range q.1.1.2.length :=
      Primrec.list_range.to_comp.comp
        (Primrec.list_length.to_comp.comp
          (Computable.snd.comp (Computable.fst.comp Computable.fst)))
    have hterm : Computable fun r :
        ((((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) × List (List (List ℕ × ℚ))) × ℕ) × ℕ ↦
        polyMulList r.1.1.1.1.1 (r.1.1.2.getD r.2 [])
          ((r.1.1.1.2.getD r.2 []).getD r.1.2 []) :=
      comp₃ computable_polyMulList
        (Computable.fst.comp (Computable.fst.comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst))))
        (comp_getD ([] : List (List ℕ × ℚ))
          (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd)
        (comp_getD ([] : List (List ℕ × ℚ))
          (comp_getD ([] : List (List (List ℕ × ℚ)))
            (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
            Computable.snd)
          (Computable.snd.comp Computable.fst))
    exact comp_flatten
      (comp_list_map
        (f := fun (q : (((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) ×
              List (List (List ℕ × ℚ))) × ℕ) (j : ℕ) ↦
          polyMulList q.1.1.1.1 (q.1.2.getD j []) ((q.1.1.2.getD j []).getD q.2 []))
        hrange hterm)
  exact (comp_list_map
    (f := fun (p : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) × List (List (List ℕ × ℚ)))
        (i : ℕ) ↦
      ((List.range p.1.2.length).map fun j ↦
        polyMulList p.1.1.1 (p.2.getD j []) ((p.1.2.getD j []).getD i [])).flatten)
    (Primrec.list_range.to_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
    hcoord).of_eq fun _ ↦ rfl

private lemma computable_isNontrivialNonnegTupleList :
    Computable fun p : (ℕ × ℕ) × List (List (List ℕ × ℚ)) ↦
      isNontrivialNonnegTupleList p.1.1 p.1.2 p.2 := by
  classical
  have hnn_poly : ComputablePred fun p : ℕ × List (List ℕ × ℚ) ↦
      isNonnegPolyList p.1 p.2 = true :=
    (ComputablePred.forall_mem_list Computable.snd
      (computablePred_comp Computability.computablePred_rat_le
        ((Computable.const (0 : ℚ)).pair
          (comp₃ computable_polyCoeffList (Computable.fst.comp Computable.fst)
            (Computable.snd.comp Computable.fst) (Computable.fst.comp Computable.snd))))).of_eq
      fun p ↦ by simp [isNonnegPolyList, List.all_eq_true]
  have hpos_poly : ComputablePred fun p : ℕ × List (List ℕ × ℚ) ↦
      hasPosCoeffPolyList p.1 p.2 = true :=
    (ComputablePred.exists_mem_list Computable.snd
      (computablePred_comp Computability.computablePred_rat_lt
        ((Computable.const (0 : ℚ)).pair
          (comp₃ computable_polyCoeffList (Computable.fst.comp Computable.fst)
            (Computable.snd.comp Computable.fst) (Computable.fst.comp Computable.snd))))).of_eq
      fun p ↦ by simp [hasPosCoeffPolyList, List.any_eq_true]
  have hnn_tuple := ComputablePred.forall_mem_list
    (Primrec.list_range.to_comp.comp (Computable.snd.comp Computable.fst))
    (computablePred_comp hnn_poly
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (comp_getD ([] : List (List ℕ × ℚ)) (Computable.snd.comp Computable.fst) Computable.snd)))
  have hpos_tuple := ComputablePred.exists_mem_list
    (Primrec.list_range.to_comp.comp (Computable.snd.comp Computable.fst))
    (computablePred_comp hpos_poly
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (comp_getD ([] : List (List ℕ × ℚ)) (Computable.snd.comp Computable.fst) Computable.snd)))
  have hboth : ComputablePred fun p : (ℕ × ℕ) × List (List (List ℕ × ℚ)) ↦
      isNontrivialNonnegTupleList p.1.1 p.1.2 p.2 = true :=
    (hnn_tuple.and hpos_tuple).of_eq fun p ↦ by
      simp [isNontrivialNonnegTupleList, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  exact (computablePred_iff_computable_decide.1 hboth).of_eq fun p ↦ by
    cases isNontrivialNonnegTupleList p.1.1 p.1.2 p.2 <;> simp

private def posWitnessCheck (x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))))
    (H : List (List (List ℕ × ℚ))) : Option (List (List (List ℕ × ℚ))) :=
  let P := polyTupleLinComb x.1.1 x.1.2 x.2 H
  if isNontrivialNonnegTupleList x.1.1 x.1.2 P then some P else Option.none

private lemma computable_posWitnessCheck :
    Computable fun q : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) ×
        List (List (List ℕ × ℚ)) ↦
      posWitnessCheck q.1 q.2 := by
  have hpair : Computable fun q : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) ×
      List (List (List ℕ × ℚ)) ↦
      (q.1.1, polyTupleLinComb q.1.1.1 q.1.1.2 q.1.2 q.2) :=
    ((Computable.fst.comp Computable.fst).pair computable_polyTupleLinComb).of_eq fun _ ↦ rfl
  have htest : Computable fun q : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) ×
      List (List (List ℕ × ℚ)) ↦
      isNontrivialNonnegTupleList q.1.1.1 q.1.1.2
        (polyTupleLinComb q.1.1.1 q.1.1.2 q.1.2 q.2) :=
    (comp₁ computable_isNontrivialNonnegTupleList hpair).of_eq fun _ ↦ rfl
  exact (comp_option_guard htest computable_polyTupleLinComb).of_eq fun _ ↦ rfl

/-- Search step for `partFindPositivePolyTupleLists`: decode `s` as multiplier polynomials `H`,
form `P = polyTupleLinComb k n G H`, and return `some P` when `P` passes the positivity test. -/
def posWitnessSearchStep (x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) (s : ℕ) :
    Option (List (List (List ℕ × ℚ))) :=
  (@Encodable.decode (List (List (List ℕ × ℚ))) Primcodable.toEncodable s).bind (posWitnessCheck x)

private lemma computable₂_posWitnessSearchStep : Computable₂ posWitnessSearchStep :=
  comp_decode_bind computable_posWitnessCheck

private lemma posWitnessSearchStep_eq_some_spec {k n : ℕ}
    {G : List (List (List (List ℕ × ℚ)))} {s : ℕ} {P : List (List (List ℕ × ℚ))}
    (hs : posWitnessSearchStep ((k, n), G) s = some P) :
    MvPolynomial.tupleOfMonomialLists k n P ∈
        MvPolynomial.polySpanOfList (G.map (MvPolynomial.tupleOfMonomialLists k n)) ∧
      IsNontrivialNonnegPolyTuple
        (ratToRealPolyTuple (MvPolynomial.tupleOfMonomialLists k n P)) := by
  rw [posWitnessSearchStep, Option.bind_eq_some_iff] at hs
  obtain ⟨H, _, hH⟩ := hs
  dsimp only [posWitnessCheck] at hH
  split_ifs at hH with htest; rw [Option.some.injEq] at hH; subst hH
  exact ⟨tupleOfMonomialLists_polyTupleLinComb_mem_span k n G H,
    (isNontrivialNonnegTupleList_eq_true_iff k n _).mp htest⟩

/-- Standard-Lean-axioms partial recursive witness search returning a list-encoded rational tuple
in `MvPolynomial.polySpanOfList (G.map (tupleOfMonomialLists k n))` whenever
`MvPolynomial.polySpanRealOfLists k n G` meets $(\mathbb{A}^+)^n \setminus \{0^n\}$. -/
def partFindPositivePolyTupleLists (x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) :
    Part (List (List (List ℕ × ℚ))) :=
  Nat.rfindOpt (posWitnessSearchStep x)

theorem partFindPositivePolyTupleLists_def (x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) :
    partFindPositivePolyTupleLists x = Nat.rfindOpt (posWitnessSearchStep x) := by rfl

/-- `partFindPositivePolyTupleLists` is partial recursive (`Partrec`) under standard Lean axioms.
-/
theorem partrec_partFindPositivePolyTupleLists : Partrec partFindPositivePolyTupleLists :=
  Partrec.rfindOpt computable₂_posWitnessSearchStep

/-- Every witness `P` returned by `partFindPositivePolyTupleLists ((k, n), G)` lies in the
rational submodule generated by `G` and casts into $(\mathbb{A}^+)^n \setminus \{0^n\}$. -/
theorem partFindPositivePolyTupleLists_mem_spec {k n : ℕ}
    {G : List (List (List (List ℕ × ℚ)))} {P : List (List (List ℕ × ℚ))}
    (hP : P ∈ partFindPositivePolyTupleLists ((k, n), G)) :
    MvPolynomial.tupleOfMonomialLists k n P ∈
        MvPolynomial.polySpanOfList (G.map (MvPolynomial.tupleOfMonomialLists k n)) ∧
      IsNontrivialNonnegPolyTuple
        (ratToRealPolyTuple (MvPolynomial.tupleOfMonomialLists k n P)) := by
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hP
  exact posWitnessSearchStep_eq_some_spec (Option.mem_def.mp hs)

/-- `partFindPositivePolyTupleLists x` terminates if and only if
`MvPolynomial.polySpanRealOfLists x.1.1 x.1.2 x.2` meets $(\mathbb{A}^+)^n \setminus \{0^n\}$. -/
theorem partFindPositivePolyTupleLists_dom_iff (x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) :
    (partFindPositivePolyTupleLists x).Dom ↔
      ∃ f ∈ MvPolynomial.polySpanRealOfLists x.1.1 x.1.2 x.2, IsNontrivialNonnegPolyTuple f := by
  rcases x with ⟨⟨k, n⟩, G⟩
  let g : Fin G.length → Fin n → MvPolynomial (Fin k) ℚ :=
    fun j ↦ MvPolynomial.tupleOfMonomialLists k n (G.get j)
  have hspan_rat : polySpan g =
      MvPolynomial.polySpanOfList (G.map (MvPolynomial.tupleOfMonomialLists k n)) := by
    rw [polySpan_eq_polySpanOfList]; congr 1
    have hmap : List.ofFn g = (List.ofFn fun j : Fin G.length ↦ G.get j).map
        (MvPolynomial.tupleOfMonomialLists k n) := by rw [List.map_ofFn]; rfl
    rw [hmap, List.ofFn_get]
  have hspan_real : polySpan (fun j ↦ ratToRealPolyTuple (g j)) =
      MvPolynomial.polySpanRealOfLists k n G := by
    rw [polySpan_eq_polySpanOfList, MvPolynomial.polySpanRealOfLists_def]; congr 1
    have hmap : List.ofFn (fun j : Fin G.length ↦ ratToRealPolyTuple (g j)) =
        (List.ofFn fun j : Fin G.length ↦ G.get j).map
          (fun t i ↦ MvPolynomial.map (algebraMap ℚ ℝ)
            (MvPolynomial.tupleOfMonomialLists k n t i)) := by
      rw [List.map_ofFn]
      congr 1; funext j i
      rw [Function.comp_apply, ratToRealPolyTuple_apply, ratToRealPoly_def]
    rw [hmap, List.ofFn_get]
  constructor
  · intro hdom
    have hspec := partFindPositivePolyTupleLists_mem_spec (Part.get_mem hdom)
    rw [← hspan_rat] at hspec; rw [← hspan_real]
    exact ⟨ratToRealPolyTuple (MvPolynomial.tupleOfMonomialLists k n
        ((partFindPositivePolyTupleLists ((k, n), G)).get hdom)),
      ratToRealPolyTuple_mem_polySpan hspec.1, hspec.2⟩
  · intro hex
    rw [← hspan_real, exists_rat_isNontrivialNonnegPolyTuple_mem_polySpan_iff] at hex
    obtain ⟨f_rat, hf_mem, hf_pos⟩ := hex
    rw [mem_polySpan_iff_exists_sum] at hf_mem; obtain ⟨h, rfl⟩ := hf_mem
    let H : List (List (List ℕ × ℚ)) := List.ofFn fun j : Fin G.length ↦
      MvPolynomial.toMonomialList k (h j)
    let P : List (List (List ℕ × ℚ)) := polyTupleLinComb k n G H
    have hP_eq : MvPolynomial.tupleOfMonomialLists k n P = ∑ j : Fin G.length, h j • g j := by
      rw [tupleOfMonomialLists_polyTupleLinComb]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hHj : H.getD j.val [] = MvPolynomial.toMonomialList k (h j) := by
        simp [H, List.getD_eq_getElem?_getD, j.isLt]
      rw [hHj, MvPolynomial.ofMonomialList_toMonomialList]
    have htest : isNontrivialNonnegTupleList k n P = true := by
      rw [isNontrivialNonnegTupleList_eq_true_iff, hP_eq]; exact hf_pos
    rw [partFindPositivePolyTupleLists_def, Nat.rfindOpt_dom]
    refine ⟨@Encodable.encode (List (List (List ℕ × ℚ))) Primcodable.toEncodable H, P, ?_⟩
    rw [Option.mem_def, posWitnessSearchStep,
      @Encodable.encodek (List (List (List ℕ × ℚ))) Primcodable.toEncodable H, Option.bind_some]
    simp [posWitnessCheck, P, htest]

/-! ### Section 6: Computable Decision Procedures -/

/-- List-encoded positive polynomial tuple membership predicate. -/
def ExistsPosPolyTupleInLists (x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) : Prop :=
  ∃ f ∈ MvPolynomial.polySpanRealOfLists x.1.1 x.1.2 x.2, IsPosPolyTuple f

theorem existsPosPolyTupleInLists_def (x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) :
    ExistsPosPolyTupleInLists x ↔
      ∃ f ∈ MvPolynomial.polySpanRealOfLists x.1.1 x.1.2 x.2, IsPosPolyTuple f := Iff.rfl

/-- **Proposition 10**: deciding whether `polySpanRealOfLists k n G`
contains an element of $(\mathbb{A}^{++})^n$ is computable (`ComputablePred`), via the
Einsiedler–Mouat–Tuncel reduction and first-order decidability of `ExistPosOnBox`. -/
theorem computablePred_existsPosPolyTupleInLists :
    ComputablePred ExistsPosPolyTupleInLists := by
  have hEMT :=
    AddMonoidAlgebra.einsiedlerMouatTuncel_computablePred_exists_isPosLaurentTuple
      FirstOrder.OrderedRing.computablePred_existPosOnBox_laurentSpanRealOfLists
  refine hEMT.of_eq fun x ↦ ?_
  rw [existsPosPolyTupleInLists_def]
  exact (AddMonoidAlgebra.exists_isPosCoeffTuple_mem_polySpanRealOfLists_iff_laurentSpanRealOfLists
    x.1.1 x.1.2 x.2).symm

/-- Fixed-dimension computable boolean decider for . -/
theorem exists_computable_decider_isPosPolyTuple (k n : ℕ) :
    ∃ dec : List (List (List (List ℕ × ℚ))) → Bool, Computable dec ∧
      ∀ G, dec G = true ↔
        ∃ f ∈ MvPolynomial.polySpanRealOfLists k n G, IsPosPolyTuple f := by
  have hfixed : ComputablePred fun G : List (List (List (List ℕ × ℚ))) ↦
      ExistsPosPolyTupleInLists ((k, n), G) :=
    computablePred_comp computablePred_existsPosPolyTupleInLists
      ((Computable.const (k, n)).pair Computable.id)
  obtain ⟨dec, hdec_comp, hdec_iff⟩ := ComputablePred.computable_iff.mp hfixed
  refine ⟨dec, hdec_comp, fun G ↦ ?_⟩
  simpa [existsPosPolyTupleInLists_def] using (congrFun hdec_iff G).symm

/-- List-encoded non-trivial non-negative polynomial tuple membership. -/
def ExistsNontrivialNonnegPolyTupleInLists
    (x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) : Prop :=
  ∃ f ∈ MvPolynomial.polySpanRealOfLists x.1.1 x.1.2 x.2, IsNontrivialNonnegPolyTuple f

theorem existsNontrivialNonnegPolyTupleInLists_def
    (x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) :
    ExistsNontrivialNonnegPolyTupleInLists x ↔
      ∃ f ∈ MvPolynomial.polySpanRealOfLists x.1.1 x.1.2 x.2, IsNontrivialNonnegPolyTuple f :=
  Iff.rfl

private theorem exists_nontrivialNonnegPolyTuple_iff_exists_mask {k n : ℕ}
    (M : Submodule (MvPolynomial (Fin k) ℝ) (Fin n → MvPolynomial (Fin k) ℝ)) :
    (∃ f ∈ M, IsNontrivialNonnegPolyTuple f) ↔
      ∃ mask ∈ Computability.allBinaryWords n,
        0 < (MvPolynomial.keptIndices n mask).length ∧
          ∃ f ∈ MvPolynomial.restrictedSubmodule (MvPolynomial.maskEquiv n mask) M,
            IsPosPolyTuple f := by
  classical
  constructor
  · rw [exists_nontrivialNonnegPolyTuple_mem_iff_exists_nonempty_finset]
    rintro ⟨I, ⟨i₀, hi₀⟩, f, hfM, hf⟩
    let mask : List Bool := List.ofFn fun i : Fin n ↦ decide (i ∈ I)
    have hmask_getD : ∀ i : Fin n, mask.getD i.val false = decide (i ∈ I) := fun i ↦ by
      simp [mask, List.getD_eq_getElem?_getD, i.isLt]
    have hkept_pos : 0 < (MvPolynomial.keptIndices n mask).length :=
      List.length_pos_iff_exists_mem.mpr ⟨i₀.val, by
        rw [MvPolynomial.keptIndices_def, List.mem_filter]
        exact ⟨List.mem_range.mpr i₀.isLt, by rw [hmask_getD, decide_eq_true hi₀]⟩⟩
    have hmem_I : ∀ j : Fin (MvPolynomial.keptIndices n mask).length,
        (MvPolynomial.maskEquiv n mask).symm (Sum.inr j) ∈ I := fun j ↦ by
      have h1 := (MvPolynomial.exists_maskEquiv_eq_inr_iff n mask _).mp
        ⟨j, Equiv.apply_symm_apply _ _⟩
      rw [hmask_getD] at h1; exact of_decide_eq_true h1
    let g : Fin (MvPolynomial.keptIndices n mask).length → MvPolynomial (Fin k) ℝ :=
      fun j ↦ f ⟨(MvPolynomial.maskEquiv n mask).symm (Sum.inr j), hmem_I j⟩
    have hext : MvPolynomial.extendByEquiv (MvPolynomial.maskEquiv n mask) g =
        extendFromSubset I f := by
      funext i
      rw [MvPolynomial.extendByEquiv_apply, extendFromSubset_apply]
      by_cases hi : i ∈ I
      · obtain ⟨j, hj⟩ := (MvPolynomial.exists_maskEquiv_eq_inr_iff n mask i).mpr
          (by rw [hmask_getD, decide_eq_true hi])
        rw [hj, Sum.elim_inr]
        simp only [hi, ↓reduceDIte]
        exact congrArg f (Subtype.ext ((Equiv.symm_apply_eq _).mpr hj.symm))
      · obtain ⟨j, hj⟩ := (MvPolynomial.exists_maskEquiv_eq_inl_iff n mask i).mpr
          (by rw [hmask_getD, decide_eq_false hi])
        rw [hj, Sum.elim_inl]
        simp only [hi, ↓reduceDIte]
    exact ⟨mask, Computability.mem_allBinaryWords_iff.mpr (by simp [mask]), hkept_pos, g,
      (MvPolynomial.mem_restrictedSubmodule_iff _ _ _).mpr (hext ▸ hfM), fun j ↦ hf _⟩
  · rintro ⟨mask, _, hpos, g, hgM, hg⟩
    refine ⟨MvPolynomial.extendByEquiv (MvPolynomial.maskEquiv n mask) g,
      (MvPolynomial.mem_restrictedSubmodule_iff _ _ _).mp hgM, ?_⟩
    rw [isNontrivialNonnegPolyTuple_iff_exists_isPosPoly, isNonnegPolyTuple_def]
    refine ⟨fun i ↦ ?_, (MvPolynomial.maskEquiv n mask).symm (Sum.inr ⟨0, hpos⟩), ?_⟩
    · rw [MvPolynomial.extendByEquiv_apply]
      cases MvPolynomial.maskEquiv n mask i with
      | inl _ => exact IsNonnegPoly.zero
      | inr j => exact (hg j).1
    · rw [MvPolynomial.extendByEquiv_symm_inr]; exact hg ⟨0, hpos⟩

private lemma length_filter_eq_foldr {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map fun x ↦ cond (p x) 1 0).foldr (· + ·) 0 := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [h, ih, Nat.add_comm]

private lemma computable_keptIndices_length :
    Computable₂ fun (n : ℕ) (mask : List Bool) ↦ (MvPolynomial.keptIndices n mask).length := by
  have hmap : Computable fun p : ℕ × List Bool ↦
      (List.range p.1).map fun i ↦ cond (p.2.getD i false) (1 : ℕ) 0 :=
    comp_list_map (Primrec.list_range.to_comp.comp Computable.fst)
      (Computable.cond (comp_getD false (Computable.snd.comp Computable.fst) Computable.snd)
        (Computable.const 1) (Computable.const 0))
  exact Computable₂.mk <|
    ((Computable.list_foldr Primrec.nat_add.to_comp 0).comp hmap).of_eq fun p ↦ by
      rw [MvPolynomial.keptIndices_def, length_filter_eq_foldr]

/-- **Proposition 4 (, decision part)**: deciding whether a finitely generated
polynomial submodule over $\mathbb{R}$ given by rational generators contains an element of
$(\mathbb{A}^+)^n \setminus \{0^n\}$ is computable (`ComputablePred`), via support masks,
computable restricted-submodule Gröbner bases (`computeRestrictedBasisLists`), and
`computablePred_existsPosPolyTupleInLists`. -/
theorem computablePred_existsNontrivialNonnegPolyTupleInLists :
    ComputablePred ExistsNontrivialNonnegPolyTupleInLists := by
  have hmasks : Computable fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) ↦
      Computability.allBinaryWords x.1.2 :=
    Computability.primrec_allBinaryWords.to_comp.comp (Computable.snd.comp Computable.fst)
  have hlen : Computable fun p :
      ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) × List Bool ↦
      (MvPolynomial.keptIndices p.1.1.2 p.2).length :=
    comp₂ computable_keptIndices_length
      (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd
  have hpos : ComputablePred fun p :
      ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) × List Bool ↦
      0 < (MvPolynomial.keptIndices p.1.1.2 p.2).length :=
    computablePred_comp (p := fun q : ℕ × ℕ ↦ q.1 < q.2) Primrec.nat_lt.computablePred
      ((Computable.const 0).pair hlen)
  have hbasis_arg : Computable fun p :
      ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) × List Bool ↦
      (p.1.1.1, p.1.1.2, p.2, p.1.2) :=
    ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.pair (Computable.snd.comp Computable.fst)))).of_eq fun _ ↦ rfl
  have hbasis : Computable fun p :
      ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) × List Bool ↦
      MvPolynomial.computeRestrictedBasisLists (p.1.1.1, p.1.1.2, p.2, p.1.2) :=
    comp₁ MvPolynomial.computable_computeRestrictedBasisLists hbasis_arg
  have hsub_arg : Computable fun p :
      ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) × List Bool ↦
      ((p.1.1.1, (MvPolynomial.keptIndices p.1.1.2 p.2).length),
        MvPolynomial.computeRestrictedBasisLists (p.1.1.1, p.1.1.2, p.2, p.1.2)) :=
    (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair hlen).pair hbasis).of_eq
      fun _ ↦ rfl
  have hsub : ComputablePred fun p :
      ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) × List Bool ↦
      ExistsPosPolyTupleInLists
        ((p.1.1.1, (MvPolynomial.keptIndices p.1.1.2 p.2).length),
          MvPolynomial.computeRestrictedBasisLists (p.1.1.1, p.1.1.2, p.2, p.1.2)) :=
    computablePred_comp computablePred_existsPosPolyTupleInLists hsub_arg
  refine (ComputablePred.exists_mem_list hmasks (hpos.and hsub)).of_eq fun x ↦ ?_
  rw [existsNontrivialNonnegPolyTupleInLists_def, exists_nontrivialNonnegPolyTuple_iff_exists_mask]
  refine exists_congr fun mask ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [existsPosPolyTupleInLists_def,
    MvPolynomial.span_real_computeRestrictedBasisLists_eq_restrictedSubmodule]

private lemma computable_option_map_some {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} (hf : Computable f) :
    Computable fun a ↦ (f a).map (some : β → Option β) :=
  (Computable.option_bind hf
    (Computable₂.mk
      (Computable.option_some.comp (Computable.option_some.comp Computable.snd)))).of_eq
    fun a ↦ by cases f a <;> rfl

/-- **Proposition 4 (, witness-producing part)**: there exists a total computable
function `find` returning `some P` (a rational polynomial tuple in the rational submodule whose
real cast lies in $(\mathbb{A}^+)^n \setminus \{0^n\}$) if and only if
`MvPolynomial.polySpanRealOfLists k n G` contains an element of
$(\mathbb{A}^+)^n \setminus \{0^n\}$, and `none` otherwise. -/
theorem exists_computable_findPositivePolyTupleLists :
    ∃ find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) →
        Option (List (List (List ℕ × ℚ))),
      Computable find ∧
      (∀ k n G, (find ((k, n), G)).isSome ↔
        ∃ f ∈ MvPolynomial.polySpanRealOfLists k n G, IsNontrivialNonnegPolyTuple f) ∧
      (∀ k n G P, find ((k, n), G) = some P →
        MvPolynomial.tupleOfMonomialLists k n P ∈
          MvPolynomial.polySpanOfList (G.map (MvPolynomial.tupleOfMonomialLists k n)) ∧
        IsNontrivialNonnegPolyTuple
          (ratToRealPolyTuple (MvPolynomial.tupleOfMonomialLists k n P))) := by
  obtain ⟨dec, hdec_comp, hdec_iff⟩ :=
    ComputablePred.computable_iff.mp computablePred_existsNontrivialNonnegPolyTupleInLists
  have hdec_true : ∀ x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))),
      dec x = true ↔ ExistsNontrivialNonnegPolyTupleInLists x := fun x ↦ by
    simpa using (congrFun hdec_iff x).symm
  let step : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → ℕ →
      Option (Option (List (List (List ℕ × ℚ)))) := fun x s ↦
    cond (dec x) ((posWitnessSearchStep x s).map some) (some Option.none)
  have hstep_comp : Computable₂ step := Computable₂.mk <|
    (Computable.cond (hdec_comp.comp Computable.fst)
      (computable_option_map_some computable₂_posWitnessSearchStep)
      (Computable.const (some (Option.none : Option (List (List (List ℕ × ℚ))))))).of_eq
      fun _ ↦ rfl
  have hdom : ∀ x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))),
      (Nat.rfindOpt (step x)).Dom := fun x ↦ by
    rw [Nat.rfindOpt_dom]
    cases hd : dec x with
    | false => exact ⟨0, Option.none, by simp [step, hd]⟩
    | true =>
      have hdom' := (partFindPositivePolyTupleLists_dom_iff x).mpr ((hdec_true x).mp hd)
      rw [partFindPositivePolyTupleLists_def, Nat.rfindOpt_dom] at hdom'
      obtain ⟨s, P, hs⟩ := hdom'
      exact ⟨s, some P, by simp [step, hd, Option.mem_def.mp hs]⟩
  let find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ))) :=
    fun x ↦ (Nat.rfindOpt (step x)).get (hdom x)
  have hfind_comp : Computable find :=
    (Partrec.rfindOpt hstep_comp).of_eq_tot fun x ↦ Part.get_mem (hdom x)
  have hfind_step : ∀ (x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))))
      (P : List (List (List ℕ × ℚ))), find x = some P →
      ∃ s, posWitnessSearchStep x s = some P := by
    intro x P hP
    have hmem : (some P : Option (List (List (List ℕ × ℚ)))) ∈ Nat.rfindOpt (step x) := by
      simpa [find, hP] using Part.get_mem (hdom x)
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hmem
    cases hd : dec x with
    | false => simp [step, hd] at hs
    | true =>
      simp only [step, hd, Bool.cond_true, Option.mem_def, Option.map_eq_some_iff] at hs
      obtain ⟨Q, hQ, hQP⟩ := hs
      exact ⟨s, Option.some.inj hQP ▸ hQ⟩
  refine ⟨find, hfind_comp, fun k n G ↦ ?_, fun k n G P hP ↦ ?_⟩
  · let x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) := ((k, n), G)
    refine ⟨fun his ↦ ?_, fun hex ↦ ?_⟩
    · obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp his
      obtain ⟨s, hs⟩ := hfind_step x P hP
      exact (partFindPositivePolyTupleLists_dom_iff x).mp
        (Nat.rfindOpt_dom.mpr ⟨s, P, Option.mem_def.mpr hs⟩)
    · have hd : dec x = true := (hdec_true x).mpr hex
      obtain ⟨s, hs⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom x))
      have hs' : (posWitnessSearchStep x s).map some = some (find x) := by
        have hstep_eq : step x s = (posWitnessSearchStep x s).map some := by simp [step, hd]
        exact hstep_eq ▸ Option.mem_def.mp hs
      obtain ⟨P, _, hP⟩ := Option.map_eq_some_iff.mp hs'
      change (find x).isSome
      rw [hP.symm]; rfl
  · obtain ⟨s, hs⟩ := hfind_step ((k, n), G) P hP
    exact posWitnessSearchStep_eq_some_spec hs

end Papers.arxiv_2302_01003
