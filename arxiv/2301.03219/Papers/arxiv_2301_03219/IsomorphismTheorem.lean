module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Krylov, Askar Tuganbaev, "Formal
   Matrix Rings: Isomorphism Problem", arXiv:2301.03219v1, https://arxiv.org/abs/2301.03219v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.OreLocalization.LeftOreDomain
public import PaperLib.RingTheory.SimpleModule.ExactAlgebra
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2301_03219.PrimeRadical

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Isomorphism Theorem for $(s1)$-Formal Matrix Rings

This module formalizes the main isomorphism results in Section 3 (, lines
130–165) of P. A. Krylov and A. A. Tuganbaev, *Formal Matrix Rings: Isomorphism Problem*
(`arXiv:2301.03219v1`), under standard Lean axioms.

## Main declarations

- `IsIndecomposableRing.matrix`: a full matrix ring `Matrix ι ι A` over a nonempty finite index
  type `ι` is indecomposable whenever `A` is an indecomposable ring.
- `RingEquiv.exists_equiv_factors_of_isIndecomposableRing`: uniqueness of factors up to
  bijection and ring isomorphism for direct products of indecomposable rings.
- `SatisfiesMatrixRankInvariance`, `satisfiesMatrixRankInvariance_of_injective_to_divisionRing`,
  `CommRing.satisfiesMatrixRankInvariance`, `IsLocalRing.satisfiesMatrixRankInvariance`,
  `IsLeftOreDomain.satisfiesMatrixRankInvariance`,
  `IsPrincipalIdealRing.satisfiesMatrixRankInvariance`,
  `IsRightPrincipalIdealRing.satisfiesMatrixRankInvariance`: the $(n, m)$-condition
  $M_n(R) \simeq+* M_m(R) \implies n = m$, proved for rings embedding into division rings,
  nontrivial commutative rings, local rings, left Ore domains, and left/right principal ideal
  domains.
- `theorem_3_1_part1`: Theorem 3.1.1, showing that isomorphic $(s1)$-formal matrix rings with
  $s \in P(R)$ over a ring whose quotient $R / P(R)$ is indecomposable and satisfies the
  $(n, m)$-condition have principal factor matrices with the same canonical form.
- `corollary_3_2`: Corollary 3.2, characterizing isomorphism of $K_1 / P(K_1)$ and $K_2 / P(K_2)$
  by equality of canonical forms of the principal factor matrices.
- `theorem_3_1_part2_of_two_blocks`, `theorem_3_1_part2_of_le_two`: Theorem 3.1.2 for $k \le 2$
  diagonal blocks (and for orders $n \le 2$).

## Source correspondence

- `main.tex`:
  - Line 138: `SatisfiesMatrixRankInvariance`,
    `satisfiesMatrixRankInvariance_of_injective_to_divisionRing`,
    `CommRing.satisfiesMatrixRankInvariance`, `IsLocalRing.satisfiesMatrixRankInvariance`,
    `IsLeftOreDomain.satisfiesMatrixRankInvariance`,
    `IsPrincipalIdealRing.satisfiesMatrixRankInvariance`,
    `IsRightPrincipalIdealRing.satisfiesMatrixRankInvariance`.
  - Line 140 & line 158: `IsIndecomposableRing.matrix`,
    `RingEquiv.exists_equiv_factors_of_isIndecomposableRing`.
  - Theorem 3.1.1 (lines 142–159): `theorem_3_1_part1`.
  - Theorem 3.1.2 (line 146 & line 160): `theorem_3_1_part2_of_two_blocks`,
    `theorem_3_1_part2_of_le_two`.
  - Corollary 3.2 (line 162): `corollary_3_2`.

## Formalization Notes

See `Papers/arxiv_2301_03219/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
and `Papers/arxiv_2301_03219/Counterexample.lean` for the scope of Theorem 3.1.2 when the principal
factor matrix has $k \ge 3$ diagonal blocks.
-/

public section

namespace Papers.arxiv_2301_03219

open scoped Matrix

universe u v w x

/-! ### 1. Indecomposability of Matrix Rings and Product Uniqueness -/

private lemma single_one_mul_apply {A : Type u} [Semiring A] {ι : Type v} [Fintype ι]
    [DecidableEq ι] (i j p q : ι) (M : Matrix ι ι A) :
    (Matrix.single i j (1 : A) * M) p q = if i = p then M j q else 0 := by
  rw [Matrix.mul_apply]
  by_cases hip : i = p
  · subst hip
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Ne.symm hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  · simp only [hip, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hip]

private lemma mul_single_one_apply {A : Type u} [Semiring A] {ι : Type v} [Fintype ι]
    [DecidableEq ι] (i j p q : ι) (M : Matrix ι ι A) :
    (M * Matrix.single i j (1 : A)) p q = if j = q then M p i else 0 := by
  rw [Matrix.mul_apply]
  by_cases hjq : j = q
  · subst hjq
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · simp only [hjq, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hjq]

/-- A full matrix ring `Matrix ι ι A` over a nonempty finite index type `ι` is indecomposable
whenever `A` is an indecomposable ring. -/
theorem IsIndecomposableRing.matrix {A : Type u} [Ring A] (hA : IsIndecomposableRing A)
    (ι : Type v) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsIndecomposableRing (Matrix ι ι A) := by
  obtain ⟨hnt, hcenter⟩ := hA
  have : Nontrivial A := hnt
  refine ⟨inferInstance, fun M hM_center hM_idem ↦ ?_⟩
  rw [Subsemiring.mem_center_iff] at hM_center
  have hoff : ∀ i j : ι, i ≠ j → M i j = 0 := by
    intro i j hij
    have hcomm := congrFun (congrFun (hM_center (Matrix.single j j (1 : A))) i) j
    rw [single_one_mul_apply, mul_single_one_apply] at hcomm
    simp only [hij.symm, ↓reduceIte] at hcomm
    exact hcomm.symm
  have hdiag : ∀ i j : ι, M i i = M j j := by
    intro i j
    have hcomm := congrFun (congrFun (hM_center (Matrix.single i j (1 : A))) i) j
    rw [single_one_mul_apply, mul_single_one_apply] at hcomm
    simp only [↓reduceIte] at hcomm
    exact hcomm.symm
  let i₀ : ι := Classical.arbitrary ι
  let e : A := M i₀ i₀
  have he_center : e ∈ Subsemiring.center A := by
    rw [Subsemiring.mem_center_iff]
    intro a
    have hcomm := congrFun (congrFun (hM_center (Matrix.single i₀ i₀ a)) i₀) i₀
    have hlhs : (Matrix.single i₀ i₀ a * M) i₀ i₀ = a * e := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
      · simp [e]
      · intro k _ hki
        simp [Ne.symm hki]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i₀))
    have hrhs : (M * Matrix.single i₀ i₀ a) i₀ i₀ = e * a := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
      · simp [e]
      · intro k _ hki
        simp [Ne.symm hki]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i₀))
    rwa [hlhs, hrhs] at hcomm
  have he_idem : IsIdempotentElem e := by
    have hsq := congrFun (congrFun hM_idem.eq i₀) i₀
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀] at hsq
    · exact hsq
    · intro k _ hki
      rw [hoff i₀ k (Ne.symm hki), zero_mul]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i₀))
  rcases hcenter e he_center he_idem with he0 | he1
  · left
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [hdiag i i₀]
      exact he0
    · exact hoff i j hij
  · right
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, hdiag i i₀]
      exact he1
    · rw [Matrix.one_apply_ne hij]
      exact hoff i j hij

section IndecomposableProduct

open TauCeti

private lemma image_coordinate_eq_zero_or_one_of_ind
    {ι : Type u} {κ : Type v} {A : ι → Type w} {B : κ → Type x}
    [∀ i, Ring (A i)] [∀ j, Ring (B j)]
    (hB : ∀ j, IsIndecomposableRing (B j))
    [DecidableEq ι] (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι) (j : κ) :
    f (Pi.single i (1 : A i)) j = 0 ∨ f (Pi.single i (1 : A i)) j = 1 := by
  have hsingle : Pi.single i (1 : A i) ∈ centralIdempotents (∀ i, A i) := by
    rw [mem_centralIdempotents_pi]
    intro k
    by_cases h : k = i
    · subst k
      simpa using (one_mem_centralIdempotents (R := A i))
    · simpa [Pi.single_eq_of_ne h] using (zero_mem_centralIdempotents (R := A k))
  have hmem := (mem_centralIdempotents_pi B).mp (f.map_mem_centralIdempotents hsingle) j
  have hpair := ((isIndecomposableRing_iff_centralIdempotents (B j)).mp (hB j)).2
  simpa [hpair] using hmem

private lemma image_single_one_of_coordinate_eq_one_of_ind
    {ι : Type u} {κ : Type v} {A : ι → Type w} {B : κ → Type x}
    [∀ i, Ring (A i)] [∀ j, Ring (B j)]
    (hA : ∀ i, IsIndecomposableRing (A i))
    [DecidableEq ι] [DecidableEq κ] [∀ j, Nontrivial (B j)]
    (f : (∀ i, A i) ≃+* (∀ j, B j)) {i : ι} {j : κ} (h : f (Pi.single i (1 : A i)) j = 1) :
    f (Pi.single i (1 : A i)) = Pi.single j (1 : B j) := by
  have hmul : Pi.single j (1 : B j) * f (Pi.single i (1 : A i)) = Pi.single j (1 : B j) := by
    rw [← Pi.single_mul_left, h, one_mul]
  have hpre := congrArg f.symm hmul
  rw [map_mul, f.symm_apply_apply, ← Pi.single_mul_right, mul_one] at hpre
  have hcoord : f.symm (Pi.single j (1 : B j)) i = 1 := by
    rcases image_coordinate_eq_zero_or_one_of_ind hA f.symm j i with hz | ho
    · rw [hz, Pi.single_zero] at hpre
      have hz' := congrArg f hpre
      have := congrFun hz' j
      simp at this
    · exact ho
  rw [hcoord] at hpre
  exact (congrArg f hpre).trans (f.apply_symm_apply _)

private lemma exists_image_single_one_of_ind
    {ι : Type u} {κ : Type v} {A : ι → Type w} {B : κ → Type x}
    [∀ i, Ring (A i)] [∀ j, Ring (B j)]
    (hA : ∀ i, IsIndecomposableRing (A i)) (hB : ∀ j, IsIndecomposableRing (B j))
    [DecidableEq ι] [DecidableEq κ] (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι) :
    ∃ j : κ, f (Pi.single i (1 : A i)) = Pi.single j (1 : B j) := by
  have : ∀ j, Nontrivial (B j) := fun j ↦ ((isIndecomposableRing_iff (B j)).mp (hB j)).1
  have : Nontrivial (A i) := ((isIndecomposableRing_iff (A i)).mp (hA i)).1
  have himage : f (Pi.single i (1 : A i)) ≠ 0 := by simp
  obtain ⟨j, hj⟩ := Function.ne_iff.mp himage
  exact ⟨j, image_single_one_of_coordinate_eq_one_of_ind hA f
    ((image_coordinate_eq_zero_or_one_of_ind hB f i j).resolve_left hj)⟩

private noncomputable def indTargetIndex
    {ι : Type u} {κ : Type v} {A : ι → Type w} {B : κ → Type x}
    [∀ i, Ring (A i)] [∀ j, Ring (B j)]
    (hA : ∀ i, IsIndecomposableRing (A i)) (hB : ∀ j, IsIndecomposableRing (B j))
    [DecidableEq ι] [DecidableEq κ] (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι) : κ :=
  (exists_image_single_one_of_ind hA hB f i).choose

private lemma image_single_one_indTargetIndex
    {ι : Type u} {κ : Type v} {A : ι → Type w} {B : κ → Type x}
    [∀ i, Ring (A i)] [∀ j, Ring (B j)]
    (hA : ∀ i, IsIndecomposableRing (A i)) (hB : ∀ j, IsIndecomposableRing (B j))
    [DecidableEq ι] [DecidableEq κ] (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι) :
    f (Pi.single i (1 : A i)) =
      Pi.single (indTargetIndex hA hB f i) (1 : B (indTargetIndex hA hB f i)) :=
  (exists_image_single_one_of_ind hA hB f i).choose_spec

private lemma indTargetIndex_bijective
    {ι : Type u} {κ : Type v} {A : ι → Type w} {B : κ → Type x}
    [∀ i, Ring (A i)] [∀ j, Ring (B j)]
    (hA : ∀ i, IsIndecomposableRing (A i)) (hB : ∀ j, IsIndecomposableRing (B j))
    [DecidableEq ι] [DecidableEq κ] (f : (∀ i, A i) ≃+* (∀ j, B j)) :
    Function.Bijective (indTargetIndex hA hB f) := by
  have : ∀ i, Nontrivial (A i) := fun i ↦ ((isIndecomposableRing_iff (A i)).mp (hA i)).1
  have : ∀ j, Nontrivial (B j) := fun j ↦ ((isIndecomposableRing_iff (B j)).mp (hB j)).1
  constructor
  · intro i i' h
    have hsingle : Pi.single i (1 : A i) = Pi.single i' (1 : A i') := f.injective (by
      rw [image_single_one_indTargetIndex hA hB, image_single_one_indTargetIndex hA hB, h])
    by_contra hi
    have := congrFun hsingle i
    simp [Pi.single_eq_of_ne hi] at this
  · intro j
    obtain ⟨i, hi⟩ := exists_image_single_one_of_ind hB hA f.symm j
    refine ⟨i, ?_⟩
    have hsingle :
        Pi.single (indTargetIndex hA hB f i) (1 : B (indTargetIndex hA hB f i)) =
          Pi.single j (1 : B j) := by
      rw [← image_single_one_indTargetIndex, ← hi, f.apply_symm_apply]
    by_contra hj
    have := congrFun hsingle j
    simp [Pi.single_eq_of_ne (Ne.symm hj)] at this

private noncomputable def indBlockEquiv
    {ι : Type u} {κ : Type v} {A : ι → Type w} {B : κ → Type x}
    [∀ i, Ring (A i)] [∀ j, Ring (B j)]
    (hA : ∀ i, IsIndecomposableRing (A i)) (hB : ∀ j, IsIndecomposableRing (B j))
    [DecidableEq ι] [DecidableEq κ] (f : (∀ i, A i) ≃+* (∀ j, B j)) : ι ≃ κ :=
  Equiv.ofBijective (indTargetIndex hA hB f) (indTargetIndex_bijective hA hB f)

private lemma image_single_one_indBlockEquiv
    {ι : Type u} {κ : Type v} {A : ι → Type w} {B : κ → Type x}
    [∀ i, Ring (A i)] [∀ j, Ring (B j)]
    (hA : ∀ i, IsIndecomposableRing (A i)) (hB : ∀ j, IsIndecomposableRing (B j))
    [DecidableEq ι] [DecidableEq κ] (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι) :
    f (Pi.single i (1 : A i)) =
      Pi.single (indBlockEquiv hA hB f i) (1 : B (indBlockEquiv hA hB f i)) :=
  image_single_one_indTargetIndex hA hB f i

private lemma map_single_eq_single_of_ind
    {ι : Type u} {κ : Type v} {A : ι → Type w} {B : κ → Type x}
    [∀ i, Ring (A i)] [∀ j, Ring (B j)]
    (hA : ∀ i, IsIndecomposableRing (A i)) (hB : ∀ j, IsIndecomposableRing (B j))
    [DecidableEq ι] [DecidableEq κ] (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι) (x : A i) :
    f (Pi.single i x) =
      Pi.single (indBlockEquiv hA hB f i) (f (Pi.single i x) (indBlockEquiv hA hB f i)) := by
  have hmul : Pi.single i (1 : A i) * Pi.single i x = Pi.single i x := by
    rw [← Pi.single_mul, one_mul]
  have h := congrArg f hmul
  rw [map_mul, image_single_one_indBlockEquiv, ← Pi.single_mul_left, one_mul] at h
  exact h.symm

private lemma symm_map_single_eq_single_of_ind
    {ι : Type u} {κ : Type v} {A : ι → Type w} {B : κ → Type x}
    [∀ i, Ring (A i)] [∀ j, Ring (B j)]
    (hA : ∀ i, IsIndecomposableRing (A i)) (hB : ∀ j, IsIndecomposableRing (B j))
    [DecidableEq ι] [DecidableEq κ] (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι)
    (y : B (indBlockEquiv hA hB f i)) :
    f.symm (Pi.single (indBlockEquiv hA hB f i) y) =
      Pi.single i (f.symm (Pi.single (indBlockEquiv hA hB f i) y) i) := by
  have hcoord :
      f.symm (Pi.single (indBlockEquiv hA hB f i) (1 : B (indBlockEquiv hA hB f i))) =
        Pi.single i (1 : A i) := by
    rw [← image_single_one_indBlockEquiv, f.symm_apply_apply]
  have hmul :
      Pi.single (indBlockEquiv hA hB f i) (1 : B (indBlockEquiv hA hB f i)) *
        Pi.single (indBlockEquiv hA hB f i) y =
      Pi.single (indBlockEquiv hA hB f i) y := by
    rw [← Pi.single_mul, one_mul]
  have h := congrArg f.symm hmul
  rw [map_mul, hcoord, ← Pi.single_mul_left, one_mul] at h
  exact h.symm

private noncomputable def indFactorRingEquiv
    {ι : Type u} {κ : Type v} {A : ι → Type w} {B : κ → Type x}
    [∀ i, Ring (A i)] [∀ j, Ring (B j)]
    (hA : ∀ i, IsIndecomposableRing (A i)) (hB : ∀ j, IsIndecomposableRing (B j))
    [DecidableEq ι] [DecidableEq κ] (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι) :
    A i ≃+* B (indBlockEquiv hA hB f i) where
  toFun x := f (Pi.single i x) (indBlockEquiv hA hB f i)
  invFun y := f.symm (Pi.single (indBlockEquiv hA hB f i) y) i
  map_add' x y := by rw [Pi.single_add, map_add]; rfl
  map_mul' x y := by rw [Pi.single_mul, map_mul]; rfl
  left_inv x := by
    have h := congrFun (congrArg f.symm (map_single_eq_single_of_ind hA hB f i x)) i
    rw [f.symm_apply_apply, Pi.single_eq_same] at h
    exact h.symm
  right_inv y := by
    have h := congrFun (congrArg f (symm_map_single_eq_single_of_ind hA hB f i y))
      (indBlockEquiv hA hB f i)
    rw [f.apply_symm_apply, Pi.single_eq_same] at h
    exact h.symm

/-- A ring isomorphism between arbitrary direct products of indecomposable rings induces a
bijection of index sets and ring isomorphisms between corresponding factors. -/
theorem RingEquiv.exists_equiv_factors_of_isIndecomposableRing
    {ι : Type u} {κ : Type v} {A : ι → Type w} {B : κ → Type x}
    [∀ i, Ring (A i)] [∀ j, Ring (B j)]
    (hA : ∀ i, IsIndecomposableRing (A i)) (hB : ∀ j, IsIndecomposableRing (B j))
    (f : (∀ i, A i) ≃+* (∀ j, B j)) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (A i ≃+* B (σ i)) := by
  classical
  exact ⟨indBlockEquiv hA hB f, fun i ↦ ⟨indFactorRingEquiv hA hB f i⟩⟩

end IndecomposableProduct

/-! ### 2. The $(n, m)$-Condition (`SatisfiesMatrixRankInvariance`) -/

/-- A unital associative ring `R` satisfies the **$(n, m)$-condition**
(`SatisfiesMatrixRankInvariance R`) if `Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin m) (Fin m) R`
with `0 < n` and `0 < m` implies `n = m`. -/
def SatisfiesMatrixRankInvariance (R : Type u) [Ring R] : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m →
    Nonempty (Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin m) (Fin m) R) → n = m

/-- Definitional expansion of `SatisfiesMatrixRankInvariance`. -/
theorem satisfiesMatrixRankInvariance_def (R : Type u) [Ring R] :
    SatisfiesMatrixRankInvariance R ↔
      ∀ n m : ℕ, 0 < n → 0 < m →
        Nonempty (Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin m) (Fin m) R) → n = m := by
  rw [SatisfiesMatrixRankInvariance]

/-- Simplification characterization of `SatisfiesMatrixRankInvariance`. -/
@[simp]
theorem satisfiesMatrixRankInvariance_iff (R : Type u) [Ring R] :
    SatisfiesMatrixRankInvariance R ↔
      ∀ n m : ℕ, 0 < n → 0 < m →
        Nonempty (Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin m) (Fin m) R) → n = m :=
  Iff.rfl

/-- `SatisfiesMatrixRankInvariance` is invariant under ring isomorphism. -/
theorem RingEquiv.satisfiesMatrixRankInvariance {R : Type u} {S : Type v} [Ring R] [Ring S]
    (e : R ≃+* S) (hR : SatisfiesMatrixRankInvariance R) :
    SatisfiesMatrixRankInvariance S := by
  intro n m hn hm ⟨φ⟩
  refine hR n m hn hm ⟨?_⟩
  exact (e.mapMatrix).trans (φ.trans e.symm.mapMatrix)

private def matrixQuotientHom {R : Type u} [Ring R] (ι : Type v) [Fintype ι] [DecidableEq ι]
    (I : TwoSidedIdeal R) :
    Matrix ι ι R →+* Matrix ι ι (R ⧸ I) where
  toFun A := A.map (TwoSidedIdeal.Quotient.mk I)
  map_one' := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  map_mul' A B := by
    ext i j
    simp [Matrix.mul_apply]
  map_zero' := by
    ext i j
    simp
  map_add' A B := by
    ext i j
    simp

private lemma matrixQuotientHom_surjective {R : Type u} [Ring R] (ι : Type v)
    [Fintype ι] [DecidableEq ι] (I : TwoSidedIdeal R) :
    Function.Surjective (matrixQuotientHom ι I) := by
  classical
  intro B
  refine ⟨Matrix.of fun i j ↦ Classical.choose (TwoSidedIdeal.Quotient.mk_surjective I (B i j)), ?_⟩
  ext i j
  exact Classical.choose_spec (TwoSidedIdeal.Quotient.mk_surjective I (B i j))

private lemma ker_matrixQuotientHom {R : Type u} [Ring R] (ι : Type v)
    [Fintype ι] [DecidableEq ι] (I : TwoSidedIdeal R) :
    TwoSidedIdeal.ker (matrixQuotientHom ι I).toNonUnitalRingHom = I.matrix ι := by
  ext A
  rw [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_matrix]
  change matrixQuotientHom ι I A = 0 ↔ _
  simp only [← Matrix.ext_iff, matrixQuotientHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.map_apply, Matrix.zero_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]

private noncomputable def matrixQuotientRingEquiv {R : Type u} [Ring R] (ι : Type v)
    [Fintype ι] [DecidableEq ι] (I : TwoSidedIdeal R) :
    (Matrix ι ι R) ⧸ (I.matrix ι) ≃+* Matrix ι ι (R ⧸ I) :=
  (TwoSidedIdeal.quotEquivOfEq (ker_matrixQuotientHom ι I).symm).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective
      (matrixQuotientHom ι I).toNonUnitalRingHom
      (matrixQuotientHom_surjective ι I))

private lemma card_le_of_orthogonal_idempotents_matrix_divisionRing
    {D : Type v} [DivisionRing D] {n m : ℕ}
    (p : Fin n → Matrix (Fin m) (Fin m) D)
    (hp_ne : ∀ i, p i ≠ 0)
    (hp_idem : ∀ i, p i * p i = p i)
    (hp_orth : ∀ i j, i ≠ j → p i * p j = 0) :
    n ≤ m := by
  have hex_vec : ∀ i : Fin n, ∃ v : Fin m → D, p i *ᵥ v ≠ 0 := by
    intro i
    by_contra! hall
    apply hp_ne i
    ext r c
    have hrc := congrFun (hall (Pi.single c 1)) r
    simpa [Matrix.mulVec_single, Pi.zero_apply] using hrc
  let v : Fin n → Fin m → D := fun i ↦ (hex_vec i).choose
  let w : Fin n → Fin m → D := fun i ↦ p i *ᵥ v i
  have hw_ne : ∀ i : Fin n, w i ≠ 0 := fun i ↦ (hex_vec i).choose_spec
  have hw_eig : ∀ i : Fin n, p i *ᵥ w i = w i := by
    intro i
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, hp_idem i]
  have hw_orth : ∀ i j : Fin n, i ≠ j → p j *ᵥ w i = 0 := by
    intro i j hij
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, hp_orth j i (Ne.symm hij), Matrix.zero_mulVec]
  have hw_linInd : LinearIndependent Dᵐᵒᵖ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hmul : p j *ᵥ (∑ i : Fin n, c i • w i) = 0 := by
      rw [hc, Matrix.mulVec_zero]
    have hsum : p j *ᵥ (∑ i : Fin n, c i • w i) = c j • w j := by
      rw [Matrix.mulVec_sum, Finset.sum_eq_single j]
      · ext r
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop]
        have h1 : (∑ k : Fin m, p j r k * (w j k * (c j).unop)) =
            (∑ k : Fin m, p j r k * w j k) * (c j).unop := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_assoc]
        rw [h1]
        have heig := congrFun (hw_eig j) r
        simpa [Matrix.mulVec, dotProduct] using congrArg (· * (c j).unop) heig
      · intro i _ hij
        ext r
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
          Pi.zero_apply]
        have h1 : (∑ k : Fin m, p j r k * (w i k * (c i).unop)) =
            (∑ k : Fin m, p j r k * w i k) * (c i).unop := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_assoc]
        rw [h1]
        have horth := congrFun (hw_orth i j hij) r
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at horth
        rw [horth, zero_mul]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [hsum] at hmul
    obtain ⟨r, hr⟩ := Function.ne_iff.mp (hw_ne j)
    have hcoord := congrFun hmul r
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, Pi.zero_apply, mul_eq_zero] at hcoord
    exact MulOpposite.unop_injective (hcoord.resolve_left hr)
  let toOp : (Fin m → D) ≃ₗ[Dᵐᵒᵖ] (Fin m → Dᵐᵒᵖ) :=
    { toFun := fun u i ↦ MulOpposite.op (u i)
      invFun := fun u i ↦ (u i).unop
      left_inv := fun u ↦ by ext i; rfl
      right_inv := fun u ↦ by ext i; rfl
      map_add' := fun u₁ u₂ ↦ by ext i; rfl
      map_smul' := fun d u ↦ by ext i; simp }
  have hw'_linInd : LinearIndependent Dᵐᵒᵖ (fun i ↦ toOp (w i)) :=
    hw_linInd.map' toOp.toLinearMap (LinearEquiv.ker toOp)
  have hcard := hw'_linInd.fintype_card_le_finrank
  simpa only [Module.finrank_pi, Fintype.card_fin] using hcard

private lemma single_one_idem {R : Type u} [Ring R] {n : ℕ} (i : Fin n) :
    Matrix.single i i (1 : R) * Matrix.single i i (1 : R) = Matrix.single i i (1 : R) := by
  ext r c
  rw [single_one_mul_apply]
  by_cases hir : i = r <;> simp [hir]

private lemma single_one_orth {R : Type u} [Ring R] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Matrix.single i i (1 : R) * Matrix.single j j (1 : R) = 0 := by
  ext r c
  rw [single_one_mul_apply]
  by_cases hir : i = r
  · subst hir
    simp only [↓reduceIte, Matrix.zero_apply]
    exact Matrix.single_apply_of_ne j j (1 : R) i c (fun h ↦ hij h.1.symm)
  · simp [hir]

private lemma card_le_of_matrix_ringEquiv_divisionRing {D₁ : Type u} {D₂ : Type v}
    [DivisionRing D₁] [DivisionRing D₂] {n m : ℕ}
    (φ : Matrix (Fin n) (Fin n) D₁ ≃+* Matrix (Fin m) (Fin m) D₂) :
    n ≤ m := by
  refine card_le_of_orthogonal_idempotents_matrix_divisionRing
    (fun i ↦ φ (Matrix.single i i (1 : D₁))) ?_ ?_ ?_
  · intro i hp0
    have hs0 : Matrix.single i i (1 : D₁) = 0 := φ.injective (hp0.trans (map_zero φ).symm)
    have h1 := congrFun (congrFun hs0 i) i
    simp at h1
  · intro i
    rw [← map_mul, single_one_idem]
  · intro i j hij
    rw [← map_mul, single_one_orth hij, map_zero]

private lemma divisionRing_matrix_rank_eq {D₁ : Type u} {D₂ : Type v}
    [DivisionRing D₁] [DivisionRing D₂] {n m : ℕ}
    (φ : Matrix (Fin n) (Fin n) D₁ ≃+* Matrix (Fin m) (Fin m) D₂) :
    n = m :=
  le_antisymm (card_le_of_matrix_ringEquiv_divisionRing φ)
    (card_le_of_matrix_ringEquiv_divisionRing φ.symm)

private lemma card_le_of_matrix_ringEquiv_of_injective_to_divisionRing
    {R : Type u} {D : Type v} [Ring R] [Nontrivial R] [DivisionRing D]
    (f : R →+* D) (hf : Function.Injective f) {n m : ℕ}
    (φ : Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin m) (Fin m) R) :
    n ≤ m := by
  let g : Matrix (Fin m) (Fin m) R →+* Matrix (Fin m) (Fin m) D := f.mapMatrix
  refine card_le_of_orthogonal_idempotents_matrix_divisionRing
    (fun i ↦ g (φ (Matrix.single i i (1 : R)))) ?_ ?_ ?_
  · intro i hp0
    have hsingle : Matrix.single i i (1 : R) ≠ 0 := by
      intro hs0
      have h1 := congrFun (congrFun hs0 i) i
      simp at h1
    have hφ : φ (Matrix.single i i (1 : R)) ≠ 0 :=
      fun h ↦ hsingle (φ.injective (h.trans (map_zero φ).symm))
    apply hφ
    ext r c
    apply hf
    have hrc := congrFun (congrFun hp0 r) c
    simpa [g, RingHom.mapMatrix_apply, map_zero] using hrc
  · intro i
    rw [← map_mul g, ← map_mul φ, single_one_idem]
  · intro i j hij
    rw [← map_mul g, ← map_mul φ, single_one_orth hij, map_zero φ, map_zero g]

/-- Any nontrivial ring admitting an injective ring homomorphism into a division ring satisfies
the $(n, m)$-condition. -/
theorem satisfiesMatrixRankInvariance_of_injective_to_divisionRing
    {R : Type u} {D : Type v} [Ring R] [Nontrivial R] [DivisionRing D]
    (f : R →+* D) (hf : Function.Injective f) :
    SatisfiesMatrixRankInvariance R := by
  intro n m _ _ ⟨φ⟩
  exact le_antisymm
    (card_le_of_matrix_ringEquiv_of_injective_to_divisionRing f hf φ)
    (card_le_of_matrix_ringEquiv_of_injective_to_divisionRing f hf φ.symm)

/-- Every left Ore domain satisfies the $(n, m)$-condition. -/
theorem IsLeftOreDomain.satisfiesMatrixRankInvariance
    {R : Type u} [Ring R] (h : IsLeftOreDomain R) :
    SatisfiesMatrixRankInvariance R := by
  have : IsDomain R := h.toIsDomain
  let _ : OreLocalization.OreSet (nonZeroDivisors R) := h.oreSetNonZeroDivisors
  exact satisfiesMatrixRankInvariance_of_injective_to_divisionRing
    (OreLocalization.numeratorRingHom : R →+* GoldieQuotient R)
    GoldieQuotient.numeratorRingHom_injective

/-- Every left principal ideal domain satisfies the $(n, m)$-condition. -/
theorem IsPrincipalIdealRing.satisfiesMatrixRankInvariance
    {R : Type u} [Ring R] [IsDomain R] [IsPrincipalIdealRing R] :
    SatisfiesMatrixRankInvariance R :=
  Papers.arxiv_2301_03219.IsLeftOreDomain.satisfiesMatrixRankInvariance
    (_root_.IsNoetherianRing.isLeftOreDomain (R := R))

private def matrixOppositeTransposeRingEquiv {R : Type u} [Ring R] {n : ℕ} :
    (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ ≃+* Matrix (Fin n) (Fin n) Rᵐᵒᵖ where
  toFun M := M.unop.transpose.map MulOpposite.op
  invFun M := MulOpposite.op (M.transpose.map MulOpposite.unop)
  left_inv M := MulOpposite.unop_injective <| by ext i j; rfl
  right_inv M := by ext i j; rfl
  map_mul' A B := by
    ext i j
    simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.mul_apply,
      MulOpposite.unop_mul]
    rw [← MulOpposite.opAddEquiv_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rfl
  map_add' A B := by ext i j; rfl

private lemma satisfiesMatrixRankInvariance_of_mulOpposite
    {R : Type u} [Ring R] (h : SatisfiesMatrixRankInvariance Rᵐᵒᵖ) :
    SatisfiesMatrixRankInvariance R := by
  intro n m hn hm ⟨φ⟩
  refine h n m hn hm ⟨?_⟩
  let φop : (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ ≃+* (Matrix (Fin m) (Fin m) R)ᵐᵒᵖ :=
    { toFun := fun M ↦ MulOpposite.op (φ M.unop)
      invFun := fun M ↦ MulOpposite.op (φ.symm M.unop)
      left_inv := fun M ↦ MulOpposite.unop_injective (φ.symm_apply_apply M.unop)
      right_inv := fun M ↦ MulOpposite.unop_injective (φ.apply_symm_apply M.unop)
      map_mul' := fun A B ↦ MulOpposite.unop_injective (map_mul φ B.unop A.unop)
      map_add' := fun A B ↦ MulOpposite.unop_injective (map_add φ A.unop B.unop) }
  exact matrixOppositeTransposeRingEquiv.symm.trans
    (φop.trans matrixOppositeTransposeRingEquiv)

/-- Every right principal ideal domain (`[IsDomain R] [IsPrincipalIdealRing Rᵐᵒᵖ]`) satisfies the
$(n, m)$-condition. -/
theorem IsRightPrincipalIdealRing.satisfiesMatrixRankInvariance
    {R : Type u} [Ring R] [IsDomain R] [IsPrincipalIdealRing Rᵐᵒᵖ] :
    SatisfiesMatrixRankInvariance R :=
  satisfiesMatrixRankInvariance_of_mulOpposite
    IsPrincipalIdealRing.satisfiesMatrixRankInvariance

private lemma exists_maximal_quotient_matrix_equiv {R : Type u} [Ring R] [Nontrivial R]
    {n m : ℕ} [NeZero n] [NeZero m]
    (e : Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin m) (Fin m) R) :
    ∃ (M M' : TwoSidedIdeal R), M.IsMaximal ∧ M'.IsMaximal ∧
      Nonempty (Matrix (Fin n) (Fin n) (R ⧸ M) ≃+* Matrix (Fin m) (Fin m) (R ⧸ M')) := by
  obtain ⟨M, hM⟩ := TwoSidedIdeal.exists_isMaximal R
  have hMn : (M.matrix (Fin n)).IsMaximal := TwoSidedIdeal.matrix_isMaximal_iff.mpr hM
  let Q : TwoSidedIdeal (Matrix (Fin m) (Fin m) R) :=
    (M.matrix (Fin n)).map e.toNonUnitalRingHom
  let f : Matrix (Fin n) (Fin n) R →ₙ+* (Matrix (Fin m) (Fin m) R) ⧸ Q :=
    (TwoSidedIdeal.Quotient.mk Q).comp e.toNonUnitalRingHom
  have hsurj : Function.Surjective f :=
    (TwoSidedIdeal.Quotient.mk_surjective Q).comp e.surjective
  have hker : TwoSidedIdeal.ker f = M.matrix (Fin n) := by
    ext A
    rw [TwoSidedIdeal.mem_ker]
    change TwoSidedIdeal.Quotient.mk Q (e.toNonUnitalRingHom A) = 0 ↔
      A ∈ TwoSidedIdeal.matrix (Fin n) M
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem,
      ← TwoSidedIdeal.mem_comap (f := e.toNonUnitalRingHom)]
    have hcm : Q.comap e.toNonUnitalRingHom = M.matrix (Fin n) := by
      rw [TwoSidedIdeal.comap_map_of_surjective e.toNonUnitalRingHom e.surjective, sup_eq_left]
      intro B hB
      rw [TwoSidedIdeal.mem_ker] at hB
      change e B = 0 at hB
      rw [map_eq_zero_iff e e.injective] at hB
      rw [hB]
      exact (M.matrix (Fin n)).zero_mem
    rw [hcm]
  let eqv₁ : ((Matrix (Fin n) (Fin n) R) ⧸ (M.matrix (Fin n))) ≃+*
      ((Matrix (Fin m) (Fin m) R) ⧸ Q) :=
    (TwoSidedIdeal.quotEquivOfEq hker.symm).trans
      (TwoSidedIdeal.quotientKerEquivOfSurjective f hsurj)
  have hQ : Q.IsMaximal := by
    rw [TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient]
    have hsimple : IsSimpleRing ((Matrix (Fin n) (Fin n) R) ⧸ (M.matrix (Fin n))) :=
      TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient.mp hMn
    have : Nontrivial ((Matrix (Fin m) (Fin m) R) ⧸ Q) := eqv₁.symm.toEquiv.nontrivial
    refine IsSimpleRing.of_eq_bot_or_eq_top fun L ↦ ?_
    rcases hsimple.simple.eq_bot_or_eq_top (L.comap eqv₁.toNonUnitalRingHom) with hbot | htop
    · left
      rw [← TwoSidedIdeal.map_comap_of_surjective eqv₁.toNonUnitalRingHom eqv₁.surjective L,
        hbot, TwoSidedIdeal.map_bot]
    · right
      rw [← TwoSidedIdeal.map_comap_of_surjective eqv₁.toNonUnitalRingHom eqv₁.surjective L,
        htop, TwoSidedIdeal.map_top_of_surjective eqv₁.toNonUnitalRingHom eqv₁.surjective]
  let M' : TwoSidedIdeal R := TwoSidedIdeal.orderIsoMatrix.symm Q
  have hM'_eq : M'.matrix (Fin m) = Q := TwoSidedIdeal.orderIsoMatrix.apply_symm_apply Q
  have hM' : M'.IsMaximal :=
    TwoSidedIdeal.matrix_isMaximal_iff.mp (hM'_eq.symm ▸ hQ)
  refine ⟨M, M', hM, hM', ⟨?_⟩⟩
  exact (matrixQuotientRingEquiv (Fin n) M).symm.trans
    (eqv₁.trans ((TwoSidedIdeal.quotEquivOfEq hM'_eq.symm).trans
      (matrixQuotientRingEquiv (Fin m) M')))

private noncomputable def commQuotientEquivAsIdeal {R : Type u} [CommRing R] (J : TwoSidedIdeal R) :
    (R ⧸ J) ≃+* (R ⧸ J.asIdeal) := by
  have hker : TwoSidedIdeal.ker (Ideal.Quotient.mk J.asIdeal).toNonUnitalRingHom = J := by
    ext x
    rw [TwoSidedIdeal.mem_ker]
    change Ideal.Quotient.mk J.asIdeal x = 0 ↔ x ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  exact (TwoSidedIdeal.quotEquivOfEq hker.symm).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective
      (Ideal.Quotient.mk J.asIdeal).toNonUnitalRingHom Ideal.Quotient.mk_surjective)

/-- Every nontrivial commutative ring satisfies the $(n, m)$-condition. -/
theorem CommRing.satisfiesMatrixRankInvariance {R : Type u} [CommRing R] [Nontrivial R] :
    SatisfiesMatrixRankInvariance R := by
  intro n m hn hm ⟨e⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨M, M', hM, hM', ⟨φ⟩⟩ := exists_maximal_quotient_matrix_equiv e
  have hm₁ : M.asIdeal.IsMaximal := TwoSidedIdeal.isMaximal_iff_asIdeal_isMaximal.mp hM
  have hm₂ : M'.asIdeal.IsMaximal := TwoSidedIdeal.isMaximal_iff_asIdeal_isMaximal.mp hM'
  let : Field (R ⧸ M.asIdeal) := Ideal.Quotient.field M.asIdeal
  let : Field (R ⧸ M'.asIdeal) := Ideal.Quotient.field M'.asIdeal
  let φ' : Matrix (Fin n) (Fin n) (R ⧸ M.asIdeal) ≃+*
      Matrix (Fin m) (Fin m) (R ⧸ M'.asIdeal) :=
    (commQuotientEquivAsIdeal M).symm.mapMatrix.trans
      (φ.trans (commQuotientEquivAsIdeal M').mapMatrix)
  exact divisionRing_matrix_rank_eq φ'

private lemma isUnit_of_mul_eq_one_of_isLocalRing {R : Type u} [Ring R] [IsLocalRing R]
    {a b : R} (hab : a * b = 1) : IsUnit a := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (b * a) with hu | hu
  · obtain ⟨u, hu⟩ := hu
    refine ⟨⟨a, (↑u⁻¹ : R) * b, ?_, ?_⟩, rfl⟩
    · calc
        a * ((↑u⁻¹ : R) * b) = a * ((↑u⁻¹ : R) * ((b * a) * b)) := by
          rw [mul_assoc b a b, hab, mul_one]
        _ = a * (((↑u⁻¹ : R) * (b * a)) * b) := by simp only [mul_assoc]
        _ = a * (((↑u⁻¹ : R) * ↑u) * b) := by rw [hu]
        _ = 1 := by simp [hab]
    · calc
        ((↑u⁻¹ : R) * b) * a = (↑u⁻¹ : R) * (b * a) := by simp only [mul_assoc]
        _ = (↑u⁻¹ : R) * ↑u := by rw [hu]
        _ = 1 := Units.inv_mul u
  · obtain ⟨u, hu⟩ := hu
    have ha0 : a = 0 := by
      have hmul : a * (1 - b * a) = 0 := by
        calc
          a * (1 - b * a) = a - (a * b) * a := by rw [mul_sub, mul_one, mul_assoc]
          _ = a - 1 * a := by rw [hab]
          _ = 0 := by simp
      calc
        a = a * (↑u * ↑u⁻¹) := by simp
        _ = (a * ↑u) * ↑u⁻¹ := by simp only [mul_assoc]
        _ = (a * (1 - b * a)) * ↑u⁻¹ := by rw [hu]
        _ = 0 := by rw [hmul, zero_mul]
    rw [ha0, zero_mul] at hab
    exact False.elim (zero_ne_one hab)

private lemma isUnit_left_of_isUnit_mul_of_isLocalRing {R : Type u} [Ring R] [IsLocalRing R]
    {a b : R} (hab : IsUnit (a * b)) : IsUnit a := by
  obtain ⟨u, hu⟩ := hab
  exact isUnit_of_mul_eq_one_of_isLocalRing (b := b * ↑u⁻¹) (by
    calc
      a * (b * ↑u⁻¹) = (a * b) * ↑u⁻¹ := by simp only [mul_assoc]
      _ = ↑u * ↑u⁻¹ := by rw [hu]
      _ = 1 := Units.mul_inv u)

private lemma isUnit_right_of_isUnit_mul_of_isLocalRing {R : Type u} [Ring R] [IsLocalRing R]
    {a b : R} (hab : IsUnit (a * b)) : IsUnit b := by
  obtain ⟨v, hv⟩ := isUnit_left_of_isUnit_mul_of_isLocalRing hab
  obtain ⟨u, hu⟩ := hab
  refine ⟨⟨b, (↑u⁻¹ : R) * ↑v, ?_, ?_⟩, rfl⟩
  · calc
      b * ((↑u⁻¹ : R) * ↑v) = (↑v⁻¹ * ↑v) * (b * ((↑u⁻¹ : R) * ↑v)) := by simp
      _ = ↑v⁻¹ * (((↑v * b) * ↑u⁻¹) * ↑v) := by simp only [mul_assoc]
      _ = ↑v⁻¹ * (((a * b) * ↑u⁻¹) * ↑v) := by rw [hv]
      _ = ↑v⁻¹ * ((↑u * ↑u⁻¹) * ↑v) := by rw [hu]
      _ = 1 := by simp
  · calc
      ((↑u⁻¹ : R) * ↑v) * b = ↑u⁻¹ * (↑v * b) := by simp only [mul_assoc]
      _ = ↑u⁻¹ * (a * b) := by rw [hv]
      _ = ↑u⁻¹ * ↑u := by rw [hu]
      _ = 1 := Units.inv_mul u

private def localNonUnitsIdeal (R : Type u) [Ring R] [IsLocalRing R] : TwoSidedIdeal R :=
  TwoSidedIdeal.mk'
    {y : R | ¬ IsUnit y}
    not_isUnit_zero
    (fun {y z} hy hz hyz ↦ by
      obtain ⟨u, hu⟩ := hyz
      have hsum : (↑u⁻¹ : R) * y + (↑u⁻¹ : R) * z = 1 := by
        rw [← mul_add, ← hu, Units.inv_mul]
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (hsum ▸ isUnit_one) with hy' | hz'
      · exact hy (isUnit_right_of_isUnit_mul_of_isLocalRing hy')
      · exact hz (isUnit_right_of_isUnit_mul_of_isLocalRing hz'))
    (fun {y} hy hneg ↦ hy (neg_neg y ▸ hneg.neg))
    (fun {_ y} hy hry ↦ hy (isUnit_right_of_isUnit_mul_of_isLocalRing hry))
    (fun {y _} hy hyr ↦ hy (isUnit_left_of_isUnit_mul_of_isLocalRing hyr))

private lemma eq_localNonUnitsIdeal_of_isMaximal {R : Type u} [Ring R] [IsLocalRing R]
    {M : TwoSidedIdeal R} (hM : M.IsMaximal) : M = localNonUnitsIdeal R := by
  have hle : M ≤ localNonUnitsIdeal R := by
    intro x hx
    rw [localNonUnitsIdeal, TwoSidedIdeal.mem_mk']
    intro hu
    obtain ⟨u, rfl⟩ := hu
    exact hM.ne_top ((M.one_mem_iff).mp (by
      simpa using M.mul_mem_right (u : R) (↑u⁻¹ : R) hx))
  have hne_top : localNonUnitsIdeal R ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ localNonUnitsIdeal R := htop ▸ TwoSidedIdeal.mem_top R
    rw [localNonUnitsIdeal, TwoSidedIdeal.mem_mk'] at h1
    exact h1 isUnit_one
  exact hM.eq_of_le hne_top hle

/-- Every local ring satisfies the $(n, m)$-condition. -/
theorem IsLocalRing.satisfiesMatrixRankInvariance {R : Type u} [Ring R] [IsLocalRing R] :
    SatisfiesMatrixRankInvariance R := by
  classical
  intro n m hn hm ⟨e⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨M, M', hM, hM', ⟨φ⟩⟩ := exists_maximal_quotient_matrix_equiv e
  have hMM' : M = M' :=
    (eq_localNonUnitsIdeal_of_isMaximal hM).trans (eq_localNonUnitsIdeal_of_isMaximal hM').symm
  subst hMM'
  have : Nontrivial (R ⧸ M) := TwoSidedIdeal.nontrivial_quotient_iff.mpr hM.ne_top
  have hMeq : M = localNonUnitsIdeal R := eq_localNonUnitsIdeal_of_isMaximal hM
  have hunit_of_mk_ne : ∀ x : R ⧸ M, x ≠ 0 →
      ∃ a : R, TwoSidedIdeal.Quotient.mk M a = x ∧ IsUnit a := by
    intro x hx
    obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective M x
    refine ⟨a, rfl, ?_⟩
    by_contra hnu
    apply hx
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, hMeq, localNonUnitsIdeal, TwoSidedIdeal.mem_mk']
    exact hnu
  let : DivisionRing (R ⧸ M) :=
    { toRing := inferInstance
      inv := fun x ↦
        if hx : x = 0 then 0
        else TwoSidedIdeal.Quotient.mk M (↑(hunit_of_mk_ne x hx).choose_spec.2.unit⁻¹ : R)
      exists_pair_ne := exists_pair_ne (R ⧸ M)
      mul_inv_cancel := fun x hx ↦ by
        split_ifs with h0
        · exact False.elim (hx h0)
        · let a := (hunit_of_mk_ne x hx).choose
          have ha : TwoSidedIdeal.Quotient.mk M a = x := (hunit_of_mk_ne x hx).choose_spec.1
          have hu : IsUnit a := (hunit_of_mk_ne x hx).choose_spec.2
          rw (occs := .pos [1]) [← ha]
          change TwoSidedIdeal.Quotient.mk M a *
            TwoSidedIdeal.Quotient.mk M (↑hu.unit⁻¹ : R) = 1
          rw [← map_mul (TwoSidedIdeal.Quotient.mk M), hu.mul_val_inv]
          simp
      inv_zero := by simp
      nnqsmul := _
      nnqsmul_def := fun _ _ ↦ rfl
      qsmul := _
      qsmul_def := fun _ _ ↦ rfl }
  exact divisionRing_matrix_rank_eq φ

/-! ### 3. Theorem 3.1 and Corollary 3.2 -/

private def matrixReindexRingEquiv {R : Type u} [Semiring R] {ι : Type v} {κ : Type w}
    [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    Matrix ι ι R ≃+* Matrix κ κ R where
  toFun M := M.submatrix e.symm e.symm
  invFun M := M.submatrix e e
  left_inv M := by ext i j; simp
  right_inv M := by ext i j; simp
  map_mul' A B := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (e.symm.sum_comp fun k ↦ A (e.symm i) k * B k (e.symm j)).symm
  map_add' A B := by ext i j; rfl

private lemma ne_one_of_mem_ringPrimeRadical_of_nontrivial {R : Type v} [Ring R] {s : R}
    (hs : s ∈ ringPrimeRadical R) (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R)) :
    s ≠ 1 := by
  intro h1
  have htop : ringPrimeRadical R = ⊤ :=
    (ringPrimeRadical R).one_mem_iff.mp (h1 ▸ hs)
  exact (TwoSidedIdeal.nontrivial_quotient_iff.mp hR_nt) htop

private lemma not_isUnit_of_mem_ringPrimeRadical_of_nontrivial {R : Type v} [Ring R] {s : R}
    (hs : s ∈ ringPrimeRadical R) (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R)) :
    ¬ IsUnit s := by
  rintro ⟨u, rfl⟩
  have h1 : (1 : R) ∈ ringPrimeRadical R := by
    simpa using (ringPrimeRadical R).mul_mem_right (u : R) (↑u⁻¹ : R) hs
  exact (TwoSidedIdeal.nontrivial_quotient_iff.mp hR_nt)
    ((ringPrimeRadical R).one_mem_iff.mp h1)

private lemma sameCanonicalForm_of_quotient_ringEquiv {n : ℕ} {R : Type v} [Ring R] {s : R}
    {fs₁ fs₂ : FactorSystem (Fin n) R}
    (hind : IsIndecomposableRing (R ⧸ ringPrimeRadical R))
    (hnm : SatisfiesMatrixRankInvariance (R ⧸ ringPrimeRadical R))
    (hs : s ∈ ringPrimeRadical R)
    (hbin₁ : fs₁.IsBinary s) (hbin₂ : fs₂.IsBinary s)
    (hqiso : Nonempty
      ((FormalMatrix (Fin n) R fs₁ ⧸ ringPrimeRadical (FormalMatrix (Fin n) R fs₁)) ≃+*
       (FormalMatrix (Fin n) R fs₂ ⧸ ringPrimeRadical (FormalMatrix (Fin n) R fs₂)))) :
    SameCanonicalForm s fs₁.principalFactorMatrix fs₂.principalFactorMatrix := by
  have hR_nt : Nontrivial (R ⧸ ringPrimeRadical R) := hind.1
  have hs1 : s ≠ 1 := ne_one_of_mem_ringPrimeRadical_of_nontrivial hs hR_nt
  have hnu : ¬ IsUnit s := not_isUnit_of_mem_ringPrimeRadical_of_nontrivial hs hR_nt
  obtain ⟨k₁, b₁, τ₁, hb₁⟩ := FactorSystem.exists_perm_canonicalForm hbin₁ hnu
  obtain ⟨k₂, b₂, τ₂, hb₂⟩ := FactorSystem.exists_perm_canonicalForm hbin₂ hnu
  have hbin₁' : (fs₁.reindex τ₁).IsBinary s := (FactorSystem.isBinary_reindex τ₁ s fs₁).mpr hbin₁
  have hbin₂' : (fs₂.reindex τ₂).IsBinary s := (FactorSystem.isBinary_reindex τ₂ s fs₂).mpr hbin₂
  obtain ⟨eQ⟩ := hqiso
  let e₁ : (FormalMatrix (Fin n) R (fs₁.reindex τ₁) ⧸
      ringPrimeRadical (FormalMatrix (Fin n) R (fs₁.reindex τ₁))) ≃+*
      ∀ r : Fin k₁, Matrix {p : Fin n // b₁ p = r} {p : Fin n // b₁ p = r}
        (R ⧸ ringPrimeRadical R) :=
    quotientPrimeRadicalRingEquiv hbin₁' hs hR_nt hb₁
  let e₂ : (FormalMatrix (Fin n) R (fs₂.reindex τ₂) ⧸
      ringPrimeRadical (FormalMatrix (Fin n) R (fs₂.reindex τ₂))) ≃+*
      ∀ r : Fin k₂, Matrix {p : Fin n // b₂ p = r} {p : Fin n // b₂ p = r}
        (R ⧸ ringPrimeRadical R) :=
    quotientPrimeRadicalRingEquiv hbin₂' hs hR_nt hb₂
  let er₁ : (FormalMatrix (Fin n) R fs₁ ⧸ ringPrimeRadical (FormalMatrix (Fin n) R fs₁)) ≃+*
      (FormalMatrix (Fin n) R (fs₁.reindex τ₁) ⧸
        ringPrimeRadical (FormalMatrix (Fin n) R (fs₁.reindex τ₁))) :=
    RingEquiv.ringPrimeRadical_quotient (FormalMatrix.reindexRingEquiv τ₁ fs₁)
  let er₂ : (FormalMatrix (Fin n) R fs₂ ⧸ ringPrimeRadical (FormalMatrix (Fin n) R fs₂)) ≃+*
      (FormalMatrix (Fin n) R (fs₂.reindex τ₂) ⧸
        ringPrimeRadical (FormalMatrix (Fin n) R (fs₂.reindex τ₂))) :=
    RingEquiv.ringPrimeRadical_quotient (FormalMatrix.reindexRingEquiv τ₂ fs₂)
  let eProd :
      (∀ r : Fin k₁, Matrix {p : Fin n // b₁ p = r} {p : Fin n // b₁ p = r}
        (R ⧸ ringPrimeRadical R)) ≃+*
      (∀ r : Fin k₂, Matrix {p : Fin n // b₂ p = r} {p : Fin n // b₂ p = r}
        (R ⧸ ringPrimeRadical R)) :=
    e₁.symm.trans (er₁.symm.trans (eQ.trans (er₂.trans e₂)))
  have hb₁_surj : Function.Surjective b₁ := ((isBlockCanonicalForm_iff _ _ _).mp hb₁).2.1
  have hb₂_surj : Function.Surjective b₂ := ((isBlockCanonicalForm_iff _ _ _).mp hb₂).2.1
  have hind₁ : ∀ r : Fin k₁, IsIndecomposableRing
      (Matrix {p : Fin n // b₁ p = r} {p : Fin n // b₁ p = r} (R ⧸ ringPrimeRadical R)) := by
    intro r
    have : Nonempty {p : Fin n // b₁ p = r} :=
      let ⟨p, hp⟩ := hb₁_surj r
      ⟨⟨p, hp⟩⟩
    exact IsIndecomposableRing.matrix hind _
  have hind₂ : ∀ r : Fin k₂, IsIndecomposableRing
      (Matrix {p : Fin n // b₂ p = r} {p : Fin n // b₂ p = r} (R ⧸ ringPrimeRadical R)) := by
    intro r
    have : Nonempty {p : Fin n // b₂ p = r} :=
      let ⟨p, hp⟩ := hb₂_surj r
      ⟨⟨p, hp⟩⟩
    exact IsIndecomposableRing.matrix hind _
  obtain ⟨σ, hσ⟩ := RingEquiv.exists_equiv_factors_of_isIndecomposableRing hind₁ hind₂ eProd
  have hcard : ∀ r : Fin k₁,
      Fintype.card {p : Fin n // b₁ p = r} = Fintype.card {q : Fin n // b₂ q = σ r} := by
    intro r
    obtain ⟨ef⟩ := hσ r
    let c₁ := Fintype.card {p : Fin n // b₁ p = r}
    let c₂ := Fintype.card {q : Fin n // b₂ q = σ r}
    have : Nonempty {p : Fin n // b₁ p = r} :=
      let ⟨p, hp⟩ := hb₁_surj r
      ⟨⟨p, hp⟩⟩
    have : Nonempty {q : Fin n // b₂ q = σ r} :=
      let ⟨q, hq⟩ := hb₂_surj (σ r)
      ⟨⟨q, hq⟩⟩
    have hc₁ : 0 < c₁ := Fintype.card_pos
    have hc₂ : 0 < c₂ := Fintype.card_pos
    let idx₁ : {p : Fin n // b₁ p = r} ≃ Fin c₁ := Fintype.equivFin _
    let idx₂ : {q : Fin n // b₂ q = σ r} ≃ Fin c₂ := Fintype.equivFin _
    let eMat : Matrix (Fin c₁) (Fin c₁) (R ⧸ ringPrimeRadical R) ≃+*
        Matrix (Fin c₂) (Fin c₂) (R ⧸ ringPrimeRadical R) :=
      (matrixReindexRingEquiv idx₁).symm.trans (ef.trans (matrixReindexRingEquiv idx₂))
    exact hnm c₁ c₂ hc₁ hc₂ ⟨eMat⟩
  have hsame' : SameCanonicalForm s (fs₁.reindex τ₁).principalFactorMatrix
      (fs₂.reindex τ₂).principalFactorMatrix :=
    (sameCanonicalForm_iff_exists_blockEquiv hb₁ hb₂ hs1).mpr ⟨σ, hcard⟩
  rw [sameCanonicalForm_def] at hsame' ⊢
  rcases hsame' with ⟨m, b, ρ₁, ρ₂, hS₁, hS₂⟩
  rw [FactorSystem.principalFactorMatrix_reindex] at hS₁ hS₂
  refine ⟨m, b, ρ₁.trans τ₁, ρ₂.trans τ₂, ?_, ?_⟩
  · simpa [Matrix.submatrix_submatrix] using hS₁
  · simpa [Matrix.submatrix_submatrix] using hS₂

/-- **Theorem 3.1 (Part 1)**: Let `R ⧸ ringPrimeRadical R` be indecomposable and satisfy the
$(n, m)$-condition (`SatisfiesMatrixRankInvariance`), and let `s ∈ ringPrimeRadical R`. If two
$(s1)$-formal matrix rings `FormalMatrix (Fin n) R fs₁` and `FormalMatrix (Fin n) R fs₂` are
ring-isomorphic, then their principal factor matrices have the same canonical form. -/
theorem theorem_3_1_part1 {n : ℕ} {R : Type v} [Ring R] {s : R}
    {fs₁ fs₂ : FactorSystem (Fin n) R}
    (hind : IsIndecomposableRing (R ⧸ ringPrimeRadical R))
    (hnm : SatisfiesMatrixRankInvariance (R ⧸ ringPrimeRadical R))
    (hs : s ∈ ringPrimeRadical R)
    (hbin₁ : fs₁.IsBinary s) (hbin₂ : fs₂.IsBinary s)
    (hiso : Nonempty (FormalMatrix (Fin n) R fs₁ ≃+* FormalMatrix (Fin n) R fs₂)) :
    SameCanonicalForm s fs₁.principalFactorMatrix fs₂.principalFactorMatrix := by
  obtain ⟨e⟩ := hiso
  exact sameCanonicalForm_of_quotient_ringEquiv hind hnm hs hbin₁ hbin₂
    ⟨RingEquiv.ringPrimeRadical_quotient e⟩

/-- **Corollary 3.2**: Under the hypotheses of Theorem 3.1, the quotient rings modulo their prime
radicals `FormalMatrix (Fin n) R fs₁ ⧸ ringPrimeRadical (FormalMatrix (Fin n) R fs₁)` and
`FormalMatrix (Fin n) R fs₂ ⧸ ringPrimeRadical (FormalMatrix (Fin n) R fs₂)` are ring-isomorphic if
and only if `fs₁.principalFactorMatrix` and `fs₂.principalFactorMatrix` have the same canonical
form. -/
theorem corollary_3_2 {n : ℕ} {R : Type v} [Ring R] {s : R}
    {fs₁ fs₂ : FactorSystem (Fin n) R}
    (hind : IsIndecomposableRing (R ⧸ ringPrimeRadical R))
    (hnm : SatisfiesMatrixRankInvariance (R ⧸ ringPrimeRadical R))
    (hs : s ∈ ringPrimeRadical R)
    (hbin₁ : fs₁.IsBinary s) (hbin₂ : fs₂.IsBinary s) :
    Nonempty
      ((FormalMatrix (Fin n) R fs₁ ⧸ ringPrimeRadical (FormalMatrix (Fin n) R fs₁)) ≃+*
       (FormalMatrix (Fin n) R fs₂ ⧸ ringPrimeRadical (FormalMatrix (Fin n) R fs₂))) ↔
      SameCanonicalForm s fs₁.principalFactorMatrix fs₂.principalFactorMatrix := by
  refine ⟨sameCanonicalForm_of_quotient_ringEquiv hind hnm hs hbin₁ hbin₂, ?_⟩
  rw [sameCanonicalForm_def]
  rintro ⟨k, b, τ₁, τ₂, hb₁, hb₂⟩
  have hR_nt : Nontrivial (R ⧸ ringPrimeRadical R) := hind.1
  rw [← FactorSystem.principalFactorMatrix_reindex] at hb₁ hb₂
  have hbin₁' : (fs₁.reindex τ₁).IsBinary s := (FactorSystem.isBinary_reindex τ₁ s fs₁).mpr hbin₁
  have hbin₂' : (fs₂.reindex τ₂).IsBinary s := (FactorSystem.isBinary_reindex τ₂ s fs₂).mpr hbin₂
  let e₁ := quotientPrimeRadicalRingEquiv hbin₁' hs hR_nt hb₁
  let e₂ := quotientPrimeRadicalRingEquiv hbin₂' hs hR_nt hb₂
  let er₁ := RingEquiv.ringPrimeRadical_quotient (FormalMatrix.reindexRingEquiv τ₁ fs₁)
  let er₂ := RingEquiv.ringPrimeRadical_quotient (FormalMatrix.reindexRingEquiv τ₂ fs₂)
  exact ⟨er₁.trans (e₁.trans (e₂.symm.trans er₂.symm))⟩

/-- **Theorem 3.1 (Part 2, $k \le 2$ blocks)**: When `s ^ 2 ≠ 1`, `s ^ 2 ≠ s`, and the principal
factor matrices of two $(s1)$-formal matrix rings reduce to the same canonical block form with
`k ≤ 2` blocks, the two formal matrix rings are ring-isomorphic. (This holds without requiring
`s ∈ ringPrimeRadical R`, hence in particular under the standing hypothesis `s ∈ ringPrimeRadical R`
of Theorem 3.1.) -/
theorem theorem_3_1_part2_of_two_blocks {n : ℕ} {R : Type v} [Ring R] {s : R}
    {fs₁ fs₂ : FactorSystem (Fin n) R}
    (hs2_one : s ^ 2 ≠ 1) (hs2_self : s ^ 2 ≠ s)
    (hbin₁ : fs₁.IsBinary s) (hbin₂ : fs₂.IsBinary s)
    (hcan : ∃ k ≤ 2, ∃ (b : Fin n → Fin k) (τ₁ τ₂ : Equiv.Perm (Fin n)),
      IsBlockCanonicalForm s (fs₁.principalFactorMatrix.submatrix τ₁ τ₁) b ∧
      IsBlockCanonicalForm s (fs₂.principalFactorMatrix.submatrix τ₂ τ₂) b) :
    Nonempty (FormalMatrix (Fin n) R fs₁ ≃+* FormalMatrix (Fin n) R fs₂) := by
  rcases hcan with ⟨k, hk, b, τ₁, τ₂, hb₁, hb₂⟩
  rw [← FactorSystem.principalFactorMatrix_reindex] at hb₁ hb₂
  have hbin₁' : (fs₁.reindex τ₁).IsBinary s := (FactorSystem.isBinary_reindex τ₁ s fs₁).mpr hbin₁
  have hbin₂' : (fs₂.reindex τ₂).IsBinary s := (FactorSystem.isBinary_reindex τ₂ s fs₂).mpr hbin₂
  have hfs : fs₁.reindex τ₁ = fs₂.reindex τ₂ :=
    FactorSystem.IsBinary.eq_of_same_block_map_of_card_le_two
      hk hs2_one hs2_self hbin₁' hbin₂' hb₁ hb₂
  let e_eq : FormalMatrix (Fin n) R (fs₁.reindex τ₁) ≃+* FormalMatrix (Fin n) R (fs₂.reindex τ₂) :=
    hfs ▸ RingEquiv.refl _
  exact ⟨(FormalMatrix.reindexRingEquiv τ₁ fs₁).trans
    (e_eq.trans (FormalMatrix.reindexRingEquiv τ₂ fs₂).symm)⟩

/-- Specialization of `theorem_3_1_part2_of_two_blocks` to matrix orders `n ≤ 2`, where every
canonical block partition automatically has `k ≤ n ≤ 2` blocks. (As in
`theorem_3_1_part2_of_two_blocks`, this holds without requiring `s ∈ ringPrimeRadical R`, hence in
particular under the standing hypothesis `s ∈ ringPrimeRadical R` of Theorem 3.1.) -/
theorem theorem_3_1_part2_of_le_two {n : ℕ} (hn : n ≤ 2) {R : Type v} [Ring R] {s : R}
    {fs₁ fs₂ : FactorSystem (Fin n) R}
    (hs2_one : s ^ 2 ≠ 1) (hs2_self : s ^ 2 ≠ s)
    (hbin₁ : fs₁.IsBinary s) (hbin₂ : fs₂.IsBinary s)
    (hsame : SameCanonicalForm s fs₁.principalFactorMatrix fs₂.principalFactorMatrix) :
    Nonempty (FormalMatrix (Fin n) R fs₁ ≃+* FormalMatrix (Fin n) R fs₂) := by
  rw [sameCanonicalForm_def] at hsame
  rcases hsame with ⟨k, b, τ₁, τ₂, hb₁, hb₂⟩
  have hk : k ≤ 2 := by
    have hsurj := ((isBlockCanonicalForm_iff _ _ _).mp hb₁).2.1
    have hkn : k ≤ n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective b hsurj
    omega
  exact theorem_3_1_part2_of_two_blocks hs2_one hs2_self hbin₁ hbin₂
    ⟨k, hk, b, τ₁, τ₂, hb₁, hb₂⟩

end Papers.arxiv_2301_03219
