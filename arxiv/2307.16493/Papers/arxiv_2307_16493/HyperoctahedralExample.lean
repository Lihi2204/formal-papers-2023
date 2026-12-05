module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazmiye Alemdar, Hasan Arslan, "A Note on
   the Soft Group Category", arXiv:2307.16493 (v1), https://arxiv.org/abs/2307.16493v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Coxeter
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2307_16493.Category

import TauCeti.Data.Finset.Inversions

/-!
# Hyperoctahedral Soft Groups, Bi-Partitions, Signed Compositions, and Soft Kernel Example

This module formalizes Section 5 of Nazmiye Alemdar and Hasan Arslan, *A Note on the Soft Group
Category* (`arXiv:2307.16493v1`), proved under standard Lean axioms. We construct the signed
interval `I_n = [-n, n] \ {0}` and the faithful odd signed-permutation action of the
hyperoctahedral group `SignedPerm n` ($W_n$), establish its parabolic subgroups, presentation
relations, and semidirect decomposition $W_n = S_n \rtimes \mathcal{V}_n$, define signed
compositions $\mathcal{SC}(n)$, bi-partitions $\mathcal{BP}(n)$, the decreasing rearrangement
surjection $\boldsymbol{\Lambda} : \mathcal{SC}(n) \to \mathcal{BP}(n)$ with its concatenation
section $\mu \mapsto \hat{\mu}$, and construct the Bonnafé–Hohlweg reflection subgroups $W_A$.
Finally, we assemble the soft groups $(G, \mathcal{BP}(n))_{W_n}$ and $(F, \mathcal{SC}(n))_{W_n}$
and prove that the soft group homomorphism $(1_{W_n}, \boldsymbol{\Lambda})$ has soft kernel
parameter set equal to the singleton $\{(-1, -1, \dots, -1)\}$, instantiating the categorical
results of Section 3 on a concrete non-abelian reflection group example.

## Main declarations

* `Papers.arxiv_2307_16493.SignedInterval`, `Papers.arxiv_2307_16493.posSignedInterval`,
  `Papers.arxiv_2307_16493.signedIntervalAction`,
  `Papers.arxiv_2307_16493.signedIntervalAction_neg`, and
  `Papers.arxiv_2307_16493.signedIntervalAction_injective`: the signed interval
  $I_n = [-n, n] \setminus \{0\}$ and the faithful odd action of `SignedPerm n` on `I_n`.
* `Papers.arxiv_2307_16493.canonicalSimpleGenSet`,
  `Papers.arxiv_2307_16493.allReflectionGenSet`,
  `Papers.arxiv_2307_16493.standardParabolicSubgroup`,
  `Papers.arxiv_2307_16493.IsParabolicSubgroup`,
  `Papers.arxiv_2307_16493.symmGenSubgroup`, and
  `Papers.arxiv_2307_16493.signGenSubgroup`: canonical simple and reflection generating sets,
  standard and general parabolic subgroups, and the split extension decomposition
  `symmGenSubgroup n ⊓ signGenSubgroup n = ⊥` and `symmGenSubgroup n ⊔ signGenSubgroup n = ⊤`.
* `Papers.arxiv_2307_16493.SignedComposition`, `Papers.arxiv_2307_16493.Bipartition`,
  `Papers.arxiv_2307_16493.bipartitionOfSignedComp`,
  `Papers.arxiv_2307_16493.signedCompOfBipartition`,
  `Papers.arxiv_2307_16493.bipartitionOfSignedComp_signedCompOfBipartition`, and
  `Papers.arxiv_2307_16493.surjective_bipartitionOfSignedComp`: signed compositions
  $\mathcal{SC}(n)$, bi-partitions $\mathcal{BP}(n)$, the rearrangement map $\boldsymbol{\Lambda}$,
  and its section $\mu \mapsto \hat{\mu}$.
* `Papers.arxiv_2307_16493.bonnafeHohlwegGenSet` and
  `Papers.arxiv_2307_16493.bonnafeHohlwegSubgroup`: the Bonnafé–Hohlweg reflection generating set
  $R_A \subseteq R'_n$ and reflection subgroup $W_A \le W_n$.
* `Papers.arxiv_2307_16493.bipartitionSoftGrp`, `Papers.arxiv_2307_16493.signedCompSoftGrp`,
  `Papers.arxiv_2307_16493.hyperoctahedralSoftHom`, `Papers.arxiv_2307_16493.allNegOnes`, and
  `Papers.arxiv_2307_16493.softKernelParamSet_hyperoctahedralSoftHom`: the soft groups
  $(G, \mathcal{BP}(n))_{W_n}$ and $(F, \mathcal{SC}(n))_{W_n}$, the soft group homomorphism
  $(1_{W_n}, \boldsymbol{\Lambda})$, and the exact identification of its soft kernel parameter set
  with $\{(-1, \dots, -1)\}$, together with categorical epimorphism and non-monomorphism
  corollaries.

## Source correspondence

* Section 5 (`main.tex` lines 436–484): `SignedInterval`, `posSignedInterval`,
  `signedIntervalAction`, `signedIntervalAction_neg`, `signedIntervalAction_injective`,
  `signedIntervalAction_swapGen_pos`, `signedIntervalAction_flipGen_pos`,
  `canonicalSimpleGenSet`, `allReflectionGenSet`, `standardParabolicSubgroup`,
  `IsParabolicSubgroup`, `swapGen_conj_flipGen_succ`, `symmGenSubgroup`, `signGenSubgroup`,
  `mem_signGenSubgroup_iff`, `mem_symmGenSubgroup_iff`, `normal_signGenSubgroup`,
  `symmGenSubgroup_inf_signGenSubgroup`, `symmGenSubgroup_sup_signGenSubgroup`,
  `card_hyperoctahedral`, `swapGen_sq_eq_one`, `swapGen_mul_succ_pow_three_eq_one`,
  `swapGen_mul_pow_two_eq_one`, `flipGen_sq_eq_one`,
  `flipGen_zero_mul_swapGen_zero_pow_four_eq_one`, `flipGen_mul_comm`, `swapGen_flipGen_comm`.
* Section 5 (`main.tex` lines 486–498, 513): `SignedComposition`, `Bipartition`,
  `bipartitionOfSignedComp`, `lambdaPosList`, `lambdaNegList`, `signedCompOfBipartition`,
  `bipartitionOfSignedComp_signedCompOfBipartition`, `surjective_bipartitionOfSignedComp`,
  `SignedComposition.prefixAbs`, `bonnafeHohlwegGenSet`,
  `bonnafeHohlwegGenSet_subset_allReflectionGenSet`, `bonnafeHohlwegSubgroup`.
* Section 5 (`main.tex` lines 501–520): `bipartitionSoftGrp`, `signedCompSoftGrp`,
  `hyperoctahedralSoftHom`, `hyperoctahedralSoftHom_comm_diagram`, `allNegOnes`,
  `softKernelParamSet_hyperoctahedralSoftHom`, `hasNonemptySoftKernel_hyperoctahedralSoftHom`,
  `isTrivialSoftGroup_softKernel_hyperoctahedralSoftHom`, `epi_hyperoctahedralSoftHom`,
  `not_injective_bipartitionOfSignedComp_add_two`, `not_mono_hyperoctahedralSoftHom_add_two`.

## Formalization Notes

None in Section 5.
-/

@[expose] public section

namespace Papers.arxiv_2307_16493

open CategoryTheory
open scoped Pointwise Papers.arxiv_2307_16493

/-! ### Signed interval `I_n = [-n, n] \ {0}` and faithful hyperoctahedral action -/

/-- The signed interval `I_n = [-n, n] \ {0}` of nonzero integers of absolute value at most `n`. -/
abbrev SignedInterval (n : ℕ) : Type :=
  { x : ℤ // x ∈ Finset.Icc (-(n : ℤ)) n ∧ x ≠ 0 }

/-- Negation on `SignedInterval n`, sending `x` to `-x`. -/
instance instNegSignedInterval (n : ℕ) : Neg (SignedInterval n) where
  neg x := ⟨-x.1, by
    rcases Finset.mem_Icc.mp x.2.1 with ⟨h1, h2⟩
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_ne_zero.mpr x.2.2⟩⟩

/-- Underlying integer of `-x` in `SignedInterval n`. -/
@[simp, grind =]
theorem coe_neg_signedInterval {n : ℕ} (x : SignedInterval n) :
    ((-x : SignedInterval n) : ℤ) = -x.1 := rfl

/-- Negation on `SignedInterval n` is involutive. -/
@[simp, grind =]
theorem neg_neg_signedInterval {n : ℕ} (x : SignedInterval n) : -(-x) = x :=
  Subtype.ext (neg_neg x.1)

/-- Positive index embedding `Fin n → SignedInterval n` sending `k` to `k + 1 ∈ {1, ..., n}`. -/
def posSignedInterval {n : ℕ} (k : Fin n) : SignedInterval n :=
  ⟨(k.1 : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

/-- Underlying integer of `posSignedInterval k`. -/
@[simp, grind =]
theorem coe_posSignedInterval {n : ℕ} (k : Fin n) :
    (posSignedInterval k : ℤ) = (k.1 : ℤ) + 1 := rfl

/-- Coordinate index `|x| - 1 ∈ Fin n` of an element `x : SignedInterval n`. -/
def signedIntervalIndex {n : ℕ} (x : SignedInterval n) : Fin n :=
  ⟨x.1.natAbs - 1, by
    rcases Finset.mem_Icc.mp x.2.1 with ⟨_, _⟩; have := x.2.2; omega⟩

private lemma signedIntervalIndex_neg {n : ℕ} (x : SignedInterval n) :
    signedIntervalIndex (-x) = signedIntervalIndex x := by
  ext; simp [signedIntervalIndex]

private lemma signedIntervalIndex_pos {n : ℕ} (k : Fin n) :
    signedIntervalIndex (posSignedInterval k) = k := by
  ext; simp only [signedIntervalIndex, coe_posSignedInterval]; omega

/-- Action map of `w : SignedPerm n` on `x : SignedInterval n`, sending `x` to `w.signedVal k` if
`0 < x` and `-w.signedVal k` if `x < 0`, where `k = signedIntervalIndex x`. -/
def signedIntervalActFun {n : ℕ} (w : SignedPerm n) (x : SignedInterval n) :
    SignedInterval n :=
  ⟨(if 0 < x.1 then (1 : ℤ) else -1) * w.signedVal (signedIntervalIndex x), by
    have hk_lt : (w.perm (signedIntervalIndex x)).1 < n := (w.perm (signedIntervalIndex x)).isLt
    have hval := w.signedVal_def (signedIntervalIndex x)
    have hnz := w.signedVal_ne_zero (signedIntervalIndex x)
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_Icc]
      split_ifs with hx <;> split_ifs at hval <;> simp only [one_mul, neg_one_mul] at hval ⊢ <;>
        omega
    · split_ifs
      · simpa only [one_mul] using hnz
      · simpa only [neg_one_mul, neg_ne_zero] using hnz⟩

private lemma coe_signedIntervalActFun {n : ℕ} (w : SignedPerm n) (x : SignedInterval n) :
    (signedIntervalActFun w x : ℤ) =
      if 0 < x.1 then w.signedVal (signedIntervalIndex x)
      else -w.signedVal (signedIntervalIndex x) := by
  change ((if 0 < x.1 then (1 : ℤ) else -1) * w.signedVal (signedIntervalIndex x)) = _
  split_ifs <;> simp

private lemma signedIntervalActFun_neg {n : ℕ} (w : SignedPerm n) (x : SignedInterval n) :
    signedIntervalActFun w (-x) = -signedIntervalActFun w x := by
  apply Subtype.ext
  rw [coe_neg_signedInterval, coe_signedIntervalActFun, coe_signedIntervalActFun,
    coe_neg_signedInterval, signedIntervalIndex_neg]
  have := x.2.2; split_ifs <;> omega

private lemma signedIntervalIndex_actFun {n : ℕ} (w : SignedPerm n) (x : SignedInterval n) :
    signedIntervalIndex (signedIntervalActFun w x) = w.perm (signedIntervalIndex x) := by
  ext
  change (signedIntervalActFun w x : ℤ).natAbs - 1 = (w.perm (signedIntervalIndex x)).1
  have hnat : (signedIntervalActFun w x : ℤ).natAbs =
      (w.signedVal (signedIntervalIndex x)).natAbs := by
    rw [coe_signedIntervalActFun]; split_ifs <;> simp
  rw [hnat, SignedPerm.natAbs_signedVal]; omega

private lemma signedIntervalActFun_one {n : ℕ} (x : SignedInterval n) :
    signedIntervalActFun (1 : SignedPerm n) x = x := by
  apply Subtype.ext
  rw [coe_signedIntervalActFun, SignedPerm.signedVal_one]
  rcases Finset.mem_Icc.mp x.2.1 with ⟨_, _⟩
  have := x.2.2; simp only [signedIntervalIndex]; split_ifs <;> omega

private lemma signedIntervalActFun_mul {n : ℕ} (a b : SignedPerm n) (x : SignedInterval n) :
    signedIntervalActFun (a * b) x = signedIntervalActFun a (signedIntervalActFun b x) := by
  apply Subtype.ext
  rw [coe_signedIntervalActFun, coe_signedIntervalActFun, signedIntervalIndex_actFun,
    SignedPerm.signedVal_mul]
  let k := signedIntervalIndex x
  have hb_coe := coe_signedIntervalActFun b x
  have hb_def := b.signedVal_def k
  by_cases hx : 0 < x.1 <;> by_cases hs : b.sign k = true
  · have hlt : ¬ 0 < (signedIntervalActFun b x : ℤ) := by
      rw [hb_coe, ite_eq_left hx, hb_def, ite_eq_left hs]; omega
    rw [ite_eq_left hx, ite_eq_left hs, ite_eq_right hlt]; ring
  · have hs' : b.sign k = false := Bool.eq_false_iff.mpr hs
    have hgt : 0 < (signedIntervalActFun b x : ℤ) := by
      rw [hb_coe, ite_eq_left hx, hb_def, hs']
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; omega
    rw [ite_eq_left hx, hs', ite_eq_left hgt]; simp
  · have hgt : 0 < (signedIntervalActFun b x : ℤ) := by
      rw [hb_coe, ite_eq_right hx, hb_def, ite_eq_left hs]; omega
    rw [ite_eq_right hx, ite_eq_left hs, ite_eq_left hgt]; ring
  · have hs' : b.sign k = false := Bool.eq_false_iff.mpr hs
    have hlt : ¬ 0 < (signedIntervalActFun b x : ℤ) := by
      rw [hb_coe, ite_eq_right hx, hb_def, hs']
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; omega
    rw [ite_eq_right hx, hs', ite_eq_right hlt]; simp

/-- Faithful group action of `SignedPerm n` on the signed interval `I_n = [-n, n] \ {0}` by odd
permutations. -/
def signedIntervalAction (n : ℕ) : SignedPerm n →* Equiv.Perm (SignedInterval n) where
  toFun w :=
    { toFun := signedIntervalActFun w
      invFun := signedIntervalActFun w⁻¹
      left_inv x := by rw [← signedIntervalActFun_mul, inv_mul_cancel, signedIntervalActFun_one]
      right_inv x := by rw [← signedIntervalActFun_mul, mul_inv_cancel, signedIntervalActFun_one] }
  map_one' := by exact Equiv.Perm.ext signedIntervalActFun_one
  map_mul' a b := by exact Equiv.Perm.ext (signedIntervalActFun_mul a b)

/-- Integer value formula for `signedIntervalAction n w x`. -/
theorem coe_signedIntervalAction {n : ℕ} (w : SignedPerm n) (x : SignedInterval n) :
    (signedIntervalAction n w x : ℤ) =
      if 0 < x.1 then w.signedVal (signedIntervalIndex x)
      else -w.signedVal (signedIntervalIndex x) :=
  coe_signedIntervalActFun w x

/-- Evaluation of `signedIntervalAction n w` on a positive index `posSignedInterval k` equals
`w.signedVal k`. -/
@[simp, grind =]
theorem coe_signedIntervalAction_pos {n : ℕ} (w : SignedPerm n) (k : Fin n) :
    (signedIntervalAction n w (posSignedInterval k) : ℤ) = w.signedVal k := by
  change (signedIntervalActFun w (posSignedInterval k) : ℤ) = w.signedVal k
  rw [coe_signedIntervalActFun, signedIntervalIndex_pos, ite_eq_left]
  simp only [coe_posSignedInterval]; omega

/-- Every element `w : SignedPerm n` acts as an odd permutation `w(-x) = -w(x)` on `I_n`. -/
@[simp, grind =]
theorem signedIntervalAction_neg (n : ℕ) (w : SignedPerm n) (x : SignedInterval n) :
    signedIntervalAction n w (-x) = -(signedIntervalAction n w x) := by
  exact signedIntervalActFun_neg w x

/-- Faithfulness of the hyperoctahedral action on `SignedInterval n`. -/
theorem signedIntervalAction_injective (n : ℕ) : Function.Injective (signedIntervalAction n) :=
  fun _ _ huv ↦ SignedPerm.eq_of_forall_signedVal fun k ↦ by
    simpa only [coe_signedIntervalAction_pos] using
      congrArg (fun σ : Equiv.Perm (SignedInterval n) ↦ (σ (posSignedInterval k) : ℤ)) huv

/-- Explicit formula for the adjacent transposition generator `SignedPerm.swapGen i` on positive
elements of `SignedInterval n` (`1`-indexed values `(k : ℤ) + 1`). -/
theorem signedIntervalAction_swapGen_pos {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    (signedIntervalAction n (SignedPerm.swapGen i) (posSignedInterval k) : ℤ) =
      if k.1 = i.1 then (i.1 : ℤ) + 2
      else if k.1 = i.1 + 1 then (i.1 : ℤ) + 1
      else (k.1 : ℤ) + 1 := by
  rw [coe_signedIntervalAction_pos, SignedPerm.signedVal_def, SignedPerm.swapGen_sign,
    SignedPerm.val_swapGen_perm]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; split_ifs <;> omega

/-- Explicit formula for the coordinate sign-flip generator `SignedPerm.flipGen i` on positive
elements of `SignedInterval n` (`1`-indexed values `(k : ℤ) + 1`). -/
theorem signedIntervalAction_flipGen_pos {n : ℕ} (i k : Fin n) :
    (signedIntervalAction n (SignedPerm.flipGen i) (posSignedInterval k) : ℤ) =
      if k = i then -((i.1 : ℤ) + 1) else (k.1 : ℤ) + 1 := by
  rw [coe_signedIntervalAction_pos, SignedPerm.signedVal_flipGen]
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

/-! ### Canonical generators, parabolic subgroups, split extension, and presentation relations -/

/-- Canonical simple reflection set `R_n = {v_1, r_1, ..., r_{n-1}}` of `SignedPerm n`. -/
def canonicalSimpleGenSet (n : ℕ) : Set (SignedPerm n) :=
  Set.range (SignedPerm.coxeterSimpleRev (n := n))

/-- Definitional unfolding of `canonicalSimpleGenSet`. -/
theorem canonicalSimpleGenSet_def (n : ℕ) :
    canonicalSimpleGenSet n = Set.range (SignedPerm.coxeterSimpleRev (n := n)) := rfl

/-- Full coordinate-reflection set `R'_n = {r_1, ..., r_{n-1}, v_1, ..., v_n}` of `SignedPerm n`. -/
def allReflectionGenSet (n : ℕ) : Set (SignedPerm n) :=
  Set.range (SignedPerm.swapGen (n := n)) ∪ Set.range (SignedPerm.flipGen (n := n))

/-- Definitional unfolding of `allReflectionGenSet`. -/
theorem allReflectionGenSet_def (n : ℕ) :
    allReflectionGenSet n =
      Set.range (SignedPerm.swapGen (n := n)) ∪ Set.range (SignedPerm.flipGen (n := n)) := rfl

/-- Every canonical simple reflection belongs to `allReflectionGenSet n`. -/
theorem canonicalSimpleGenSet_subset_allReflectionGenSet (n : ℕ) :
    canonicalSimpleGenSet n ⊆ allReflectionGenSet n := by
  rintro _ ⟨i, rfl⟩
  cases n with
  | zero => exact i.elim0
  | succ m => cases i using Fin.cases <;> [exact Or.inr ⟨0, rfl⟩; exact Or.inl ⟨_, rfl⟩]

/-- The canonical simple reflections `canonicalSimpleGenSet n` generate `SignedPerm n`. -/
theorem closure_canonicalSimpleGenSet (n : ℕ) :
    Subgroup.closure (canonicalSimpleGenSet n) = ⊤ := by
  have hcs := (SignedPerm.coxeterSystemRev n).subgroupClosure_range_simple
  rwa [funext SignedPerm.coxeterSystemRev_simple] at hcs

/-- The standard parabolic subgroup `W_K = ⟨K⟩ ≤ SignedPerm n` generated by a subset `K`. -/
def standardParabolicSubgroup {n : ℕ} (K : Set (SignedPerm n)) : Subgroup (SignedPerm n) :=
  Subgroup.closure K

/-- Definitional unfolding of `standardParabolicSubgroup`. -/
theorem standardParabolicSubgroup_def {n : ℕ} (K : Set (SignedPerm n)) :
    standardParabolicSubgroup K = Subgroup.closure K := rfl

/-- A subgroup `P ≤ SignedPerm n` is a parabolic subgroup if it is conjugate in `SignedPerm n` to
`standardParabolicSubgroup K` for some `K ⊆ canonicalSimpleGenSet n`. -/
def IsParabolicSubgroup {n : ℕ} (P : Subgroup (SignedPerm n)) : Prop :=
  ∃ K ⊆ canonicalSimpleGenSet n, ∃ w : SignedPerm n,
    P = MulAut.conj w • standardParabolicSubgroup K

/-- Definitional unfolding of `IsParabolicSubgroup`. -/
theorem isParabolicSubgroup_def {n : ℕ} (P : Subgroup (SignedPerm n)) :
    IsParabolicSubgroup P =
      (∃ K ⊆ canonicalSimpleGenSet n, ∃ w : SignedPerm n,
        P = MulAut.conj w • standardParabolicSubgroup K) := rfl

/-- Existential characterization of `IsParabolicSubgroup`. -/
theorem isParabolicSubgroup_iff {n : ℕ} (P : Subgroup (SignedPerm n)) :
    IsParabolicSubgroup P ↔
      ∃ K ⊆ canonicalSimpleGenSet n, ∃ w : SignedPerm n,
        P = MulAut.conj w • standardParabolicSubgroup K := Iff.rfl

/-- Every standard parabolic subgroup for `K ⊆ canonicalSimpleGenSet n` is parabolic. -/
theorem isParabolicSubgroup_standardParabolicSubgroup {n : ℕ} {K : Set (SignedPerm n)}
    (hK : K ⊆ canonicalSimpleGenSet n) :
    IsParabolicSubgroup (standardParabolicSubgroup K) :=
  ⟨K, hK, 1, by simp⟩

/-- Recursive reflection conjugation formula `r_i v_i r_i = v_{i+1}` in `SignedPerm n`. -/
theorem swapGen_conj_flipGen_succ {n : ℕ} (i : Fin (n - 1)) :
    SignedPerm.swapGen i * SignedPerm.flipGen ⟨i.1, by omega⟩ * SignedPerm.swapGen i =
      SignedPerm.flipGen ⟨i.1 + 1, by omega⟩ := by
  rw [SignedPerm.swapGen_conj_flipGen]
  exact congrArg SignedPerm.flipGen (Fin.ext (by rw [SignedPerm.val_swapGen_perm, ite_eq_left rfl]))

/-- Symmetric subgroup `S_n ≤ SignedPerm n` generated by `{r_1, ..., r_{n-1}}`. -/
def symmGenSubgroup (n : ℕ) : Subgroup (SignedPerm n) :=
  Subgroup.closure (Set.range (SignedPerm.swapGen (n := n)))

/-- Sign-flip subgroup `V_n ≤ SignedPerm n` generated by `{v_1, ..., v_n}`. -/
def signGenSubgroup (n : ℕ) : Subgroup (SignedPerm n) :=
  Subgroup.closure (Set.range (SignedPerm.flipGen (n := n)))

private def purePermHom (n : ℕ) : Equiv.Perm (Fin n) →* SignedPerm n where
  toFun σ := ⟨σ, fun _ ↦ false⟩
  map_one' := rfl
  map_mul' _ _ := SignedPerm.ext rfl (funext fun _ ↦ rfl)

private lemma perm_inv_count_zero_eq_one {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card = 0) :
    σ = 1 := by
  have hw : (purePermHom n σ).invCount = 0 := by
    rw [SignedPerm.invCount_def]
    have h1 : (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ (purePermHom n σ).signedVal p.2 < (purePermHom n σ).signedVal p.1) =
        Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1 := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, purePermHom, MonoidHom.coe_mk,
        OneHom.coe_mk, SignedPerm.signedVal_def, Bool.false_eq_true, ↓reduceIte, one_mul,
        Fin.lt_def]; omega
    have h2 : (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ≤ p.2 ∧ (purePermHom n σ).signedVal p.1 + (purePermHom n σ).signedVal p.2 < 0) =
        ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ⟨a, b⟩ - ⟨_, hsum⟩
      simp only [purePermHom, MonoidHom.coe_mk, OneHom.coe_mk, SignedPerm.signedVal_def,
        Bool.false_eq_true, ↓reduceIte, one_mul] at hsum; omega
    rw [h1, h2, h, Finset.card_empty]
  exact congrArg SignedPerm.perm ((SignedPerm.invCount_eq_zero_iff (purePermHom n σ)).mp hw)

private lemma purePerm_mem_symmGenSubgroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    purePermHom n σ ∈ symmGenSubgroup n := by
  suffices ∀ k : ℕ, ∀ τ : Equiv.Perm (Fin n), (purePermHom n τ).invCount = k →
      purePermHom n τ ∈ symmGenSubgroup n from this (purePermHom n σ).invCount σ rfl
  intro k; induction k with
  | zero =>
    intro τ h0
    rw [(SignedPerm.invCount_eq_zero_iff (purePermHom n τ)).mp h0]
    exact Subgroup.one_mem _
  | succ k ih =>
    intro τ hk
    have hne : τ ≠ 1 := fun h1 ↦ by rw [h1, map_one, SignedPerm.invCount_one] at hk; omega
    have hex : ∃ i : Fin (n - 1), τ ⟨i.1 + 1, by omega⟩ < τ ⟨i.1, by omega⟩ := by
      by_contra hno; push Not at hno
      have hmono : Monotone τ := by
        intro a b
        suffices ∀ m : ℕ, ∀ c : Fin n, c.1 = m → a ≤ c → τ a ≤ τ c from
          fun hab ↦ this b.1 b rfl hab
        intro m; induction m using Nat.strong_induction_on with
        | _ m ihm =>
          intro c hc hab
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · rcases m with _ | m
            · have : a.1 < c.1 := hlt; omega
            · let b' : Fin n := ⟨m, by omega⟩
              have hab' : a ≤ b' := Fin.le_def.mpr (by have : a.1 < c.1 := hlt; simp [b']; omega)
              have hstep := hno ⟨m, by omega⟩
              rw [show (⟨m + 1, by omega⟩ : Fin n) = c from Fin.ext (by simp [hc])] at hstep
              exact (ihm m (Nat.lt_succ_self m) b' rfl hab').trans hstep
      have hemp : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ τ p.2 < τ p.1).card =
          0 := by
        rw [Finset.card_eq_zero, ← Finset.inversions_univ]
        exact Finset.inversions_eq_empty_of_monotone hmono Finset.univ
      exact hne (perm_inv_count_zero_eq_one hemp)
    obtain ⟨i, hi⟩ := hex
    have hs_mem : SignedPerm.swapGen i ∈ symmGenSubgroup n := Subgroup.subset_closure ⟨i, rfl⟩
    have hprod : purePermHom n τ * SignedPerm.swapGen i =
        purePermHom n (τ * (SignedPerm.swapGen i).perm) :=
      SignedPerm.ext rfl (funext fun _ ↦ rfl)
    have hgt : (purePermHom n τ).signedVal ⟨i.1 + 1, by omega⟩ <
        (purePermHom n τ).signedVal ⟨i.1, by omega⟩ := by
      simp only [purePermHom, MonoidHom.coe_mk, OneHom.coe_mk, SignedPerm.signedVal_def,
        Bool.false_eq_true, ↓reduceIte, one_mul]
      have : (τ ⟨i.1 + 1, by omega⟩).1 < (τ ⟨i.1, by omega⟩).1 := hi; omega
    have hk' : (purePermHom n (τ * (SignedPerm.swapGen i).perm)).invCount = k := by
      have hdec := SignedPerm.invCount_mul_swapGen_of_gt (w := purePermHom n τ) (i := i) hgt
      rw [hprod] at hdec; omega
    have hrec : purePermHom n τ =
        purePermHom n (τ * (SignedPerm.swapGen i).perm) * SignedPerm.swapGen i := by
      rw [← hprod]; simp
    rw [hrec]
    exact Subgroup.mul_mem _ (ih _ hk') hs_mem

/-- Membership in `symmGenSubgroup n`: an element belongs to `S_n` iff all its signs are `false`. -/
theorem mem_symmGenSubgroup_iff {n : ℕ} (w : SignedPerm n) :
    w ∈ symmGenSubgroup n ↔ w.sign = fun _ ↦ false := by
  refine ⟨fun hw ↦ ?_, fun hs ↦ ?_⟩
  · refine Subgroup.closure_induction (fun x hx ↦ ?_) (by ext; simp)
      (fun x y _ _ hx hy ↦ by ext k; simp [hx, hy]) (fun x _ hx ↦ by ext k; simp [hx]) hw
    rcases hx with ⟨i, rfl⟩; ext k; simp
  · rw [show w = purePermHom n w.perm from SignedPerm.ext rfl hs]
    exact purePerm_mem_symmGenSubgroup w.perm

private lemma list_prod_flipGen_perm_and_sign {n : ℕ} (L : List (Fin n)) (hnd : L.Nodup) :
    (L.map SignedPerm.flipGen).prod.perm = 1 ∧
      ∀ k : Fin n, (L.map SignedPerm.flipGen).prod.sign k = decide (k ∈ L) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd_tl⟩
    rcases ih hnd_tl with ⟨hp, hs⟩
    simp only [List.map_cons, List.prod_cons]
    refine ⟨by simp [hp], fun k ↦ ?_⟩
    rw [SignedPerm.mul_sign, hp, Equiv.Perm.one_apply, SignedPerm.flipGen_sign, hs k]
    by_cases hk : k = a
    · subst hk; simp [ha]
    · simp [hk]

/-- Membership in `signGenSubgroup n`: an element belongs to `V_n` iff its underlying permutation
is `1`. -/
theorem mem_signGenSubgroup_iff {n : ℕ} (w : SignedPerm n) :
    w ∈ signGenSubgroup n ↔ w.perm = 1 := by
  refine ⟨fun hw ↦ ?_, fun hp ↦ ?_⟩
  · refine Subgroup.closure_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by simp [hx, hy]) (fun x _ hx ↦ by simp [hx]) hw
    rcases hx with ⟨i, rfl⟩; simp
  · let L := (List.finRange n).filter (fun i ↦ w.sign i)
    rcases list_prod_flipGen_perm_and_sign L ((List.nodup_finRange n).filter _) with ⟨hperm, hsign⟩
    have heq : w = (L.map SignedPerm.flipGen).prod :=
      SignedPerm.ext (hp.trans hperm.symm) (funext fun k ↦ by
        rw [hsign k]; simp [L, List.mem_finRange])
    rw [heq]
    refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact Subgroup.subset_closure ⟨i, rfl⟩

/-- The sign subgroup `signGenSubgroup n` is equal to the kernel of `SignedPerm.permHom n`. -/
theorem signGenSubgroup_eq_ker_permHom (n : ℕ) :
    signGenSubgroup n = (SignedPerm.permHom n).ker := by
  ext w; exact mem_signGenSubgroup_iff w

/-- The sign subgroup `signGenSubgroup n` (`V_n`) is normal in `SignedPerm n` (`W_n`). -/
instance normal_signGenSubgroup (n : ℕ) : (signGenSubgroup n).Normal := by
  rw [signGenSubgroup_eq_ker_permHom]; infer_instance

/-- Trivial intersection `S_n ∩ V_n = {1}` in the split extension `W_n = S_n ⋉ V_n`. -/
theorem symmGenSubgroup_inf_signGenSubgroup (n : ℕ) :
    symmGenSubgroup n ⊓ signGenSubgroup n = ⊥ := by
  ext w
  simp only [Subgroup.mem_inf, mem_symmGenSubgroup_iff, mem_signGenSubgroup_iff, Subgroup.mem_bot]
  exact ⟨fun ⟨hs, hp⟩ ↦ SignedPerm.ext hp hs, fun hw ↦ hw ▸ ⟨rfl, rfl⟩⟩

/-- Generation `S_n ⊔ V_n = W_n` in the split extension `W_n = S_n ⋉ V_n`. -/
theorem symmGenSubgroup_sup_signGenSubgroup (n : ℕ) :
    symmGenSubgroup n ⊔ signGenSubgroup n = ⊤ := by
  rw [eq_top_iff]; intro w _
  let s : SignedPerm n := ⟨w.perm, fun _ ↦ false⟩
  let v : SignedPerm n := ⟨1, fun k ↦ w.sign k⟩
  have hmul : s * v = w := SignedPerm.ext (by simp [s, v]) (funext fun k ↦ by simp [s, v])
  rw [← hmul]
  exact Subgroup.mul_mem_sup ((mem_symmGenSubgroup_iff s).mpr rfl)
    ((mem_signGenSubgroup_iff v).mpr rfl)

/-- Cardinality of the hyperoctahedral group `SignedPerm n` is `2 ^ n * n!`. -/
theorem card_hyperoctahedral (n : ℕ) :
    Fintype.card (SignedPerm n) = 2 ^ n * n.factorial :=
  SignedPerm.card_eq n

/-- Presentation relation `r_i ^ 2 = 1`. -/
theorem swapGen_sq_eq_one {n : ℕ} (i : Fin (n - 1)) :
    (SignedPerm.swapGen i) ^ 2 = 1 := by
  rw [sq, SignedPerm.swapGen_mul_self]

/-- Presentation relation `(r_i * r_{i+1}) ^ 3 = 1` for adjacent transpositions. -/
theorem swapGen_mul_succ_pow_three_eq_one {n : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) :
    (SignedPerm.swapGen i * SignedPerm.swapGen j) ^ 3 = 1 := by
  have hb := SignedPerm.swapGen_braid (n := n) (i := i) (j := j) (Or.inl hij)
  calc
    (SignedPerm.swapGen i * SignedPerm.swapGen j) ^ 3
        = (SignedPerm.swapGen i * SignedPerm.swapGen j * SignedPerm.swapGen i) *
            (SignedPerm.swapGen j * SignedPerm.swapGen i * SignedPerm.swapGen j) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (SignedPerm.swapGen i * SignedPerm.swapGen j * SignedPerm.swapGen i) *
          (SignedPerm.swapGen i * SignedPerm.swapGen j * SignedPerm.swapGen i) := by rw [← hb]
    _ = SignedPerm.swapGen i * SignedPerm.swapGen j *
          ((SignedPerm.swapGen i * SignedPerm.swapGen i) *
            (SignedPerm.swapGen j * SignedPerm.swapGen i)) := by simp only [mul_assoc]
    _ = SignedPerm.swapGen i *
          ((SignedPerm.swapGen j * SignedPerm.swapGen j) * SignedPerm.swapGen i) := by
          rw [SignedPerm.swapGen_mul_self, one_mul]; simp only [mul_assoc]
    _ = 1 := by rw [SignedPerm.swapGen_mul_self, one_mul, SignedPerm.swapGen_mul_self]

/-- Presentation relation `(r_i * r_j) ^ 2 = 1` when `|i - j| > 1`. -/
theorem swapGen_mul_pow_two_eq_one {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (SignedPerm.swapGen i * SignedPerm.swapGen j) ^ 2 = 1 := by
  have hc := SignedPerm.swapGen_comm (n := n) hij
  calc
    (SignedPerm.swapGen i * SignedPerm.swapGen j) ^ 2
        = SignedPerm.swapGen i * (SignedPerm.swapGen j * SignedPerm.swapGen i) *
            SignedPerm.swapGen j := by rw [sq]; simp only [mul_assoc]
    _ = (SignedPerm.swapGen i * SignedPerm.swapGen i) *
          (SignedPerm.swapGen j * SignedPerm.swapGen j) := by rw [← hc]; simp only [mul_assoc]
    _ = 1 := by simp

/-- Presentation relation `v_i ^ 2 = 1`. -/
theorem flipGen_sq_eq_one {n : ℕ} (i : Fin n) :
    (SignedPerm.flipGen i) ^ 2 = 1 := by
  rw [sq, SignedPerm.flipGen_mul_self]

/-- Presentation relation `(v_1 * r_1) ^ 4 = 1`. -/
theorem flipGen_zero_mul_swapGen_zero_pow_four_eq_one (n : ℕ) :
    (SignedPerm.flipGen (0 : Fin (n + 2)) *
      SignedPerm.swapGen (n := n + 2) (0 : Fin (n + 1))) ^ 4 = 1 :=
  SignedPerm.flipGen_zero_mul_swapGen_zero_pow_four n

/-- Presentation relation `v_i * v_j = v_j * v_i`. -/
theorem flipGen_mul_comm {n : ℕ} (i j : Fin n) :
    SignedPerm.flipGen i * SignedPerm.flipGen j =
      SignedPerm.flipGen j * SignedPerm.flipGen i :=
  SignedPerm.flipGen_comm i j

/-- Presentation relation `r_i * v_j = v_j * r_i` for `j ≠ i, i + 1`. -/
theorem swapGen_flipGen_comm {n : ℕ} {i : Fin (n - 1)} {j : Fin n}
    (h : (j : ℕ) ≠ i ∧ (j : ℕ) ≠ (i : ℕ) + 1) :
    SignedPerm.swapGen i * SignedPerm.flipGen j =
      SignedPerm.flipGen j * SignedPerm.swapGen i :=
  SignedPerm.swapGen_mul_flipGen_comm h

/-! ### Signed compositions, bi-partitions, rearrangement `Λ`, section `μ̂`, and `W_A` -/

/-- A signed composition of `n` (`A ∈ SC(n)`), consisting of a list of nonzero integers whose
absolute values sum to `n`. -/
@[ext]
structure SignedComposition (n : ℕ) where
  /-- The ordered sequence `(a_1, ..., a_k)` of nonzero integer parts. -/
  parts : List ℤ
  /-- Every entry of `parts` is nonzero. -/
  parts_ne_zero : ∀ a ∈ parts, a ≠ 0
  /-- The sum `∑ |a_i|` of absolute values equals `n`. -/
  sum_natAbs : (parts.map Int.natAbs).sum = n
deriving DecidableEq

/-- A bi-partition of `n` (`μ = (μ⁺; μ⁻) ∈ BP(n)`), consisting of nonnegative weights summing to
`n` together with partitions `pos` and `neg` of those weights. -/
@[ext]
structure Bipartition (n : ℕ) where
  /-- Weight `|μ⁺|` of the positive partition component. -/
  posWeight : ℕ
  /-- Weight `|μ⁻|` of the negative partition component. -/
  negWeight : ℕ
  /-- Total weight condition `|μ⁺| + |μ⁻| = n`. -/
  weight_add : posWeight + negWeight = n
  /-- First partition component `μ⁺ ⊢ posWeight`. -/
  pos : posWeight.Partition
  /-- Second partition component `μ⁻ ⊢ negWeight`. -/
  neg : negWeight.Partition
deriving DecidableEq

private instance instIsTransNatGe : IsTrans ℕ (fun a b ↦ b ≤ a) :=
  ⟨fun _ _ _ hab hbc ↦ le_trans hbc hab⟩

private instance instAntisymmNatGe : Std.Antisymm (α := ℕ) (fun a b ↦ b ≤ a) :=
  ⟨fun _ _ hab hba ↦ le_antisymm hba hab⟩

private instance instTotalNatGe : Std.Total (α := ℕ) (fun a b ↦ b ≤ a) :=
  ⟨fun a b ↦ le_total b a⟩

private lemma sum_natAbs_filter_pos_add_neg (L : List ℤ) (h0 : ∀ a ∈ L, a ≠ 0) :
    ((L.filter (· > 0)).map Int.natAbs).sum + ((L.filter (· < 0)).map Int.natAbs).sum =
      (L.map Int.natAbs).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha0 : a ≠ 0 := h0 a List.mem_cons_self
    have hrec := ih fun x hx ↦ h0 x (List.mem_cons_of_mem a hx)
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · have hnot : ¬ (a > 0) := by omega
      simp only [List.filter_cons, decide_eq_true_eq, hnot, ↓reduceIte, hlt, List.map_cons,
        List.sum_cons]; omega
    · exact absurd rfl ha0
    · have hnot : ¬ (a < 0) := by omega
      simp only [List.filter_cons, decide_eq_true_eq, hgt, ↓reduceIte, hnot, List.map_cons,
        List.sum_cons]; omega

/-- Decreasing rearrangement map `Λ : SC(n) → BP(n)` sending `A` to `(Λ⁺(A); Λ⁻(A))`. -/
def bipartitionOfSignedComp (n : ℕ) : SignedComposition n → Bipartition n :=
  fun A ↦
    let posL : List ℕ := (A.parts.filter (· > 0)).map Int.natAbs
    let negL : List ℕ := (A.parts.filter (· < 0)).map Int.natAbs
    { posWeight := posL.sum
      negWeight := negL.sum
      weight_add := by
        exact (sum_natAbs_filter_pos_add_neg A.parts A.parts_ne_zero).trans A.sum_natAbs
      pos :=
        { parts := (posL : Multiset ℕ)
          parts_pos := by
            intro m hm; rw [Multiset.mem_coe, List.mem_map] at hm
            rcases hm with ⟨a, ha, rfl⟩
            have : a > 0 := by simpa using (List.mem_filter.mp ha).2
            omega
          parts_sum := by exact Multiset.sum_coe posL }
      neg :=
        { parts := (negL : Multiset ℕ)
          parts_pos := by
            intro m hm; rw [Multiset.mem_coe, List.mem_map] at hm
            rcases hm with ⟨a, ha, rfl⟩
            have : a < 0 := by simpa using (List.mem_filter.mp ha).2
            omega
          parts_sum := by exact Multiset.sum_coe negL } }

/-- Multiset of parts of the positive component `(bipartitionOfSignedComp n A).pos`. -/
@[simp, grind =]
theorem bipartitionOfSignedComp_pos_parts {n : ℕ} (A : SignedComposition n) :
    (bipartitionOfSignedComp n A).pos.parts =
      ↑((A.parts.filter (· > 0)).map Int.natAbs) := rfl

/-- Multiset of parts of the negative component `(bipartitionOfSignedComp n A).neg`. -/
@[simp, grind =]
theorem bipartitionOfSignedComp_neg_parts {n : ℕ} (A : SignedComposition n) :
    (bipartitionOfSignedComp n A).neg.parts =
      ↑((A.parts.filter (· < 0)).map Int.natAbs) := rfl

/-- Sorted decreasing positive part list `Λ⁺(A)` of a signed composition `A`. -/
def lambdaPosList {n : ℕ} (A : SignedComposition n) : List ℕ :=
  (bipartitionOfSignedComp n A).pos.parts.sort (fun a b ↦ b ≤ a)

/-- Sorted decreasing negative-magnitude part list `Λ⁻(A)` of a signed composition `A`. -/
def lambdaNegList {n : ℕ} (A : SignedComposition n) : List ℕ :=
  (bipartitionOfSignedComp n A).neg.parts.sort (fun a b ↦ b ≤ a)

private lemma map_natAbs_natCast (L : List ℕ) :
    (L.map (Nat.cast : ℕ → ℤ)).map Int.natAbs = L := by
  induction L <;> simp [*]

private lemma map_natAbs_neg_natCast (L : List ℕ) :
    (L.map (fun k : ℕ ↦ -(k : ℤ))).map Int.natAbs = L := by
  induction L <;> simp [*]

/-- Concatenation section `μ ↦ μ̂ = μ⁺ ⊔ (-μ⁻)` from `Bipartition n` to `SignedComposition n`. -/
def signedCompOfBipartition (n : ℕ) (μ : Bipartition n) : SignedComposition n where
  parts :=
    (μ.pos.parts.sort (fun a b ↦ b ≤ a)).map (Nat.cast : ℕ → ℤ) ++
      (μ.neg.parts.sort (fun a b ↦ b ≤ a)).map (fun k : ℕ ↦ -(k : ℤ))
  parts_ne_zero := by
    intro a ha
    rcases List.mem_append.mp ha with hp | hn <;> rcases List.mem_map.mp ‹_› with ⟨k, hk, rfl⟩
    · have := μ.pos.parts_pos ((Multiset.mem_sort _).mp hk); omega
    · have := μ.neg.parts_pos ((Multiset.mem_sort _).mp hk); omega
  sum_natAbs := by
    rw [List.map_append, List.sum_append, map_natAbs_natCast, map_natAbs_neg_natCast,
      ← Multiset.sum_coe, ← Multiset.sum_coe, Multiset.sort_eq, Multiset.sort_eq,
      μ.pos.parts_sum, μ.neg.parts_sum, μ.weight_add]

/-- Underlying integer list of `signedCompOfBipartition n μ`. -/
@[simp, grind =]
theorem signedCompOfBipartition_parts (n : ℕ) (μ : Bipartition n) :
    (signedCompOfBipartition n μ).parts =
      (μ.pos.parts.sort (fun a b ↦ b ≤ a)).map (Nat.cast : ℕ → ℤ) ++
        (μ.neg.parts.sort (fun a b ↦ b ≤ a)).map (fun k : ℕ ↦ -(k : ℤ)) := rfl

private lemma filter_gt_zero_signedCompOfBipartition {n : ℕ} (μ : Bipartition n) :
    (((signedCompOfBipartition n μ).parts.filter (· > 0)).map Int.natAbs) =
      μ.pos.parts.sort (fun a b ↦ b ≤ a) := by
  rw [signedCompOfBipartition_parts, List.filter_append]
  have h1 : (((μ.pos.parts.sort (fun a b ↦ b ≤ a)).map (Nat.cast : ℕ → ℤ)).filter (· > 0)) =
      (μ.pos.parts.sort (fun a b ↦ b ≤ a)).map (Nat.cast : ℕ → ℤ) :=
    List.filter_eq_self.mpr fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨k, hk, rfl⟩
      have := μ.pos.parts_pos ((Multiset.mem_sort _).mp hk); simp; omega
  have h2 : (((μ.neg.parts.sort (fun a b ↦ b ≤ a)).map
      (fun k : ℕ ↦ -(k : ℤ))).filter (· > 0)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨k, _, rfl⟩; simp
  rw [h1, h2, List.append_nil, map_natAbs_natCast]

private lemma filter_lt_zero_signedCompOfBipartition {n : ℕ} (μ : Bipartition n) :
    (((signedCompOfBipartition n μ).parts.filter (· < 0)).map Int.natAbs) =
      μ.neg.parts.sort (fun a b ↦ b ≤ a) := by
  rw [signedCompOfBipartition_parts, List.filter_append]
  have h1 : (((μ.pos.parts.sort (fun a b ↦ b ≤ a)).map (Nat.cast : ℕ → ℤ)).filter (· < 0)) =
      [] :=
    List.filter_eq_nil_iff.mpr fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨k, _, rfl⟩; simp
  have h2 : (((μ.neg.parts.sort (fun a b ↦ b ≤ a)).map
      (fun k : ℕ ↦ -(k : ℤ))).filter (· < 0)) =
      (μ.neg.parts.sort (fun a b ↦ b ≤ a)).map (fun k : ℕ ↦ -(k : ℤ)) :=
    List.filter_eq_self.mpr fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨k, hk, rfl⟩
      have := μ.neg.parts_pos ((Multiset.mem_sort _).mp hk); simp; omega
  rw [h1, h2, List.nil_append, map_natAbs_neg_natCast]

private lemma bipartition_ext_parts {n : ℕ} {μ ν : Bipartition n}
    (hp : μ.pos.parts = ν.pos.parts) (hn : μ.neg.parts = ν.neg.parts) : μ = ν := by
  have hpw : μ.posWeight = ν.posWeight := by rw [← μ.pos.parts_sum, ← ν.pos.parts_sum, hp]
  have hnw : μ.negWeight = ν.negWeight := by rw [← μ.neg.parts_sum, ← ν.neg.parts_sum, hn]
  rcases μ with ⟨pw1, nw1, hw1, p1, q1⟩
  rcases ν with ⟨pw2, nw2, hw2, p2, q2⟩
  dsimp only at hpw hnw hp hn; subst hpw; subst hnw
  congr 1 <;> exact Nat.Partition.ext ‹_›

/-- Right-inverse identity `Λ(μ̂) = μ` for all `μ ∈ BP(n)`. -/
@[simp, grind =]
theorem bipartitionOfSignedComp_signedCompOfBipartition (n : ℕ) (μ : Bipartition n) :
    bipartitionOfSignedComp n (signedCompOfBipartition n μ) = μ :=
  bipartition_ext_parts
    (by rw [bipartitionOfSignedComp_pos_parts, filter_gt_zero_signedCompOfBipartition,
          Multiset.sort_eq])
    (by rw [bipartitionOfSignedComp_neg_parts, filter_lt_zero_signedCompOfBipartition,
          Multiset.sort_eq])

/-- Surjectivity of `Λ : SC(n) → BP(n)`. -/
theorem surjective_bipartitionOfSignedComp (n : ℕ) :
    Function.Surjective (bipartitionOfSignedComp n) :=
  fun μ ↦ ⟨signedCompOfBipartition n μ, bipartitionOfSignedComp_signedCompOfBipartition n μ⟩

/-- Explicit decomposition `μ̂ = Λ⁺(A) ⊔ (-Λ⁻(A))` when `μ = Λ(A)`. -/
theorem signedCompOfBipartition_bipartitionOfSignedComp_parts {n : ℕ} (A : SignedComposition n) :
    (signedCompOfBipartition n (bipartitionOfSignedComp n A)).parts =
      (lambdaPosList A).map (Nat.cast : ℕ → ℤ) ++
        (lambdaNegList A).map (fun k : ℕ ↦ -(k : ℤ)) := rfl

/-- Prefix absolute sum `|a_1| + ⋯ + |a_k|` of the first `k` parts of `A ∈ SC(n)`. -/
def SignedComposition.prefixAbs {n : ℕ} (A : SignedComposition n) (k : ℕ) : ℕ :=
  ((A.parts.take k).map Int.natAbs).sum

/-- `SignedComposition.prefixAbs` at `0` equals `0`. -/
@[simp, grind =]
theorem SignedComposition.prefixAbs_zero {n : ℕ} (A : SignedComposition n) :
    A.prefixAbs 0 = 0 := rfl

/-- Step recurrence `prefixAbs A (i + 1) = prefixAbs A i + |A.parts[i]|` for `i < A.parts.length`.
-/
theorem SignedComposition.prefixAbs_succ {n : ℕ} (A : SignedComposition n) (i : ℕ)
    (hi : i < A.parts.length) :
    A.prefixAbs (i + 1) = A.prefixAbs i + (A.parts[i]'hi).natAbs := by
  rw [SignedComposition.prefixAbs, SignedComposition.prefixAbs, List.take_add_one,
    List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

/-- Every prefix absolute sum of `A ∈ SC(n)` is at most `n`. -/
theorem SignedComposition.prefixAbs_le {n : ℕ} (A : SignedComposition n) (k : ℕ) :
    A.prefixAbs k ≤ n := by
  have hsum : A.prefixAbs k + ((A.parts.drop k).map Int.natAbs).sum = n := by
    rw [SignedComposition.prefixAbs, ← List.sum_append, ← List.map_append,
      List.take_append_drop, A.sum_natAbs]
  omega

/-- Bonnafé–Hohlweg reflection generating set `R_A ⊆ R'_n` associated to `A ∈ SC(n)` (`0`-indexed
counterpart of `1`-indexed `|a_1| + ⋯ + |a_{i-1}| + 1 ≤ p < |a_1| + ⋯ + |a_i|` and
`v_{|a_1| + ⋯ + |a_{j-1}| + 1}` for `a_j > 0`). -/
def bonnafeHohlwegGenSet {n : ℕ} (A : SignedComposition n) : Set (SignedPerm n) :=
  { w |
    (∃ (p : Fin (n - 1)) (i : Fin A.parts.length),
      A.prefixAbs i.1 ≤ p.1 ∧ p.1 + 1 < A.prefixAbs (i.1 + 1) ∧ w = SignedPerm.swapGen p) ∨
    (∃ (q : Fin n) (j : Fin A.parts.length),
      0 < A.parts[j] ∧ q.1 = A.prefixAbs j.1 ∧ w = SignedPerm.flipGen q) }

/-- Definitional unfolding of `bonnafeHohlwegGenSet`. -/
theorem bonnafeHohlwegGenSet_def {n : ℕ} (A : SignedComposition n) :
    bonnafeHohlwegGenSet A =
      { w |
        (∃ (p : Fin (n - 1)) (i : Fin A.parts.length),
          A.prefixAbs i.1 ≤ p.1 ∧ p.1 + 1 < A.prefixAbs (i.1 + 1) ∧ w = SignedPerm.swapGen p) ∨
        (∃ (q : Fin n) (j : Fin A.parts.length),
          0 < A.parts[j] ∧ q.1 = A.prefixAbs j.1 ∧ w = SignedPerm.flipGen q) } := rfl

/-- Membership characterization for `bonnafeHohlwegGenSet A`. -/
@[simp, grind =]
theorem mem_bonnafeHohlwegGenSet_iff {n : ℕ} (A : SignedComposition n) (w : SignedPerm n) :
    w ∈ bonnafeHohlwegGenSet A ↔
      (∃ (p : Fin (n - 1)) (i : Fin A.parts.length),
        A.prefixAbs i.1 ≤ p.1 ∧ p.1 + 1 < A.prefixAbs (i.1 + 1) ∧ w = SignedPerm.swapGen p) ∨
      (∃ (q : Fin n) (j : Fin A.parts.length),
        0 < A.parts[j] ∧ q.1 = A.prefixAbs j.1 ∧ w = SignedPerm.flipGen q) := Iff.rfl

/-- Inclusion `R_A ⊆ R'_n` (`bonnafeHohlwegGenSet A ⊆ allReflectionGenSet n`). -/
theorem bonnafeHohlwegGenSet_subset_allReflectionGenSet {n : ℕ} (A : SignedComposition n) :
    bonnafeHohlwegGenSet A ⊆ allReflectionGenSet n := by
  rintro w (⟨p, _, _, _, rfl⟩ | ⟨q, _, _, _, rfl⟩)
  · exact Or.inl ⟨p, rfl⟩
  · exact Or.inr ⟨q, rfl⟩

/-- Bonnafé–Hohlweg reflection subgroup `W_A = ⟨R_A⟩ ≤ SignedPerm n` associated to `A ∈ SC(n)`. -/
def bonnafeHohlwegSubgroup {n : ℕ} (A : SignedComposition n) : Subgroup (SignedPerm n) :=
  Subgroup.closure (bonnafeHohlwegGenSet A)

/-- Definitional unfolding of `bonnafeHohlwegSubgroup`. -/
theorem bonnafeHohlwegSubgroup_def {n : ℕ} (A : SignedComposition n) :
    bonnafeHohlwegSubgroup A = Subgroup.closure (bonnafeHohlwegGenSet A) := rfl

/-! ### Soft groups `(G, BP(n))_{W_n}`, `(F, SC(n))_{W_n}`, soft homomorphism, and soft kernel -/

/-- The bi-partition soft group `(G, BP(n))_{W_n}` with `G(μ) = W_{μ̂}`. -/
def bipartitionSoftGrp (n : ℕ) : SoftGrpCat.{0} :=
  SoftGrpCat.mkOf (SignedPerm n) (Bipartition n)
    (fun μ ↦ bonnafeHohlwegSubgroup (signedCompOfBipartition n μ))

/-- Subgroup approximation of `bipartitionSoftGrp n` at `μ ∈ BP(n)`. -/
@[simp, grind =]
theorem bipartitionSoftGrp_approx (n : ℕ) (μ : Bipartition n) :
    (bipartitionSoftGrp n).approx μ = bonnafeHohlwegSubgroup (signedCompOfBipartition n μ) := rfl

/-- The signed-composition soft group `(F, SC(n))_{W_n}` with `F(A) = W_{Λ(A)^}`. -/
def signedCompSoftGrp (n : ℕ) : SoftGrpCat.{0} :=
  SoftGrpCat.mkOf (SignedPerm n) (SignedComposition n)
    (fun A ↦ bonnafeHohlwegSubgroup (signedCompOfBipartition n (bipartitionOfSignedComp n A)))

/-- Subgroup approximation of `signedCompSoftGrp n` at `A ∈ SC(n)`. -/
@[simp, grind =]
theorem signedCompSoftGrp_approx (n : ℕ) (A : SignedComposition n) :
    (signedCompSoftGrp n).approx A =
      bonnafeHohlwegSubgroup (signedCompOfBipartition n (bipartitionOfSignedComp n A)) := rfl

/-- The hyperoctahedral soft group homomorphism `(1_{W_n}, Λ) : (F, SC(n))_{W_n} → (G, BP(n))_{W_n}`
pairing the identity automorphism of `SignedPerm n` with `bipartitionOfSignedComp n`. -/
def hyperoctahedralSoftHom (n : ℕ) : signedCompSoftGrp n ⟶ bipartitionSoftGrp n where
  hom := MonoidHom.id (SignedPerm n)
  paramMap := bipartitionOfSignedComp n
  map_approx := by exact fun _ ↦ Subgroup.map_id _

/-- Underlying group homomorphism of `hyperoctahedralSoftHom n`. -/
@[simp, grind =]
theorem hyperoctahedralSoftHom_hom (n : ℕ) :
    (hyperoctahedralSoftHom n).hom = MonoidHom.id (SignedPerm n) := rfl

/-- Underlying parameter map of `hyperoctahedralSoftHom n`. -/
@[simp, grind =]
theorem hyperoctahedralSoftHom_paramMap (n : ℕ) :
    (hyperoctahedralSoftHom n).paramMap = bipartitionOfSignedComp n := rfl

/-- Commutativity of the power-set diagram `(bipartitionSoftGrp n).approxSet ∘ Λ = f̂ ∘ F` for
`hyperoctahedralSoftHom n`. -/
theorem hyperoctahedralSoftHom_comm_diagram (n : ℕ) :
    (bipartitionSoftGrp n).approxSet ∘ bipartitionOfSignedComp n =
      (Set.image (MonoidHom.id (SignedPerm n))) ∘ (signedCompSoftGrp n).approxSet :=
  (hyperoctahedralSoftHom n).image_approxSet_comp.symm

/-- The all-`(-1)` signed composition `(-1, -1, ..., -1) ∈ SC(n)` of length `n`. -/
def allNegOnes (n : ℕ) : SignedComposition n where
  parts := List.replicate n (-1)
  parts_ne_zero := by intro a ha; rw [List.eq_of_mem_replicate ha]; decide
  sum_natAbs := by simp

/-- Underlying integer list of `allNegOnes n`. -/
@[simp, grind =]
theorem allNegOnes_parts (n : ℕ) : (allNegOnes n).parts = List.replicate n (-1) := rfl

private lemma eq_allNegOnes_of_forall_eq_neg_one {n : ℕ} {A : SignedComposition n}
    (h : ∀ a ∈ A.parts, a = -1) : A = allNegOnes n := by
  have hrep : A.parts = List.replicate A.parts.length (-1) :=
    List.ext_getElem (by simp) fun k hk _ ↦ by simpa using h A.parts[k] (List.getElem_mem hk)
  have hlen : A.parts.length = n := by
    have hsum := A.sum_natAbs; rw [hrep] at hsum; simpa using hsum
  ext1; rw [hrep, hlen, allNegOnes_parts]

private lemma bonnafeHohlwegGenSet_eq_empty_iff {n : ℕ} (B : SignedComposition n) :
    bonnafeHohlwegGenSet B = ∅ ↔ B = allNegOnes n := by
  refine ⟨fun hemp ↦ eq_allNegOnes_of_forall_eq_neg_one fun a ha ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have hnz : B.parts[k] ≠ 0 := B.parts_ne_zero _ (List.getElem_mem hk)
    have hsucc := B.prefixAbs_succ k hk
    have hle_n : B.prefixAbs (k + 1) ≤ n := B.prefixAbs_le (k + 1)
    have hle_one : (B.parts[k]).natAbs ≤ 1 := by
      by_contra hgt
      let p : Fin (n - 1) := ⟨B.prefixAbs k, by omega⟩
      have hmem : SignedPerm.swapGen p ∈ bonnafeHohlwegGenSet B :=
        Or.inl ⟨p, ⟨k, hk⟩, le_rfl, by simp [p]; omega, rfl⟩
      rw [hemp] at hmem; exact hmem
    have hnot_pos : ¬ 0 < B.parts[k] := fun hpos ↦ by
      let q : Fin n := ⟨B.prefixAbs k, by omega⟩
      have hmem : SignedPerm.flipGen q ∈ bonnafeHohlwegGenSet B :=
        Or.inr ⟨q, ⟨k, hk⟩, hpos, rfl, rfl⟩
      rw [hemp] at hmem; exact hmem
    omega
  · subst hB
    rw [Set.eq_empty_iff_forall_notMem]
    rintro w (⟨p, i, hp1, hp2, _⟩ | ⟨q, j, hjpos, _, _⟩)
    · have hsucc := (allNegOnes n).prefixAbs_succ i.1 i.isLt
      have hi_eq : (allNegOnes n).parts[i.1]'i.isLt = -1 :=
        List.eq_of_mem_replicate (by rw [← allNegOnes_parts n]; exact List.getElem_mem i.isLt)
      rw [hi_eq] at hsucc; simp only [Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one] at hsucc
      omega
    · have hj_eq : (allNegOnes n).parts[j] = -1 :=
        List.eq_of_mem_replicate (by rw [← allNegOnes_parts n]; exact List.getElem_mem j.isLt)
      rw [hj_eq] at hjpos; omega

private lemma bonnafeHohlwegSubgroup_eq_bot_iff {n : ℕ} (B : SignedComposition n) :
    bonnafeHohlwegSubgroup B = ⊥ ↔ B = allNegOnes n := by
  rw [bonnafeHohlwegSubgroup_def, Subgroup.closure_eq_bot_iff, ← bonnafeHohlwegGenSet_eq_empty_iff]
  refine ⟨fun hsub ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_,
    fun hemp ↦ by rw [hemp]; exact Set.empty_subset _⟩
  have hw1 : w = 1 := hsub hw
  rcases hw with (⟨p, _, _, _, rfl⟩ | ⟨q, _, _, _, rfl⟩)
  · exact SignedPerm.swapGen_ne_one p hw1
  · exact SignedPerm.flipGen_ne_one q hw1

private lemma signedCompOfBipartition_bipartitionOfSignedComp_eq_allNegOnes_iff {n : ℕ}
    (A : SignedComposition n) :
    signedCompOfBipartition n (bipartitionOfSignedComp n A) = allNegOnes n ↔
      A = allNegOnes n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hparts := congrArg SignedComposition.parts h
    rw [signedCompOfBipartition_parts, allNegOnes_parts] at hparts
    have hpos_nil : (bipartitionOfSignedComp n A).pos.parts.sort (fun a b ↦ b ≤ a) = [] := by
      rcases hsort : (bipartitionOfSignedComp n A).pos.parts.sort (fun a b ↦ b ≤ a) with _ | ⟨k, tl⟩
      · rfl
      · exfalso
        have hk_mem : k ∈ (bipartitionOfSignedComp n A).pos.parts.sort (fun a b ↦ b ≤ a) := by
          rw [hsort]; exact List.mem_cons_self
        have hk_pos := (bipartitionOfSignedComp n A).pos.parts_pos ((Multiset.mem_sort _).mp hk_mem)
        have hmem_z : (k : ℤ) ∈ List.replicate n (-1 : ℤ) := by rw [← hparts, hsort]; simp
        have := List.eq_of_mem_replicate hmem_z; omega
    have hfilt_pos : A.parts.filter (· > 0) = [] := by
      have hm : (bipartitionOfSignedComp n A).pos.parts = 0 := by
        rw [← Multiset.sort_eq (bipartitionOfSignedComp n A).pos.parts (fun a b ↦ b ≤ a), hpos_nil]
        rfl
      rwa [bipartitionOfSignedComp_pos_parts, Multiset.coe_eq_zero, List.map_eq_nil_iff] at hm
    rw [hpos_nil, List.map_nil, List.nil_append] at hparts
    refine eq_allNegOnes_of_forall_eq_neg_one fun a ha ↦ ?_
    have ha_nz : a ≠ 0 := A.parts_ne_zero a ha
    have ha_not_pos : ¬ (a > 0) := fun hgt ↦ by
      have hmem : a ∈ A.parts.filter (· > 0) := List.mem_filter.mpr ⟨ha, decide_eq_true hgt⟩
      rw [hfilt_pos] at hmem; cases hmem
    have ha_lt : a < 0 := by omega
    have hmem_sort : a.natAbs ∈ (bipartitionOfSignedComp n A).neg.parts.sort (fun x y ↦ y ≤ x) :=
      (Multiset.mem_sort _).mpr <| by
        rw [bipartitionOfSignedComp_neg_parts, Multiset.mem_coe, List.mem_map]
        exact ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true ha_lt⟩, rfl⟩
    have hmem_rep : -(a.natAbs : ℤ) ∈ List.replicate n (-1 : ℤ) := by
      rw [← hparts, List.mem_map]; exact ⟨a.natAbs, hmem_sort, rfl⟩
    have := List.eq_of_mem_replicate hmem_rep; omega
  · subst h
    have hpos_empty : (bipartitionOfSignedComp n (allNegOnes n)).pos.parts = 0 := by
      rw [bipartitionOfSignedComp_pos_parts, allNegOnes_parts]
      have hf : (List.replicate n (-1 : ℤ)).filter (· > 0) = [] :=
        List.filter_eq_nil_iff.mpr fun a ha ↦ by rw [List.eq_of_mem_replicate ha]; decide
      simp [hf]
    have hneg_rep : (bipartitionOfSignedComp n (allNegOnes n)).neg.parts =
        Multiset.replicate n 1 := by
      rw [bipartitionOfSignedComp_neg_parts, allNegOnes_parts]
      have hf : (List.replicate n (-1 : ℤ)).filter (· < 0) = List.replicate n (-1 : ℤ) :=
        List.filter_eq_self.mpr fun a ha ↦ by rw [List.eq_of_mem_replicate ha]; decide
      rw [hf, List.map_replicate]; rfl
    have hsort_pos :
        (bipartitionOfSignedComp n (allNegOnes n)).pos.parts.sort (fun a b ↦ b ≤ a) = [] := by
      rw [hpos_empty, Multiset.sort_zero]
    have hsort_neg :
        (bipartitionOfSignedComp n (allNegOnes n)).neg.parts.sort (fun a b ↦ b ≤ a) =
          List.replicate n 1 := by
      rw [hneg_rep]
      have hlen : ((Multiset.replicate n 1).sort (fun a b ↦ b ≤ a)).length =
          (List.replicate n 1).length := by
        rw [Multiset.length_sort, Multiset.card_replicate, List.length_replicate]
      refine List.ext_getElem hlen fun k hk _ ↦ ?_
      have hmem : ((Multiset.replicate n 1).sort (fun a b ↦ b ≤ a))[k]'hk ∈
          Multiset.replicate n 1 := (Multiset.mem_sort _).mp (List.getElem_mem hk)
      exact (Multiset.eq_of_mem_replicate hmem).trans (List.getElem_replicate _).symm
    ext1
    rw [signedCompOfBipartition_parts, hsort_pos, hsort_neg, List.map_nil, List.nil_append,
      List.map_replicate, allNegOnes_parts]; rfl

/-- Exact soft kernel parameter set of the hyperoctahedral soft group homomorphism
`(1_{W_n}, Λ) : (F, SC(n))_{W_n} → (G, BP(n))_{W_n}`: it is the singleton `{allNegOnes n}`. -/
theorem softKernelParamSet_hyperoctahedralSoftHom (n : ℕ) :
    (hyperoctahedralSoftHom n).softKernelParamSet = {allNegOnes n} := by
  ext A
  let A' : SignedComposition n := A
  change bonnafeHohlwegSubgroup (signedCompOfBipartition n (bipartitionOfSignedComp n A')) =
    (MonoidHom.id (SignedPerm n)).ker ↔ A' = allNegOnes n
  rw [MonoidHom.ker_id, bonnafeHohlwegSubgroup_eq_bot_iff,
    signedCompOfBipartition_bipartitionOfSignedComp_eq_allNegOnes_iff]

/-! ### Categorical consequences for `hyperoctahedralSoftHom` -/

/-- `hyperoctahedralSoftHom n` has a nonempty soft kernel for every `n : ℕ` (witnessed by
`allNegOnes n`). -/
theorem hasNonemptySoftKernel_hyperoctahedralSoftHom (n : ℕ) :
    (hyperoctahedralSoftHom n).HasNonemptySoftKernel := by
  rw [SoftGroupHom.hasNonemptySoftKernel_iff_nonempty_set,
    softKernelParamSet_hyperoctahedralSoftHom]
  exact Set.singleton_nonempty (allNegOnes n)

/-- The soft kernel of `hyperoctahedralSoftHom n` is a trivial soft group for every `n : ℕ`. -/
theorem isTrivialSoftGroup_softKernel_hyperoctahedralSoftHom (n : ℕ) :
    IsTrivialSoftGroup (hyperoctahedralSoftHom n).softKernel :=
  (injective_hom_iff_isTrivialSoftGroup_softKernel (hyperoctahedralSoftHom n)
    (hasNonemptySoftKernel_hyperoctahedralSoftHom n)).mp Function.injective_id

/-- `hyperoctahedralSoftHom n` is an epimorphism in `SoftGrpCat` for every `n : ℕ`. -/
theorem epi_hyperoctahedralSoftHom (n : ℕ) :
    CategoryTheory.Epi (hyperoctahedralSoftHom n) :=
  epi_of_surjective (hyperoctahedralSoftHom n) Function.surjective_id
    (surjective_bipartitionOfSignedComp n)

/-- For `n + 2 ≥ 2`, the rearrangement map `bipartitionOfSignedComp (n + 2)` is not injective
(witnessed by `(1, -1, ...)` vs `(-1, 1, ...)`). -/
theorem not_injective_bipartitionOfSignedComp_add_two (n : ℕ) :
    ¬ Function.Injective (bipartitionOfSignedComp (n + 2)) := by
  intro hinj
  let A₁ : SignedComposition (n + 2) :=
    { parts := (1 : ℤ) :: (-1 : ℤ) :: List.replicate n (-1 : ℤ)
      parts_ne_zero := by
        intro a ha; rcases List.mem_cons.mp ha with rfl | h
        · decide
        · rcases List.mem_cons.mp h with rfl | h
          · decide
          · rw [List.eq_of_mem_replicate h]; decide
      sum_natAbs := by simp; omega }
  let A₂ : SignedComposition (n + 2) :=
    { parts := (-1 : ℤ) :: (1 : ℤ) :: List.replicate n (-1 : ℤ)
      parts_ne_zero := by
        intro a ha; rcases List.mem_cons.mp ha with rfl | h
        · decide
        · rcases List.mem_cons.mp h with rfl | h
          · decide
          · rw [List.eq_of_mem_replicate h]; decide
      sum_natAbs := by simp; omega }
  have hne : A₁ ≠ A₂ := fun h ↦ by
    have hp := congrArg SignedComposition.parts h; simp [A₁, A₂] at hp
  have hf_gt : (List.replicate n (-1 : ℤ)).filter (· > 0) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha ↦ by rw [List.eq_of_mem_replicate ha]; decide
  have hf_lt : (List.replicate n (-1 : ℤ)).filter (· < 0) = List.replicate n (-1 : ℤ) :=
    List.filter_eq_self.mpr fun a ha ↦ by rw [List.eq_of_mem_replicate ha]; decide
  exact hne <| hinj <| bipartition_ext_parts
    (by simp [bipartitionOfSignedComp_pos_parts, A₁, A₂, hf_gt])
    (by simp [bipartitionOfSignedComp_neg_parts, A₁, A₂, hf_lt])

/-- For `n + 2 ≥ 2`, `hyperoctahedralSoftHom (n + 2)` is not a monomorphism in `SoftGrpCat`,
demonstrating that injectivity of the underlying group homomorphism (`1_{W_n}`) does not suffice
for categorical monicity when the parameter map `Λ` is non-injective. -/
theorem not_mono_hyperoctahedralSoftHom_add_two (n : ℕ) :
    ¬ CategoryTheory.Mono (hyperoctahedralSoftHom (n + 2)) := by
  intro hmono
  exact not_injective_bipartitionOfSignedComp_add_two n
    (injective_of_mono (hyperoctahedralSoftHom (n + 2))
      (hasNonemptySoftKernel_hyperoctahedralSoftHom (n + 2))).2

end Papers.arxiv_2307_16493
