module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, Zheyan Wan,
   "The photography method: solving pentagon equation", arXiv:2305.11945,
   https://arxiv.org/abs/2305.11945, DOI: https://doi.org/10.1142/S0218216523500748. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11945.Defs
public import Papers.arxiv_2305_11945.KorepanovMatrix
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Korepanov Area-Matrix Braid Cocycle and Pure Braid Representation

Formalization of the Korepanov area-matrix braid cocycle action and the induced non-trivial
$2n \times 2n$ linear representation of the pure braid group from Section 3 of Manturov and Wan,
*The photography method: solving pentagon equation* (`arXiv:2305.11945`, `gamma-rep-8.tex:807-812`).

All results are proved over an arbitrary field `K` (of any characteristic) under standard Lean
axioms.

## Main declarations

- `BigonVertex`, `KorepanovParamField`, `korepanovVar`, `korepanovVar_sub_ne_zero`,
  `korepanovPermAut`: rational function field $K(z_N, z_S, z_0, \dots, z_{n-1})$ of vertex
  parameters of the $n$-punctured bigon and its canonical strand-permutation automorphisms.
- `korepanovFourFlipBlock`, `korepanovFourFlipBlockInv`, `korepanovFourFlipBlock_eq_four_flips`,
  `korepanovFourFlipBlock_braid`: exact $4 \times 4$ area-transport block matrix realizing four
  Korepanov diagonal flips per elementary half-twist, its inverse, column-sum property, and the
  $6 \times 6$ cocycle braid identity.
- `KorepanovTwistedMat`, `korepanovGenTwisted`, `korepanovBraidCocycle`,
  `korepanovBraidAction`: semidirect product $\mathfrak{S}_n \ltimes \mathrm{GL}_{2n}(F)$,
  braid cocycle homomorphism on `TauCeti.BraidGroup n`, and action on $2n$-component triangle
  area vectors.
- `korepanovPureBraidRep`, `korepanovPureBraidRep_col_sum`,
  `korepanovPureBraidRep_preserves_totalArea`, `korepanovPureBraidRep_sigma_sq_ne_one`,
  `exists_pureBraid_korepanovAction_ne`: genuine $2n \times 2n$ linear representation of
  `TauCeti.BraidGroup.pureSubgroup n`, column-sum / total-area invariance, and non-triviality
  over every field `K`.

## Source correspondence

- Pure braid group action from Korepanov's area-splitting matrices (Section 3,
  `gamma-rep-8.tex:807-812`): `korepanovFourFlipBlock_eq_four_flips`, `korepanovBraidCocycle`,
  `korepanovBraidAction`, `korepanovPureBraidRep`, and `korepanovPureBraidRep_sigma_sq_ne_one`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_11945

open Matrix

public section

section BigonVertexSetup

/-- Vertex index of the standard triangulated $n$-punctured bigon: boundary vertices `north` ($N$)
and `south` ($S$) together with $n$ interior punctures `puncture k` (`k : Fin n`). -/
inductive BigonVertex (n : ℕ) : Type
  | north
  | south
  | puncture (k : Fin n)
  deriving DecidableEq

/-- Rational function field $K(z_N, z_S, z_0, \dots, z_{n-1})$ of vertex parameters of the
$n$-punctured bigon over an arbitrary field `K`. -/
abbrev KorepanovParamField (n : ℕ) (K : Type*) [Field K] : Type _ :=
  FractionRing (MvPolynomial (BigonVertex n) K)

/-- Canonical indeterminate in `KorepanovParamField n K` associated with `v : BigonVertex n`. -/
noncomputable def korepanovVar {n : ℕ} {K : Type*} [Field K] (v : BigonVertex n) :
    KorepanovParamField n K :=
  algebraMap (MvPolynomial (BigonVertex n) K) (KorepanovParamField n K) (MvPolynomial.X v)

/-- Distinct bigon vertices yield distinct indeterminates in `KorepanovParamField n K`. -/
theorem korepanovVar_injective {n : ℕ} {K : Type*} [Field K] :
    Function.Injective (korepanovVar (n := n) (K := K)) := by
  intro v w hvw
  have hpoly : (MvPolynomial.X v : MvPolynomial (BigonVertex n) K) = MvPolynomial.X w :=
    IsFractionRing.injective (MvPolynomial (BigonVertex n) K) (KorepanovParamField n K) hvw
  have hc := congrArg
    (MvPolynomial.eval₂Hom (RingHom.id K)
      (fun x : BigonVertex n => if x = v then (1 : K) else 0))
    hpoly
  simp only [MvPolynomial.eval₂Hom_X', ↓reduceIte] at hc
  split_ifs at hc with h
  · exact h.symm
  · exact absurd hc one_ne_zero

/-- For any two distinct vertices `v ≠ w`, the difference `korepanovVar v - korepanovVar w` is
nonzero over every field `K`. -/
theorem korepanovVar_sub_ne_zero {n : ℕ} {K : Type*} [Field K]
    {v w : BigonVertex n} (h : v ≠ w) :
    korepanovVar (K := K) v - korepanovVar w ≠ 0 :=
  sub_ne_zero.mpr (korepanovVar_injective.ne h)

private lemma north_ne_south {n : ℕ} : (BigonVertex.north : BigonVertex n) ≠ .south :=
  fun h => by cases h

private lemma north_ne_puncture {n : ℕ} (k : Fin n) :
    (BigonVertex.north : BigonVertex n) ≠ .puncture k :=
  fun h => by cases h

private lemma south_ne_puncture {n : ℕ} (k : Fin n) :
    (BigonVertex.south : BigonVertex n) ≠ .puncture k :=
  fun h => by cases h

private def bigonVertexPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (BigonVertex n) where
  toFun
    | .north => .north
    | .south => .south
    | .puncture k => .puncture (π k)
  invFun
    | .north => .north
    | .south => .south
    | .puncture k => .puncture (π⁻¹ k)
  left_inv v := by cases v <;> simp
  right_inv v := by cases v <;> simp

/-- Canonical field automorphism of `KorepanovParamField n K` induced by `π : Equiv.Perm (Fin n)`,
fixing `north` and `south` and sending `puncture k ↦ puncture (π k)`. -/
noncomputable def korepanovPermAut {n : ℕ} {K : Type*} [Field K] (π : Equiv.Perm (Fin n)) :
    KorepanovParamField n K ≃+* KorepanovParamField n K :=
  IsFractionRing.ringEquivOfRingEquiv
    (MvPolynomial.renameEquiv K (bigonVertexPerm π)).toRingEquiv

/-- Action of `korepanovPermAut π` on vertex indeterminates. -/
@[simp]
theorem korepanovPermAut_korepanovVar {n : ℕ} {K : Type*} [Field K]
    (π : Equiv.Perm (Fin n)) (v : BigonVertex n) :
    korepanovPermAut (K := K) π (korepanovVar v) =
      korepanovVar (match v with
        | .north => .north
        | .south => .south
        | .puncture k => .puncture (π k)) := by
  simp only [korepanovPermAut, korepanovVar, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  cases v <;> rfl

/-- `korepanovPermAut π` fixes the north boundary parameter. -/
theorem korepanovPermAut_north {n : ℕ} {K : Type*} [Field K] (π : Equiv.Perm (Fin n)) :
    korepanovPermAut (K := K) π (korepanovVar .north) = korepanovVar .north :=
  korepanovPermAut_korepanovVar π .north

/-- `korepanovPermAut π` fixes the south boundary parameter. -/
theorem korepanovPermAut_south {n : ℕ} {K : Type*} [Field K] (π : Equiv.Perm (Fin n)) :
    korepanovPermAut (K := K) π (korepanovVar .south) = korepanovVar .south :=
  korepanovPermAut_korepanovVar π .south

/-- `korepanovPermAut π` permutes the puncture indeterminates by `π`. -/
theorem korepanovPermAut_puncture {n : ℕ} {K : Type*} [Field K]
    (π : Equiv.Perm (Fin n)) (k : Fin n) :
    korepanovPermAut (K := K) π (korepanovVar (.puncture k)) =
      korepanovVar (.puncture (π k)) :=
  korepanovPermAut_korepanovVar π (.puncture k)

/-- `korepanovPermAut π` fixes base-field constants. -/
@[simp]
theorem korepanovPermAut_algebraMap {n : ℕ} {K : Type*} [Field K]
    (π : Equiv.Perm (Fin n)) (c : K) :
    korepanovPermAut (K := K) π (algebraMap K (KorepanovParamField n K) c) =
      algebraMap K (KorepanovParamField n K) c := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (BigonVertex n) K) (KorepanovParamField n K)]
  simp only [korepanovPermAut, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]

private lemma korepanovParamField_ringEquiv_ext {n : ℕ} {K : Type*} [Field K]
    {f g : KorepanovParamField n K ≃+* KorepanovParamField n K}
    (hconst : ∀ c : K, f (algebraMap K (KorepanovParamField n K) c) =
      g (algebraMap K (KorepanovParamField n K) c))
    (hvar : ∀ v : BigonVertex n, f (korepanovVar v) = g (korepanovVar v)) : f = g := by
  have hhom : f.toRingHom = g.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := MvPolynomial (BigonVertex n) K)
    intro p
    have hpoly : f.toRingHom.comp
          (algebraMap (MvPolynomial (BigonVertex n) K) (KorepanovParamField n K)) =
        g.toRingHom.comp
          (algebraMap (MvPolynomial (BigonVertex n) K) (KorepanovParamField n K)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply K (MvPolynomial (BigonVertex n) K)
            (KorepanovParamField n K)]
        exact hconst c
      · exact hvar
    exact DFunLike.congr_fun hpoly p
  ext x; exact DFunLike.congr_fun hhom x

/-- The identity permutation induces the identity field automorphism. -/
@[simp]
theorem korepanovPermAut_one {n : ℕ} {K : Type*} [Field K] :
    korepanovPermAut (n := n) (K := K) 1 = RingEquiv.refl _ := by
  apply korepanovParamField_ringEquiv_ext
  · intro c; simp
  · intro v; cases v <;> simp

/-- `korepanovPermAut` respects permutation multiplication. -/
theorem korepanovPermAut_mul {n : ℕ} {K : Type*} [Field K]
    (π₁ π₂ : Equiv.Perm (Fin n)) :
    korepanovPermAut (K := K) (π₁ * π₂) = korepanovPermAut π₁ * korepanovPermAut π₂ := by
  apply korepanovParamField_ringEquiv_ext
  · intro c; simp
  · intro v; cases v <;> simp

end BigonVertexSetup

section BlockEmbedding

private def blockEntry {k : ℕ} {F : Type*} [Ring F] (offset r c : ℕ)
    (M : Matrix (Fin k) (Fin k) F) : F :=
  if hr : offset ≤ r ∧ r < offset + k then
    if hc : offset ≤ c ∧ c < offset + k then
      M ⟨r - offset, by omega⟩ ⟨c - offset, by omega⟩
    else 0
  else if r = c then 1 else 0

private lemma blockEntry_of_mem {k : ℕ} {F : Type*} [Ring F] (offset : ℕ)
    (M : Matrix (Fin k) (Fin k) F) {r c : ℕ} (hr : offset ≤ r ∧ r < offset + k)
    (hc : offset ≤ c ∧ c < offset + k) :
    blockEntry offset r c M = M ⟨r - offset, by omega⟩ ⟨c - offset, by omega⟩ := by
  dsimp only [blockEntry]
  split_ifs; rfl

private lemma blockEntry_add {k : ℕ} {F : Type*} [Ring F] (offset : ℕ)
    (M : Matrix (Fin k) (Fin k) F) (a b : Fin k) :
    blockEntry offset (offset + a.val) (offset + b.val) M = M a b := by
  dsimp only [blockEntry]
  split_ifs with h1 h2
  · congr 1 <;> exact Fin.ext (Nat.add_sub_cancel_left _ _)
  · have := b.isLt; omega
  all_goals have := a.isLt; omega

private lemma blockEntry_of_not_left {k : ℕ} {F : Type*} [Ring F] (offset : ℕ)
    (M : Matrix (Fin k) (Fin k) F) {r c : ℕ} (hr : ¬ (offset ≤ r ∧ r < offset + k)) :
    blockEntry offset r c M = if r = c then 1 else 0 := by
  simp [blockEntry, hr]

private lemma blockEntry_of_left_not_right {k : ℕ} {F : Type*} [Ring F] (offset : ℕ)
    (M : Matrix (Fin k) (Fin k) F) {r c : ℕ} (hr : offset ≤ r ∧ r < offset + k)
    (hc : ¬ (offset ≤ c ∧ c < offset + k)) :
    blockEntry offset r c M = 0 := by
  simp [blockEntry, hr, hc]

private lemma blockEntry_of_not_left_right {k : ℕ} {F : Type*} [Ring F] (offset : ℕ)
    (M : Matrix (Fin k) (Fin k) F) {r c : ℕ} (hr : ¬ (offset ≤ r ∧ r < offset + k))
    (hc : offset ≤ c ∧ c < offset + k) :
    blockEntry offset r c M = 0 := by
  have hrc : r ≠ c := by omega
  simp [blockEntry, hr, hrc]

private lemma sum_block_range {m k : ℕ} {F : Type*} [AddCommMonoid F]
    (offset : ℕ) (h : offset + k ≤ m) (g : ℕ → F)
    (hg1 : ∀ s < offset, g s = 0) (hg2 : ∀ s, offset + k ≤ s → g s = 0) :
    ∑ s : Fin m, g s.val = ∑ s' : Fin k, g (offset + s'.val) := by
  rw [Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range (fun s' => g (offset + s'))]
  have hm : m = (offset + k) + (m - (offset + k)) := by omega
  rw [hm, Finset.sum_range_add, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range offset, g x = 0 :=
    Finset.sum_eq_zero fun x hx => hg1 x (Finset.mem_range.mp hx)
  have h2 : ∑ x ∈ Finset.range (m - (offset + k)), g (offset + k + x) = 0 :=
    Finset.sum_eq_zero fun x _ => hg2 _ (by omega)
  rw [h0, h2, zero_add, add_zero]

private def embedBlock {m k : ℕ} {F : Type*} [Ring F] (offset : ℕ)
    (M : Matrix (Fin k) (Fin k) F) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun r c => blockEntry offset r.val c.val M

private lemma embedBlock_one {m k : ℕ} {F : Type*} [Ring F] (offset : ℕ) :
    embedBlock (m := m) (F := F) offset (1 : Matrix (Fin k) (Fin k) F) = 1 := by
  ext r c
  simp only [embedBlock, blockEntry, Matrix.of_apply, Matrix.one_apply]
  split_ifs with hr hc hrc <;> simp_all [Fin.ext_iff]; omega

private lemma embedBlock_mul {m k : ℕ} {F : Type*} [Ring F] (offset : ℕ) (h : offset + k ≤ m)
    (A B : Matrix (Fin k) (Fin k) F) :
    embedBlock (m := m) offset A * embedBlock offset B = embedBlock offset (A * B) := by
  ext r c
  simp only [Matrix.mul_apply, embedBlock, Matrix.of_apply]
  by_cases hr : offset ≤ r.val ∧ r.val < offset + k
  · let r' : Fin k := ⟨r.val - offset, by omega⟩
    have hr_eq : r.val = offset + r'.val := by dsimp [r']; omega
    rw [hr_eq]
    have hsum : ∑ s : Fin m,
        blockEntry offset (offset + r'.val) s.val A * blockEntry offset s.val c.val B =
        ∑ s' : Fin k, A r' s' * blockEntry offset (offset + s'.val) c.val B := by
      rw [sum_block_range offset h (fun s =>
        blockEntry offset (offset + r'.val) s A * blockEntry offset s c.val B)
        (fun s hs => by rw [blockEntry_of_left_not_right offset A (by omega) (by omega), zero_mul])
        (fun s hs => by rw [blockEntry_of_left_not_right offset A (by omega) (by omega), zero_mul])]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [blockEntry_add]
    rw [hsum]
    by_cases hc : offset ≤ c.val ∧ c.val < offset + k
    · let c' : Fin k := ⟨c.val - offset, by omega⟩
      have hc_eq : c.val = offset + c'.val := by dsimp [c']; omega
      rw [hc_eq, blockEntry_add]
      simp only [blockEntry_add, Matrix.mul_apply]
    · rw [blockEntry_of_left_not_right offset (A * B) (by omega) hc]
      refine Finset.sum_eq_zero fun s' _ => ?_
      rw [blockEntry_of_left_not_right offset B (by omega) hc, mul_zero]
  · rw [blockEntry_of_not_left offset (A * B) hr]
    rw [Finset.sum_eq_single r]
    · simp [blockEntry_of_not_left offset A hr, blockEntry_of_not_left offset B hr]
    · intro s _ hsr
      simp [blockEntry_of_not_left offset A hr, Fin.val_ne_of_ne hsr.symm]
    · intro hr_mem; exact absurd (Finset.mem_univ r) hr_mem

private lemma embedBlock_comm_of_le {m k₁ k₂ : ℕ} {F : Type*} [Ring F]
    (o₁ o₂ : ℕ) (hsep : o₁ + k₁ ≤ o₂)
    (A : Matrix (Fin k₁) (Fin k₁) F) (B : Matrix (Fin k₂) (Fin k₂) F) :
    embedBlock (m := m) o₁ A * embedBlock o₂ B = embedBlock o₂ B * embedBlock o₁ A := by
  ext r c
  simp only [Matrix.mul_apply, embedBlock, Matrix.of_apply]
  by_cases hr₁ : o₁ ≤ r.val ∧ r.val < o₁ + k₁
  · have hr₂ : ¬ (o₂ ≤ r.val ∧ r.val < o₂ + k₂) := by omega
    rw [Finset.sum_eq_single c]
    · symm
      rw [Finset.sum_eq_single r]
      · simp only [blockEntry_of_not_left o₂ B hr₂, ↓reduceIte, one_mul]
        by_cases hc₁ : o₁ ≤ c.val ∧ c.val < o₁ + k₁
        · have hc₂ : ¬ (o₂ ≤ c.val ∧ c.val < o₂ + k₂) := by omega
          simp [blockEntry_of_not_left o₂ B hc₂]
        · rw [blockEntry_of_left_not_right o₁ A hr₁ hc₁, zero_mul]
      · intro s _ hsr
        simp [blockEntry_of_not_left o₂ B hr₂, Fin.val_ne_of_ne hsr.symm]
      · intro hr_mem; exact absurd (Finset.mem_univ r) hr_mem
    · intro s _ hsc
      by_cases hs₁ : o₁ ≤ s.val ∧ s.val < o₁ + k₁
      · have hs₂ : ¬ (o₂ ≤ s.val ∧ s.val < o₂ + k₂) := by omega
        simp [blockEntry_of_not_left o₂ B hs₂, Fin.val_ne_of_ne hsc]
      · simp [blockEntry_of_left_not_right o₁ A hr₁ hs₁]
    · intro hc_mem; exact absurd (Finset.mem_univ c) hc_mem
  · rw [Finset.sum_eq_single r]
    · simp only [blockEntry_of_not_left o₁ A hr₁, ↓reduceIte, one_mul]
      symm
      rw [Finset.sum_eq_single c]
      · by_cases hc₁ : o₁ ≤ c.val ∧ c.val < o₁ + k₁
        · have hc₂ : ¬ (o₂ ≤ c.val ∧ c.val < o₂ + k₂) := by omega
          have hrc : r.val ≠ c.val := fun h => hr₁ (h ▸ hc₁)
          have h0 : blockEntry o₂ r.val c.val B = 0 := by
            by_cases hr₂ : o₂ ≤ r.val ∧ r.val < o₂ + k₂
            · exact blockEntry_of_left_not_right o₂ B hr₂ hc₂
            · exact (blockEntry_of_not_left o₂ B hr₂).trans
                (ite_eq_right_iff.mpr fun h => absurd h hrc)
          rw [h0, zero_mul]
        · rw [blockEntry_of_not_left o₁ A hc₁, ite_eq_left_iff.mpr (fun h => absurd rfl h),
            mul_one]
      · intro s _ hsc
        by_cases hs₁ : o₁ ≤ s.val ∧ s.val < o₁ + k₁
        · have hs₂ : ¬ (o₂ ≤ s.val ∧ s.val < o₂ + k₂) := by omega
          have hrs : r.val ≠ s.val := fun h => hr₁ (h ▸ hs₁)
          have h0 : blockEntry o₂ r.val s.val B = 0 := by
            by_cases hr₂ : o₂ ≤ r.val ∧ r.val < o₂ + k₂
            · exact blockEntry_of_left_not_right o₂ B hr₂ hs₂
            · exact (blockEntry_of_not_left o₂ B hr₂).trans
                (ite_eq_right_iff.mpr fun h => absurd h hrs)
          rw [h0, zero_mul]
        · simp [blockEntry_of_not_left o₁ A hs₁, Fin.val_ne_of_ne hsc]
      · intro hc_mem; exact absurd (Finset.mem_univ c) hc_mem
    · intro s _ hsr
      simp [blockEntry_of_not_left o₁ A hr₁, Fin.val_ne_of_ne hsr.symm]
    · intro hr_mem; exact absurd (Finset.mem_univ r) hr_mem

private lemma embedBlock_col_sum {m k : ℕ} {F : Type*} [Ring F] (offset : ℕ) (h : offset + k ≤ m)
    {M : Matrix (Fin k) (Fin k) F} (hM : ∀ j : Fin k, ∑ r : Fin k, M r j = 1) (c : Fin m) :
    ∑ r : Fin m, embedBlock offset M r c = 1 := by
  simp only [embedBlock, Matrix.of_apply]
  by_cases hc : offset ≤ c.val ∧ c.val < offset + k
  · let c' : Fin k := ⟨c.val - offset, by omega⟩
    have hc_eq : c.val = offset + c'.val := by dsimp [c']; omega
    rw [hc_eq]
    have hsum : ∑ r : Fin m, blockEntry offset r.val (offset + c'.val) M =
        ∑ r' : Fin k, M r' c' := by
      rw [sum_block_range offset h (fun r => blockEntry offset r (offset + c'.val) M)
        (fun r hr => blockEntry_of_not_left_right offset M (by omega) (by omega))
        (fun r hr => blockEntry_of_not_left_right offset M (by omega) (by omega))]
      refine Finset.sum_congr rfl fun r' _ => blockEntry_add offset M r' c'
    rw [hsum, hM c']
  · rw [Finset.sum_eq_single c]
    · simp [blockEntry_of_not_left offset M hc]
    · intro r _ hrc
      by_cases hr : offset ≤ r.val ∧ r.val < offset + k
      · exact blockEntry_of_left_not_right offset M hr hc
      · simp [blockEntry_of_not_left offset M hr, Fin.val_ne_of_ne hrc]
    · intro hc_mem; exact absurd (Finset.mem_univ c) hc_mem

private lemma embedBlock_nest {m k₁ k₂ : ℕ} {F : Type*} [Ring F]
    (o₁ o₂ : ℕ) (h₂ : o₂ + k₂ ≤ k₁) (M : Matrix (Fin k₂) (Fin k₂) F) :
    embedBlock (m := m) o₁ (embedBlock (m := k₁) o₂ M) = embedBlock (o₁ + o₂) M := by
  ext r c
  simp only [embedBlock, Matrix.of_apply]
  by_cases hr : o₁ + o₂ ≤ r.val ∧ r.val < o₁ + o₂ + k₂
  · have hr₁ : o₁ ≤ r.val ∧ r.val < o₁ + k₁ := by omega
    have hr₂ : o₂ ≤ r.val - o₁ ∧ r.val - o₁ < o₂ + k₂ := by omega
    by_cases hc : o₁ + o₂ ≤ c.val ∧ c.val < o₁ + o₂ + k₂
    · have hc₁ : o₁ ≤ c.val ∧ c.val < o₁ + k₁ := by omega
      have hc₂ : o₂ ≤ c.val - o₁ ∧ c.val - o₁ < o₂ + k₂ := by omega
      rw [blockEntry_of_mem o₁ _ hr₁ hc₁, Matrix.of_apply, blockEntry_of_mem o₂ M hr₂ hc₂,
        blockEntry_of_mem (o₁ + o₂) M hr hc]
      congr 1 <;> exact Fin.ext (by dsimp; omega)
    · rw [blockEntry_of_left_not_right (o₁ + o₂) M hr hc]
      by_cases hc₁ : o₁ ≤ c.val ∧ c.val < o₁ + k₁
      · have hc₂ : ¬ (o₂ ≤ c.val - o₁ ∧ c.val - o₁ < o₂ + k₂) := by omega
        rw [blockEntry_of_mem o₁ _ hr₁ hc₁, Matrix.of_apply,
          blockEntry_of_left_not_right o₂ M hr₂ hc₂]
      · exact blockEntry_of_left_not_right o₁ _ hr₁ hc₁
  · by_cases hr₁ : o₁ ≤ r.val ∧ r.val < o₁ + k₁
    · have hr₂ : ¬ (o₂ ≤ r.val - o₁ ∧ r.val - o₁ < o₂ + k₂) := by omega
      by_cases hc₁ : o₁ ≤ c.val ∧ c.val < o₁ + k₁
      · have hrc_iff : (r.val - o₁ = c.val - o₁) ↔ (r.val = c.val) := by omega
        simp [blockEntry, hr₁, hc₁, hr₂, hr, hrc_iff]
      · have hrc : r.val ≠ c.val := by omega
        rw [blockEntry_of_left_not_right o₁ _ hr₁ hc₁, blockEntry_of_not_left (o₁ + o₂) M hr]
        exact (ite_eq_right_iff.mpr fun h => absurd h hrc).symm
    · rw [blockEntry_of_not_left o₁ _ hr₁, blockEntry_of_not_left (o₁ + o₂) M hr]

private lemma mapMatrix_embedBlock {m k : ℕ} {F : Type*} [Ring F] (σ : F ≃+* F)
    (offset : ℕ) (M : Matrix (Fin k) (Fin k) F) :
    σ.mapMatrix (embedBlock (m := m) offset M) = embedBlock offset (σ.mapMatrix M) := by
  ext r c
  simp only [RingEquiv.mapMatrix_apply, Matrix.map_apply, embedBlock, Matrix.of_apply, blockEntry]
  split_ifs <;> simp

end BlockEmbedding

section FourFlipBlock

/-- Exact $4 \times 4$ area-transport block matrix realizing four Korepanov diagonal flips for
an elementary half-twist across two adjacent punctures with parameters `a, b` and boundary
parameters `zN, zS`. -/
def korepanovFourFlipBlock {F : Type*} [Field F] (zN zS a b : F) :
    Matrix (Fin 4) (Fin 4) F :=
  let rN := (zN - b) / (zN - a)
  let rS := (zS - a) / (zS - b)
  Matrix.of ![![rN, rN, 1, 0], ![-rN, -rN, 0, 1], ![1, 0, -rS, -rS], ![0, 1, rS, rS]]

/-- Explicit inverse of `korepanovFourFlipBlock zN zS a b`. -/
def korepanovFourFlipBlockInv {F : Type*} [Field F] (zN zS a b : F) :
    Matrix (Fin 4) (Fin 4) F :=
  let rN := (zN - b) / (zN - a)
  let rS := (zS - a) / (zS - b)
  Matrix.of ![![rS, rS, 1, 0], ![-rS, -rS, 0, 1], ![1, 0, -rN, -rN], ![0, 1, rN, rN]]

private lemma fourFlipRaw_mul {F : Type*} [Ring F] (rN rS : F) :
    (Matrix.of ![![rN, rN, 1, 0], ![-rN, -rN, 0, 1], ![1, 0, -rS, -rS], ![0, 1, rS, rS]] :
        Matrix (Fin 4) (Fin 4) F) *
      Matrix.of ![![rS, rS, 1, 0], ![-rS, -rS, 0, 1], ![1, 0, -rN, -rN], ![0, 1, rN, rN]] =
        1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Right-inverse identity for `korepanovFourFlipBlock`. -/
theorem korepanovFourFlipBlock_mul_inv {F : Type*} [Field F] (zN zS a b : F) :
    korepanovFourFlipBlock zN zS a b * korepanovFourFlipBlockInv zN zS a b = 1 :=
  fourFlipRaw_mul _ _

/-- Left-inverse identity for `korepanovFourFlipBlock`. -/
theorem korepanovFourFlipBlock_inv_mul {F : Type*} [Field F] (zN zS a b : F) :
    korepanovFourFlipBlockInv zN zS a b * korepanovFourFlipBlock zN zS a b = 1 :=
  fourFlipRaw_mul _ _

/-- Every column of `korepanovFourFlipBlock zN zS a b` sums to `1`. -/
theorem korepanovFourFlipBlock_col_sum {F : Type*} [Field F] (zN zS a b : F) (j : Fin 4) :
    ∑ i : Fin 4, korepanovFourFlipBlock zN zS a b i j = 1 := by
  fin_cases j <;> simp [korepanovFourFlipBlock, Fin.sum_univ_four]

/-- Every column of `korepanovFourFlipBlockInv zN zS a b` sums to `1`. -/
theorem korepanovFourFlipBlockInv_col_sum {F : Type*} [Field F] (zN zS a b : F) (j : Fin 4) :
    ∑ i : Fin 4, korepanovFourFlipBlockInv zN zS a b i j = 1 := by
  fin_cases j <;> simp [korepanovFourFlipBlockInv, Fin.sum_univ_four]

/-- Embed a $2 \times 2$ matrix on indices `(0, 1)` of `Fin 4`. -/
def embed4_01 {F : Type*} [Ring F] (M : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 4) (Fin 4) F :=
  embedBlock 0 M

/-- Embed a $2 \times 2$ matrix on indices `(1, 2)` of `Fin 4`. -/
def embed4_12 {F : Type*} [Ring F] (M : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 4) (Fin 4) F :=
  embedBlock 1 M

/-- Embed a $2 \times 2$ matrix on indices `(2, 3)` of `Fin 4`. -/
def embed4_23 {F : Type*} [Ring F] (M : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 4) (Fin 4) F :=
  embedBlock 2 M

/-- $4 \times 4$ permutation matrix sending `(0, 1, 2, 3) ↦ (0, 3, 1, 2)`. -/
def perm0312 {F : Type*} [Ring F] : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of ![![1, 0, 0, 0],
    ![0, 0, 0, 1],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0]]

@[simp]
private lemma embed4_01_apply {F : Type*} [Ring F] (M : Matrix (Fin 2) (Fin 2) F) (i j : Fin 4) :
    embed4_01 M i j = blockEntry 0 i.val j.val M := by rfl

@[simp]
private lemma embed4_12_apply {F : Type*} [Ring F] (M : Matrix (Fin 2) (Fin 2) F) (i j : Fin 4) :
    embed4_12 M i j = blockEntry 1 i.val j.val M := by rfl

@[simp]
private lemma embed4_23_apply {F : Type*} [Ring F] (M : Matrix (Fin 2) (Fin 2) F) (i j : Fin 4) :
    embed4_23 M i j = blockEntry 2 i.val j.val M := by rfl

private def fourFlipLeft3 {F : Type*} [Field F] (zN zS a b : F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of ![![1, 0, 0, 0],
    ![0, (zN - b) / (a - b), (zS - b) / (a - b) * ((zN - b) / (zS - b)),
      (zS - b) / (a - b) * ((a - b) / (zS - b))],
    ![0, (zN - a) / (b - a), (zS - a) / (b - a) * ((zN - b) / (zS - b)),
      (zS - a) / (b - a) * ((a - b) / (zS - b))],
    ![0, 0, (zN - zS) / (b - zS), (a - zS) / (b - zS)]]

private lemma fourFlipLeft3_eq {F : Type*} [Field F] (zN zS a b : F) :
    embed4_12 (korepanovMatrix zN b zS a) * perm0312 * embed4_23 (korepanovMatrix a zS zN b) =
      fourFlipLeft3 zN zS a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [perm0312, blockEntry, fourFlipLeft3, Matrix.mul_apply, Fin.sum_univ_four]

private def fourFlipRight2 {F : Type*} [Field F] (zN zS a b : F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of ![![(b - zN) / (a - zN), (zS - zN) / (a - zN) * ((b - zN) / (zS - zN)),
      (zS - zN) / (a - zN) * ((a - zN) / (zS - zN)), 0],
    ![(b - a) / (zN - a), (zS - a) / (zN - a) * ((b - zN) / (zS - zN)),
      (zS - a) / (zN - a) * ((a - zN) / (zS - zN)), 0],
    ![0, (b - zS) / (zN - zS), (a - zS) / (zN - zS), 0],
    ![0, 0, 0, 1]]

private lemma fourFlipRight2_eq {F : Type*} [Field F] (zN zS a b : F) :
    embed4_01 (korepanovInvMatrix zN zS a b) *
        embed4_12 (korepanovInvMatrix zN a zS b) =
      fourFlipRight2 zN zS a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockEntry, fourFlipRight2, korepanovInvMatrix_eq_rowSwap, Matrix.mul_apply,
      Fin.sum_univ_four]

/-- **4-Korepanov-flip factorization**: `korepanovFourFlipBlock zN zS a b` equals the product of
the four Korepanov flip matrices (and the intermediate triangle permutation `perm0312`) realizing
an elementary half-twist. -/
theorem korepanovFourFlipBlock_eq_four_flips {F : Type*} [Field F]
    {zN zS a b : F} (hzNS : zN ≠ zS) (hzNa : zN ≠ a) (hzSb : zS ≠ b) (hab : a ≠ b) :
    embed4_12 (korepanovMatrix zN b zS a) * perm0312 *
        embed4_23 (korepanovMatrix a zS zN b) *
        embed4_01 (korepanovInvMatrix zN zS a b) *
        embed4_12 (korepanovInvMatrix zN a zS b) =
      korepanovFourFlipBlock zN zS a b := by
  rw [Matrix.mul_assoc (embed4_12 (korepanovMatrix zN b zS a) * perm0312 *
    embed4_23 (korepanovMatrix a zS zN b)), fourFlipLeft3_eq, fourFlipRight2_eq]
  have h1 : zN - zS ≠ 0 := sub_ne_zero.mpr hzNS
  have h2 : zS - zN ≠ 0 := sub_ne_zero.mpr hzNS.symm
  have h3 : zN - a ≠ 0 := sub_ne_zero.mpr hzNa
  have h4 : a - zN ≠ 0 := sub_ne_zero.mpr hzNa.symm
  have h5 : zS - b ≠ 0 := sub_ne_zero.mpr hzSb
  have h6 : b - zS ≠ 0 := sub_ne_zero.mpr hzSb.symm
  have h7 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h8 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourFlipLeft3, fourFlipRight2, korepanovFourFlipBlock, Matrix.mul_apply,
      Fin.sum_univ_four] <;>
    field_simp [h1, h2, h3, h4, h5, h6, h7, h8] <;> ring

/-- Embed a $4 \times 4$ matrix on the first four indices `(0, 1, 2, 3)` of `Fin 6`. -/
def embed6_01 {F : Type*} [Ring F] (M : Matrix (Fin 4) (Fin 4) F) :
    Matrix (Fin 6) (Fin 6) F :=
  embedBlock 0 M

/-- Embed a $4 \times 4$ matrix on the last four indices `(2, 3, 4, 5)` of `Fin 6`. -/
def embed6_12 {F : Type*} [Ring F] (M : Matrix (Fin 4) (Fin 4) F) :
    Matrix (Fin 6) (Fin 6) F :=
  embedBlock 2 M

@[simp]
private lemma embed6_01_apply {F : Type*} [Ring F] (M : Matrix (Fin 4) (Fin 4) F) (i j : Fin 6) :
    embed6_01 M i j = blockEntry 0 i.val j.val M := by rfl

@[simp]
private lemma embed6_12_apply {F : Type*} [Ring F] (M : Matrix (Fin 4) (Fin 4) F) (i j : Fin 6) :
    embed6_12 M i j = blockEntry 2 i.val j.val M := by rfl

private def rawBlock4 {F : Type*} [Ring F] (rN rS : F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of ![![rN, rN, 1, 0], ![-rN, -rN, 0, 1], ![1, 0, -rS, -rS], ![0, 1, rS, rS]]

private def braidTripleProd {F : Type*} [Ring F] (rN1 rS1 rN2 rS2 rN3 rS3 : F) :
    Matrix (Fin 6) (Fin 6) F :=
  Matrix.of ![![rN2, rN2, rN1, rN1, 1, 0],
    ![-rN2, -rN2, -rN1, -rN1, 0, 1],
    ![rN3, rN3, 1, 0, -rS1, -rS1],
    ![-rN3, -rN3, 0, 1, rS1, rS1],
    ![1, 0, -rS3, -rS3, -rS2, -rS2],
    ![0, 1, rS3, rS3, rS2, rS2]]

private def braidLeft2 {F : Type*} [Ring F] (rN1 rS1 rN2 rS2 : F) :
    Matrix (Fin 6) (Fin 6) F :=
  Matrix.of ![![rN1, rN1, rN2, rN2, 1, 0],
    ![-rN1, -rN1, -rN2, -rN2, 0, 1],
    ![1, 0, 0, 0, -rS1, -rS1],
    ![0, 1, 0, 0, rS1, rS1],
    ![0, 0, 1, 0, -rS2, -rS2],
    ![0, 0, 0, 1, rS2, rS2]]

private lemma braidLeft2_eq {F : Type*} [Ring F] (rN1 rS1 rN2 rS2 : F) :
    embed6_01 (rawBlock4 rN1 rS1) * embed6_12 (rawBlock4 rN2 rS2) =
      braidLeft2 rN1 rS1 rN2 rS2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockEntry, rawBlock4, braidLeft2, Matrix.mul_apply, Fin.sum_univ_six]

private def braidRight2 {F : Type*} [Ring F] (rN3 rS3 rN2 rS2 : F) :
    Matrix (Fin 6) (Fin 6) F :=
  Matrix.of ![![rN2, rN2, 1, 0, 0, 0],
    ![-rN2, -rN2, 0, 1, 0, 0],
    ![rN3, rN3, 0, 0, 1, 0],
    ![-rN3, -rN3, 0, 0, 0, 1],
    ![1, 0, -rS2, -rS2, -rS3, -rS3],
    ![0, 1, rS2, rS2, rS3, rS3]]

private lemma braidRight2_eq {F : Type*} [Ring F] (rN3 rS3 rN2 rS2 : F) :
    embed6_12 (rawBlock4 rN3 rS3) * embed6_01 (rawBlock4 rN2 rS2) =
      braidRight2 rN3 rS3 rN2 rS2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockEntry, rawBlock4, braidRight2, Matrix.mul_apply, Fin.sum_univ_six]

private lemma rawBlock4_braid {F : Type*} [Ring F] (rN1 rS1 rN2 rS2 rN3 rS3 : F) :
    embed6_01 (rawBlock4 rN1 rS1) * embed6_12 (rawBlock4 rN2 rS2) *
        embed6_01 (rawBlock4 rN3 rS3) =
      embed6_12 (rawBlock4 rN3 rS3) * embed6_01 (rawBlock4 rN2 rS2) *
        embed6_12 (rawBlock4 rN1 rS1) := by
  have hl : embed6_01 (rawBlock4 rN1 rS1) * embed6_12 (rawBlock4 rN2 rS2) *
      embed6_01 (rawBlock4 rN3 rS3) = braidTripleProd rN1 rS1 rN2 rS2 rN3 rS3 := by
    rw [braidLeft2_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockEntry, rawBlock4, braidLeft2, braidTripleProd, Matrix.mul_apply,
        Fin.sum_univ_six]
  have hr : embed6_12 (rawBlock4 rN3 rS3) * embed6_01 (rawBlock4 rN2 rS2) *
      embed6_12 (rawBlock4 rN1 rS1) = braidTripleProd rN1 rS1 rN2 rS2 rN3 rS3 := by
    rw [braidRight2_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockEntry, rawBlock4, braidRight2, braidTripleProd, Matrix.mul_apply,
        Fin.sum_univ_six]
  exact hl.trans hr.symm

/-- **$6 \times 6$ Cocycle Braid Identity**: the twisted 4-flip blocks satisfy the Artin braid
relation on six consecutive triangles. -/
theorem korepanovFourFlipBlock_braid {F : Type*} [Field F] (zN zS a b c : F) :
    embed6_01 (korepanovFourFlipBlock zN zS a b) *
        embed6_12 (korepanovFourFlipBlock zN zS a c) *
        embed6_01 (korepanovFourFlipBlock zN zS b c) =
      embed6_12 (korepanovFourFlipBlock zN zS b c) *
        embed6_01 (korepanovFourFlipBlock zN zS a c) *
        embed6_12 (korepanovFourFlipBlock zN zS a b) :=
  rawBlock4_braid _ _ _ _ _ _

end FourFlipBlock

section TwistedMatrixGroup

/-- Embed a $4 \times 4$ matrix into `Matrix (Fin (2 * n)) (Fin (2 * n)) F` on the four
consecutive indices `2 * i.val, 2 * i.val + 1, 2 * i.val + 2, 2 * i.val + 3` and the identity
elsewhere. -/
def embedBlock4 {n : ℕ} {F : Type*} [Ring F] (i : Fin (n - 1))
    (M : Matrix (Fin 4) (Fin 4) F) : Matrix (Fin (2 * n)) (Fin (2 * n)) F :=
  embedBlock (2 * i.val) M

private lemma embedBlock4_entry {n : ℕ} {F : Type*} [Ring F] (i : Fin (n - 1))
    (M : Matrix (Fin 4) (Fin 4) F) {r c : Fin (2 * n)} (a b : Fin 4)
    (hr : r.val = 2 * i.val + a.val) (hc : c.val = 2 * i.val + b.val) :
    embedBlock4 (n := n) (F := F) i M r c = M a b := by
  simp only [embedBlock4, embedBlock, Matrix.of_apply, hr, hc]
  exact blockEntry_add (2 * i.val) M a b

private lemma embedBlock4_comm {n : ℕ} {F : Type*} [Ring F] {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (A B : Matrix (Fin 4) (Fin 4) F) :
    embedBlock4 (n := n) (F := F) i A * embedBlock4 j B =
      embedBlock4 j B * embedBlock4 i A := by
  rcases hij with h1 | h2
  · exact embedBlock_comm_of_le (2 * i.val) (2 * j.val) (by omega) A B
  · exact (embedBlock_comm_of_le (2 * j.val) (2 * i.val) (by omega) B A).symm

/-- Forward $2n \times 2n$ area-transport matrix associated to the $i$-th elementary braid
generator $\sigma_i$. -/
noncomputable def korepanovGenMatrix {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K) :=
  embedBlock4 i (korepanovFourFlipBlock
    (korepanovVar .north)
    (korepanovVar .south)
    (korepanovVar (.puncture (TauCeti.BraidGroup.strand i)))
    (korepanovVar (.puncture (TauCeti.BraidGroup.strandSucc i))))

/-- Inverse $2n \times 2n$ area-transport matrix associated to $\sigma_i^{-1}$. -/
noncomputable def korepanovGenInvMatrix {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K) :=
  embedBlock4 i (korepanovFourFlipBlockInv
    (korepanovVar .north)
    (korepanovVar .south)
    (korepanovVar (.puncture (TauCeti.BraidGroup.strand i)))
    (korepanovVar (.puncture (TauCeti.BraidGroup.strandSucc i))))

/-- Right-inverse identity `korepanovGenMatrix i * korepanovGenInvMatrix i = 1`. -/
theorem korepanovGenMatrix_mul_inv {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    korepanovGenMatrix (K := K) i * korepanovGenInvMatrix i = 1 := by
  rw [korepanovGenMatrix, korepanovGenInvMatrix, embedBlock4, embedBlock4,
    embedBlock_mul (2 * i.val) (by have := i.isLt; omega),
    korepanovFourFlipBlock_mul_inv, embedBlock_one]

/-- Left-inverse identity `korepanovGenInvMatrix i * korepanovGenMatrix i = 1`. -/
theorem korepanovGenInvMatrix_mul {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    korepanovGenInvMatrix (K := K) i * korepanovGenMatrix i = 1 := by
  rw [korepanovGenMatrix, korepanovGenInvMatrix, embedBlock4, embedBlock4,
    embedBlock_mul (2 * i.val) (by have := i.isLt; omega),
    korepanovFourFlipBlock_inv_mul, embedBlock_one]

/-- Invertible $2n \times 2n$ matrix unit associated to the $i$-th elementary braid generator. -/
noncomputable def korepanovGenUnit {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    (Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K))ˣ where
  val := korepanovGenMatrix i
  inv := korepanovGenInvMatrix i
  val_inv := korepanovGenMatrix_mul_inv i
  inv_val := korepanovGenInvMatrix_mul i

/-- Underlying matrix of `korepanovGenUnit i`. -/
@[simp]
theorem korepanovGenUnit_val {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    (korepanovGenUnit (K := K) i).val = korepanovGenMatrix i := by rfl

/-- Semidirect product $\mathfrak{S}_n \ltimes \mathrm{GL}_{2n}(K(z_N, z_S, z_0, \dots, z_{n-1}))$
with cocycle multiplication `(π₁, M₁) * (π₂, M₂) = (π₁ * π₂, M₁ * π₁(M₂))`. -/
@[ext]
structure KorepanovTwistedMat (n : ℕ) (K : Type*) [Field K] where
  /-- Underlying strand permutation in $\mathfrak{S}_n$. -/
  perm : Equiv.Perm (Fin n)
  /-- Invertible $2n \times 2n$ area-transport matrix. -/
  mat : (Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K))ˣ

/-- Entrywise action of a field automorphism on an invertible $2n \times 2n$ matrix unit. -/
noncomputable def mapMatrixUnit {n : ℕ} {K : Type*} [Field K]
    (σ : KorepanovParamField n K ≃+* KorepanovParamField n K)
    (M : (Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K))ˣ) :
    (Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K))ˣ where
  val := σ.mapMatrix M.val
  inv := σ.mapMatrix M.inv
  val_inv := by rw [← map_mul, M.val_inv, map_one]
  inv_val := by rw [← map_mul, M.inv_val, map_one]

@[simp]
theorem mapMatrixUnit_val {n : ℕ} {K : Type*} [Field K]
    (σ : KorepanovParamField n K ≃+* KorepanovParamField n K)
    (M : (Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K))ˣ) :
    (mapMatrixUnit σ M).val = σ.mapMatrix M.val := by rfl

@[simp]
theorem mapMatrixUnit_refl {n : ℕ} {K : Type*} [Field K]
    (M : (Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K))ˣ) :
    mapMatrixUnit (RingEquiv.refl (KorepanovParamField n K)) M = M := by
  ext r c; rfl

theorem mapMatrixUnit_mul_aut {n : ℕ} {K : Type*} [Field K]
    (σ₁ σ₂ : KorepanovParamField n K ≃+* KorepanovParamField n K)
    (M : (Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K))ˣ) :
    mapMatrixUnit (σ₁ * σ₂) M = mapMatrixUnit σ₁ (mapMatrixUnit σ₂ M) := by
  ext r c; rfl

theorem mapMatrixUnit_mul {n : ℕ} {K : Type*} [Field K]
    (σ : KorepanovParamField n K ≃+* KorepanovParamField n K)
    (M₁ M₂ : (Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K))ˣ) :
    mapMatrixUnit σ (M₁ * M₂) = mapMatrixUnit σ M₁ * mapMatrixUnit σ M₂ := by
  ext r c
  simp [Matrix.mul_apply, map_mul]

@[simp]
theorem mapMatrixUnit_one {n : ℕ} {K : Type*} [Field K]
    (σ : KorepanovParamField n K ≃+* KorepanovParamField n K) :
    mapMatrixUnit σ (1 : (Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K))ˣ) = 1 := by
  ext r c
  simp [Matrix.one_apply]

noncomputable instance instGroupKorepanovTwistedMat {n : ℕ} {K : Type*} [Field K] :
    Group (KorepanovTwistedMat n K) where
  one := ⟨1, 1⟩
  mul x y := ⟨x.perm * y.perm, x.mat * mapMatrixUnit (korepanovPermAut x.perm) y.mat⟩
  inv x := ⟨x.perm⁻¹, mapMatrixUnit (korepanovPermAut x.perm⁻¹) x.mat⁻¹⟩
  mul_assoc x y z := by
    apply KorepanovTwistedMat.ext
    · exact mul_assoc _ _ _
    · change (x.mat * mapMatrixUnit (korepanovPermAut x.perm) y.mat) *
          mapMatrixUnit (korepanovPermAut (x.perm * y.perm)) z.mat =
        x.mat * mapMatrixUnit (korepanovPermAut x.perm)
          (y.mat * mapMatrixUnit (korepanovPermAut y.perm) z.mat)
      rw [korepanovPermAut_mul, mapMatrixUnit_mul_aut, mapMatrixUnit_mul, mul_assoc]
  one_mul x := by
    apply KorepanovTwistedMat.ext
    · exact one_mul _
    · change 1 * mapMatrixUnit (korepanovPermAut 1) x.mat = x.mat
      rw [korepanovPermAut_one, mapMatrixUnit_refl, one_mul]
  mul_one x := by
    apply KorepanovTwistedMat.ext
    · exact mul_one _
    · change x.mat * mapMatrixUnit (korepanovPermAut x.perm) 1 = x.mat
      rw [mapMatrixUnit_one, mul_one]
  inv_mul_cancel x := by
    apply KorepanovTwistedMat.ext
    · exact inv_mul_cancel _
    · change mapMatrixUnit (korepanovPermAut x.perm⁻¹) x.mat⁻¹ *
          mapMatrixUnit (korepanovPermAut x.perm⁻¹) x.mat = 1
      rw [← mapMatrixUnit_mul, inv_mul_cancel, mapMatrixUnit_one]

@[simp]
theorem KorepanovTwistedMat.one_perm {n : ℕ} {K : Type*} [Field K] :
    (1 : KorepanovTwistedMat n K).perm = 1 := by rfl

@[simp]
theorem KorepanovTwistedMat.one_mat {n : ℕ} {K : Type*} [Field K] :
    (1 : KorepanovTwistedMat n K).mat = 1 := by rfl

@[simp]
theorem KorepanovTwistedMat.mul_perm {n : ℕ} {K : Type*} [Field K]
    (x y : KorepanovTwistedMat n K) :
    (x * y).perm = x.perm * y.perm := by rfl

@[simp]
theorem KorepanovTwistedMat.mul_mat {n : ℕ} {K : Type*} [Field K]
    (x y : KorepanovTwistedMat n K) :
    (x * y).mat = x.mat * mapMatrixUnit (korepanovPermAut x.perm) y.mat := by rfl

@[simp]
theorem KorepanovTwistedMat.inv_perm {n : ℕ} {K : Type*} [Field K]
    (x : KorepanovTwistedMat n K) :
    x⁻¹.perm = x.perm⁻¹ := by rfl

@[simp]
theorem KorepanovTwistedMat.inv_mat {n : ℕ} {K : Type*} [Field K]
    (x : KorepanovTwistedMat n K) :
    x⁻¹.mat = mapMatrixUnit (korepanovPermAut x.perm⁻¹) x.mat⁻¹ := by rfl

/-- Elementary twisted generator corresponding to $\sigma_i$ in `KorepanovTwistedMat n K`. -/
noncomputable def korepanovGenTwisted {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    KorepanovTwistedMat n K :=
  ⟨TauCeti.BraidGroup.transposition i, korepanovGenUnit i⟩

private lemma mapMatrix_korepanovFourFlipBlock {F : Type*} [Field F] (σ : F ≃+* F)
    (zN zS a b : F) :
    σ.mapMatrix (korepanovFourFlipBlock zN zS a b) =
      korepanovFourFlipBlock (σ zN) (σ zS) (σ a) (σ b) := by
  ext i j
  rw [RingEquiv.mapMatrix_apply, Matrix.map_apply]
  fin_cases i <;> fin_cases j <;> simp [korepanovFourFlipBlock]

private noncomputable def korepanovBlockUnit {n : ℕ} {K : Type*} [Field K]
    (j : Fin (n - 1)) (p q : Fin n) :
    (Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K))ˣ where
  val := embedBlock4 j (korepanovFourFlipBlock (korepanovVar .north) (korepanovVar .south)
    (korepanovVar (.puncture p)) (korepanovVar (.puncture q)))
  inv := embedBlock4 j (korepanovFourFlipBlockInv (korepanovVar .north) (korepanovVar .south)
    (korepanovVar (.puncture p)) (korepanovVar (.puncture q)))
  val_inv := by
    rw [embedBlock4, embedBlock4, embedBlock_mul (2 * j.val) (by have := j.isLt; omega),
      korepanovFourFlipBlock_mul_inv, embedBlock_one]
  inv_val := by
    rw [embedBlock4, embedBlock4, embedBlock_mul (2 * j.val) (by have := j.isLt; omega),
      korepanovFourFlipBlock_inv_mul, embedBlock_one]

@[simp]
private lemma korepanovBlockUnit_val {n : ℕ} {K : Type*} [Field K]
    (j : Fin (n - 1)) (p q : Fin n) :
    (korepanovBlockUnit (K := K) j p q).val =
      embedBlock4 j (korepanovFourFlipBlock (korepanovVar .north) (korepanovVar .south)
        (korepanovVar (.puncture p)) (korepanovVar (.puncture q))) := by
  rfl

private lemma korepanovGenUnit_eq_blockUnit {n : ℕ} {K : Type*} [Field K] (j : Fin (n - 1)) :
    korepanovGenUnit (K := K) j =
      korepanovBlockUnit j (TauCeti.BraidGroup.strand j) (TauCeti.BraidGroup.strandSucc j) := by
  ext r c; rfl

private lemma mapMatrixUnit_swap_blockUnit {n : ℕ} {K : Type*} [Field K]
    (u v : Fin n) (j : Fin (n - 1)) (p q : Fin n) :
    mapMatrixUnit (korepanovPermAut (K := K) (Equiv.swap u v)) (korepanovBlockUnit j p q) =
      korepanovBlockUnit j (Equiv.swap u v p) (Equiv.swap u v q) := by
  ext r c
  change (korepanovPermAut (K := K) (Equiv.swap u v)).mapMatrix (embedBlock4 j _) r c = _
  rw [embedBlock4, mapMatrix_embedBlock, mapMatrix_korepanovFourFlipBlock,
    korepanovPermAut_north, korepanovPermAut_south, korepanovPermAut_puncture,
    korepanovPermAut_puncture]
  rfl

/-- Distant commutation relation for `korepanovGenTwisted` when `|i - j| ≥ 2`. -/
theorem korepanovGenTwisted_comm {n : ℕ} {K : Type*} [Field K] {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    korepanovGenTwisted (K := K) i * korepanovGenTwisted j =
      korepanovGenTwisted j * korepanovGenTwisted i := by
  have hnodup := TauCeti.BraidGroup.nodup_strand_strandSucc_strand_strandSucc h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, and_true,
    not_or, not_false_eq_true] at hnodup
  have hisj : TauCeti.BraidGroup.strand i ≠ TauCeti.BraidGroup.strand j := hnodup.1.2.1
  have hitj : TauCeti.BraidGroup.strandSucc i ≠ TauCeti.BraidGroup.strand j := hnodup.2.1.1
  have histj : TauCeti.BraidGroup.strand i ≠ TauCeti.BraidGroup.strandSucc j := hnodup.1.2.2
  have hittj : TauCeti.BraidGroup.strandSucc i ≠ TauCeti.BraidGroup.strandSucc j := hnodup.2.1.2
  apply KorepanovTwistedMat.ext
  · exact TauCeti.BraidGroup.transposition_mul_transposition_comm h
  · apply Units.ext
    simp only [KorepanovTwistedMat.mul_mat, korepanovGenTwisted,
      TauCeti.BraidGroup.transposition_eq_swap, korepanovGenUnit_eq_blockUnit,
      mapMatrixUnit_swap_blockUnit, Units.val_mul, korepanovBlockUnit_val]
    rw [Equiv.swap_apply_of_ne_of_ne hisj.symm hitj.symm,
      Equiv.swap_apply_of_ne_of_ne histj.symm hittj.symm,
      Equiv.swap_apply_of_ne_of_ne hisj histj,
      Equiv.swap_apply_of_ne_of_ne hitj hittj]
    exact embedBlock4_comm (F := KorepanovParamField n K) h _ _

private lemma korepanovGenTwisted_braid_succ {n : ℕ} {K : Type*} [Field K] {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) :
    korepanovGenTwisted (K := K) i * korepanovGenTwisted j * korepanovGenTwisted i =
      korepanovGenTwisted j * korepanovGenTwisted i * korepanovGenTwisted j := by
  let s0 := TauCeti.BraidGroup.strand i
  let s1 := TauCeti.BraidGroup.strandSucc i
  let s2 := TauCeti.BraidGroup.strandSucc j
  have hsi : TauCeti.BraidGroup.strand i = s0 := rfl
  have hssi : TauCeti.BraidGroup.strandSucc i = s1 := rfl
  have hsj : TauCeti.BraidGroup.strand j = s1 :=
    TauCeti.BraidGroup.strand_eq_strandSucc_of_succ hij
  have hssj : TauCeti.BraidGroup.strandSucc j = s2 := rfl
  have hs01 : s0 ≠ s1 := TauCeti.BraidGroup.strand_ne_strandSucc i
  have hs12 : s1 ≠ s2 := by rw [← hsj]; exact TauCeti.BraidGroup.strand_ne_strandSucc j
  have hs02 : s0 ≠ s2 := TauCeti.BraidGroup.strand_ne_strandSucc_of_succ hij
  have hjlt : (i : ℕ) + 1 < n - 1 := by have := j.isLt; omega
  apply KorepanovTwistedMat.ext
  · exact TauCeti.BraidGroup.transposition_braid (Or.inl hij)
  · apply Units.ext
    simp only [KorepanovTwistedMat.mul_mat, KorepanovTwistedMat.mul_perm, korepanovGenTwisted,
      TauCeti.BraidGroup.transposition_eq_swap]
    rw [hsi, hssi, hsj, hssj, korepanovPermAut_mul, mapMatrixUnit_mul_aut,
      korepanovPermAut_mul, mapMatrixUnit_mul_aut, korepanovGenUnit_eq_blockUnit,
      korepanovGenUnit_eq_blockUnit, hsi, hssi, hsj, hssj]
    simp only [mapMatrixUnit_swap_blockUnit, Units.val_mul, korepanovBlockUnit_val]
    simp only [Equiv.swap_apply_right, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hs01 hs02,
      Equiv.swap_apply_of_ne_of_ne hs02.symm hs12.symm]
    simp only [embedBlock4]
    have h01 : ∀ M : Matrix (Fin 4) (Fin 4) (KorepanovParamField n K),
        embedBlock (m := 2 * n) (2 * i.val) M =
          embedBlock (2 * i.val) (embedBlock (m := 6) 0 M) :=
      fun M => (embedBlock_nest (2 * i.val) 0 (by omega) M).symm
    have h12 : ∀ M : Matrix (Fin 4) (Fin 4) (KorepanovParamField n K),
        embedBlock (m := 2 * n) (2 * j.val) M =
          embedBlock (2 * i.val) (embedBlock (m := 6) 2 M) := by
      intro M
      have hij2 : 2 * j.val = 2 * i.val + 2 := by omega
      rw [hij2]
      exact (embedBlock_nest (2 * i.val) 2 (by omega) M).symm
    have hbound : 2 * i.val + 6 ≤ 2 * n := by omega
    let B01 := korepanovFourFlipBlock (korepanovVar (K := K) .north) (korepanovVar .south)
      (korepanovVar (.puncture s0)) (korepanovVar (.puncture s1))
    let B02 := korepanovFourFlipBlock (korepanovVar (K := K) .north) (korepanovVar .south)
      (korepanovVar (.puncture s0)) (korepanovVar (.puncture s2))
    let B12 := korepanovFourFlipBlock (korepanovVar (K := K) .north) (korepanovVar .south)
      (korepanovVar (.puncture s1)) (korepanovVar (.puncture s2))
    change (embedBlock (2 * i.val) B01 * embedBlock (2 * j.val) B02) * embedBlock (2 * i.val) B12 =
      (embedBlock (2 * j.val) B12 * embedBlock (2 * i.val) B02) * embedBlock (2 * j.val) B01
    rw [h01 B01, h12 B02, h01 B12, h12 B12, h01 B02, h12 B01,
      embedBlock_mul (2 * i.val) hbound, embedBlock_mul (2 * i.val) hbound,
      embedBlock_mul (2 * i.val) hbound, embedBlock_mul (2 * i.val) hbound]
    have hbraid := korepanovFourFlipBlock_braid (korepanovVar (K := K) .north)
      (korepanovVar .south) (korepanovVar (.puncture s0))
      (korepanovVar (.puncture s1)) (korepanovVar (.puncture s2))
    simp only [embed6_01, embed6_12] at hbraid
    exact congrArg (embedBlock (2 * i.val)) hbraid

/-- Adjacent Artin braid relation for `korepanovGenTwisted` when `|i - j| = 1`. -/
theorem korepanovGenTwisted_braid {n : ℕ} {K : Type*} [Field K] {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    korepanovGenTwisted (K := K) i * korepanovGenTwisted j * korepanovGenTwisted i =
      korepanovGenTwisted j * korepanovGenTwisted i * korepanovGenTwisted j := by
  rcases h with h1 | h2
  · exact korepanovGenTwisted_braid_succ h1
  · exact (korepanovGenTwisted_braid_succ h2).symm

/-- **Korepanov Area-Matrix Braid Cocycle**: group homomorphism from `TauCeti.BraidGroup n` into
`KorepanovTwistedMat n K` sending $\sigma_i$ to `korepanovGenTwisted i`. -/
noncomputable def korepanovBraidCocycle (n : ℕ) (K : Type*) [Field K] :
    TauCeti.BraidGroup n →* KorepanovTwistedMat n K :=
  TauCeti.BraidGroup.lift (korepanovGenTwisted (K := K))
    (fun h => korepanovGenTwisted_comm h) (fun h => korepanovGenTwisted_braid h)

/-- Evaluation of `korepanovBraidCocycle` on an elementary generator $\sigma_i$. -/
@[simp]
theorem korepanovBraidCocycle_sigma {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    korepanovBraidCocycle n K (TauCeti.BraidGroup.sigma i) = korepanovGenTwisted i :=
  TauCeti.BraidGroup.lift_sigma _ _ _ i

/-- Underlying permutation of `korepanovBraidCocycle n K b` equals
`TauCeti.BraidGroup.permHom n b`. -/
@[simp]
theorem korepanovBraidCocycle_perm {n : ℕ} {K : Type*} [Field K] (b : TauCeti.BraidGroup n) :
    (korepanovBraidCocycle n K b).perm = TauCeti.BraidGroup.permHom n b := by
  induction b using TauCeti.BraidGroup.sigma_induction_on with
  | sigma i =>
    rw [korepanovBraidCocycle_sigma, TauCeti.BraidGroup.permHom_sigma]
    rfl
  | one => simp
  | mul b₁ b₂ hb₁ hb₂ => rw [map_mul, map_mul, KorepanovTwistedMat.mul_perm, hb₁, hb₂]
  | inv b hb =>
    refine mul_left_cancel (a := (korepanovBraidCocycle n K b).perm) ?_
    rw [← KorepanovTwistedMat.mul_perm, ← map_mul, mul_inv_cancel, map_one,
      KorepanovTwistedMat.one_perm, hb, ← map_mul, mul_inv_cancel, map_one]

private lemma mapMatrix_mulVec_comp {m : Type*} [Fintype m] [DecidableEq m]
    {F : Type*} [CommRing F] (σ : F ≃+* F) (M : Matrix m m F) (v : m → F) :
    σ.mapMatrix M *ᵥ (σ ∘ v) = σ ∘ (M *ᵥ v) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, RingEquiv.mapMatrix_apply, Matrix.map_apply,
    Function.comp_apply, map_sum, map_mul]

private noncomputable def twistedMatPerm {n : ℕ} {K : Type*} [Field K]
    (g : KorepanovTwistedMat n K) :
    Equiv.Perm (Fin (2 * n) → KorepanovParamField n K) where
  toFun v := g.mat.val *ᵥ (korepanovPermAut g.perm ∘ v)
  invFun v := korepanovPermAut g.perm⁻¹ ∘ (g.mat⁻¹.val *ᵥ v)
  left_inv v := by
    ext r
    simp only [Function.comp_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    have h := DFunLike.congr_fun (korepanovPermAut_mul (K := K) g.perm⁻¹ g.perm) (v r)
    rw [inv_mul_cancel, korepanovPermAut_one] at h
    exact h.symm
  right_inv v := by
    change g.mat.val *ᵥ
      (korepanovPermAut g.perm ∘ (korepanovPermAut g.perm⁻¹ ∘ (g.mat⁻¹.val *ᵥ v))) = v
    have hcomp : korepanovPermAut (K := K) g.perm ∘
        (korepanovPermAut g.perm⁻¹ ∘ (g.mat⁻¹.val *ᵥ v)) = g.mat⁻¹.val *ᵥ v := by
      ext r
      have h := DFunLike.congr_fun (korepanovPermAut_mul (K := K) g.perm g.perm⁻¹)
        ((g.mat⁻¹.val *ᵥ v) r)
      rw [mul_inv_cancel, korepanovPermAut_one] at h
      exact h.symm
    rw [hcomp, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

private noncomputable def twistedMatHom {n : ℕ} {K : Type*} [Field K] :
    KorepanovTwistedMat n K →* Equiv.Perm (Fin (2 * n) → KorepanovParamField n K) where
  toFun := twistedMatPerm
  map_one' := by
    ext v r
    simp [twistedMatPerm]
  map_mul' g₁ g₂ := by
    ext v r
    change (twistedMatPerm (g₁ * g₂)) v r = (twistedMatPerm g₁) ((twistedMatPerm g₂) v) r
    simp only [twistedMatPerm, Equiv.coe_fn_mk, KorepanovTwistedMat.mul_perm,
      KorepanovTwistedMat.mul_mat, Units.val_mul, mapMatrixUnit_val]
    have hperm : korepanovPermAut (K := K) (g₁.perm * g₂.perm) ∘ v =
        korepanovPermAut g₁.perm ∘ (korepanovPermAut g₂.perm ∘ v) := by
      ext k; exact DFunLike.congr_fun (korepanovPermAut_mul g₁.perm g₂.perm) (v k)
    rw [hperm, ← Matrix.mulVec_mulVec]
    congr 2
    exact mapMatrix_mulVec_comp (korepanovPermAut g₁.perm) g₂.mat.val
      (korepanovPermAut g₂.perm ∘ v)

/-- **Korepanov Braid Group Action** on $2n$-component triangle area vectors
`Fin (2 * n) → KorepanovParamField n K`, acting by
`b • v = (korepanovBraidCocycle n K b).mat.val *ᵥ (korepanovPermAut (permHom n b) ∘ v)`. -/
noncomputable def korepanovBraidAction (n : ℕ) (K : Type*) [Field K] :
    TauCeti.BraidGroup n →* Equiv.Perm (Fin (2 * n) → KorepanovParamField n K) :=
  twistedMatHom.comp (korepanovBraidCocycle n K)

/-- Pointwise formula for `korepanovBraidAction n K`. -/
@[simp]
theorem korepanovBraidAction_apply {n : ℕ} {K : Type*} [Field K]
    (b : TauCeti.BraidGroup n) (v : Fin (2 * n) → KorepanovParamField n K) :
    korepanovBraidAction n K b v =
      (korepanovBraidCocycle n K b).mat.val *ᵥ
        (korepanovPermAut (TauCeti.BraidGroup.permHom n b) ∘ v) := by
  change twistedMatPerm (korepanovBraidCocycle n K b) v = _
  simp [twistedMatPerm]

/-- **Genuine $2n \times 2n$ Linear Pure Braid Group Representation**: restriction of
`korepanovBraidCocycle n K` to `TauCeti.BraidGroup.pureSubgroup n`, where the underlying strand
permutation is trivial so the cocycle restricts to a genuine group homomorphism into
`(Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K))ˣ`. -/
noncomputable def korepanovPureBraidRep (n : ℕ) (K : Type*) [Field K] :
    TauCeti.BraidGroup.pureSubgroup n →*
      (Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K))ˣ where
  toFun p := (korepanovBraidCocycle n K p.1).mat
  map_one' := by simp
  map_mul' p₁ p₂ := by
    have hp₁ : (korepanovBraidCocycle n K p₁.1).perm = 1 := by
      rw [korepanovBraidCocycle_perm]
      exact (TauCeti.BraidGroup.mem_pureSubgroup).mp p₁.2
    change (korepanovBraidCocycle n K (p₁.1 * p₂.1)).mat =
      (korepanovBraidCocycle n K p₁.1).mat * (korepanovBraidCocycle n K p₂.1).mat
    rw [map_mul, KorepanovTwistedMat.mul_mat, hp₁, korepanovPermAut_one, mapMatrixUnit_refl]

/-- On pure braids, `korepanovBraidAction` acts purely linearly via `korepanovPureBraidRep`. -/
theorem korepanovPureBraidRep_action {n : ℕ} {K : Type*} [Field K]
    (p : TauCeti.BraidGroup.pureSubgroup n) (v : Fin (2 * n) → KorepanovParamField n K) :
    korepanovBraidAction n K p.1 v = (korepanovPureBraidRep n K p).val *ᵥ v := by
  have hp : TauCeti.BraidGroup.permHom n p.1 = 1 :=
    (TauCeti.BraidGroup.mem_pureSubgroup).mp p.2
  rw [korepanovBraidAction_apply, hp, korepanovPermAut_one]
  rfl

private lemma col_sum_mul {m : Type*} [Fintype m] {F : Type*} [CommRing F]
    {A B : Matrix m m F} (hA : ∀ c : m, ∑ r : m, A r c = 1)
    (hB : ∀ c : m, ∑ r : m, B r c = 1) (c : m) :
    ∑ r : m, (A * B) r c = 1 := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hA, one_mul, hB]

private lemma col_sum_inv {m : Type*} [Fintype m] [DecidableEq m] {F : Type*} [CommRing F]
    {A Ainv : Matrix m m F} (hA : ∀ c : m, ∑ r : m, A r c = 1)
    (hMul : A * Ainv = 1) (c : m) :
    ∑ r : m, Ainv r c = 1 := by
  have h1 : ∑ r : m, (A * Ainv) r c = 1 := by rw [hMul]; simp [Matrix.one_apply]
  simp only [Matrix.mul_apply] at h1
  rw [Finset.sum_comm] at h1
  simpa only [← Finset.sum_mul, hA, one_mul] using h1

/-- Every column of `(korepanovBraidCocycle n K b).mat.val` sums to `1`. -/
theorem korepanovBraidCocycle_col_sum {n : ℕ} {K : Type*} [Field K]
    (b : TauCeti.BraidGroup n) (c : Fin (2 * n)) :
    ∑ r : Fin (2 * n), (korepanovBraidCocycle n K b).mat.val r c = 1 := by
  revert c
  induction b using TauCeti.BraidGroup.sigma_induction_on with
  | sigma i =>
    intro c
    rw [korepanovBraidCocycle_sigma]
    exact embedBlock_col_sum (2 * i.val) (by have := i.isLt; omega)
      (korepanovFourFlipBlock_col_sum _ _ _ _) c
  | one => intro c; simp [Matrix.one_apply]
  | mul b₁ b₂ hb₁ hb₂ =>
    intro c
    rw [map_mul, KorepanovTwistedMat.mul_mat, Units.val_mul, mapMatrixUnit_val]
    refine col_sum_mul hb₁ (fun j => ?_) c
    change ∑ r : Fin (2 * n),
      korepanovPermAut (korepanovBraidCocycle n K b₁).perm
        ((korepanovBraidCocycle n K b₂).mat.val r j) = 1
    rw [← map_sum, hb₂ j, map_one]
  | inv b hb =>
    intro c
    have hcol_inv : ∀ j : Fin (2 * n),
        ∑ r : Fin (2 * n), (korepanovBraidCocycle n K b).mat⁻¹.val r j = 1 :=
      col_sum_inv hb (Units.mul_inv _)
    have hmat_inv : (korepanovBraidCocycle n K b⁻¹).mat.val =
        (korepanovPermAut (korepanovBraidCocycle n K b).perm⁻¹).mapMatrix
          (korepanovBraidCocycle n K b).mat⁻¹.val := by
      rw [map_inv, KorepanovTwistedMat.inv_mat, mapMatrixUnit_val]
    rw [hmat_inv]
    change ∑ r : Fin (2 * n),
      korepanovPermAut (korepanovBraidCocycle n K b).perm⁻¹
        ((korepanovBraidCocycle n K b).mat⁻¹.val r c) = 1
    rw [← map_sum, hcol_inv c, map_one]

/-- Every column of `korepanovPureBraidRep n K p` sums to `1`. -/
theorem korepanovPureBraidRep_col_sum {n : ℕ} {K : Type*} [Field K]
    (p : TauCeti.BraidGroup.pureSubgroup n) (c : Fin (2 * n)) :
    ∑ r : Fin (2 * n), (korepanovPureBraidRep n K p).val r c = 1 :=
  korepanovBraidCocycle_col_sum p.1 c

/-- The pure braid representation `korepanovPureBraidRep n K` preserves the total sum of
triangle areas $\sum_{k=0}^{2n-1} v_k$. -/
theorem korepanovPureBraidRep_preserves_totalArea {n : ℕ} {K : Type*} [Field K]
    (p : TauCeti.BraidGroup.pureSubgroup n) (v : Fin (2 * n) → KorepanovParamField n K) :
    ∑ k : Fin (2 * n), ((korepanovPureBraidRep n K p).val *ᵥ v) k = ∑ k : Fin (2 * n), v k := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, korepanovPureBraidRep_col_sum, one_mul]

private lemma fourFlip_sq_entry20 {F : Type*} [Field F] {zN zS a b : F}
    (hNb : zN - b ≠ 0) (hSb : zS - b ≠ 0) (hbN : b - zN ≠ 0) (hbS : b - zS ≠ 0) :
    (korepanovFourFlipBlock zN zS a b * korepanovFourFlipBlock zN zS b a) 2 0 =
      (zN - zS) * (a - b) / ((b - zN) * (b - zS)) := by
  simp only [korepanovFourFlipBlock, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [one_mul, zero_mul, add_zero, neg_mul, mul_one, mul_zero, add_zero, ← sub_eq_add_neg,
    div_sub_div _ _ hNb hSb, div_eq_div_iff (mul_ne_zero hNb hSb) (mul_ne_zero hbN hbS)]
  ring

/-- Explicit off-diagonal entry `(2 * i + 2, 2 * i)` of `korepanovPureBraidRep n K (σ i ^ 2)`. -/
theorem korepanovPureBraidRep_sigma_sq_entry {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    let zN : KorepanovParamField n K := korepanovVar .north
    let zS : KorepanovParamField n K := korepanovVar .south
    let a : KorepanovParamField n K := korepanovVar (.puncture (TauCeti.BraidGroup.strand i))
    let b : KorepanovParamField n K := korepanovVar (.puncture (TauCeti.BraidGroup.strandSucc i))
    (korepanovPureBraidRep n K
        ⟨TauCeti.BraidGroup.sigma i ^ 2, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup i⟩).val
      ⟨2 * i.val + 2, by have := i.isLt; omega⟩
      ⟨2 * i.val, by have := i.isLt; omega⟩ =
      (zN - zS) * (a - b) / ((b - zN) * (b - zS)) := by
  dsimp only
  let s := TauCeti.BraidGroup.strand i
  let t := TauCeti.BraidGroup.strandSucc i
  have hsq : (korepanovPureBraidRep n K
      ⟨TauCeti.BraidGroup.sigma i ^ 2, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup i⟩).val =
      embedBlock4 i (korepanovFourFlipBlock (korepanovVar .north) (korepanovVar .south)
          (korepanovVar (.puncture s)) (korepanovVar (.puncture t)) *
        korepanovFourFlipBlock (korepanovVar .north) (korepanovVar .south)
          (korepanovVar (.puncture t)) (korepanovVar (.puncture s))) := by
    change (korepanovBraidCocycle n K (TauCeti.BraidGroup.sigma i ^ 2)).mat.val = _
    rw [sq, map_mul, korepanovBraidCocycle_sigma, KorepanovTwistedMat.mul_mat, Units.val_mul,
      korepanovGenTwisted, TauCeti.BraidGroup.transposition_eq_swap, korepanovGenUnit_eq_blockUnit,
      mapMatrixUnit_swap_blockUnit, Equiv.swap_apply_left, Equiv.swap_apply_right,
      korepanovBlockUnit_val, korepanovBlockUnit_val]
    exact embedBlock_mul (2 * i.val) (by have := i.isLt; omega) _ _
  rw [hsq]
  have hentry := embedBlock4_entry i
    (korepanovFourFlipBlock (korepanovVar (K := K) .north) (korepanovVar .south)
        (korepanovVar (.puncture s)) (korepanovVar (.puncture t)) *
      korepanovFourFlipBlock (korepanovVar .north) (korepanovVar .south)
        (korepanovVar (.puncture t)) (korepanovVar (.puncture s)))
    (r := ⟨2 * i.val + 2, by have := i.isLt; omega⟩)
    (c := ⟨2 * i.val, by have := i.isLt; omega⟩)
    ⟨2, by omega⟩ ⟨0, by omega⟩ rfl rfl
  rw [hentry]
  exact fourFlip_sq_entry20
    (korepanovVar_sub_ne_zero (north_ne_puncture t))
    (korepanovVar_sub_ne_zero (south_ne_puncture t))
    (korepanovVar_sub_ne_zero (north_ne_puncture t).symm)
    (korepanovVar_sub_ne_zero (south_ne_puncture t).symm)

/-- **Non-triviality of the $2n \times 2n$ linear pure braid representation**: for every
`i : Fin (n - 1)` and every field `K`, `korepanovPureBraidRep n K (σ i ^ 2) ≠ 1`. -/
theorem korepanovPureBraidRep_sigma_sq_ne_one {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    korepanovPureBraidRep n K
      ⟨TauCeti.BraidGroup.sigma i ^ 2, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup i⟩ ≠ 1 := by
  intro h
  have hval : (korepanovPureBraidRep n K
      ⟨TauCeti.BraidGroup.sigma i ^ 2, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup i⟩).val =
      (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K)) := by
    rw [h]; rfl
  let r₀ : Fin (2 * n) := ⟨2 * i.val + 2, by have := i.isLt; omega⟩
  let c₀ : Fin (2 * n) := ⟨2 * i.val, by have := i.isLt; omega⟩
  have hne : r₀ ≠ c₀ := by simp [r₀, c₀, Fin.ext_iff]
  have hentry := congrArg (fun M : Matrix (Fin (2 * n)) (Fin (2 * n)) (KorepanovParamField n K) =>
    M r₀ c₀) hval
  rw [korepanovPureBraidRep_sigma_sq_entry i, Matrix.one_apply_ne hne] at hentry
  have hst : TauCeti.BraidGroup.strand i ≠ TauCeti.BraidGroup.strandSucc i :=
    TauCeti.BraidGroup.strand_ne_strandSucc i
  have hnum : (korepanovVar (K := K) .north - korepanovVar .south) *
      (korepanovVar (.puncture (TauCeti.BraidGroup.strand i)) -
        korepanovVar (.puncture (TauCeti.BraidGroup.strandSucc i))) ≠ 0 :=
    mul_ne_zero (korepanovVar_sub_ne_zero north_ne_south)
      (korepanovVar_sub_ne_zero (fun h => hst (BigonVertex.puncture.inj h)))
  have hden : (korepanovVar (K := K) (.puncture (TauCeti.BraidGroup.strandSucc i)) -
        korepanovVar .north) *
      (korepanovVar (.puncture (TauCeti.BraidGroup.strandSucc i)) - korepanovVar .south) ≠ 0 :=
    mul_ne_zero (korepanovVar_sub_ne_zero (north_ne_puncture _).symm)
      (korepanovVar_sub_ne_zero (south_ne_puncture _).symm)
  exact div_ne_zero hnum hden hentry

/-- **Non-triviality of the Korepanov pure braid action on triangle areas**: for every `n ≥ 2` and
every field `K`, there exists a pure braid `p : TauCeti.BraidGroup.pureSubgroup n` moving a
triangle-area vector `v : Fin (2 * n) → KorepanovParamField n K`. -/
theorem exists_pureBraid_korepanovAction_ne {n : ℕ} {K : Type*} [Field K] (hn : 2 ≤ n) :
    ∃ (p : TauCeti.BraidGroup.pureSubgroup n)
      (v : Fin (2 * n) → KorepanovParamField n K),
      korepanovBraidAction n K p.1 v ≠ v := by
  let i : Fin (n - 1) := ⟨0, by omega⟩
  let p : TauCeti.BraidGroup.pureSubgroup n :=
    ⟨TauCeti.BraidGroup.sigma i ^ 2, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup i⟩
  let c₀ : Fin (2 * n) := ⟨2 * i.val, by omega⟩
  let r₀ : Fin (2 * n) := ⟨2 * i.val + 2, by omega⟩
  let v : Fin (2 * n) → KorepanovParamField n K := Pi.single c₀ 1
  refine ⟨p, v, ?_⟩
  intro hEq
  have hr : korepanovBraidAction n K p.1 v r₀ = v r₀ := congrFun hEq r₀
  rw [korepanovPureBraidRep_action] at hr
  have hmul : ((korepanovPureBraidRep n K p).val *ᵥ Pi.single c₀ (1 : KorepanovParamField n K))
      r₀ = (korepanovPureBraidRep n K p).val r₀ c₀ := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hrc : r₀ ≠ c₀ := by simp [r₀, c₀, Fin.ext_iff]
  have hvr : v r₀ = 0 := Pi.single_eq_of_ne hrc 1
  rw [hmul, hvr, korepanovPureBraidRep_sigma_sq_entry i] at hr
  have hst : TauCeti.BraidGroup.strand i ≠ TauCeti.BraidGroup.strandSucc i :=
    TauCeti.BraidGroup.strand_ne_strandSucc i
  have hnum : (korepanovVar (K := K) .north - korepanovVar .south) *
      (korepanovVar (.puncture (TauCeti.BraidGroup.strand i)) -
        korepanovVar (.puncture (TauCeti.BraidGroup.strandSucc i))) ≠ 0 :=
    mul_ne_zero (korepanovVar_sub_ne_zero north_ne_south)
      (korepanovVar_sub_ne_zero (fun h => hst (BigonVertex.puncture.inj h)))
  have hden : (korepanovVar (K := K) (.puncture (TauCeti.BraidGroup.strandSucc i)) -
        korepanovVar .north) *
      (korepanovVar (.puncture (TauCeti.BraidGroup.strandSucc i)) - korepanovVar .south) ≠ 0 :=
    mul_ne_zero (korepanovVar_sub_ne_zero (north_ne_puncture _).symm)
      (korepanovVar_sub_ne_zero (south_ne_puncture _).symm)
  exact div_ne_zero hnum hden hr

end TwistedMatrixGroup

end

end Papers.arxiv_2305_11945
