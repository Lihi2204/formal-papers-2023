module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yang Yang, Xiaomin Tang, and Abror Khudoyberdiyev,
"Transposed Poisson structures on Schrodinger algebra in (n+1)-dimensional space-time",
arXiv:2303.08180, https://arxiv.org/abs/2303.08180.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_08180.Schrodinger

import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Canonical basis, `ZMod 2`-grading, and special `2⁻¹`-derivation on `Schrodinger n R`

This file constructs the canonical `R`-basis, coordinate equivalence, `ZMod 2`-grading, finite
generation, and the special `2⁻¹`-derivation `reMap` on `Papers.arxiv_2303_08180.Schrodinger n R`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_08180.SchrodingerIdx`,
  `Papers.arxiv_2303_08180.schrodingerEquivFun`,
  `Papers.arxiv_2303_08180.schrodingerBasis`,
  `Papers.arxiv_2303_08180.finrank_schrodinger`,
  `Papers.arxiv_2303_08180.schrodinger_ext_coeff`,
  `Papers.arxiv_2303_08180.eq_sum_schrodinger`: standard basis, coordinate extraction,
  rank `4 + 2 * n + n * (n - 1) / 2`, and coordinate expansion when `Invertible (2 : R)`.
* `Papers.arxiv_2303_08180.schrodingerGrading`,
  `Papers.arxiv_2303_08180.instGradedLieAlgebraSchrodingerGrading`,
  `Papers.arxiv_2303_08180.lieSpan_schrodingerBasis_eq_top`,
  `Papers.arxiv_2303_08180.exists_finset_lieSpan_eq_top_schrodinger`: `ZMod 2`-grading and
  finite generation.
* `Papers.arxiv_2303_08180.reMap`, `Papers.arxiv_2303_08180.isDeltaDerivation_reMap`,
  `Papers.arxiv_2303_08180.isDeltaDerivation_invOf_two_reMap`,
  `Papers.arxiv_2303_08180.isNontrivialHomLieStructure_reMap`: the special `2⁻¹`-derivation on
  `Schrodinger 2 R` and its induced nontrivial Hom-Lie structure.

## Source correspondence

* Section 1 (`\label{grad111}`, arXiv:2303.08180): canonical basis `schrodingerBasis`, dimension
  `finrank_schrodinger`, and `ZMod 2`-grading `schrodingerGrading`.
* Section 3 (`\eqref{ders2}`, lines 267–272, arXiv:2303.08180): the `2⁻¹`-derivation `reMap` on
  `Schrodinger 2 R` and its Hom-Lie structure.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_08180

open LieAlgebra hiding Heisenberg
open LieAlgebra.Heisenberg
open Module
open scoped DirectSum Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Canonical basis and dimension -/

section BasisAndRank

/-- Index type for the canonical basis of `Schrodinger n R`. -/
inductive SchrodingerIdx (n : ℕ) where
  | e
  | f
  | h
  | z
  | x (i : Fin n)
  | y (i : Fin n)
  | s (p : {p : Fin n × Fin n // p.1 < p.2})
  deriving DecidableEq

/-- Equivalence between `SchrodingerIdx n` and an explicit disjoint sum of index types. -/
def schrodingerIdxEquivSum (n : ℕ) :
    SchrodingerIdx n ≃
      Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin n ⊕ Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2} where
  toFun
    | .e => Sum.inl ()
    | .f => Sum.inr (Sum.inl ())
    | .h => Sum.inr (Sum.inr (Sum.inl ()))
    | .z => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | .x i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    | .y i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    | .s p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))))
  invFun
    | Sum.inl () => .e
    | Sum.inr (Sum.inl ()) => .f
    | Sum.inr (Sum.inr (Sum.inl ())) => .h
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .z
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => .x i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) => .y i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) => .s p
  left_inv idx := by cases idx <;> rfl
  right_inv s := by
    rcases s with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | i | i | p <;> rfl

/-- `Fintype` instance on `SchrodingerIdx n` transported from `schrodingerIdxEquivSum n`. -/
instance instFintypeSchrodingerIdx (n : ℕ) : Fintype (SchrodingerIdx n) :=
  Fintype.ofEquiv _ (schrodingerIdxEquivSum n).symm

private lemma card_upper_pairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  let eSwap : {p : Fin n × Fin n // p.1 < p.2} ≃ {p : Fin n × Fin n // p.2 < p.1} :=
    { toFun := fun p => ⟨(p.1.2, p.1.1), p.2⟩
      invFun := fun p => ⟨(p.1.2, p.1.1), p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eAll : Fin n × Fin n ≃
      {p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.2 < p.1} ⊕ Fin n :=
    { toFun := fun p =>
        if hlt : p.1 < p.2 then Sum.inl ⟨p, hlt⟩
        else if hgt : p.2 < p.1 then Sum.inr (Sum.inl ⟨p, hgt⟩)
        else Sum.inr (Sum.inr p.1)
      invFun := fun
        | Sum.inl p => p.1
        | Sum.inr (Sum.inl p) => p.1
        | Sum.inr (Sum.inr i) => (i, i)
      left_inv := fun p => by
        by_cases hlt : p.1 < p.2
        · simp [hlt]
        · by_cases hgt : p.2 < p.1
          · simp [hlt, hgt]
          · have heq : p.1 = p.2 := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
            ext <;> simp [heq]
      right_inv := fun
        | Sum.inl p => by simp [p.2]
        | Sum.inr (Sum.inl p) => by simp [p.2, not_lt.mpr (le_of_lt p.2)]
        | Sum.inr (Sum.inr i) => by simp }
  have hcard := Fintype.card_congr eAll
  have hswap : Fintype.card {p : Fin n × Fin n // p.2 < p.1} =
      Fintype.card {p : Fin n × Fin n // p.1 < p.2} := Fintype.card_congr eSwap.symm
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, hswap] at hcard
  rw [← add_assoc, ← two_mul] at hcard
  have hsub : 2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) := by
    cases n with
    | zero => simp
    | succ m =>
      have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      simp only [Nat.succ_sub_one]
      linarith
  rw [← hsub, Nat.mul_div_cancel_left _ (by decide)]

/-- Cardinality of `SchrodingerIdx n`: `4 + 2 * n + n * (n - 1) / 2`. -/
@[simp]
theorem card_schrodingerIdx (n : ℕ) :
    Fintype.card (SchrodingerIdx n) = 4 + 2 * n + n * (n - 1) / 2 := by
  rw [Fintype.card_congr (schrodingerIdxEquivSum n)]
  simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin, card_upper_pairs]
  omega

/-- Coordinate linear equivalence `Schrodinger n R ≃ₗ[R] (SchrodingerIdx n → R)` when `2` is
invertible in `R`. -/
def schrodingerEquivFun (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Schrodinger n R ≃ₗ[R] (SchrodingerIdx n → R) where
  toFun u idx :=
    match idx with
    | .e => eCoeff u
    | .f => fCoeff u
    | .h => hCoeff u
    | .z => zCoeff u
    | .x i => xCoeff i u
    | .y i => yCoeff i u
    | .s p => sCoeff p.1.1 p.1.2 u
  map_add' _ _ := by
    ext idx
    cases idx <;> simp [-SemiDirectSum.add_eq_mk]
  map_smul' _ _ := by
    ext idx
    cases idx <;> simp [-SemiDirectSum.smul_eq_mk]
  invFun f :=
    { left := of (fun i => f (.x i)) (fun i => f (.y i)) (f .z)
      right :=
        (f .e • SpecialLinear.single 0 1 zero_ne_one 1 +
          f .f • SpecialLinear.single 1 0 one_ne_zero 1 +
          f .h • SpecialLinear.singleSubSingle 0 1 1,
         ⟨Matrix.of fun j k =>
            if hjk : j < k then f (.s ⟨(j, k), hjk⟩)
            else if hkj : k < j then -f (.s ⟨(k, j), hkj⟩)
            else 0,
          (Orthogonal.mem_so (Fin n) R _).mpr (by
            ext j k
            simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
            rcases lt_trichotomy j k with hjk | rfl | hkj
            · have h1 : ¬k < j := not_lt_of_gt hjk
              simp [hjk, h1]
            · simp
            · have h1 : ¬j < k := not_lt_of_gt hkj
              simp [hkj, h1])⟩) }
  left_inv u := by
    apply SemiDirectSum.ext
    · simpa [zCoeff_apply, xCoeff_apply, yCoeff_apply] using (eq_of u.left).symm
    · refine Prod.ext ?_ (Subtype.ext ?_)
      · simpa [eCoeff_apply, fCoeff_apply, hCoeff_apply] using
          (TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle
            u.right.1 zero_ne_one).symm
      · ext j k
        simp only [Matrix.of_apply]
        rcases lt_trichotomy j k with hjk | rfl | hkj
        · simp [hjk, sCoeff_apply]
        · simpa [sCoeff_apply] using (sCoeff_self_eq_zero j u).symm
        · have h1 : ¬j < k := not_lt_of_gt hkj
          simpa [h1, hkj, sCoeff_apply] using (sCoeff_swap k j u).symm
  right_inv f := by
    ext idx
    cases idx with
    | e => simp [eCoeff_apply]
    | f => simp [fCoeff_apply]
    | h => simp [hCoeff_apply]
    | z => simp [zCoeff_apply]
    | x i => simp [xCoeff_apply]
    | y i => simp [yCoeff_apply]
    | s p => simp [sCoeff_apply, p.2]

@[simp] theorem schrodingerEquivFun_apply_e {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)]
    (u : Schrodinger n R) : schrodingerEquivFun n R u .e = eCoeff u := by rfl

@[simp] theorem schrodingerEquivFun_apply_f {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)]
    (u : Schrodinger n R) : schrodingerEquivFun n R u .f = fCoeff u := by rfl

@[simp] theorem schrodingerEquivFun_apply_h {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)]
    (u : Schrodinger n R) : schrodingerEquivFun n R u .h = hCoeff u := by rfl

@[simp] theorem schrodingerEquivFun_apply_z {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)]
    (u : Schrodinger n R) : schrodingerEquivFun n R u .z = zCoeff u := by rfl

@[simp] theorem schrodingerEquivFun_apply_x {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)]
    (u : Schrodinger n R) (i : Fin n) : schrodingerEquivFun n R u (.x i) = xCoeff i u := by rfl

@[simp] theorem schrodingerEquivFun_apply_y {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)]
    (u : Schrodinger n R) (i : Fin n) : schrodingerEquivFun n R u (.y i) = yCoeff i u := by rfl

@[simp] theorem schrodingerEquivFun_apply_s {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)]
    (u : Schrodinger n R) (p : {p : Fin n × Fin n // p.1 < p.2}) :
    schrodingerEquivFun n R u (.s p) = sCoeff p.1.1 p.1.2 u := by rfl

@[simp] theorem schrodingerEquivFun_symm_apply {n : ℕ} {R : Type*} [CommRing R]
    [Invertible (2 : R)] (f : SchrodingerIdx n → R) :
    (schrodingerEquivFun n R).symm f =
      f .e • eEl + f .f • fEl + f .h • hEl + f .z • zEl +
        (∑ i : Fin n, f (.x i) • xEl i) + (∑ i : Fin n, f (.y i) • yEl i) +
        ∑ p : {p : Fin n × Fin n // p.1 < p.2}, f (.s p) • sEl p.1.1 p.1.2 := by
  apply (schrodingerEquivFun n R).injective
  rw [LinearEquiv.apply_symm_apply]
  ext idx
  cases idx with
  | e => simp [schrodingerEquivFun_apply_e, -SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
  | f => simp [schrodingerEquivFun_apply_f, -SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
  | h => simp [schrodingerEquivFun_apply_h, -SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
  | z => simp [schrodingerEquivFun_apply_z, -SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
  | x i => simp [schrodingerEquivFun_apply_x, -SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
  | y i => simp [schrodingerEquivFun_apply_y, -SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
  | s p =>
    simp only [schrodingerEquivFun_apply_s, map_add, map_smul, map_sum, sCoeff_eEl, smul_zero,
      sCoeff_fEl, sCoeff_hEl, sCoeff_zEl, sCoeff_xEl, Finset.sum_const_zero, add_zero, sCoeff_yEl,
      zero_add]
    symm
    rw [Finset.sum_eq_single p]
    · simp [sCoeff_sEl_of_lt p.2 p.2]
    · intro q _ hqp
      have hne : ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h1, h2⟩ =>
        hqp (Subtype.ext (Prod.ext h1 h2)).symm
      simp [sCoeff_sEl_of_lt p.2 q.2, hne]
    · intro hp; exact absurd (Finset.mem_univ p) hp

/-- The canonical `R`-basis of `Schrodinger n R` when `2` is invertible in `R`. -/
noncomputable def schrodingerBasis (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Module.Basis (SchrodingerIdx n) R (Schrodinger n R) :=
  Module.Basis.ofEquivFun (schrodingerEquivFun n R)

@[simp]
theorem schrodingerBasis_equivFun (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (schrodingerBasis n R).equivFun = schrodingerEquivFun n R := by
  rw [schrodingerBasis, Basis.equivFun_ofEquivFun]

private lemma schrodingerBasis_apply_eq {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)]
    (idx : SchrodingerIdx n) (v : Schrodinger n R)
    (he : eCoeff v = if idx = .e then 1 else 0)
    (hf : fCoeff v = if idx = .f then 1 else 0)
    (hh : hCoeff v = if idx = .h then 1 else 0)
    (hz : zCoeff v = if idx = .z then 1 else 0)
    (hx : ∀ i, xCoeff i v = if idx = .x i then 1 else 0)
    (hy : ∀ i, yCoeff i v = if idx = .y i then 1 else 0)
    (hs : ∀ p : {p : Fin n × Fin n // p.1 < p.2},
      sCoeff p.1.1 p.1.2 v = if idx = .s p then 1 else 0) :
    schrodingerBasis n R idx = v := by
  rw [schrodingerBasis, Basis.coe_ofEquivFun]
  apply (schrodingerEquivFun n R).injective
  rw [LinearEquiv.apply_symm_apply]
  ext idx'
  cases idx' with
  | e => simpa [Pi.single_apply, eq_comm] using he.symm
  | f => simpa [Pi.single_apply, eq_comm] using hf.symm
  | h => simpa [Pi.single_apply, eq_comm] using hh.symm
  | z => simpa [Pi.single_apply, eq_comm] using hz.symm
  | x i => simpa [Pi.single_apply, eq_comm] using (hx i).symm
  | y i => simpa [Pi.single_apply, eq_comm] using (hy i).symm
  | s p => simpa [Pi.single_apply, eq_comm] using (hs p).symm

@[simp]
theorem schrodingerBasis_e (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    schrodingerBasis n R .e = eEl :=
  schrodingerBasis_apply_eq .e eEl (by simp) (by simp) (by simp) (by simp)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)

@[simp]
theorem schrodingerBasis_f (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    schrodingerBasis n R .f = fEl :=
  schrodingerBasis_apply_eq .f fEl (by simp) (by simp) (by simp) (by simp)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)

@[simp]
theorem schrodingerBasis_h (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    schrodingerBasis n R .h = hEl :=
  schrodingerBasis_apply_eq .h hEl (by simp) (by simp) (by simp) (by simp)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)

@[simp]
theorem schrodingerBasis_z (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    schrodingerBasis n R .z = zEl :=
  schrodingerBasis_apply_eq .z zEl (by simp) (by simp) (by simp) (by simp)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)

@[simp]
theorem schrodingerBasis_x {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)] (i : Fin n) :
    schrodingerBasis n R (.x i) = xEl i :=
  schrodingerBasis_apply_eq (.x i) (xEl i) (by simp) (by simp) (by simp) (by simp)
    (fun j => by simp [eq_comm]) (fun _ => by simp) (fun _ => by simp)

@[simp]
theorem schrodingerBasis_y {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)] (i : Fin n) :
    schrodingerBasis n R (.y i) = yEl i :=
  schrodingerBasis_apply_eq (.y i) (yEl i) (by simp) (by simp) (by simp) (by simp)
    (fun _ => by simp) (fun j => by simp [eq_comm]) (fun _ => by simp)

@[simp]
theorem schrodingerBasis_s {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)]
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    schrodingerBasis n R (.s p) = sEl p.1.1 p.1.2 := by
  refine schrodingerBasis_apply_eq (.s p) (sEl p.1.1 p.1.2)
    (by simp) (by simp) (by simp) (by simp) (fun _ => by simp) (fun _ => by simp) fun q => ?_
  rw [sCoeff_sEl_of_lt q.2 p.2]
  simp only [SchrodingerIdx.s.injEq, Subtype.ext_iff, Prod.ext_iff]
  by_cases h1 : q.1.1 = p.1.1 <;> by_cases h2 : q.1.2 = p.1.2
  · simp [h1, h2]
  · simp [h1, h2, ne_comm.mp h2]
  · simp [h1, h2, ne_comm.mp h1]
  · simp [h1, h2, ne_comm.mp h1]

/-- When `2` is invertible in `R`, `Schrodinger n R` is a free `R`-module. -/
instance instModuleFreeSchrodinger {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)] :
    Module.Free R (Schrodinger n R) :=
  Module.Free.of_equiv (schrodingerEquivFun n R).symm

/-- When `2` is invertible in `R`, `Schrodinger n R` is a finitely generated `R`-module. -/
instance instModuleFiniteSchrodinger {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)] :
    Module.Finite R (Schrodinger n R) :=
  Module.Finite.equiv (schrodingerEquivFun n R).symm

/-- Rank of `Schrodinger n R` over any commutative ring with `Invertible (2 : R)` and
`StrongRankCondition R`. -/
@[simp]
theorem finrank_schrodinger (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    [StrongRankCondition R] :
    Module.finrank R (Schrodinger n R) = 4 + 2 * n + n * (n - 1) / 2 := by
  rw [Module.finrank_eq_card_basis (schrodingerBasis n R), card_schrodingerIdx]

/-- Dimension of `Schrodinger 1 R` is `6`. -/
theorem finrank_schrodinger_one (R : Type*) [CommRing R] [Invertible (2 : R)]
    [StrongRankCondition R] : Module.finrank R (Schrodinger 1 R) = 6 := by
  simp

/-- Dimension of `Schrodinger 2 R` is `9`. -/
theorem finrank_schrodinger_two (R : Type*) [CommRing R] [Invertible (2 : R)]
    [StrongRankCondition R] : Module.finrank R (Schrodinger 2 R) = 9 := by
  simp

/-- Extensionality of elements of `Schrodinger n R` via their basis coordinates when `2` is
invertible in `R`. -/
theorem schrodinger_ext_coeff {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)]
    {u v : Schrodinger n R}
    (he : eCoeff u = eCoeff v) (hf : fCoeff u = fCoeff v) (hh : hCoeff u = hCoeff v)
    (hz : zCoeff u = zCoeff v) (hx : ∀ i, xCoeff i u = xCoeff i v)
    (hy : ∀ i, yCoeff i u = yCoeff i v)
    (hs : ∀ p : {p : Fin n × Fin n // p.1 < p.2}, sCoeff p.1.1 p.1.2 u = sCoeff p.1.1 p.1.2 v) :
    u = v := by
  apply (schrodingerEquivFun n R).injective
  ext idx
  cases idx with
  | e => exact he
  | f => exact hf
  | h => exact hh
  | z => exact hz
  | x i => exact hx i
  | y i => exact hy i
  | s p => exact hs p

/-- Canonical basis expansion of any element `u : Schrodinger n R` when `2` is invertible. -/
theorem eq_sum_schrodinger {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)]
    (u : Schrodinger n R) :
    u = eCoeff u • eEl + fCoeff u • fEl + hCoeff u • hEl + zCoeff u • zEl +
      (∑ i : Fin n, xCoeff i u • xEl i) + (∑ i : Fin n, yCoeff i u • yEl i) +
      ∑ p : {p : Fin n × Fin n // p.1 < p.2}, sCoeff p.1.1 p.1.2 u • sEl p.1.1 p.1.2 := by
  refine schrodinger_ext_coeff ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
  · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
  · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
  · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
  · intro i; simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
  · intro i; simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
  · intro p
    simp only [map_add, map_smul, map_sum, sCoeff_eEl, smul_zero, sCoeff_fEl, sCoeff_hEl,
      sCoeff_zEl, sCoeff_xEl, Finset.sum_const_zero, add_zero, sCoeff_yEl, zero_add]
    rw [Finset.sum_eq_single p]
    · simp [sCoeff_sEl_of_lt p.2 p.2]
    · intro q _ hqp
      have hne : ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h1, h2⟩ =>
        hqp (Subtype.ext (Prod.ext h1 h2)).symm
      simp [sCoeff_sEl_of_lt p.2 q.2, hne]
    · intro hp; exact absurd (Finset.mem_univ p) hp

end BasisAndRank

/-! ### $\mathbb{Z}_2$-grading and finite generation (`Lemma \ref{grad111}`) -/

section Grading

private lemma zmod_two_cases (g : ZMod 2) : g = 0 ∨ g = 1 := by
  fin_cases g
  · left; rfl
  · right; rfl

/-- Even submodule `(S_n)_0` of `Schrodinger n R` (`x_i` and `y_i` coordinates vanish). -/
def schrodingerEvenSubmodule (n : ℕ) (R : Type*) [CommRing R] :
    Submodule R (Schrodinger n R) where
  carrier := {u | (∀ i, xCoeff i u = 0) ∧ (∀ i, yCoeff i u = 0)}
  zero_mem' := ⟨fun _ => by simp [-SemiDirectSum.zero_eq_mk],
    fun _ => by simp [-SemiDirectSum.zero_eq_mk]⟩
  add_mem' := fun {a b} ha hb =>
    ⟨fun i => by simp only [map_add, ha.1 i, hb.1 i, add_zero],
     fun i => by simp only [map_add, ha.2 i, hb.2 i, add_zero]⟩
  smul_mem' := fun r {a} ha =>
    ⟨fun i => by simp only [map_smul, smul_eq_mul, ha.1 i, mul_zero],
     fun i => by simp only [map_smul, smul_eq_mul, ha.2 i, mul_zero]⟩

/-- Odd submodule `(S_n)_1` of `Schrodinger n R` (`sl₂ × soₙ` and `z` components vanish). -/
def schrodingerOddSubmodule (n : ℕ) (R : Type*) [CommRing R] :
    Submodule R (Schrodinger n R) where
  carrier := {u | u.right = 0 ∧ zCoeff u = 0}
  zero_mem' := ⟨rfl, by simp [-SemiDirectSum.zero_eq_mk]⟩
  add_mem' := fun {a b} ha hb =>
    ⟨by simp [ha.1, hb.1], by simp only [map_add, ha.2, hb.2, add_zero]⟩
  smul_mem' := fun r {a} ha =>
    ⟨by simp [ha.1], by simp only [map_smul, smul_eq_mul, ha.2, mul_zero]⟩

/-- The canonical `ZMod 2`-grading on `Schrodinger n R`: degree `0` consists of elements with
vanishing `x_i` and `y_i` coordinates, and degree `1` consists of elements with vanishing
`sl₂ × soₙ` and `z` components. -/
def schrodingerGrading (n : ℕ) (R : Type*) [CommRing R] :
    ZMod 2 → Submodule R (Schrodinger n R) :=
  fun g => if g = 0 then schrodingerEvenSubmodule n R else schrodingerOddSubmodule n R

/-- Degree-`0` piece of `schrodingerGrading`. -/
theorem schrodingerGrading_zero (n : ℕ) (R : Type*) [CommRing R] :
    schrodingerGrading n R 0 = schrodingerEvenSubmodule n R := by rfl

/-- Degree-`1` piece of `schrodingerGrading`. -/
theorem schrodingerGrading_one (n : ℕ) (R : Type*) [CommRing R] :
    schrodingerGrading n R 1 = schrodingerOddSubmodule n R := by
  simp [schrodingerGrading]

/-- Membership characterization for the even graded piece `(S_n)_0`. -/
@[simp, grind =]
theorem mem_schrodingerGrading_zero_iff {n : ℕ} {R : Type*} [CommRing R]
    {u : Schrodinger n R} :
    u ∈ schrodingerGrading n R 0 ↔ (∀ i, xCoeff i u = 0) ∧ (∀ i, yCoeff i u = 0) := by
  rw [schrodingerGrading_zero]
  change u ∈ ({u : Schrodinger n R | (∀ i, xCoeff i u = 0) ∧ (∀ i, yCoeff i u = 0)}) ↔ _
  rfl

/-- Membership characterization for the odd graded piece `(S_n)_1`. -/
@[simp, grind =]
theorem mem_schrodingerGrading_one_iff {n : ℕ} {R : Type*} [CommRing R]
    {u : Schrodinger n R} :
    u ∈ schrodingerGrading n R 1 ↔ u.right = 0 ∧ zCoeff u = 0 := by
  rw [schrodingerGrading_one]
  change u ∈ ({u : Schrodinger n R | u.right = 0 ∧ zCoeff u = 0}) ↔ _
  rfl

section GradingGenerators

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The generator `eEl` has degree `0` in `schrodingerGrading n R`. -/
theorem eEl_mem_schrodingerGrading_zero :
    (eEl : Schrodinger n R) ∈ schrodingerGrading n R 0 := by simp

/-- The generator `fEl` has degree `0` in `schrodingerGrading n R`. -/
theorem fEl_mem_schrodingerGrading_zero :
    (fEl : Schrodinger n R) ∈ schrodingerGrading n R 0 := by simp

/-- The generator `hEl` has degree `0` in `schrodingerGrading n R`. -/
theorem hEl_mem_schrodingerGrading_zero :
    (hEl : Schrodinger n R) ∈ schrodingerGrading n R 0 := by simp

/-- The central generator `zEl` has degree `0` in `schrodingerGrading n R`. -/
theorem zEl_mem_schrodingerGrading_zero :
    (zEl : Schrodinger n R) ∈ schrodingerGrading n R 0 := by simp

/-- Each rotation generator `sEl j k` has degree `0` in `schrodingerGrading n R`. -/
theorem sEl_mem_schrodingerGrading_zero (j k : Fin n) :
    (sEl j k : Schrodinger n R) ∈ schrodingerGrading n R 0 := by simp

/-- Each generator `xEl i` has degree `1` in `schrodingerGrading n R`. -/
theorem xEl_mem_schrodingerGrading_one (i : Fin n) :
    (xEl i : Schrodinger n R) ∈ schrodingerGrading n R 1 := by
  rw [mem_schrodingerGrading_one_iff]
  exact ⟨by simp [xEl_def], zCoeff_xEl i⟩

/-- Each generator `yEl i` has degree `1` in `schrodingerGrading n R`. -/
theorem yEl_mem_schrodingerGrading_one (i : Fin n) :
    (yEl i : Schrodinger n R) ∈ schrodingerGrading n R 1 := by
  rw [mem_schrodingerGrading_one_iff]
  exact ⟨by simp [yEl_def], zCoeff_yEl i⟩

end GradingGenerators

private lemma heisenberg_left_eq_z_of_mem_zero {n : ℕ} {R : Type*} [CommRing R]
    {a : Schrodinger n R} (ha : a ∈ schrodingerGrading n R 0) :
    a.left = of 0 0 (zCoeff a) := by
  obtain ⟨hx, hy⟩ := mem_schrodingerGrading_zero_iff.mp ha
  conv_lhs => rw [eq_of a.left]
  refine ext (fun j => ?_) (fun i => ?_) ?_
  · simpa [xCoeff_apply] using hx j
  · simpa [yCoeff_apply] using hy i
  · simp [zCoeff_apply]

/-- The linear decomposition map for `schrodingerGrading n R`. -/
def schrodingerDecompose (n : ℕ) (R : Type*) [CommRing R] :
    Schrodinger n R →ₗ[R] ⨁ g : ZMod 2, schrodingerGrading n R g where
  toFun u :=
    DirectSum.lof R (ZMod 2) (fun g => schrodingerGrading n R g) 0
      ⟨⟨of 0 0 (zCoeff u), u.right⟩,
        mem_schrodingerGrading_zero_iff.mpr
          ⟨fun _ => by simp [xCoeff_apply], fun _ => by simp [yCoeff_apply]⟩⟩ +
    DirectSum.lof R (ZMod 2) (fun g => schrodingerGrading n R g) 1
      ⟨⟨of (fun i => xCoeff i u) (fun i => yCoeff i u) 0, 0⟩,
        mem_schrodingerGrading_one_iff.mpr ⟨rfl, by simp [zCoeff_apply]⟩⟩
  map_add' u v := by
    refine DirectSum.ext fun g => Subtype.ext ?_
    simp only [DirectSum.add_apply, Submodule.coe_add, DirectSum.lof_eq_of, DirectSum.coe_of_apply]
    rcases zmod_two_cases g with rfl | rfl
    · simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, ZeroMemClass.coe_zero, add_zero]
      apply SemiDirectSum.ext <;> simp [zCoeff_apply]
    · simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, ZeroMemClass.coe_zero, zero_add]
      apply SemiDirectSum.ext <;> simp [xCoeff_apply, yCoeff_apply, Pi.add_def]
  map_smul' r u := by
    refine DirectSum.ext fun g => Subtype.ext ?_
    simp only [DirectSum.add_apply, Submodule.coe_add, DirectSum.smul_apply, SetLike.val_smul,
      DirectSum.lof_eq_of, DirectSum.coe_of_apply, RingHom.id_apply]
    rcases zmod_two_cases g with rfl | rfl
    · simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, ZeroMemClass.coe_zero, add_zero]
      apply SemiDirectSum.ext <;> simp [zCoeff_apply]
    · simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, ZeroMemClass.coe_zero, zero_add]
      apply SemiDirectSum.ext <;> simp [xCoeff_apply, yCoeff_apply, Pi.smul_def]

/-- The `ZMod 2`-grading `schrodingerGrading n R` makes `Schrodinger n R` a `GradedLieAlgebra`
over any commutative ring `R`. -/
instance instGradedLieAlgebraSchrodingerGrading (n : ℕ) (R : Type*) [CommRing R] :
    GradedLieAlgebra (schrodingerGrading n R) where
  decompose' u := schrodingerDecompose n R u
  left_inv u := by
    dsimp only
    rw [schrodingerDecompose, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      DirectSum.lof_eq_of, DirectSum.lof_eq_of,
      DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    apply SemiDirectSum.ext
    · simp only [SemiDirectSum.add_eq_mk, LieAlgebra.Heisenberg.of_add, add_zero]
      simpa [xCoeff_apply, yCoeff_apply, zCoeff_apply] using (eq_of u.left).symm
    · simp
  right_inv x := by
    change schrodingerDecompose n R (DirectSum.coeLinearMap (schrodingerGrading n R) x) = x
    suffices h :
        (schrodingerDecompose n R).comp (DirectSum.coeLinearMap (schrodingerGrading n R)) =
          LinearMap.id from
      DFunLike.congr_fun h x
    refine DirectSum.linearMap_ext R fun g => LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
    rcases zmod_two_cases g with rfl | rfl
    · have hv := mem_schrodingerGrading_zero_iff.mp v.2
      refine DirectSum.ext fun k => Subtype.ext ?_
      simp only [schrodingerDecompose, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.add_apply,
        Submodule.coe_add, DirectSum.lof_eq_of, DirectSum.coe_of_apply]
      rcases zmod_two_cases k with rfl | rfl
      · simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, ZeroMemClass.coe_zero, add_zero]
        apply SemiDirectSum.ext
        · exact (heisenberg_left_eq_z_of_mem_zero v.2).symm
        · rfl
      · simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, ZeroMemClass.coe_zero, zero_add]
        apply SemiDirectSum.ext
        · change of _ _ 0 = 0
          rw [← LieAlgebra.Heisenberg.of_zero]
          refine ext (fun j => ?_) (fun i => ?_) ?_ <;> simp [hv.1, hv.2]
        · rfl
    · have hv := mem_schrodingerGrading_one_iff.mp v.2
      refine DirectSum.ext fun k => Subtype.ext ?_
      simp only [schrodingerDecompose, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.add_apply,
        Submodule.coe_add, DirectSum.lof_eq_of, DirectSum.coe_of_apply]
      rcases zmod_two_cases k with rfl | rfl
      · simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, ZeroMemClass.coe_zero, add_zero]
        apply SemiDirectSum.ext
        · change of 0 0 (zCoeff v.1) = (0 : Schrodinger n R).left
          rw [hv.2, LieAlgebra.Heisenberg.of_zero]
          rfl
        · exact hv.1
      · simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, ZeroMemClass.coe_zero, zero_add]
        apply SemiDirectSum.ext
        · conv_rhs => rw [eq_of v.1.left]
          refine ext (fun _ => ?_) (fun _ => ?_) ?_
          · simp [xCoeff_apply]
          · simp [yCoeff_apply]
          · simpa [zCoeff_apply] using hv.2.symm
        · exact hv.1.symm
  bracket_mem {i j} gi hj hgi hhj := by
    rw [vadd_eq_add]
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
    · have ha := heisenberg_left_eq_z_of_mem_zero hgi
      have hb := heisenberg_left_eq_z_of_mem_zero hhj
      rw [add_zero, mem_schrodingerGrading_zero_iff]
      simp only [SemiDirectSum.lie_eq_mk, ha, hb, lie_of,
        schrodingerAction_apply_of, smul_zero, add_zero, Matrix.mulVec_zero,
        LieAlgebra.Heisenberg.of_zero, sub_self, Finset.sum_const_zero, xCoeff_apply, yCoeff_apply]
      exact ⟨fun _ => by simp, fun _ => by simp⟩
    · have ha := heisenberg_left_eq_z_of_mem_zero hgi
      have hb := mem_schrodingerGrading_one_iff.mp hhj
      rw [zero_add, mem_schrodingerGrading_one_iff]
      refine ⟨by simp [hb.1], ?_⟩
      rw [zCoeff_apply, SemiDirectSum.lie_eq_mk, ha, hb.1]
      simp only [map_zero, LieDerivation.zero_apply, sub_zero]
      rw [eq_of hj.left, lie_of, schrodingerAction_apply_of]
      simp
    · have ha := mem_schrodingerGrading_one_iff.mp hgi
      have hb := heisenberg_left_eq_z_of_mem_zero hhj
      rw [add_zero, mem_schrodingerGrading_one_iff]
      refine ⟨by simp [ha.1], ?_⟩
      rw [zCoeff_apply, SemiDirectSum.lie_eq_mk, ha.1, hb]
      simp only [map_zero, LieDerivation.zero_apply, add_zero]
      rw [eq_of gi.left, lie_of, schrodingerAction_apply_of]
      simp
    · have ha := mem_schrodingerGrading_one_iff.mp hgi
      have hb := mem_schrodingerGrading_one_iff.mp hhj
      rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_schrodingerGrading_zero_iff]
      have hl : ⁅gi, hj⁆.left = of 0 0
          (∑ k : Fin n, (gi.left.val (Sum.inl ()) (Sum.inr (Sum.inl k)) *
            hj.left.val (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr ())) -
           hj.left.val (Sum.inl ()) (Sum.inr (Sum.inl k)) *
            gi.left.val (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr ())))) := by
        rw [SemiDirectSum.lie_eq_mk]
        dsimp only
        rw [ha.1, hb.1]
        simp only [map_zero, LieDerivation.zero_apply, add_zero, sub_zero]
        conv_lhs => rw [eq_of gi.left, eq_of hj.left, lie_of]
      constructor
      · intro k; rw [xCoeff_apply, hl]; simp
      · intro k; rw [yCoeff_apply, hl]; simp

section GradingSpan

variable {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Coordinate characterization of the odd graded piece `(S_n)_1` when `2` is invertible. -/
theorem mem_schrodingerGrading_one_iff_coeff {u : Schrodinger n R} :
    u ∈ schrodingerGrading n R 1 ↔
      eCoeff u = 0 ∧ fCoeff u = 0 ∧ hCoeff u = 0 ∧ zCoeff u = 0 ∧
        ∀ p : {p : Fin n × Fin n // p.1 < p.2}, sCoeff p.1.1 p.1.2 u = 0 := by
  rw [mem_schrodingerGrading_one_iff]
  constructor
  · rintro ⟨hr, hz⟩
    refine ⟨?_, ?_, ?_, hz, ?_⟩
    · simp [eCoeff_apply, hr]
    · simp [fCoeff_apply, hr]
    · simp [hCoeff_apply, hr]
    · intro p; simp [sCoeff_apply, hr]
  · rintro ⟨he, hf, hh, hz, hs⟩
    refine ⟨?_, hz⟩
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle u.right.1 zero_ne_one]
      have he' : u.right.1.val 0 1 = 0 := by simpa [eCoeff_apply] using he
      have hf' : u.right.1.val 1 0 = 0 := by simpa [fCoeff_apply] using hf
      have hh' : u.right.1.val 0 0 = 0 := by simpa [hCoeff_apply] using hh
      simp [he', hf', hh']
    · ext j k
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · simpa [sCoeff_apply] using hs ⟨(j, k), hjk⟩
      · simpa [sCoeff_apply] using sCoeff_self_eq_zero j u
      · have h := hs ⟨(k, j), hkj⟩
        have hswap := sCoeff_swap j k u
        simp [sCoeff_apply, h] at hswap
        simpa [sCoeff_apply] using hswap

/-- Span characterization of the even graded piece `(S_n)_0`. -/
theorem schrodingerGrading_zero_eq_span :
    schrodingerGrading n R 0 =
      Submodule.span R ({(eEl : Schrodinger n R), fEl, hEl, zEl} ∪
        Set.range fun p : {p : Fin n × Fin n // p.1 < p.2} => sEl p.1.1 p.1.2) := by
  apply le_antisymm
  · intro u hu
    obtain ⟨hx, hy⟩ := mem_schrodingerGrading_zero_iff.mp hu
    have hexp := eq_sum_schrodinger u
    simp only [hx, hy, zero_smul, Finset.sum_const_zero, add_zero] at hexp
    rw [hexp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Set.mem_insert _ _)))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Or.inl (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))))
    · exact Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨p, rfl⟩))
  · rw [Submodule.span_le]
    rintro v (h | ⟨p, rfl⟩)
    · rcases h with rfl | rfl | rfl | rfl <;> simp
    · simp

/-- Span characterization of the odd graded piece `(S_n)_1`. -/
theorem schrodingerGrading_one_eq_span :
    schrodingerGrading n R 1 =
      Submodule.span R (Set.range (xEl : Fin n → Schrodinger n R) ∪
        Set.range (yEl : Fin n → Schrodinger n R)) := by
  apply le_antisymm
  · intro u hu
    obtain ⟨he, hf, hh, hz, hs⟩ := mem_schrodingerGrading_one_iff_coeff.mp hu
    have hexp := eq_sum_schrodinger u
    have hsum_s : (∑ p : {p : Fin n × Fin n // p.1 < p.2},
        sCoeff p.1.1 p.1.2 u • (sEl p.1.1 p.1.2 : Schrodinger n R)) = 0 :=
      Finset.sum_eq_zero fun p _ => by simp [hs p]
    rw [he, hf, hh, hz, hsum_s] at hexp
    simp only [zero_smul, zero_add, add_zero] at hexp
    rw [hexp]
    refine Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩)))
      (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩)))
  · rw [Submodule.span_le]
    rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact xEl_mem_schrodingerGrading_one i
    · exact yEl_mem_schrodingerGrading_one i

end GradingSpan

/-- The canonical basis generates `Schrodinger n R` as a Lie algebra. -/
theorem lieSpan_schrodingerBasis_eq_top (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    LieSubalgebra.lieSpan R (Schrodinger n R) (Set.range (schrodingerBasis n R)) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have hu : u ∈ Submodule.span R (Set.range (schrodingerBasis n R)) := by
    rw [(schrodingerBasis n R).span_eq]
    trivial
  have hle : Submodule.span R (Set.range (schrodingerBasis n R)) ≤
      (LieSubalgebra.lieSpan R (Schrodinger n R) (Set.range (schrodingerBasis n R))).toSubmodule :=
    Submodule.span_le.mpr fun v hv => LieSubalgebra.subset_lieSpan hv
  exact hle hu

/-- `Schrodinger n R` is finitely generated as a Lie algebra over any commutative ring with
`Invertible (2 : R)`. -/
theorem exists_finset_lieSpan_eq_top_schrodinger (n : ℕ) (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    ∃ S : Finset (Schrodinger n R),
      LieSubalgebra.lieSpan R (Schrodinger n R) (S : Set (Schrodinger n R)) = ⊤ := by
  classical
  refine ⟨Finset.univ.image (schrodingerBasis n R), ?_⟩
  simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
    lieSpan_schrodingerBasis_eq_top n R

end Grading

/-! ### The special `1/2`-derivation `\Re` on `\mathcal{S}_2` (`\eqref{ders2}`) -/

section ReMap

/-- The `R`-linear endomorphism `\Re` on `Schrodinger 2 R` mapping `s_{01} ↦ z` and
annihilating the other eight canonical basis elements. -/
def reMap (R : Type*) [CommRing R] : Schrodinger 2 R →ₗ[R] Schrodinger 2 R where
  toFun u := u.right.2.val 0 1 • zEl
  map_add' u v := by
    change (u.right.2.val 0 1 + v.right.2.val 0 1) • (zEl : Schrodinger 2 R) =
      u.right.2.val 0 1 • zEl + v.right.2.val 0 1 • zEl
    exact add_smul _ _ _
  map_smul' r u := by
    change (r * u.right.2.val 0 1) • (zEl : Schrodinger 2 R) =
      r • (u.right.2.val 0 1 • zEl)
    exact mul_smul _ _ _

theorem reMap_def (R : Type*) [CommRing R] :
    reMap R =
      { toFun := fun u : Schrodinger 2 R => u.right.2.val 0 1 • zEl
        map_add' := fun _ _ => add_smul _ _ _
        map_smul' := fun _ _ => mul_smul _ _ _ } := by
  rfl

theorem reMap_apply (R : Type*) [CommRing R] (u : Schrodinger 2 R) :
    reMap R u = u.right.2.val 0 1 • zEl := by
  rfl

section ReMapEval

variable (R : Type*) [CommRing R]

@[simp] theorem reMap_eEl : reMap R (eEl : Schrodinger 2 R) = 0 := by
  simp [reMap_apply, eEl_def]

@[simp] theorem reMap_fEl : reMap R (fEl : Schrodinger 2 R) = 0 := by
  simp [reMap_apply, fEl_def]

@[simp] theorem reMap_hEl : reMap R (hEl : Schrodinger 2 R) = 0 := by
  simp [reMap_apply, hEl_def]

@[simp] theorem reMap_zEl : reMap R (zEl : Schrodinger 2 R) = 0 := by
  simp [reMap_apply, zEl_def]

@[simp] theorem reMap_xEl (i : Fin 2) : reMap R (xEl i : Schrodinger 2 R) = 0 := by
  simp [reMap_apply, xEl_def]

@[simp] theorem reMap_yEl (i : Fin 2) : reMap R (yEl i : Schrodinger 2 R) = 0 := by
  simp [reMap_apply, yEl_def]

@[simp] theorem reMap_sEl_zero_one : reMap R (sEl 0 1 : Schrodinger 2 R) = zEl := by
  simp [reMap_apply, sEl_def]

@[simp] theorem reMap_sEl_one_zero : reMap R (sEl 1 0 : Schrodinger 2 R) = -zEl := by
  simp [reMap_apply, sEl_def]

end ReMapEval

private lemma so_fin_two_bracket_zero_one {R : Type*} [CommRing R] [Invertible (2 : R)]
    (A B : Orthogonal.so (Fin 2) R) : ⁅A, B⁆.val 0 1 = 0 := by
  have hdiag : ∀ C : Orthogonal.so (Fin 2) R, ∀ i : Fin 2, C.val i i = 0 := by
    intro C i
    have hso := (Orthogonal.mem_so (Fin 2) R C.val).mp C.property
    have hii : C.val i i = -C.val i i := by simpa using congrFun (congrFun hso i) i
    have h2 : (2 : R) * C.val i i = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp hii
    simpa using congrArg (fun x => ⅟(2 : R) * x) h2
  rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    hdiag A 0, hdiag A 1, hdiag B 0, hdiag B 1]
  ring

/-- When `2` is invertible in `R`, `reMap R` is a `δ`-derivation of `Schrodinger 2 R` for every
`δ : R` (and in particular a `2⁻¹`-derivation). -/
theorem isDeltaDerivation_reMap (R : Type*) [CommRing R] [Invertible (2 : R)] (δ : R) :
    IsDeltaDerivation δ (reMap R) := by
  intro u v
  have hL : reMap R ⁅u, v⁆ = 0 := by
    rw [reMap_apply]
    change ⁅u.right.2, v.right.2⁆.val 0 1 • (zEl : Schrodinger 2 R) = 0
    rw [so_fin_two_bracket_zero_one, zero_smul]
  have hR1 : ⁅reMap R u, v⁆ = 0 := by
    rw [reMap_apply, smul_lie, zEl_lie, smul_zero]
  have hR2 : ⁅u, reMap R v⁆ = 0 := by
    rw [reMap_apply, lie_smul, lie_zEl, smul_zero]
  rw [hL, hR1, hR2, add_zero, smul_zero]

/-- Specialization of `isDeltaDerivation_reMap` to `δ = ⅟(2 : R)`. -/
theorem isDeltaDerivation_invOf_two_reMap (R : Type*) [CommRing R] [Invertible (2 : R)] :
    IsDeltaDerivation (⅟(2 : R)) (reMap R) :=
  isDeltaDerivation_reMap R (⅟(2 : R))

/-- `reMap R` is a homogeneous `δ`-derivation of degree `0` with respect to
`schrodingerGrading 2 R`. -/
theorem isHomogeneousDeltaDerivation_reMap_zero (R : Type*) [CommRing R] [Invertible (2 : R)]
    (δ : R) :
    IsHomogeneousDeltaDerivation (schrodingerGrading 2 R) δ 0 (reMap R) := by
  refine ⟨isDeltaDerivation_reMap R δ, fun h u hu => ?_⟩
  rcases zmod_two_cases h with rfl | rfl
  · rw [zero_add, reMap_apply]
    exact Submodule.smul_mem _ _ zEl_mem_schrodingerGrading_zero
  · have hu1 := (mem_schrodingerGrading_one_iff.mp hu).1
    rw [zero_add, reMap_apply, hu1]
    simp only [Prod.snd_zero, ZeroMemClass.coe_zero, Matrix.zero_apply, zero_smul]
    exact (schrodingerGrading 2 R 1).zero_mem

/-- Over any nontrivial commutative ring `R`, `reMap R ≠ 0`. -/
theorem reMap_ne_zero (R : Type*) [CommRing R] [Nontrivial R] : reMap R ≠ 0 := by
  intro h0
  have hz := DFunLike.congr_fun h0 (sEl 0 1)
  rw [reMap_sEl_zero_one, LinearMap.zero_apply] at hz
  exact zEl_ne_zero hz

/-- Over any nontrivial commutative ring `R`, `reMap R` is not a scalar multiple of
`LinearMap.id`. -/
theorem not_exists_smul_id_reMap (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ ∃ c : R, reMap R = c • LinearMap.id := by
  rintro ⟨c, hc⟩
  have hz := congrArg (fun u : Schrodinger 2 R => zCoeff u)
    (LinearMap.congr_fun hc (sEl 0 1))
  simp only [reMap_sEl_zero_one, zCoeff_zEl, LinearMap.smul_apply, LinearMap.id_apply,
    map_smul, zCoeff_sEl, smul_zero] at hz
  exact one_ne_zero hz

/-- Over any commutative ring `R`, `reMap R` defines a Hom-Lie structure on `Schrodinger 2 R`. -/
theorem isHomLieStructure_reMap (R : Type*) [CommRing R] :
    IsHomLieStructure (reMap R) := by
  intro u v w
  simp only [reMap_apply, smul_lie, zEl_lie, smul_zero, add_zero]

/-- Over any nontrivial commutative ring `R`, `reMap R` defines a nontrivial Hom-Lie structure on
`Schrodinger 2 R`. -/
theorem isNontrivialHomLieStructure_reMap (R : Type*) [CommRing R] [Nontrivial R] :
    IsNontrivialHomLieStructure (reMap R) :=
  ⟨isHomLieStructure_reMap R, not_exists_smul_id_reMap R⟩

end ReMap

end Papers.arxiv_2303_08180
