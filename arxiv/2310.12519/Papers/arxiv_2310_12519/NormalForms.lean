/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Shikui Shang, "The unimodular equivalence of sublattices in an n-dimensional
   lattice", arXiv:2310.12519 (2023-10-19), https://arxiv.org/abs/2310.12519. Copyright (c)
   2023 Shikui Shang (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Papers.arxiv_2310_12519.Defs

import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import Mathlib.Data.ZMod.QuotientRing
import TauCeti.LinearAlgebra.Matrix.InvariantFactor
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Minor Determinant GCDs, Invariant Factors, and Smith Normal Form Classification

This module develops the invariant-factor and Smith normal form (SNF) theory for integer matrices
and full-rank Euclidean sublattices:

1. **Minor determinant GCDs and invariant factors**: `Matrix.minorGcdAt` ($D_k(M)$) and
   `Matrix.invariantFactor` ($d_k(M)$), including empty/out-of-range evaluations, square-matrix
   determinant evaluation, rank-`k` minor filtering, two-sided $\mathrm{GL}(\mathbb{Z})$ invariance,
   successive divisibility, and exact evaluation on Smith normal forms.
2. **Smith normal form existence and uniqueness**: `Matrix.snfMatrix`, rank-and-determinant
   characterization `Matrix.det_ne_zero_iff_rank_eq`, existence of
   $U, V \in \mathrm{GL}_n(\mathbb{Z})$ with $M = U \cdot \mathrm{snfMatrix}(M) \cdot V$, and
   uniqueness against `Matrix.IsSNF`.
3. **Quotient group and unimodular classification**: explicit matrix cokernel isomorphism
   $\mathbb{Z}^n / M\text{-rows} \simeq_+ \prod_i \mathbb{Z}/d_i(M)\mathbb{Z}$, basis-independent
   intrinsic `ZLattice.Sublattice.invariantFactor`, quotient isomorphism classification of
   unimodular equivalence, and the bijection `ZLattice.unimodularQuotientEquivSNF` with
   `Matrix.SNFSet`.
4. **Invariant-factor classes and prime-power classes**: `ZLattice.InvFactorClass`
   ($\mathcal{S}(d_1, \dots, d_n)$), `Matrix.HNFInvFactorSet`, their counting functions and HNF
   bijection, the decomposition of $f_n(m)$ over `Matrix.SNFSet`, and the prime-power
   specializations `ZLattice.PrimePowerClass` ($\mathcal{S}_\alpha(p)$) and
   `ZLattice.primePowerClassCount` ($f_\alpha(p)$).

## Main declarations

* `Matrix.minorGcdAt`, `Matrix.minorGcdAt_def`, `Matrix.minorGcdAt_zero`,
  `Matrix.minorGcdAt_of_left_lt`, `Matrix.minorGcdAt_of_right_lt`,
  `Matrix.minorGcdAt_eq_natAbs_det`, `Matrix.minorGcdAt_eq_gcd_fun`,
  `Matrix.minorGcdAt_eq_gcd_det_ne_zero`, `Matrix.minorGcdAt_eq_gcd_rank`,
  `Matrix.minorGcdAt_gl_mul`, `Matrix.minorGcdAt_mul_gl`, `Matrix.minorGcdAt_gl_mul_gl`,
  `Matrix.minorGcdAt_dvd_succ`, `Matrix.minorGcdAt_pos_of_det_ne_zero`.
* `Matrix.invariantFactor`, `Matrix.invariantFactor_def`, `Matrix.invariantFactor_zero`,
  `Matrix.prod_invariantFactor_eq_minorGcdAt`, `Matrix.prod_invariantFactor_eq_natAbs_det`,
  `Matrix.invariantFactor_pos`, `Matrix.invariantFactor_dvd_succ`,
  `Matrix.invariantFactor_gl_mul_gl`, `Matrix.invariantFactor_diagonal_of_snf`,
  `Matrix.invariantFactor_snfMatrix`.
* `Matrix.snfMatrix`, `Matrix.snfMatrix_def`, `Matrix.det_ne_zero_iff_rank_eq`,
  `Matrix.isSNF_snfMatrix_of_det_ne_zero`, `Matrix.isSNF_snfMatrix_of_rank_eq`,
  `Matrix.exists_gl_mul_snfMatrix_mul_gl_of_det_ne_zero`,
  `Matrix.exists_gl_mul_snfMatrix_mul_gl_of_rank_eq`, `Matrix.exists_gl_mul_eq_snfMatrix`,
  `Matrix.eq_snfMatrix_of_isSNF`, `Matrix.diagonalRowLatticeQuotientAddEquiv`,
  `Matrix.rowLatticeQuotientAddEquiv`.
* `ZLattice.canonicalBasis`, `ZLattice.canonicalBasis_def`,
  `ZLattice.Sublattice.invariantFactor`, `ZLattice.Sublattice.invariantFactor_def`,
  `ZLattice.Sublattice.invariantFactor_eq_of_rowLattice_eq`,
  `ZLattice.Sublattice.invariantFactor_pos`, `ZLattice.Sublattice.invariantFactor_dvd`,
  `ZLattice.Sublattice.prod_invariantFactor_eq_index`,
  `ZLattice.Sublattice.quotientAddEquiv_pi_zmod`,
  `ZLattice.Sublattice.unimodularEquiv_iff_invariantFactor_eq`,
  `ZLattice.Sublattice.unimodularEquiv_iff_nonempty_quotientAddEquiv`.
* `ZLattice.unimodularQuotientEquivSNF`, `ZLattice.unimodularClassCount_eq_card_snfSet`,
  `ZLattice.intUnimodularClassCount`, `ZLattice.unimodularClassCount_eq_intUnimodularClassCount`.
* `ZLattice.InvFactorClass`, `ZLattice.invFactorClassCount`, `Matrix.HNFInvFactorSet`,
  `ZLattice.intInvFactorClassCount`, `ZLattice.invFactorClassEquivHNFInvFactorSet`,
  `ZLattice.invFactorClassCount_eq_intInvFactorClassCount`,
  `ZLattice.intSublatticeCount_eq_sum_snfSet`, `ZLattice.sublatticeCount_eq_sum_snfSet`,
  `ZLattice.PrimePowerClass`, `ZLattice.primePowerClassCount`,
  `ZLattice.intPrimePowerClassCount`, `ZLattice.primePowerClassCount_eq_intPrimePowerClassCount`,
  `ZLattice.intInvFactorClassCount_eq_zero_of_not_chain`.

## Source correspondence

Corresponds to `main.tex`, Section 2.2–2.3:
* Section 2.2 (lines 140–151): `ZLattice.unimodularQuotientEquivSNF`,
  `ZLattice.unimodularClassCount_eq_card_snfSet`,
  `ZLattice.unimodularClassCount_eq_intUnimodularClassCount`.
* Section 2.3 (lines 172–175): `Matrix.minorGcdAt`, `Matrix.invariantFactor`.
* Theorem `\label{thm:2.3}` (lines 177–188): `Matrix.snfMatrix`,
  `Matrix.isSNF_snfMatrix_of_rank_eq`, `Matrix.exists_gl_mul_snfMatrix_mul_gl_of_rank_eq`,
  `Matrix.eq_snfMatrix_of_isSNF`.
* Quotient & basis-independence discussion (lines 189–191):
  `Matrix.rowLatticeQuotientAddEquiv`, `ZLattice.Sublattice.invariantFactor`,
  `ZLattice.Sublattice.invariantFactor_eq_of_rowLattice_eq`,
  `ZLattice.Sublattice.quotientAddEquiv_pi_zmod`,
  `ZLattice.Sublattice.unimodularEquiv_iff_invariantFactor_eq`,
  `ZLattice.Sublattice.unimodularEquiv_iff_nonempty_quotientAddEquiv`.
* Definition `\label{def:2.1}` (lines 193–196): `ZLattice.InvFactorClass`,
  `ZLattice.invFactorClassCount`, `ZLattice.intSublatticeCount_eq_sum_snfSet`,
  `ZLattice.sublatticeCount_eq_sum_snfSet`.
* Corollary `\label{cor:2.1}` (lines 199–202): `Matrix.HNFInvFactorSet`,
  `ZLattice.intInvFactorClassCount`, `ZLattice.invFactorClassEquivHNFInvFactorSet`,
  `ZLattice.invFactorClassCount_eq_intInvFactorClassCount`.
* Prime-power classes (lines 204–205): `ZLattice.PrimePowerClass`,
  `ZLattice.primePowerClassCount`, `ZLattice.intPrimePowerClassCount`.
-/

@[expose] public section

namespace Papers.arxiv_2310_12519

open Finset
open scoped _root_.Matrix

namespace Matrix
open _root_.Matrix

/-! ## Minor Determinant GCDs `D_k(M)` and Invariant Factors `d_k(M)` -/

section MinorGcdAt

variable {m n : ℕ}

/-- The greatest common divisor `D_k(M)` of all `k × k` minor determinants of an integer matrix
`M`. Returns `1` at `k = 0` and `0` when `k > m` or `k > n` or all `k × k` minors vanish. -/
noncomputable def minorGcdAt (M : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) : ℕ :=
  Finset.univ.gcd fun p : (Fin k ↪ Fin m) × (Fin k ↪ Fin n) ↦
    (M.submatrix p.1 p.2).det.natAbs

/-- Definitional equation unfolding `Matrix.minorGcdAt`. -/
theorem minorGcdAt_def (M : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) :
    (Matrix.minorGcdAt M) k =
      Finset.univ.gcd fun p : (Fin k ↪ Fin m) × (Fin k ↪ Fin n) ↦
        (M.submatrix p.1 p.2).det.natAbs :=
  rfl

/-- At `k = 0`, the `0 × 0` minor determinant gcd `D₀(M)` equals `1`. -/
@[simp]
theorem minorGcdAt_zero (M : Matrix (Fin m) (Fin n) ℤ) : (Matrix.minorGcdAt M) 0 = 1 := by
  classical
  let p₀ : (Fin 0 ↪ Fin m) × (Fin 0 ↪ Fin n) :=
    (⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, ⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩)
  have huniq : (Finset.univ : Finset ((Fin 0 ↪ Fin m) × (Fin 0 ↪ Fin n))) = {p₀} := by
    ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext a <;> exact Fin.elim0 a
  rw [minorGcdAt_def, huniq, Finset.gcd_singleton, Matrix.det_isEmpty, Int.natAbs_one, normalize_eq]

/-- When `m < k`, there are no `k × k` minors, so `D_k(M) = 0`. -/
theorem minorGcdAt_of_left_lt (M : Matrix (Fin m) (Fin n) ℤ) {k : ℕ} (hk : m < k) :
    (Matrix.minorGcdAt M) k = 0 := by
  classical
  have hEmpty : IsEmpty (Fin k ↪ Fin m) :=
    ⟨fun f ↦ by have := Fintype.card_le_of_injective f f.injective; simp at this; omega⟩
  rw [minorGcdAt_def, Finset.univ_eq_empty, Finset.gcd_empty]

/-- When `n < k`, there are no `k × k` minors, so `D_k(M) = 0`. -/
theorem minorGcdAt_of_right_lt (M : Matrix (Fin m) (Fin n) ℤ) {k : ℕ} (hk : n < k) :
    (Matrix.minorGcdAt M) k = 0 := by
  classical
  have hEmpty : IsEmpty (Fin k ↪ Fin n) :=
    ⟨fun f ↦ by have := Fintype.card_le_of_injective f f.injective; simp at this; omega⟩
  rw [minorGcdAt_def, Finset.univ_eq_empty, Finset.gcd_empty]

/-- For a square `n × n` matrix `M`, `D_n(M)` equals `|det M|`. -/
theorem minorGcdAt_eq_natAbs_det (M : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.minorGcdAt M) n = M.det.natAbs := by
  classical
  have hterm : ∀ p : (Fin n ↪ Fin n) × (Fin n ↪ Fin n),
      (M.submatrix p.1 p.2).det.natAbs = M.det.natAbs := fun ⟨f, g⟩ ↦ by
    let σ₁ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
    let σ₂ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective g (Finite.injective_iff_bijective.mp g.injective)
    have h1 : M.submatrix f g = (M.submatrix id σ₂).submatrix σ₁ id := rfl
    rw [h1, Matrix.det_permute, ← Matrix.det_transpose (M.submatrix id σ₂),
      Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose,
      Int.natAbs_mul, Int.natAbs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₂) with h2 | h2 <;> simp [h1, h2]
  rw [minorGcdAt_def]
  refine Nat.dvd_antisymm ?_ (Finset.dvd_gcd fun p _ ↦ by rw [hterm p])
  have hp : (Function.Embedding.refl (Fin n), Function.Embedding.refl (Fin n)) ∈
      (Finset.univ : Finset ((Fin n ↪ Fin n) × (Fin n ↪ Fin n))) := Finset.mem_univ _
  simpa [hterm] using Finset.gcd_dvd hp

/-- Divisibility characterization of `Matrix.minorGcdAt`. -/
theorem dvd_minorGcdAt_iff (M : Matrix (Fin m) (Fin n) ℤ) {k d : ℕ} :
    d ∣ (Matrix.minorGcdAt M) k ↔
      ∀ (f : Fin k ↪ Fin m) (g : Fin k ↪ Fin n), d ∣ (M.submatrix f g).det.natAbs := by
  classical
  simp only [minorGcdAt_def, Finset.dvd_gcd_iff, Finset.mem_univ, Prod.forall, true_implies]

/-- `M.minorGcdAt k` divides every `k × k` minor determinant (with possibly repeated rows/cols). -/
theorem minorGcdAt_dvd_det_submatrix (M : Matrix (Fin m) (Fin n) ℤ) {k : ℕ}
    (f : Fin k → Fin m) (g : Fin k → Fin n) :
    ((Matrix.minorGcdAt M) k : ℤ) ∣ (M.submatrix f g).det := by
  classical
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · refine Int.natCast_dvd.mpr ?_
      rw [minorGcdAt_def]
      exact Finset.gcd_dvd (Finset.mem_univ ((⟨f, hf⟩ : Fin k ↪ Fin m), (⟨g, hg⟩ : Fin k ↪ Fin n)))
    · obtain ⟨j₁, j₂, hgeq, hne⟩ := Function.not_injective_iff.mp hg
      rw [Matrix.det_zero_of_column_eq hne (fun i ↦ by simp [hgeq])]
      exact dvd_zero _
  · obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
    rw [Matrix.det_zero_of_row_eq hne (by ext j; simp [hfeq])]
    exact dvd_zero _

/-- `Matrix.minorGcdAt` equals the gcd over all `(Fin k → Fin m) × (Fin k → Fin n)`. -/
theorem minorGcdAt_eq_gcd_fun (M : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) :
    (Matrix.minorGcdAt M) k =
      Finset.univ.gcd fun p : (Fin k → Fin m) × (Fin k → Fin n) ↦
        (M.submatrix p.1 p.2).det.natAbs := by
  classical
  refine Nat.dvd_antisymm
    (Finset.dvd_gcd fun p _ ↦ Int.natCast_dvd.mp
      ((Matrix.minorGcdAt_dvd_det_submatrix M) p.1 p.2)) ?_
  rw [dvd_minorGcdAt_iff]
  exact fun f g ↦ Finset.gcd_dvd (Finset.mem_univ ((f : Fin k → Fin m), (g : Fin k → Fin n)))

/-- `Matrix.minorGcdAt` equals the gcd over `k × k` submatrices with nonzero determinant. -/
theorem minorGcdAt_eq_gcd_det_ne_zero (M : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) :
    (Matrix.minorGcdAt M) k =
      (Finset.univ.filter fun p : (Fin k ↪ Fin m) × (Fin k ↪ Fin n) ↦
        (M.submatrix p.1 p.2).det ≠ 0).gcd fun p ↦ (M.submatrix p.1 p.2).det.natAbs := by
  classical
  refine Nat.dvd_antisymm ?_ ?_
  · refine Finset.dvd_gcd fun p _ ↦ ?_
    rw [minorGcdAt_def]
    exact Finset.gcd_dvd (Finset.mem_univ p)
  · rw [dvd_minorGcdAt_iff]
    intro f g
    by_cases h0 : (M.submatrix f g).det = 0
    · simp [h0]
    · exact Finset.gcd_dvd (Finset.mem_filter.mpr ⟨Finset.mem_univ (f, g), h0⟩)

/-- A square integer matrix has nonzero determinant if and only if it has full rank. -/
theorem det_ne_zero_iff_rank_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) :
    M.det ≠ 0 ↔ M.rank = k := by
  rw [← Matrix.rank_map_intCast_eq (R := ℚ) M]
  let Mq : Matrix (Fin k) (Fin k) ℚ := M.map (Int.cast : ℤ → ℚ)
  have hdet : Mq.det ≠ 0 ↔ M.det ≠ 0 := by
    change (M.map (Int.castRingHom ℚ)).det ≠ 0 ↔ M.det ≠ 0
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom, Int.cast_ne_zero]
  rw [← hdet]
  refine ⟨fun h ↦ by simpa [Fintype.card_fin] using Mq.rank_of_det_ne_zero h, fun hrank h0 ↦ ?_⟩
  have hnotinj : ¬ Function.Injective Mq.mulVec := fun hinj ↦
    ((Matrix.isUnit_iff_isUnit_det Mq).mp
      ((Matrix.linearIndependent_col_iff_isUnit (A := Mq)).mp
        (Matrix.mulVec_injective_iff.mp hinj))).ne_zero h0
  rw [← coe_mulVecLin, injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨v, hv0, hvne⟩ := hnotinj
  have hker : 0 < Module.finrank ℚ (LinearMap.ker Mq.mulVecLin) :=
    Module.finrank_pos_iff.mpr ⟨⟨⟨v, hv0⟩, 0, fun h ↦ hvne (congrArg Subtype.val h)⟩⟩
  have hsum := Mq.mulVecLin.finrank_range_add_finrank_ker
  have hrank' : Module.finrank ℚ (LinearMap.range Mq.mulVecLin) = k := by
    simpa [Matrix.rank] using hrank
  rw [hrank', Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
  omega

/-- `Matrix.minorGcdAt` equals the gcd over rank-`k` `k × k` submatrices of `M`. -/
theorem minorGcdAt_eq_gcd_rank (M : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) :
    (Matrix.minorGcdAt M) k =
      (Finset.univ.filter fun p : (Fin k ↪ Fin m) × (Fin k ↪ Fin n) ↦
        (M.submatrix p.1 p.2).rank = k).gcd fun p ↦ (M.submatrix p.1 p.2).det.natAbs := by
  rw [minorGcdAt_eq_gcd_det_ne_zero]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, det_ne_zero_iff_rank_eq]

private lemma minorGcdAt_dvd_mul_mul {l m n o : ℕ} (P : Matrix (Fin l) (Fin m) ℤ)
    (M : Matrix (Fin m) (Fin n) ℤ) (Q : Matrix (Fin n) (Fin o) ℤ) (k : ℕ) :
    (Matrix.minorGcdAt M) k ∣ (Matrix.minorGcdAt (P * M * Q)) k := by
  rw [dvd_minorGcdAt_iff]
  exact fun f g ↦ Int.natCast_dvd.mp
    (Matrix.dvd_det_submatrix_mul_mul (fun f' g' ↦
      (Matrix.minorGcdAt_dvd_det_submatrix M) f' g') P Q f g)

/-- Left multiplication by a unimodular matrix preserves `Matrix.minorGcdAt`. -/
@[simp]
theorem minorGcdAt_gl_mul (U : GL (Fin m) ℤ) (M : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) :
    (Matrix.minorGcdAt ((U : Matrix (Fin m) (Fin m) ℤ) * M)) k = (Matrix.minorGcdAt M) k := by
  refine Nat.dvd_antisymm ?_ ?_
  · have h := minorGcdAt_dvd_mul_mul (↑U⁻¹ : Matrix (Fin m) (Fin m) ℤ)
      ((U : Matrix (Fin m) (Fin m) ℤ) * M) (1 : Matrix (Fin n) (Fin n) ℤ) k
    simpa [Matrix.mul_assoc] using h
  · have h := minorGcdAt_dvd_mul_mul (U : Matrix (Fin m) (Fin m) ℤ) M
      (1 : Matrix (Fin n) (Fin n) ℤ) k
    simpa using h

/-- Right multiplication by a unimodular matrix preserves `Matrix.minorGcdAt`. -/
@[simp]
theorem minorGcdAt_mul_gl (M : Matrix (Fin m) (Fin n) ℤ) (V : GL (Fin n) ℤ) (k : ℕ) :
    (Matrix.minorGcdAt (M * (V : Matrix (Fin n) (Fin n) ℤ))) k = (Matrix.minorGcdAt M) k := by
  refine Nat.dvd_antisymm ?_ ?_
  · have h := minorGcdAt_dvd_mul_mul (1 : Matrix (Fin m) (Fin m) ℤ)
      (M * (V : Matrix (Fin n) (Fin n) ℤ)) (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) k
    simpa [Matrix.mul_assoc] using h
  · have h := minorGcdAt_dvd_mul_mul (1 : Matrix (Fin m) (Fin m) ℤ) M
      (V : Matrix (Fin n) (Fin n) ℤ) k
    simpa using h

/-- Two-sided multiplication by unimodular matrices preserves `Matrix.minorGcdAt`. -/
theorem minorGcdAt_gl_mul_gl (U : GL (Fin m) ℤ) (M : Matrix (Fin m) (Fin n) ℤ)
    (V : GL (Fin n) ℤ) (k : ℕ) :
    (Matrix.minorGcdAt ((U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ))) k =
      (Matrix.minorGcdAt M) k := by
  rw [minorGcdAt_mul_gl, minorGcdAt_gl_mul]

/-- Successive divisibility `D_k(M) ∣ D_{k+1}(M)` of minor determinant gcds. -/
theorem minorGcdAt_dvd_succ (M : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) :
    (Matrix.minorGcdAt M) k ∣ (Matrix.minorGcdAt M) (k + 1) := by
  rw [dvd_minorGcdAt_iff]
  intro f g
  refine Int.natCast_dvd.mp ?_
  rw [Matrix.det_succ_row_zero]
  refine Finset.dvd_sum fun j _ ↦ ?_
  have hsub : (M.submatrix f g).submatrix Fin.succ j.succAbove =
      M.submatrix (f ∘ Fin.succ) (g ∘ j.succAbove) := rfl
  rw [hsub]
  exact dvd_mul_of_dvd_right ((Matrix.minorGcdAt_dvd_det_submatrix M) (f ∘ Fin.succ)
    (g ∘ j.succAbove)) _

/-- Monotonicity of minor determinant gcds under divisibility: `k ≤ l → D_k(M) ∣ D_l(M)`. -/
theorem minorGcdAt_dvd_of_le (M : Matrix (Fin m) (Fin n) ℤ) {k l : ℕ} (hkl : k ≤ l) :
    (Matrix.minorGcdAt M) k ∣ (Matrix.minorGcdAt M) l := by
  induction hkl with
  | refl => exact dvd_rfl
  | step _ ih => exact dvd_trans ih ((Matrix.minorGcdAt_dvd_succ M) _)

/-- For a nonsingular `n × n` integer matrix `M` and `k ≤ n`, `0 < D_k(M)`. -/
theorem minorGcdAt_pos_of_det_ne_zero {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0)
    {k : ℕ} (hk : k ≤ n) : 0 < (Matrix.minorGcdAt M) k :=
  Nat.pos_of_dvd_of_pos ((Matrix.minorGcdAt_dvd_of_le M) hk)
    (by rw [minorGcdAt_eq_natAbs_det]; exact Int.natAbs_pos.mpr hM)

end MinorGcdAt

section InvariantFactor

variable {m n : ℕ}

/-- The `i`-th invariant factor `d_i(M) = D_{i+1}(M) / D_i(M)` of an integer matrix `M`
(0-indexed). -/
noncomputable def invariantFactor (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) : ℕ :=
  (Matrix.minorGcdAt M) (i + 1) / (Matrix.minorGcdAt M) i

/-- Definitional equation unfolding `Matrix.invariantFactor`. -/
theorem invariantFactor_def (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    (Matrix.invariantFactor M) i = (Matrix.minorGcdAt M) (i + 1) / (Matrix.minorGcdAt M) i :=
  rfl

/-- The zeroth invariant factor `d₀(M)` equals `D₁(M)`. -/
@[simp]
theorem invariantFactor_zero (M : Matrix (Fin m) (Fin n) ℤ) :
    (Matrix.invariantFactor M) 0 = (Matrix.minorGcdAt M) 1 := by
  simp [invariantFactor_def]

/-- The product of the first `k` invariant factors of a nonsingular `n × n` matrix equals
`D_k(M)`. -/
theorem prod_invariantFactor_eq_minorGcdAt {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0)
    {k : ℕ} (hk : k ≤ n) :
    ∏ j : Fin k, (Matrix.invariantFactor M) j = (Matrix.minorGcdAt M) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < (Matrix.minorGcdAt M) k :=
      Matrix.minorGcdAt_pos_of_det_ne_zero hM (Nat.le_of_succ_le hk)
    rw [Fin.prod_univ_castSucc]
    simp_rw [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hk), invariantFactor_def]
    exact Nat.mul_div_cancel' ((Matrix.minorGcdAt_dvd_succ M) k)

/-- For a nonsingular `n × n` integer matrix `M`, `∏ i, d_i(M) = |det M|`. -/
theorem prod_invariantFactor_eq_natAbs_det {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) :
    ∏ j : Fin n, (Matrix.invariantFactor M) j = M.det.natAbs := by
  rw [prod_invariantFactor_eq_minorGcdAt hM le_rfl, minorGcdAt_eq_natAbs_det]

/-- Every invariant factor of a nonsingular `n × n` matrix at `i < n` is strictly positive. -/
theorem invariantFactor_pos {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) {i : ℕ}
    (hi : i < n) : 0 < (Matrix.invariantFactor M) i := by
  rw [invariantFactor_def]
  exact Nat.div_pos
    (Nat.le_of_dvd (Matrix.minorGcdAt_pos_of_det_ne_zero hM hi)
      ((Matrix.minorGcdAt_dvd_succ M) i))
    (Matrix.minorGcdAt_pos_of_det_ne_zero hM hi.le)

/-- Left multiplication by a unimodular matrix preserves `Matrix.invariantFactor`. -/
@[simp]
theorem invariantFactor_gl_mul (U : GL (Fin m) ℤ) (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    (Matrix.invariantFactor ((U : Matrix (Fin m) (Fin
      m) ℤ) * M)) i = (Matrix.invariantFactor M) i := by
  simp [invariantFactor_def]

/-- Right multiplication by a unimodular matrix preserves `Matrix.invariantFactor`. -/
@[simp]
theorem invariantFactor_mul_gl (M : Matrix (Fin m) (Fin n) ℤ) (V : GL (Fin n) ℤ) (i : ℕ) :
    (Matrix.invariantFactor (M * (V : Matrix (Fin n) (Fin
      n) ℤ))) i = (Matrix.invariantFactor M) i := by
  simp [invariantFactor_def]

/-- Two-sided multiplication by unimodular matrices preserves `Matrix.invariantFactor`. -/
theorem invariantFactor_gl_mul_gl (U : GL (Fin m) ℤ) (M : Matrix (Fin m) (Fin n) ℤ)
    (V : GL (Fin n) ℤ) (i : ℕ) :
    (Matrix.invariantFactor ((U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin n) (Fin
      n) ℤ))) i =
      (Matrix.invariantFactor M) i := by
  simp [invariantFactor_def]

private lemma minorGcdAt_eq_prod_of_mul_mul_eq_diagonal {M : Matrix (Fin n) (Fin n) ℤ}
    {L R : GL (Fin n) ℤ} {d : Fin n → ℤ} (hd_pos : ∀ i, 0 ≤ d i)
    (hd_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j)
    (h : (L : Matrix (Fin n) (Fin n) ℤ) * M * (R : Matrix (Fin n) (Fin n) ℤ) = diagonal d)
    {k : ℕ} (hk : k ≤ n) :
    (Matrix.minorGcdAt M) k = ∏ j : Fin k, (d (Fin.castLE hk j)).natAbs := by
  have hprod_eq : ((∏ j : Fin k, (d (Fin.castLE hk j)).natAbs : ℕ) : ℤ) =
      ∏ j : Fin k, d (Fin.castLE hk j) := by
    push_cast
    exact Finset.prod_congr rfl fun j _ ↦ abs_of_nonneg (hd_pos _)
  have hnat_eq : (∏ j : Fin k, d (Fin.castLE hk j)).natAbs =
      ∏ j : Fin k, (d (Fin.castLE hk j)).natAbs :=
    Int.natCast_inj.mp (by
      rw [hprod_eq, Int.natCast_natAbs,
        abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ hd_pos _)])
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← hnat_eq]
    exact Int.natCast_dvd.mp
      (Matrix.dvd_prod_of_mul_mul_eq_diagonal h hk fun f g ↦
        (Matrix.minorGcdAt_dvd_det_submatrix M) f g)
  · rw [dvd_minorGcdAt_iff]
    intro f g
    refine Int.natCast_dvd.mp ?_
    rw [hprod_eq]
    exact Matrix.prod_dvd_det_submatrix_of_mul_mul_eq_diagonal
      (isUnits_det_units L) (isUnits_det_units R) hd_dvd h hk f g

/-- If `L * M * R = diagonal d` with `d` positive and forming a divisibility chain, then
`M.invariantFactor i` equals `d i` for every `i : Fin n`. -/
theorem invariantFactor_diagonal_of_snf {M : Matrix (Fin n) (Fin n) ℤ}
    {L R : GL (Fin n) ℤ} {d : Fin n → ℤ} (hd_pos : ∀ i, 0 < d i)
    (hd_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j)
    (h : (L : Matrix (Fin n) (Fin n) ℤ) * M * (R : Matrix (Fin n) (Fin n) ℤ) = diagonal d)
    (i : Fin n) :
    ((Matrix.invariantFactor M) i : ℤ) = d i := by
  have h1 := minorGcdAt_eq_prod_of_mul_mul_eq_diagonal (fun j ↦ (hd_pos j).le) hd_dvd h i.isLt
  have h0 := minorGcdAt_eq_prod_of_mul_mul_eq_diagonal (fun j ↦ (hd_pos j).le) hd_dvd h i.isLt.le
  rw [Fin.prod_univ_castSucc] at h1
  have hprod_pos : 0 < ∏ j : Fin i.val, (d (Fin.castLE i.isLt.le j)).natAbs :=
    Finset.prod_pos fun j _ ↦ Int.natAbs_pos.mpr (hd_pos _).ne'
  have hsplit : (Matrix.minorGcdAt M) (i.val + 1) = (Matrix.minorGcdAt M) i.val * (d i).natAbs := by
    rw [h1, h0]; congr 1
  rw [invariantFactor_def, hsplit, Nat.mul_div_cancel_left _ (h0 ▸ hprod_pos)]
  exact Int.natAbs_of_nonneg (hd_pos i).le

/-- Successive divisibility `d_i(M) ∣ d_{i+1}(M)` for a nonsingular square integer matrix. -/
theorem invariantFactor_dvd_succ {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) {i : ℕ}
    (hi : i + 1 < n) : (Matrix.invariantFactor M) i ∣ (Matrix.invariantFactor M) (i + 1) := by
  obtain ⟨L, R, d, hd_pos, hd_dvd, hLR⟩ := exists_smith_normal_form_of_det_ne_zero M hM
  refine Int.ofNat_dvd.mp ?_
  rw [invariantFactor_diagonal_of_snf hd_pos hd_dvd hLR ⟨i, by omega⟩,
    invariantFactor_diagonal_of_snf hd_pos hd_dvd hLR ⟨i + 1, hi⟩]
  exact hd_dvd (show (⟨i, by omega⟩ : Fin n) ≤ ⟨i + 1, hi⟩ from Nat.le_succ i)

end InvariantFactor

/-! ## Theorem 2.3: Smith Normal Form Matrix and Uniqueness -/

section SNFMatrix

variable {n : ℕ}

/-- The canonical Smith normal form diagonal matrix `diag(d₀(M), …, d_{n-1}(M))` of a square
integer matrix `M`. -/
noncomputable def snfMatrix (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal fun i : Fin n ↦ ((Matrix.invariantFactor M) i : ℤ)

/-- Definitional equation unfolding `Matrix.snfMatrix`. -/
theorem snfMatrix_def (M : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.snfMatrix M) = Matrix.diagonal fun i : Fin n ↦ ((Matrix.invariantFactor M) i : ℤ) :=
  rfl

/-- Diagonal entries of `M.snfMatrix`. -/
@[simp]
theorem snfMatrix_diag (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    (Matrix.snfMatrix M) i i = ((Matrix.invariantFactor M) i : ℤ) := by
  simp [snfMatrix_def]

/-- Off-diagonal entries of `M.snfMatrix` vanish. -/
@[simp]
theorem snfMatrix_apply_ne (M : Matrix (Fin n) (Fin n) ℤ) {i j : Fin n} (hij : i ≠ j) :
    (Matrix.snfMatrix M) i j = 0 := by
  simp [snfMatrix_def, diagonal_apply_ne _ hij]

/-- Two-sided unimodular equivalence preserves `Matrix.snfMatrix`. -/
theorem snfMatrix_gl_mul_gl (U : GL (Fin n) ℤ) (M : Matrix (Fin n) (Fin n) ℤ) (V : GL (Fin n) ℤ) :
    (Matrix.snfMatrix ((U : Matrix (Fin n) (Fin n) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ))) =
      (Matrix.snfMatrix M) := by
  simp [snfMatrix_def]

/-- For a nonsingular square integer matrix `M`, `det (M.snfMatrix) = |det M|`. -/
theorem det_snfMatrix {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) :
    (Matrix.snfMatrix M).det = M.det.natAbs := by
  rw [snfMatrix_def, det_diagonal]
  norm_cast
  exact prod_invariantFactor_eq_natAbs_det hM

/-- Every Smith normal form matrix is also in row-style upper Hermite normal form. -/
theorem IsSNF.isRowHNF {S : Matrix (Fin n) (Fin
  n) ℤ} (hS : (Matrix.IsSNF S)) : (Matrix.IsRowHNF S) := by
  rw [isRowHNF_iff]
  refine ⟨fun i j hij ↦ hS.off_diag_zero (fun h ↦ by
      subst h; exact lt_irrefl _ (OrderDual.toDual_lt_toDual.mp hij)),
    (Matrix.IsSNF.diag_pos hS), fun i j hij ↦ by rw [hS.off_diag_zero hij.ne],
    fun i j hij ↦ by rw [hS.off_diag_zero hij.ne]; exact (Matrix.IsSNF.diag_pos hS) j⟩

/-- A matrix in Smith normal form has invariant factors equal to its diagonal entries. -/
theorem IsSNF.invariantFactor_eq {S : Matrix (Fin n) (Fin n) ℤ} (hS : (Matrix.IsSNF S)) (i : Fin
  n) :
    (Matrix.invariantFactor S i : ℤ) = S i i :=
  invariantFactor_diagonal_of_snf (L := 1) (R :=
    1) (Matrix.IsSNF.diag_pos hS) (fun _ _ hij ↦ hS.diag_dvd hij)
    (by simpa using hS.eq_diagonal) i

/-- A matrix in Smith normal form has `ℕ`-valued invariant factors `(S i i).toNat`. -/
theorem IsSNF.invariantFactor_eq_toNat {S : Matrix (Fin n) (Fin
  n) ℤ} (hS : (Matrix.IsSNF S)) (i : Fin n) :
    Matrix.invariantFactor S i = (S i i).toNat := by
  have h := hS.invariantFactor_eq i; have hpos := (Matrix.IsSNF.diag_pos hS) i; omega

/-- For `S.IsSNF`, `S.snfMatrix = S`. -/
theorem IsSNF.snfMatrix_eq {S : Matrix (Fin n) (Fin
  n) ℤ} (hS : (Matrix.IsSNF S)) : (Matrix.snfMatrix S) = S := by
  rw [snfMatrix_def]; conv_rhs => rw [hS.eq_diagonal]
  congr 1; ext i; exact hS.invariantFactor_eq i

/-- **Theorem 2.3** (determinant form): `M.snfMatrix` is in Smith normal form when `det M ≠ 0`. -/
theorem isSNF_snfMatrix_of_det_ne_zero {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) :
    (Matrix.IsSNF (Matrix.snfMatrix M)) := by
  rw [snfMatrix_def, isSNF_diagonal_iff]
  refine ⟨fun i ↦ Nat.cast_pos.mpr (invariantFactor_pos hM i.isLt), fun i j hij ↦ ?_⟩
  refine Int.ofNat_dvd.mpr ?_
  suffices h : ∀ (t : ℕ) (ht : i.1 + t < n),
      (Matrix.invariantFactor M) i.1 ∣ (Matrix.invariantFactor M) (i.1 + t) by
    simpa [Nat.add_sub_cancel' (Fin.val_le_of_le hij)] using h (j.1 - i.1) (by omega)
  intro t
  induction t with
  | zero => intro _; exact dvd_rfl
  | succ t ih => exact fun ht ↦ dvd_trans (ih (by omega)) (invariantFactor_dvd_succ hM ht)

/-- **Theorem 2.3** (rank form): `M.snfMatrix` is in Smith normal form when `M.rank = n`. -/
theorem isSNF_snfMatrix_of_rank_eq {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.rank = n) :
    (Matrix.IsSNF (Matrix.snfMatrix M)) :=
  isSNF_snfMatrix_of_det_ne_zero ((det_ne_zero_iff_rank_eq M).mpr hM)

/-- The invariant factors of `M.snfMatrix` equal those of `M` when `det M ≠ 0`. -/
theorem invariantFactor_snfMatrix {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) (i : Fin n) :
    (Matrix.invariantFactor (Matrix.snfMatrix M)) i = (Matrix.invariantFactor M) i := by
  have h := (isSNF_snfMatrix_of_det_ne_zero hM).invariantFactor_eq i
  rw [snfMatrix_diag] at h
  exact Int.ofNat.inj h

/-- **Theorem 2.3** (left-right reduction): for `M` with `det M ≠ 0`, there exist `U, V ∈ GL_n(ℤ)`
such that `U * M * V = M.snfMatrix`. -/
theorem exists_gl_mul_eq_snfMatrix {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) :
    ∃ U V : GL (Fin n) ℤ,
      (U : Matrix (Fin n) (Fin n) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ) = (Matrix.snfMatrix M) :=
        by
  obtain ⟨L, R, d, hd_pos, hd_dvd, hLR⟩ := exists_smith_normal_form_of_det_ne_zero M hM
  have hd_eq : d = fun i : Fin n ↦ ((Matrix.invariantFactor M) i : ℤ) :=
    funext fun i ↦ (invariantFactor_diagonal_of_snf hd_pos hd_dvd hLR i).symm
  exact ⟨L, R, by rwa [hd_eq] at hLR⟩

/-- **Theorem 2.3** (rank-form left-right reduction): for `M` with `M.rank = n`, there exist
`U, V ∈ GL_n(ℤ)` such that `U * M * V = M.snfMatrix`. -/
theorem exists_gl_mul_eq_snfMatrix_of_rank_eq {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.rank = n) :
    ∃ U V : GL (Fin n) ℤ,
      (U : Matrix (Fin n) (Fin n) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ) = (Matrix.snfMatrix M) :=
  exists_gl_mul_eq_snfMatrix ((det_ne_zero_iff_rank_eq M).mpr hM)

/-- **Theorem 2.3** (determinant form): for `M` with `det M ≠ 0`, there exist `U, V ∈ GL_n(ℤ)`
such that `M = U * M.snfMatrix * V`. -/
theorem exists_gl_mul_snfMatrix_mul_gl_of_det_ne_zero {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M.det ≠ 0) :
    ∃ U V : GL (Fin n) ℤ,
      M = (U : Matrix (Fin n) (Fin n) ℤ) * (Matrix.snfMatrix M) * (V : Matrix (Fin n) (Fin n) ℤ) :=
        by
  obtain ⟨L, R, hLR⟩ := exists_gl_mul_eq_snfMatrix hM
  refine ⟨L⁻¹, R⁻¹, ?_⟩
  rw [← hLR, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

/-- **Theorem 2.3** (rank form): for `M` with `M.rank = n`, there exist `U, V ∈ GL_n(ℤ)` such
that `M = U * M.snfMatrix * V`. -/
theorem exists_gl_mul_snfMatrix_mul_gl_of_rank_eq {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M.rank = n) :
    ∃ U V : GL (Fin n) ℤ,
      M = (U : Matrix (Fin n) (Fin n) ℤ) * (Matrix.snfMatrix M) * (V : Matrix (Fin n) (Fin n) ℤ) :=
  exists_gl_mul_snfMatrix_mul_gl_of_det_ne_zero ((det_ne_zero_iff_rank_eq M).mpr hM)

/-- **Uniqueness of the Smith normal form**: any `S.IsSNF` in the two-sided `GL_n(ℤ)`-orbit of `M`
equals `M.snfMatrix`. -/
theorem eq_snfMatrix_of_isSNF {M S : Matrix (Fin n) (Fin n) ℤ} (hS : (Matrix.IsSNF S))
    (U V : GL (Fin n) ℤ)
    (h : (U : Matrix (Fin n) (Fin n) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ) = S) :
    S = (Matrix.snfMatrix M) := by
  have hM : M.det ≠ 0 := fun h0 ↦
    (Matrix.IsSNF.det_ne_zero hS) (by rw [← h, det_mul, det_mul, h0, mul_zero, zero_mul])
  obtain ⟨U', V', h'⟩ := exists_gl_mul_eq_snfMatrix hM
  have hcomb : ((U' * U⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *
        diagonal (fun i ↦ S i i) *
        ((V⁻¹ * V' : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
      diagonal (fun i : Fin n ↦ ((Matrix.invariantFactor M) i : ℤ)) := by
    rw [← hS.eq_diagonal, ← h, ← snfMatrix_def, ← h', Units.val_mul, Units.val_mul]
    calc (U' : Matrix (Fin n) (Fin n) ℤ) * (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) *
          ((U : Matrix (Fin n) (Fin n) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ)) *
          ((↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) * (V' : Matrix (Fin n) (Fin n) ℤ))
        = (U' : Matrix (Fin n) (Fin n) ℤ) *
            ((↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) * (U : Matrix (Fin n) (Fin n) ℤ)) *
            M * ((V : Matrix (Fin n) (Fin n) ℤ) * (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ)) *
            (V' : Matrix (Fin n) (Fin n) ℤ) := by simp only [Matrix.mul_assoc]
      _ = (U' : Matrix (Fin n) (Fin n) ℤ) * M * (V' : Matrix (Fin n) (Fin n) ℤ) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
              ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  have hsnf := isSNF_snfMatrix_of_det_ne_zero hM
  have hdiag := smith_normal_form_unique (fun i ↦ ((Matrix.IsSNF.diag_pos hS) i).le)
    (fun i ↦ Nat.cast_nonneg _) (fun _ _ hij ↦ hS.diag_dvd hij)
    (fun _ _ hij ↦ by simpa [snfMatrix_def] using hsnf.diag_dvd hij)
    (U' * U⁻¹) (V⁻¹ * V') hcomb
  rw [hS.eq_diagonal, hdiag, ← snfMatrix_def]

end SNFMatrix

/-! ## Matrix Cokernel Isomorphism -/

section Cokernel

variable {n : ℕ}

/-- Explicit additive isomorphism `(Fin n → ℤ) ⧸ (diagonal d).rowLattice ≃+ ∀ i, ZMod (d i)`. -/
noncomputable def diagonalRowLatticeQuotientAddEquiv (d : Fin n → ℕ) :
    ((Fin n → ℤ) ⧸ (Matrix.rowLattice (Matrix.diagonal fun i : Fin n ↦ (d i : ℤ)))) ≃+
      (∀ i : Fin n, ZMod (d i)) := by
  let D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal fun i : Fin n ↦ (d i : ℤ)
  let φ : (Fin n → ℤ) →ₗ[ℤ] (∀ i : Fin n, ZMod (d i)) :=
    { toFun := fun v i ↦ (v i : ZMod (d i))
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun c v ↦ by ext i; simp [zsmul_eq_mul] }
  have hsurj : Function.Surjective φ := fun f ↦ by
    classical
    exact ⟨fun i ↦ (ZMod.intCast_surjective (f i)).choose,
      funext fun i ↦ (ZMod.intCast_surjective (f i)).choose_spec⟩
  have hker : LinearMap.ker φ = (Matrix.rowLattice D) := by
    ext v
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, mem_rowLattice_iff,
      LinearMap.coe_mk, AddHom.coe_mk, φ, D, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨fun hv ↦ ⟨fun i ↦ v i / (d i : ℤ), fun i ↦ by
        simp [vecMul_diagonal, Int.ediv_mul_cancel (hv i)]⟩,
      fun ⟨c, hc⟩ i ↦ by rw [← hc i, vecMul_diagonal]; exact dvd_mul_left _ _⟩
  exact ((Submodule.quotEquivOfEq (LinearMap.ker φ) (Matrix.rowLattice D) hker).symm.trans
    (LinearMap.quotKerEquivOfSurjective φ hsurj)).toAddEquiv

/-- Explicit additive group isomorphism between the cokernel `(Fin n → ℤ) ⧸ M.rowLattice` and
`∏ i, ZMod (M.invariantFactor i)` for any nonsingular square integer matrix `M`. -/
noncomputable def rowLatticeQuotientAddEquiv (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.det ≠ 0) :
    ((Fin n → ℤ) ⧸ (Matrix.rowLattice M)) ≃+ (∀ i : Fin n, ZMod ((Matrix.invariantFactor M) i)) :=
  let U := (exists_gl_mul_eq_snfMatrix hM).choose
  let V := (exists_gl_mul_eq_snfMatrix hM).choose_spec.choose
  have hUV : (U : Matrix (Fin n) (Fin n) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ) =
      (Matrix.snfMatrix M) :=
    (exists_gl_mul_eq_snfMatrix hM).choose_spec.choose_spec
  let eV : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
    LinearEquiv.ofLinearMap ((V : Matrix (Fin n) (Fin n) ℤ)ᵀ).mulVecLin
      ((↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ)ᵀ).mulVecLin
      (by
        ext v i
        simp only [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, ← transpose_mul,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one, one_mulVec,
          LinearMap.id_apply])
      (by
        ext v i
        simp only [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, ← transpose_mul,
          ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one, one_mulVec,
          LinearMap.id_apply])
  have hmap : (Matrix.rowLattice M).map (eV : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) =
      (Matrix.rowLattice (Matrix.snfMatrix M)) := by
    have h1 := (rowLattice_mul_gl_eq_map M V).symm
    have h2 := (rowLattice_gl_mul U (M * (V : Matrix (Fin n) (Fin n) ℤ))).symm
    change (Matrix.rowLattice M).map ((V : Matrix (Fin n) (Fin n) ℤ)ᵀ).mulVecLin
      = (Matrix.rowLattice (Matrix.snfMatrix M))
    rw [h1, h2, ← Matrix.mul_assoc, hUV]
  (Submodule.Quotient.equiv (Matrix.rowLattice M) (Matrix.rowLattice
    (Matrix.snfMatrix M)) eV hmap).toAddEquiv.trans
    (diagonalRowLatticeQuotientAddEquiv (fun i : Fin n ↦ (Matrix.invariantFactor M) i))

end Cokernel

end Matrix

/-! ## Intrinsic Sublattice Invariant Factors and Unimodular Classification -/

namespace ZLattice
open _root_.ZLattice

section SublatticeInvariantFactor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Canonical `Fin (Module.finrank ℝ E)`-indexed `ℤ`-basis of a full lattice `Λ`. -/
noncomputable def canonicalBasis (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : Module.Basis (Fin (Module.finrank ℝ E)) ℤ Λ :=
  let _ := ZLattice.module_free ℝ Λ
  let hrank : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) =
      Fintype.card (Fin (Module.finrank ℝ E)) := by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Λ]
  (Module.Free.chooseBasis ℤ Λ).reindex (Fintype.equivOfCardEq hrank)

/-- Definitional equation unfolding `ZLattice.canonicalBasis`. -/
theorem canonicalBasis_def (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    canonicalBasis Λ =
      (let _ := ZLattice.module_free ℝ Λ
      let hrank : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) =
          Fintype.card (Fin (Module.finrank ℝ E)) := by
        rw [Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Λ]
      (Module.Free.chooseBasis ℤ Λ).reindex (Fintype.equivOfCardEq hrank)) :=
  rfl

variable {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- Intrinsic invariant factors of a sublattice `S` of `Λ`, computed in a `ℤ`-basis of `Λ`.
Independent of the choice of basis and generating matrix by
`ZLattice.Sublattice.invariantFactor_eq_of_rowLattice_eq`. -/
noncomputable def Sublattice.invariantFactor (S : Sublattice Λ)
    (i : Fin (Module.finrank ℝ E)) : ℕ :=
  (Matrix.invariantFactor ((sublatticeEquivHNF (canonicalBasis Λ) S.index ⟨S, rfl⟩).1)) i

/-- Definitional equation unfolding `ZLattice.Sublattice.invariantFactor`. -/
theorem Sublattice.invariantFactor_def (S : Sublattice Λ) (i : Fin (Module.finrank ℝ E)) :
    S.invariantFactor i =
      (Matrix.invariantFactor ((sublatticeEquivHNF (canonicalBasis Λ) S.index ⟨S, rfl⟩).1)) i :=
  rfl

private lemma finiteIndex_of_rowLattice_eq {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    {S : Sublattice Λ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : (Matrix.rowLattice M) =
      (S.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ))) :
    (Matrix.rowLattice M).toAddSubgroup.FiniteIndex := by
  rw [hM]
  have hfin : Finite ((Fin n → ℤ) ⧸
      ((S.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ))).toAddSubgroup) :=
    Finite.of_equiv (Λ ⧸ S.toSubmodule.comap Λ.subtype)
      (Submodule.Quotient.equiv _ _ b.equivFun rfl).toEquiv
  exact @AddSubgroup.finiteIndex_of_finite_quotient _ _ _ hfin

private lemma invariantFactor_eq_of_rowLattice_eq_aux {n₁ n₂ : ℕ}
    (b₁ : Module.Basis (Fin n₁) ℤ Λ) (b₂ : Module.Basis (Fin n₂) ℤ Λ)
    {S : Sublattice Λ} {M₁ : Matrix (Fin n₁) (Fin n₁) ℤ} {M₂ : Matrix (Fin n₂) (Fin n₂) ℤ}
    (hM₁ : (Matrix.rowLattice M₁) =
      (S.toSubmodule.comap Λ.subtype).map (b₁.equivFun : Λ →ₗ[ℤ] (Fin n₁ → ℤ)))
    (hM₂ : (Matrix.rowLattice M₂) =
      (S.toSubmodule.comap Λ.subtype).map (b₂.equivFun : Λ →ₗ[ℤ] (Fin n₂ → ℤ)))
    (i : ℕ) : (Matrix.invariantFactor M₁) i = (Matrix.invariantFactor M₂) i := by
  have hdim : n₁ = n₂ := by
    have h1 : Module.finrank ℤ Λ = n₁ := by
      simpa [Fintype.card_fin] using Module.finrank_eq_card_basis b₁
    have h2 : Module.finrank ℤ Λ = n₂ := by
      simpa [Fintype.card_fin] using Module.finrank_eq_card_basis b₂
    exact h1.symm.trans h2
  subst hdim
  let Ψ : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₁ → ℤ) := b₁.equivFun.symm.trans b₂.equivFun
  let P : Matrix (Fin n₁) (Fin n₁) ℤ :=
    LinearMap.toMatrix (Pi.basisFun ℤ (Fin n₁)) (Pi.basisFun ℤ (Fin n₁)) Ψ.toLinearMap
  let Pinv : Matrix (Fin n₁) (Fin n₁) ℤ :=
    LinearMap.toMatrix (Pi.basisFun ℤ (Fin n₁)) (Pi.basisFun ℤ (Fin n₁)) Ψ.symm.toLinearMap
  have hPP : P * Pinv = 1 := by
    rw [← LinearMap.toMatrix_comp, show Ψ.toLinearMap ∘ₗ Ψ.symm.toLinearMap = LinearMap.id
      from LinearMap.ext fun x ↦ by simp, LinearMap.toMatrix_id]
  have hP'P : Pinv * P = 1 := by
    rw [← LinearMap.toMatrix_comp, show Ψ.symm.toLinearMap ∘ₗ Ψ.toLinearMap = LinearMap.id
      from LinearMap.ext fun x ↦ by simp, LinearMap.toMatrix_id]
  let V : GL (Fin n₁) ℤ :=
    ⟨Pᵀ, Pinvᵀ, by rw [← Matrix.transpose_mul, hP'P, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, hPP, Matrix.transpose_one]⟩
  have hV_lin : (V : Matrix (Fin n₁) (Fin n₁) ℤ)ᵀ.mulVecLin = Ψ.toLinearMap := by
    change P.mulVecLin = _
    rw [← Matrix.toLin'_apply', show P = LinearMap.toMatrix' Ψ.toLinearMap from rfl,
      Matrix.toLin'_toMatrix']
  have hcomp : Ψ.toLinearMap ∘ₗ (b₁.equivFun : Λ →ₗ[ℤ] (Fin n₁ → ℤ)) =
      (b₂.equivFun : Λ →ₗ[ℤ] (Fin n₁ → ℤ)) :=
    LinearMap.ext fun x ↦ by simp [Ψ]
  have hrow_eq : (Matrix.rowLattice (M₁ * (V : Matrix (Fin n₁) (Fin
    n₁) ℤ))) = (Matrix.rowLattice M₂) := by
    rw [Matrix.rowLattice_mul_gl_eq_map, hV_lin, hM₁, ← Submodule.map_comp, hcomp, ← hM₂]
  have hdet₁ := Matrix.det_ne_zero_of_finiteIndex_rowLattice (finiteIndex_of_rowLattice_eq b₁ hM₁)
  have hdet₂ := Matrix.det_ne_zero_of_finiteIndex_rowLattice (finiteIndex_of_rowLattice_eq b₂ hM₂)
  have hVdet : (V : Matrix (Fin n₁) (Fin n₁) ℤ).det ≠ 0 :=
    (Matrix.isUnit_det_of_left_inverse
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])).ne_zero
  obtain ⟨U, hU⟩ := Matrix.exists_gl_mul_eq_of_rowLattice_eq
    (by rw [Matrix.det_mul]; exact mul_ne_zero hdet₁ hVdet) hdet₂ hrow_eq
  rw [← hU, ← Matrix.mul_assoc, Matrix.invariantFactor_gl_mul_gl]

/-- Basis and generating-matrix independence of `ZLattice.Sublattice.invariantFactor`: for any
`ℤ`-basis `b : Module.Basis (Fin n) ℤ Λ` and any matrix `M` whose row lattice equals the
coordinate image of `S` in `b`, `M.invariantFactor i = S.invariantFactor (Fin.cast hdim i)`. -/
theorem Sublattice.invariantFactor_eq_of_rowLattice_eq {n : ℕ}
    (b : Module.Basis (Fin n) ℤ Λ) (hdim : n = Module.finrank ℝ E)
    {S : Sublattice Λ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : (Matrix.rowLattice M) =
      (S.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ)))
    (i : Fin n) :
    (Matrix.invariantFactor M) i = S.invariantFactor (Fin.cast hdim i) := by
  have hH₀ := rowLattice_sublatticeEquivHNF (canonicalBasis Λ) S.index ⟨S, rfl⟩
  exact (invariantFactor_eq_of_rowLattice_eq_aux b (canonicalBasis Λ) hM hH₀ i).trans
    (Sublattice.invariantFactor_def S (Fin.cast hdim i)).symm

/-- Every intrinsic invariant factor of a sublattice `S` is strictly positive. -/
theorem Sublattice.invariantFactor_pos (S : Sublattice Λ) (i : Fin (Module.finrank ℝ E)) :
    0 < S.invariantFactor i := by
  rw [Sublattice.invariantFactor_def]
  exact Matrix.invariantFactor_pos
    (Matrix.IsRowHNF.det_ne_zero ((sublatticeEquivHNF (canonicalBasis Λ) S.index ⟨S,
      rfl⟩).isRowHNF)) i.isLt

/-- Intrinsic invariant factors of a sublattice form a divisibility chain. -/
theorem Sublattice.invariantFactor_dvd (S : Sublattice Λ)
    {i j : Fin (Module.finrank ℝ E)} (hij : i ≤ j) :
    S.invariantFactor i ∣ S.invariantFactor j := by
  let H₀ := sublatticeEquivHNF (canonicalBasis Λ) S.index ⟨S, rfl⟩
  simp only [Sublattice.invariantFactor_def]
  suffices h : ∀ (t : ℕ) (ht : i.1 + t < Module.finrank ℝ E),
      (Matrix.invariantFactor H₀.1) i.1 ∣ (Matrix.invariantFactor H₀.1) (i.1 + t) by
    simpa [Nat.add_sub_cancel' (Fin.val_le_of_le hij)] using h (j.1 - i.1) (by omega)
  intro t
  induction t with
  | zero => intro _; exact dvd_rfl
  | succ t ih =>
    exact fun ht ↦ dvd_trans (ih (by omega))
      (Matrix.invariantFactor_dvd_succ (Matrix.IsRowHNF.det_ne_zero H₀.isRowHNF) ht)

/-- The product of the intrinsic invariant factors of `S` equals its index `[Λ : S]`. -/
theorem Sublattice.prod_invariantFactor_eq_index (S : Sublattice Λ) :
    ∏ i : Fin (Module.finrank ℝ E), S.invariantFactor i = S.index := by
  let H₀ := sublatticeEquivHNF (canonicalBasis Λ) S.index ⟨S, rfl⟩
  have hprod : ∏ i : Fin (Module.finrank ℝ E), S.invariantFactor i = H₀.1.det.natAbs := by
    simp only [Sublattice.invariantFactor_def]
    exact Matrix.prod_invariantFactor_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero H₀.isRowHNF)
  rw [hprod, H₀.det_eq, Int.natAbs_natCast]

/-- The quotient `Λ / S` is additively isomorphic to `∏ i, ZMod (S.invariantFactor i)`. -/
theorem Sublattice.quotientAddEquiv_pi_zmod (S : Sublattice Λ) :
    Nonempty
      ((Λ ⧸ S.toSubmodule.comap Λ.subtype) ≃+
        ∀ i : Fin (Module.finrank ℝ E), ZMod (S.invariantFactor i)) := by
  let b₀ := canonicalBasis Λ
  let H₀ := sublatticeEquivHNF b₀ S.index ⟨S, rfl⟩
  have hrow : (S.toSubmodule.comap Λ.subtype).map
      (b₀.equivFun : Λ →ₗ[ℤ] (Fin (Module.finrank ℝ E) → ℤ)) = (Matrix.rowLattice H₀.1) :=
    (rowLattice_sublatticeEquivHNF b₀ S.index ⟨S, rfl⟩).symm
  exact ⟨(Submodule.Quotient.equiv _ _ b₀.equivFun hrow).toAddEquiv.trans
    (Matrix.rowLatticeQuotientAddEquiv H₀.1 (Matrix.IsRowHNF.det_ne_zero H₀.isRowHNF))⟩

/-- Two sublattices of `Λ` are unimodular equivalent iff their invariant factor tuples agree. -/
theorem Sublattice.unimodularEquiv_iff_invariantFactor_eq {S₁ S₂ : Sublattice Λ} :
    S₁.UnimodularEquiv S₂ ↔ S₁.invariantFactor = S₂.invariantFactor := by
  let b₀ := canonicalBasis Λ
  let H₁ := sublatticeEquivHNF b₀ S₁.index ⟨S₁, rfl⟩
  let H₂ := sublatticeEquivHNF b₀ S₂.index ⟨S₂, rfl⟩
  rw [Sublattice.unimodularEquiv_iff_exists_gl_mul_mul b₀
    (rowLattice_sublatticeEquivHNF b₀ S₁.index ⟨S₁, rfl⟩).symm
    (rowLattice_sublatticeEquivHNF b₀ S₂.index ⟨S₂, rfl⟩).symm]
  constructor
  · rintro ⟨U, V, hUV⟩; ext i
    simp only [Sublattice.invariantFactor_def]
    change (Matrix.invariantFactor H₁.1) i = (Matrix.invariantFactor H₂.1) i
    rw [← hUV, Matrix.invariantFactor_gl_mul_gl]
  · intro heq
    have hsnf : (Matrix.snfMatrix H₁.1) = (Matrix.snfMatrix H₂.1) := by
      rw [Matrix.snfMatrix_def, Matrix.snfMatrix_def]; congr 1; ext i
      have hi := congrFun heq i
      simp only [Sublattice.invariantFactor_def] at hi
      exact congrArg Nat.cast hi
    obtain ⟨U₁, V₁, h₁⟩ :=
      Matrix.exists_gl_mul_eq_snfMatrix (Matrix.IsRowHNF.det_ne_zero H₁.isRowHNF)
    obtain ⟨U₂, V₂, h₂⟩ :=
      Matrix.exists_gl_mul_eq_snfMatrix (Matrix.IsRowHNF.det_ne_zero H₂.isRowHNF)
    refine ⟨U₂⁻¹ * U₁, V₁ * V₂⁻¹, ?_⟩
    simp only [Units.val_mul]
    have hL : ∀ Y : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℤ,
        (↑U₂⁻¹ : Matrix _ _ ℤ) * ((U₂ : Matrix _ _ ℤ) * Y) = Y := fun Y ↦ by
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hR : ∀ X : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℤ,
        X * ((V₂ : Matrix _ _ ℤ) * (↑V₂⁻¹ : Matrix _ _ ℤ)) = X := fun X ↦ by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    calc (↑U₂⁻¹ : Matrix _ _ ℤ) * (U₁ : Matrix _ _ ℤ) * H₁.1 *
          ((V₁ : Matrix _ _ ℤ) * (↑V₂⁻¹ : Matrix _ _ ℤ))
        = (↑U₂⁻¹ : Matrix _ _ ℤ) * ((U₁ : Matrix _ _ ℤ) * H₁.1 * (V₁ : Matrix _ _ ℤ)) *
            (↑V₂⁻¹ : Matrix _ _ ℤ) := by simp only [Matrix.mul_assoc]
      _ = (↑U₂⁻¹ : Matrix _ _ ℤ) * ((U₂ : Matrix _ _ ℤ) * H₂.1 * (V₂ : Matrix _ _ ℤ)) *
            (↑V₂⁻¹ : Matrix _ _ ℤ) := by rw [h₁, hsnf, ← h₂]
      _ = H₂.1 := by simp only [Matrix.mul_assoc]; rw [hR, hL]

private lemma zmod_ringEquivCongr_eq {n : ℕ} {f : Fin n → ℕ} (g : ∀ i, ZMod (f i))
    {a b : Fin n} {m : ℕ} (hab : a = b) (h1 : f a = m) (h2 : m = f b) :
    (ZMod.ringEquivCongr h2) ((ZMod.ringEquivCongr h1) (g a)) = g b := by
  subst hab; subst h1; simp

private lemma invariantFactors_pi_zmod_of_chain {n : ℕ} (f : Fin n → ℕ)
    [∀ i : Fin n, NeZero (f i)] (hf_pos : ∀ i, 0 < f i)
    (hf_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → f i ∣ f j) :
    let r := (Finset.univ.filter fun i : Fin n ↦ f i = 1).card
    ∃ hr : r ≤ n,
      (∀ i : Fin n, f i = 1 ↔ i.1 < r) ∧
      AddCommGroup.invariantFactors (∀ i : Fin n, ZMod (f i)) =
        List.ofFn fun j : Fin (n - r) ↦ f ⟨r + j.1, by omega⟩ := by
  classical
  intro r
  have hr : r ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  have hiff : ∀ i : Fin n, f i = 1 ↔ i.1 < r := by
    have hsub : ∀ i : Fin n, f i = 1 → ∀ j ≤ i, f j = 1 := fun i hi j hji ↦
      Nat.eq_one_of_dvd_one (hi ▸ hf_dvd hji)
    have hcard_lt : ∀ a : ℕ, a ≤ n →
        (Finset.univ.filter fun i : Fin n ↦ i.1 < a).card = a := fun a ha ↦ by
      have himg : (Finset.univ : Finset (Fin a)).map
          ⟨fun j ↦ ⟨j.1, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)⟩ =
          Finset.univ.filter fun i : Fin n ↦ i.1 < a := by
        ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.isLt, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩
      rw [← himg, Finset.card_map, Finset.card_fin]
    have hfilter_eq : (Finset.univ.filter fun i : Fin n ↦ f i = 1) =
        Finset.univ.filter fun i : Fin n ↦ i.1 < r := by
      by_cases hfull : ∀ i : Fin n, f i = 1
      · have hrn : r = n := by
          simp only [r, Finset.filter_true_of_mem (fun i _ ↦ hfull i), Finset.card_fin]
        ext i; simp [hfull i, hrn]
      · push Not at hfull
        let s := Finset.univ.filter fun i : Fin n ↦ f i ≠ 1
        have hs : s.Nonempty := by
          obtain ⟨i, hi⟩ := hfull
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let i₀ : Fin n := s.min' hs
        have hi₀_ne : f i₀ ≠ 1 := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
        have hlt_i₀ : ∀ i : Fin n, f i = 1 ↔ i.1 < i₀.1 := fun i ↦
          ⟨fun hi ↦ by by_contra hge; exact hi₀_ne (hsub i hi i₀ (not_lt.mp hge)),
           fun hlt ↦ by
             by_contra hne
             exact (Fin.lt_def.mp hlt).not_ge
               (Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))⟩
        have hr_eq : r = i₀.1 := by
          have heq : (Finset.univ.filter fun i : Fin n ↦ f i = 1) =
              Finset.univ.filter fun i : Fin n ↦ i.1 < i₀.1 := by ext i; simp [hlt_i₀ i]
          dsimp only [r]; rw [heq, hcard_lt i₀.1 i₀.isLt.le]
        ext i; simp [hlt_i₀ i, hr_eq]
    intro i
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ f j = 1) ↔
        i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r) := by rw [hfilter_eq]
    simpa using hmem
  let L : List ℕ := List.ofFn fun j : Fin (n - r) ↦ f ⟨r + j.1, by omega⟩
  have hlen : L.length = n - r := List.length_ofFn
  have hchain : AddCommGroup.IsInvariantFactorChain L := by
    rw [AddCommGroup.isInvariantFactorChain_iff]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      have hne : f ⟨r + j.1, by omega⟩ ≠ 1 := fun h ↦ by
        have := (hiff ⟨r + j.1, by omega⟩).mp h; dsimp at this; omega
      have hpos := hf_pos ⟨r + j.1, by omega⟩; omega
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [L, List.length_ofFn] at hi
      simp only [L, List.getElem_ofFn]
      exact hf_dvd (show (⟨r + i, by omega⟩ : Fin n) ≤ ⟨r + (i + 1), by omega⟩ from by
        simp [Fin.le_def])
  let eL : (∀ i : Fin n, ZMod (f i)) ≃+ (∀ i : Fin L.length, ZMod L[i]) :=
    { toFun := fun g j ↦
        (ZMod.ringEquivCongr (by simp [L])).toAddEquiv (g ⟨r + j.1, by rw [hlen] at j; omega⟩)
      invFun := fun h i ↦
        if hi : i.1 < r then 0
        else (ZMod.ringEquivCongr (by
          simp only [L, Fin.getElem_fin, List.getElem_ofFn]
          congr 1; ext; dsimp; omega)).toAddEquiv (h ⟨i.1 - r, by rw [hlen]; omega⟩)
      left_inv := fun g ↦ funext fun i ↦ by
        by_cases hi : i.1 < r
        · simp only [hi, ↓reduceDIte]
          have hsub : Subsingleton (ZMod (f i)) := ZMod.subsingleton_iff.mpr ((hiff i).mpr hi)
          exact Subsingleton.elim _ _
        · simp only [hi, ↓reduceDIte]
          exact zmod_ringEquivCongr_eq g (Fin.ext (by dsimp; omega)) _ _
      right_inv := fun h ↦ funext fun j ↦ by
        have hnot : ¬ (r + j.1 < r) := by omega
        simp only [hnot, ↓reduceDIte]
        have hlt : r + j.1 - r < L.length := by simpa only [Nat.add_sub_cancel_left] using j.isLt
        have hj : (⟨r + j.1 - r, hlt⟩ : Fin L.length) = j := by ext; dsimp; omega
        exact zmod_ringEquivCongr_eq h hj _ _
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _ }
  exact ⟨hr, hiff, AddCommGroup.invariantFactors_eq_iff.mpr ⟨hchain, ⟨eL⟩⟩⟩

/-- Two sublattices of `Λ` are unimodular equivalent if and only if their quotients `Λ / S₁` and
`Λ / S₂` are isomorphic as additive groups. -/
theorem Sublattice.unimodularEquiv_iff_nonempty_quotientAddEquiv {S₁ S₂ : Sublattice Λ} :
    S₁.UnimodularEquiv S₂ ↔
      Nonempty ((Λ ⧸ S₁.toSubmodule.comap Λ.subtype) ≃+ (Λ ⧸ S₂.toSubmodule.comap Λ.subtype)) := by
  refine ⟨fun h ↦ h.quotientAddEquiv, fun ⟨e⟩ ↦ ?_⟩
  rw [Sublattice.unimodularEquiv_iff_invariantFactor_eq]
  obtain ⟨e₁⟩ := S₁.quotientAddEquiv_pi_zmod
  obtain ⟨e₂⟩ := S₂.quotientAddEquiv_pi_zmod
  have ePi : (∀ i : Fin (Module.finrank ℝ E), ZMod (S₁.invariantFactor i)) ≃+
      (∀ i : Fin (Module.finrank ℝ E), ZMod (S₂.invariantFactor i)) :=
    e₁.symm.trans (e.trans e₂)
  have hfin₁ : Finite (∀ i : Fin (Module.finrank ℝ E), ZMod (S₁.invariantFactor i)) :=
    @Pi.finite _ _ _ fun i ↦ @Finite.of_fintype _
      (@ZMod.fintype (S₁.invariantFactor i) ⟨(S₁.invariantFactor_pos i).ne'⟩)
  have hfin₂ : Finite (∀ i : Fin (Module.finrank ℝ E), ZMod (S₂.invariantFactor i)) :=
    @Pi.finite _ _ _ fun i ↦ @Finite.of_fintype _
      (@ZMod.fintype (S₂.invariantFactor i) ⟨(S₂.invariantFactor_pos i).ne'⟩)
  have hinv := (@AddCommGroup.nonempty_addEquiv_iff_invariantFactors_eq _ _ _ _ hfin₁ hfin₂).mp
    ⟨ePi⟩
  obtain ⟨hr₁, hiff₁, heq₁⟩ := @invariantFactors_pi_zmod_of_chain _ S₁.invariantFactor
    (fun i ↦ ⟨(S₁.invariantFactor_pos i).ne'⟩)
    S₁.invariantFactor_pos (fun _ _ hij ↦ S₁.invariantFactor_dvd hij)
  obtain ⟨hr₂, hiff₂, heq₂⟩ := @invariantFactors_pi_zmod_of_chain _ S₂.invariantFactor
    (fun i ↦ ⟨(S₂.invariantFactor_pos i).ne'⟩)
    S₂.invariantFactor_pos (fun _ _ hij ↦ S₂.invariantFactor_dvd hij)
  rw [heq₁, heq₂] at hinv
  have hlen := congrArg List.length hinv
  simp only [List.length_ofFn] at hlen
  set r₁ := (Finset.univ.filter fun i : Fin (Module.finrank ℝ E) ↦ S₁.invariantFactor i = 1).card
  set r₂ := (Finset.univ.filter fun i : Fin (Module.finrank ℝ E) ↦ S₂.invariantFactor i = 1).card
  have hr_eq : r₁ = r₂ := by omega
  ext i
  by_cases hi : i.1 < r₁
  · rw [(hiff₁ i).mpr hi, (hiff₂ i).mpr (hr_eq ▸ hi)]
  · have hget := congrArg (fun L : List ℕ ↦ L[i.1 - r₁]?) hinv
    have hlt1 : i.1 - r₁ < Module.finrank ℝ E - r₁ := by omega
    have hlt2 : i.1 - r₁ < Module.finrank ℝ E - r₂ := by omega
    simp only [List.getElem?_ofFn] at hget
    rw [dite_eq_left hlt1, dite_eq_left hlt2] at hget
    have heq_elem := Option.some.inj hget
    have hidx1 : (⟨r₁ + (i.1 - r₁), by omega⟩ : Fin (Module.finrank ℝ E)) = i := by
      ext; dsimp; omega
    have hidx2 : (⟨r₂ + (i.1 - r₁), by omega⟩ : Fin (Module.finrank ℝ E)) = i := by
      ext; dsimp; omega
    rwa [hidx1, hidx2] at heq_elem

end SublatticeInvariantFactor

section SNFClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Bijection between unimodular equivalence classes of index-`m` sublattices of `Λ` and
`Matrix.SNFSet (Module.finrank ℝ E) m`. -/
noncomputable def unimodularQuotientEquivSNF (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (m : ℕ) :
    Quotient (unimodularSetoid Λ m) ≃ Matrix.SNFSet (Module.finrank ℝ E) m where
  toFun := Quotient.lift (β := Matrix.SNFSet (Module.finrank ℝ E) m)
    (fun S : {S : Sublattice Λ // S.index = m} ↦
      ⟨Matrix.diagonal fun i : Fin (Module.finrank ℝ E) ↦ (S.1.invariantFactor i : ℤ),
        (Matrix.isSNF_diagonal_iff _).mpr
          ⟨fun i ↦ Nat.cast_pos.mpr (S.1.invariantFactor_pos i),
           fun _ _ hij ↦ Int.ofNat_dvd.mpr (S.1.invariantFactor_dvd hij)⟩,
        by rw [Matrix.det_diagonal]; norm_cast; exact S.1.prod_invariantFactor_eq_index.trans S.2⟩)
    (fun S₁ S₂ h ↦ Matrix.SNFSet.ext <| by
      change Matrix.diagonal (fun i ↦ (S₁.1.invariantFactor i : ℤ)) =
        Matrix.diagonal (fun i ↦ (S₂.1.invariantFactor i : ℤ))
      congr 1; ext i
      exact congrArg (Nat.cast : ℕ → ℤ)
        (congrFun (Sublattice.unimodularEquiv_iff_invariantFactor_eq.mp h) i))
  invFun T :=
    Quotient.mk (unimodularSetoid Λ m)
      ((sublatticeEquivHNF (canonicalBasis Λ) m).symm ⟨T.1, T.isSNF.isRowHNF, T.det_eq⟩)
  left_inv q := Quotient.inductionOn q fun S ↦ Quotient.sound <| by
    let b₀ := canonicalBasis Λ
    let D : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℤ :=
      Matrix.diagonal fun i ↦ (S.1.invariantFactor i : ℤ)
    have hD_snf : (Matrix.IsSNF D) := (Matrix.isSNF_diagonal_iff _).mpr
      ⟨fun i ↦ Nat.cast_pos.mpr (S.1.invariantFactor_pos i),
       fun _ _ hij ↦ Int.ofNat_dvd.mpr (S.1.invariantFactor_dvd hij)⟩
    have hD_det : D.det = m := by
      rw [Matrix.det_diagonal]; norm_cast; exact S.1.prod_invariantFactor_eq_index.trans S.2
    let H : Matrix.HNFSet (Module.finrank ℝ E) m := ⟨D, hD_snf.isRowHNF, hD_det⟩
    let S' := (sublatticeEquivHNF b₀ m).symm H
    have hrow : (Matrix.rowLattice D) =
        (S'.1.toSubmodule.comap Λ.subtype).map
          (b₀.equivFun : Λ →ₗ[ℤ] (Fin (Module.finrank ℝ E) → ℤ)) := by
      have h := rowLattice_sublatticeEquivHNF b₀ m S'
      rwa [(sublatticeEquivHNF b₀ m).apply_symm_apply H] at h
    change S'.1.UnimodularEquiv S.1
    rw [Sublattice.unimodularEquiv_iff_invariantFactor_eq]
    ext i
    have hinv := Sublattice.invariantFactor_eq_of_rowLattice_eq b₀ rfl hrow i
    change (Matrix.invariantFactor D) i = S'.1.invariantFactor i at hinv
    have hD_inv := hD_snf.invariantFactor_eq i
    have hD_ii : D i i = (S.1.invariantFactor i : ℤ) := by simp [D]
    exact Int.ofNat.inj (hinv ▸ hD_inv.trans hD_ii)
  right_inv T := Matrix.SNFSet.ext <| by
    let b₀ := canonicalBasis Λ
    let H : Matrix.HNFSet (Module.finrank ℝ E) m := ⟨T.1, T.isSNF.isRowHNF, T.det_eq⟩
    let S' := (sublatticeEquivHNF b₀ m).symm H
    have hrow : (Matrix.rowLattice T.1) =
        (S'.1.toSubmodule.comap Λ.subtype).map
          (b₀.equivFun : Λ →ₗ[ℤ] (Fin (Module.finrank ℝ E) → ℤ)) := by
      have h := rowLattice_sublatticeEquivHNF b₀ m S'
      rwa [(sublatticeEquivHNF b₀ m).apply_symm_apply H] at h
    change Matrix.diagonal (fun i ↦ (S'.1.invariantFactor i : ℤ)) = T.1
    conv_rhs => rw [T.isSNF.eq_diagonal]
    congr 1; ext i
    have hinv := Sublattice.invariantFactor_eq_of_rowLattice_eq b₀ rfl hrow i
    change (Matrix.invariantFactor T.1) i = S'.1.invariantFactor i at hinv
    rw [← hinv]
    exact T.isSNF.invariantFactor_eq i

/-- `unimodularClassCount Λ m` equals the number of `n × n` Smith normal form integer matrices
of determinant `m`. -/
theorem unimodularClassCount_eq_card_snfSet (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (m : ℕ) :
    unimodularClassCount Λ m = Fintype.card (Matrix.SNFSet (Module.finrank ℝ E) m) := by
  rw [unimodularClassCount_def, Nat.card_congr (unimodularQuotientEquivSNF Λ m),
    Nat.card_eq_fintype_card]

/-- The number `g_n(m)` of unimodular equivalence classes of index-`m` sublattices of `ℤⁿ`,
counted by `Matrix.SNFSet n m`. -/
noncomputable def intUnimodularClassCount (n m : ℕ) : ℕ :=
  Fintype.card (Matrix.SNFSet n m)

/-- Definitional equation unfolding `ZLattice.intUnimodularClassCount`. -/
theorem intUnimodularClassCount_def (n m : ℕ) :
    intUnimodularClassCount n m = Fintype.card (Matrix.SNFSet n m) :=
  rfl

/-- `unimodularClassCount Λ m` depends only on the lattice dimension `Module.finrank ℝ E`. -/
theorem unimodularClassCount_eq_intUnimodularClassCount (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (m : ℕ) :
    unimodularClassCount Λ m = intUnimodularClassCount (Module.finrank ℝ E) m :=
  unimodularClassCount_eq_card_snfSet Λ m

end SNFClassification

end ZLattice

/-! ## Definition 2.1, Corollary 2.1, `f_n(m)` Class Sum, and Prime-Power Classes -/

namespace Matrix
open _root_.Matrix

/-- The finite set of `n × n` row-style upper HNF matrices with prescribed invariant factors
`d : Fin n → ℕ`. -/
def HNFInvFactorSet (n : ℕ) (d : Fin n → ℕ) : Type :=
  {H : Matrix.HNFSet n (∏ i, d i) // ∀ i : Fin n, (Matrix.invariantFactor H.1) i = d i}

namespace HNFInvFactorSet

/-- Definitional equation unfolding `Matrix.HNFInvFactorSet`. -/
theorem def_eq (n : ℕ) (d : Fin n → ℕ) :
    HNFInvFactorSet n d =
      {H : Matrix.HNFSet n (∏ i, d i) // ∀ i : Fin n, (Matrix.invariantFactor H.1) i = d i} :=
  rfl

@[ext]
theorem ext {n : ℕ} {d : Fin n → ℕ} {H₁ H₂ : HNFInvFactorSet n d} (h : H₁.1 = H₂.1) :
    H₁ = H₂ :=
  Subtype.ext h

/-- Decidable equality for `Matrix.HNFInvFactorSet n d`. -/
instance (n : ℕ) (d : Fin n → ℕ) : DecidableEq (HNFInvFactorSet n d) :=
  inferInstanceAs
    (DecidableEq {H : Matrix.HNFSet n (∏ i, d i) // ∀ i : Fin
      n, (Matrix.invariantFactor H.1) i = d i})

/-- Finiteness of `Matrix.HNFInvFactorSet n d`. -/
noncomputable instance (n : ℕ) (d : Fin n → ℕ) : Fintype (HNFInvFactorSet n d) := by
  classical
  exact inferInstanceAs
    (Fintype {H : Matrix.HNFSet n (∏ i, d i) // ∀ i : Fin n, (Matrix.invariantFactor H.1) i = d i})

/-- Every prescribed invariant factor of an element of `HNFInvFactorSet n d` is positive. -/
theorem pos {n : ℕ} {d : Fin n → ℕ} (H : HNFInvFactorSet n d) (i : Fin n) : 0 < d i := by
  rw [← H.2 i]
  exact Matrix.invariantFactor_pos (Matrix.IsRowHNF.det_ne_zero H.1.isRowHNF) i.isLt

/-- The prescribed invariant factors of an element of `HNFInvFactorSet n d` form a divisibility
chain. -/
theorem dvd {n : ℕ} {d : Fin n → ℕ} (H : HNFInvFactorSet n d) {i j : Fin n} (hij : i ≤ j) :
    d i ∣ d j := by
  rw [← H.2 i, ← H.2 j]
  suffices h : ∀ (t : ℕ) (ht : i.1 + t < n),
      (Matrix.invariantFactor H.1.1) i.1 ∣ (Matrix.invariantFactor H.1.1) (i.1 + t) by
    simpa [Nat.add_sub_cancel' (Fin.val_le_of_le hij)] using h (j.1 - i.1) (by omega)
  intro t
  induction t with
  | zero => intro _; exact dvd_rfl
  | succ t ih =>
    exact fun ht ↦ dvd_trans (ih (by omega))
      (Matrix.invariantFactor_dvd_succ (Matrix.IsRowHNF.det_ne_zero H.1.isRowHNF) ht)

end HNFInvFactorSet

end Matrix

namespace ZLattice
open _root_.ZLattice

section InvFactorClasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The unimodular equivalence class `𝒮(d₀, …, d_{n-1})` of sublattices of `Λ` with prescribed
invariant factors `d`. -/
def InvFactorClass (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (d : Fin (Module.finrank ℝ E) → ℕ) : Type _ :=
  {S : Sublattice Λ // S.invariantFactor = d}

/-- Definitional equation unfolding `ZLattice.InvFactorClass`. -/
theorem InvFactorClass.def_eq (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (d : Fin (Module.finrank ℝ E) → ℕ) :
    InvFactorClass Λ d = {S : Sublattice Λ // S.invariantFactor = d} :=
  rfl

namespace InvFactorClass

variable {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

@[ext]
theorem ext {d : Fin (Module.finrank ℝ E) → ℕ} {S₁ S₂ : InvFactorClass Λ d}
    (h : S₁.1 = S₂.1) : S₁ = S₂ :=
  Subtype.ext h

/-- Decidable equality for `ZLattice.InvFactorClass Λ d`. -/
noncomputable instance (d : Fin (Module.finrank ℝ E) → ℕ) : DecidableEq (InvFactorClass Λ d) := by
  classical
  exact inferInstanceAs (DecidableEq {S : Sublattice Λ // S.invariantFactor = d})

/-- Finiteness of `ZLattice.InvFactorClass Λ d`. -/
noncomputable instance (d : Fin (Module.finrank ℝ E) → ℕ) : Fintype (InvFactorClass Λ d) := by
  have hinj : Function.Injective
      (fun S : InvFactorClass Λ d ↦
        (⟨S.1, S.1.prod_invariantFactor_eq_index.symm.trans (by rw [S.2])⟩ :
          {S : Sublattice Λ // S.index = ∏ i, d i})) :=
    fun _ _ h ↦ InvFactorClass.ext
      (congrArg (fun x : {S : Sublattice Λ // S.index = ∏ i, d i} ↦ x.1) h)
  have : Finite (InvFactorClass Λ d) := Finite.of_injective _ hinj
  exact Fintype.ofFinite (InvFactorClass Λ d)

end InvFactorClass

/-- The cardinality `f(d₀, …, d_{n-1})` of the invariant-factor class `InvFactorClass Λ d`. -/
noncomputable def invFactorClassCount (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (d : Fin (Module.finrank ℝ E) → ℕ) : ℕ :=
  Fintype.card (InvFactorClass Λ d)

/-- Definitional equation unfolding `ZLattice.invFactorClassCount`. -/
theorem invFactorClassCount_def (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (d : Fin (Module.finrank ℝ E) → ℕ) :
    invFactorClassCount Λ d = Fintype.card (InvFactorClass Λ d) :=
  rfl

/-- The number `f(d₀, …, d_{n-1})` of `n × n` row-HNF matrices with invariant factors `d`. -/
noncomputable def intInvFactorClassCount {n : ℕ} (d : Fin n → ℕ) : ℕ :=
  Fintype.card (Matrix.HNFInvFactorSet n d)

/-- Definitional equation unfolding `ZLattice.intInvFactorClassCount`. -/
theorem intInvFactorClassCount_def {n : ℕ} (d : Fin n → ℕ) :
    intInvFactorClassCount d = Fintype.card (Matrix.HNFInvFactorSet n d) :=
  rfl

/-- **Corollary 2.1**: In a `ℤ`-basis `b` of `Λ` of length `Module.finrank ℝ E`,
`InvFactorClass Λ d` is in bijection with `Matrix.HNFInvFactorSet (Module.finrank ℝ E) d`. -/
noncomputable def invFactorClassEquivHNFInvFactorSet {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ Λ)
    (d : Fin (Module.finrank ℝ E) → ℕ) :
    InvFactorClass Λ d ≃ Matrix.HNFInvFactorSet (Module.finrank ℝ E) d where
  toFun S :=
    let H := sublatticeEquivHNF b (∏ i, d i)
      ⟨S.1, S.1.prod_invariantFactor_eq_index.symm.trans (by rw [S.2])⟩
    ⟨H, fun i ↦ by
      have hrow := rowLattice_sublatticeEquivHNF b (∏ i, d i)
        ⟨S.1, S.1.prod_invariantFactor_eq_index.symm.trans (by rw [S.2])⟩
      have hinv := Sublattice.invariantFactor_eq_of_rowLattice_eq b rfl hrow i
      change (Matrix.invariantFactor H.1) i = S.1.invariantFactor i at hinv
      exact hinv.trans (congrFun S.2 i)⟩
  invFun H :=
    let S' := (sublatticeEquivHNF b (∏ i, d i)).symm H.1
    ⟨S'.1, funext fun i ↦ by
      have hrow : (Matrix.rowLattice H.1.1) =
          (S'.1.toSubmodule.comap Λ.subtype).map
            (b.equivFun : Λ →ₗ[ℤ] (Fin (Module.finrank ℝ E) → ℤ)) := by
        have h := rowLattice_sublatticeEquivHNF b (∏ i, d i) S'
        rwa [(sublatticeEquivHNF b (∏ i, d i)).apply_symm_apply H.1] at h
      have hinv := Sublattice.invariantFactor_eq_of_rowLattice_eq b rfl hrow i
      change (Matrix.invariantFactor H.1.1) i = S'.1.invariantFactor i at hinv
      exact hinv.symm.trans (H.2 i)⟩
  left_inv S := InvFactorClass.ext <|
    congrArg (fun x : {S : Sublattice Λ // S.index = ∏ i, d i} ↦ x.1) <|
      (sublatticeEquivHNF b (∏ i, d i)).symm_apply_apply
        ⟨S.1, S.1.prod_invariantFactor_eq_index.symm.trans (by rw [S.2])⟩
  right_inv H := Matrix.HNFInvFactorSet.ext <|
    (sublatticeEquivHNF b (∏ i, d i)).apply_symm_apply H.1

/-- General-basis version of `ZLattice.invFactorClassEquivHNFInvFactorSet` for any
`b : Module.Basis (Fin n) ℤ Λ` and `hn : n = Module.finrank ℝ E`. -/
noncomputable def invFactorClassEquivHNFInvFactorSetOfBasis {Λ : Submodule ℤ E}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    (hn : n = Module.finrank ℝ E) (d : Fin (Module.finrank ℝ E) → ℕ) :
    InvFactorClass Λ d ≃ Matrix.HNFInvFactorSet (Module.finrank ℝ E) d :=
  invFactorClassEquivHNFInvFactorSet (b.reindex (finCongr hn)) d

/-- **Corollary 2.1**: `invFactorClassCount Λ d` equals `intInvFactorClassCount d`. -/
theorem invFactorClassCount_eq_intInvFactorClassCount (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (d : Fin (Module.finrank ℝ E) → ℕ) :
    invFactorClassCount Λ d = intInvFactorClassCount d := by
  rw [invFactorClassCount_def, intInvFactorClassCount_def]
  exact Fintype.card_congr (invFactorClassEquivHNFInvFactorSet (canonicalBasis Λ) d)

private lemma hnfInvFactorSet_heq {n : ℕ} {d₁ d₂ : Fin n → ℕ} (hd : d₁ = d₂)
    (H₁ : Matrix.HNFInvFactorSet n d₁) (H₂ : Matrix.HNFInvFactorSet n d₂)
    (hmat : H₁.1.1 = H₂.1.1) : HEq H₁ H₂ := by
  subst hd
  exact heq_of_eq (Matrix.HNFInvFactorSet.ext (Matrix.HNFSet.ext hmat))

private noncomputable def hnfSetEquivSigmaSNF (n m : ℕ) :
    Matrix.HNFSet n m ≃
      Σ S : Matrix.SNFSet n m, Matrix.HNFInvFactorSet n fun i ↦ (S.1 i i).toNat where
  toFun H :=
    let S : Matrix.SNFSet n m :=
      ⟨(Matrix.snfMatrix H.1),
        Matrix.isSNF_snfMatrix_of_det_ne_zero (Matrix.IsRowHNF.det_ne_zero H.isRowHNF), by
        rw [Matrix.det_snfMatrix (Matrix.IsRowHNF.det_ne_zero H.isRowHNF), H.det_eq,
          Int.natAbs_natCast]⟩
    have hdiag : ∀ i : Fin n, (S.1 i i).toNat = (Matrix.invariantFactor H.1) i := fun i ↦ by
      dsimp [S]; simp
    have hprod : ∏ i : Fin n, (S.1 i i).toNat = m := by
      simp_rw [hdiag]
      rw [Matrix.prod_invariantFactor_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero H.isRowHNF),
        H.det_eq,
        Int.natAbs_natCast]
    ⟨S, ⟨⟨H.1, H.isRowHNF, H.det_eq.trans (congrArg Nat.cast hprod.symm)⟩,
      fun i ↦ (hdiag i).symm⟩⟩
  invFun p :=
    have hprod : ∏ i : Fin n, (p.1.1 i i).toNat = m := by
      apply Int.ofNat.inj
      calc ((∏ i : Fin n, (p.1.1 i i).toNat : ℕ) : ℤ)
          = ∏ i : Fin n, ((p.1.1 i i).toNat : ℤ) := by push_cast; rfl
        _ = ∏ i : Fin n, p.1.1 i i := Finset.prod_congr rfl fun i _ ↦
            Int.toNat_of_nonneg ((Matrix.IsSNF.diag_pos p.1.isSNF) i).le
        _ = p.1.1.det := (Matrix.IsSNF.det_eq_prod_diag p.1.isSNF).symm
        _ = m := p.1.det_eq
    ⟨p.2.1.1, p.2.1.isRowHNF, p.2.1.det_eq.trans (by rw [hprod])⟩
  left_inv _ := Matrix.HNFSet.ext rfl
  right_inv p := by
    rcases p with ⟨S, H⟩
    have hS_mat : (Matrix.snfMatrix H.1.1) = S.1 := by
      change Matrix.diagonal (fun i : Fin n ↦ ((Matrix.invariantFactor H.1.1) i : ℤ)) = S.1
      conv_rhs => rw [S.isSNF.eq_diagonal]
      congr 1; ext i
      have hHi : (Matrix.invariantFactor H.1.1) i = (S.1 i i).toNat := H.2 i
      rw [hHi, Int.toNat_of_nonneg ((Matrix.IsSNF.diag_pos S.isSNF) i).le]
    have hS : (⟨(Matrix.snfMatrix H.1.1),
      Matrix.isSNF_snfMatrix_of_det_ne_zero (Matrix.IsRowHNF.det_ne_zero H.1.isRowHNF),
        by rw [hS_mat, S.det_eq]⟩ : Matrix.SNFSet n m) = S := Matrix.SNFSet.ext hS_mat
    refine Sigma.ext hS (hnfInvFactorSet_heq ?_ _ _ rfl)
    ext i
    dsimp only
    rw [hS_mat]

/-- Partition of `intSublatticeCount n m` over Smith normal form representatives in
`Matrix.SNFSet n m`. -/
theorem intSublatticeCount_eq_sum_snfSet (n m : ℕ) :
    intSublatticeCount n m =
      ∑ S ∈ (Finset.univ : Finset (Matrix.SNFSet n m)),
        intInvFactorClassCount fun i ↦ (S.1 i i).toNat := by
  rw [intSublatticeCount_def, Fintype.card_congr (hnfSetEquivSigmaSNF n m), Fintype.card_sigma]
  rfl

/-- Partition of `sublatticeCount Λ m` over Smith normal form representatives in
`Matrix.SNFSet (Module.finrank ℝ E) m`. -/
theorem sublatticeCount_eq_sum_snfSet (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (m : ℕ) :
    sublatticeCount Λ m =
      ∑ S ∈ (Finset.univ : Finset (Matrix.SNFSet (Module.finrank ℝ E) m)),
        invFactorClassCount Λ fun i ↦ (S.1 i i).toNat := by
  rw [sublatticeCount_eq_intSublatticeCount Λ m, intSublatticeCount_eq_sum_snfSet]
  exact Finset.sum_congr rfl fun S _ ↦
    (invFactorClassCount_eq_intInvFactorClassCount Λ fun i ↦ (S.1 i i).toNat).symm

/-- If `d` is not a positive divisibility chain, then `intInvFactorClassCount d = 0`. -/
theorem intInvFactorClassCount_eq_zero_of_not_chain {n : ℕ} {d : Fin n → ℕ}
    (h : ¬ ((∀ i, 0 < d i) ∧ ∀ i j : Fin n, i ≤ j → d i ∣ d j)) :
    intInvFactorClassCount d = 0 := by
  rw [intInvFactorClassCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun H ↦ h ⟨H.pos, fun _ _ hij ↦ H.dvd hij⟩⟩

/-- If `d` is not a positive divisibility chain, then `invFactorClassCount Λ d = 0`. -/
theorem invFactorClassCount_eq_zero_of_not_chain (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {d : Fin (Module.finrank ℝ E) → ℕ}
    (h : ¬ ((∀ i, 0 < d i) ∧ ∀ i j : Fin (Module.finrank ℝ E), i ≤ j → d i ∣ d j)) :
    invFactorClassCount Λ d = 0 := by
  rw [invFactorClassCount_eq_intInvFactorClassCount, intInvFactorClassCount_eq_zero_of_not_chain h]

end InvFactorClasses

section PrimePowerClasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The prime-power unimodular equivalence class `𝒮_α(p) = 𝒮(p^{α₀}, …, p^{α_{n-1}})` for a
partition tuple `α : PartitionTuple (Module.finrank ℝ E) r`. -/
def PrimePowerClass (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (p : ℕ) {r : ℕ} (α : PartitionTuple (Module.finrank ℝ E) r) : Type _ :=
  InvFactorClass Λ fun i ↦ p ^ α i

/-- Definitional equation unfolding `ZLattice.PrimePowerClass`. -/
theorem PrimePowerClass.def_eq (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (p : ℕ) {r : ℕ} (α : PartitionTuple (Module.finrank ℝ E) r) :
    PrimePowerClass Λ p α = InvFactorClass Λ fun i ↦ p ^ α i :=
  rfl

namespace PrimePowerClass

variable {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

@[ext]
theorem ext {p : ℕ} {r : ℕ} {α : PartitionTuple (Module.finrank ℝ E) r}
    {S₁ S₂ : PrimePowerClass Λ p α} (h : S₁.1 = S₂.1) : S₁ = S₂ :=
  InvFactorClass.ext h

/-- Decidable equality for `ZLattice.PrimePowerClass Λ p α`. -/
noncomputable instance (p : ℕ) {r : ℕ} (α : PartitionTuple (Module.finrank ℝ E) r) :
    DecidableEq (PrimePowerClass Λ p α) :=
  inferInstanceAs (DecidableEq (InvFactorClass Λ fun i ↦ p ^ α i))

/-- Finiteness of `ZLattice.PrimePowerClass Λ p α`. -/
noncomputable instance (p : ℕ) {r : ℕ} (α : PartitionTuple (Module.finrank ℝ E) r) :
    Fintype (PrimePowerClass Λ p α) :=
  inferInstanceAs (Fintype (InvFactorClass Λ fun i ↦ p ^ α i))

end PrimePowerClass

/-- The cardinality `f_α(p)` of the prime-power unimodular equivalence class `𝒮_α(p)`. -/
noncomputable def primePowerClassCount (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (p : ℕ) {r : ℕ} (α : PartitionTuple (Module.finrank ℝ E) r) : ℕ :=
  invFactorClassCount Λ fun i ↦ p ^ α i

/-- Definitional equation unfolding `ZLattice.primePowerClassCount`. -/
theorem primePowerClassCount_def (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (p : ℕ) {r : ℕ} (α : PartitionTuple (Module.finrank ℝ E) r) :
    primePowerClassCount Λ p α = invFactorClassCount Λ fun i ↦ p ^ α i :=
  rfl

/-- `primePowerClassCount Λ p α` equals the cardinality of `PrimePowerClass Λ p α`. -/
theorem primePowerClassCount_eq_card (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (p : ℕ) {r : ℕ} (α : PartitionTuple (Module.finrank ℝ E) r) :
    primePowerClassCount Λ p α = Fintype.card (PrimePowerClass Λ p α) :=
  rfl

/-- The cardinality `f_α(p)` of `n × n` row-HNF matrices with invariant factors `p ^ α i`. -/
noncomputable def intPrimePowerClassCount {n r : ℕ} (p : ℕ) (α : PartitionTuple n r) : ℕ :=
  intInvFactorClassCount fun i ↦ p ^ α i

/-- Definitional equation unfolding `ZLattice.intPrimePowerClassCount`. -/
theorem intPrimePowerClassCount_def {n r : ℕ} (p : ℕ) (α : PartitionTuple n r) :
    intPrimePowerClassCount p α = intInvFactorClassCount fun i ↦ p ^ α i :=
  rfl

/-- `primePowerClassCount Λ p α` equals `intPrimePowerClassCount p α`. -/
theorem primePowerClassCount_eq_intPrimePowerClassCount (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (p : ℕ) {r : ℕ} (α : PartitionTuple (Module.finrank ℝ E) r) :
    primePowerClassCount Λ p α = intPrimePowerClassCount p α := by
  rw [primePowerClassCount_def, invFactorClassCount_eq_intInvFactorClassCount,
    intPrimePowerClassCount_def]

end PrimePowerClasses

end ZLattice

end Papers.arxiv_2310_12519
