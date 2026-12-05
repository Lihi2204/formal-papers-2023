module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Coates, Alexander M. Kasprzyk, Sara
   Veneziale, "Machine learning detects terminal singularities", arXiv:2310.20458 (v1),
   https://arxiv.org/abs/2310.20458. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20458.Defs
public import TauCeti.Algebra.Module.Primitive

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Standard Form Reduction, Kernel Bases, Dual Exactness, and Primitivity

This module establishes the structural lattice-theoretic properties of admissible Picard-rank-two
weight matrices `W : Matrix (Fin 2) (Fin N) ℤ`.

## Main declarations

- `exists_standardForm_of_isAdmissibleWeight`: every admissible weight matrix can be brought into
  standard form (`IsInStandardForm`) by an `SL_2(ℤ)` row transformation and column permutation.
- `isStandardWeight_iff_surjective_mulVecLin`: minor-gcd `1` is equivalent to surjectivity of
  `W.mulVecLin : (Fin N → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)`.
- `exists_isKernelBasis`: every standard `2 × N` weight matrix (`2 ≤ N`) admits an `N × (N - 2)`
  integral kernel basis `M`.
- `IsKernelBasis.surjective_transpose_mulVecLin`,
  `IsKernelBasis.ker_transpose_eq_range_transpose`, and `IsKernelBasis.sum_smul_row_eq_zero_iff`:
  dual exactness `0 → ℤ² → ℤ^N → ℤ^{N-2} → 0` and its base change to any commutative ring `R`.
- `isWellFormedWeight_iff_forall_isPrimitive`: a standard weight matrix is well-formed if and only
  if every row `e_k = M k` of its kernel basis is primitive in `ℤ^{N-2}`.
- `IsAdmissibleWeight.row_not_pos_smul`, `IsAdmissibleWeight.row_injective`,
  `IsAdmissibleWeight.isPrimitive_row`: admissibility ensures the `N` rows `e₁, ..., e_N` are
  distinct primitive vectors generating `N` distinct rays.

## Source correspondence

Formalizes structural claims from `main.tex`
(`arXiv:2310.20458v1`):
- Section 2 (`\label{sec:mathematical_background_main}`, lines
  201–211).
- Appendix A (`\label{sec:mathematical_background_supp}`, lines 536–543).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_20458

open Matrix

section StandardForm

variable {N : ℕ}

/-- Every admissible weight matrix can be transformed into standard form by left multiplication by
a matrix `U ∈ SL_2(ℤ)` and a permutation `σ` of its columns. -/
theorem exists_standardForm_of_isAdmissibleWeight {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) :
    ∃ (U : Matrix.SpecialLinearGroup (Fin 2) ℤ) (σ : Equiv.Perm (Fin N)),
      IsInStandardForm ((U.1 * W).submatrix id σ) := by
  have hN : 0 < N := by have := hW.four_le; omega
  obtain ⟨u, v, huv⟩ := (hasStrictlyConvexColumns_iff W).mp hW.strictlyConvex
  let lval : Fin N → ℝ := fun j ↦ u * (W 0 j : ℝ) + v * (W 1 j : ℝ)
  have hlpos : ∀ j, 0 < lval j := huv
  let slope : Fin N → ℝ := fun j ↦ (u * (W 1 j : ℝ) - v * (W 0 j : ℝ)) / lval j
  have hslope_diff : ∀ i j : Fin N,
      slope j - slope i = (u ^ 2 + v ^ 2) * (minor2 W i j : ℝ) / (lval i * lval j) := by
    intro i j
    have hi : lval i ≠ 0 := (hlpos i).ne'
    have hj : lval j ≠ 0 := (hlpos j).ne'
    simp only [slope, lval, minor2_def, Int.cast_sub, Int.cast_mul]
    rw [div_sub_div _ _ hj hi]
    congr 1 <;> ring
  have huv_pos : 0 < u ^ 2 + v ^ 2 := by
    by_contra hle
    have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have := hlpos ⟨0, hN⟩
    simp [lval, hu0, hv0] at this
  let σ : Equiv.Perm (Fin N) := Tuple.sort slope
  have hmono : Monotone (slope ∘ σ) := Tuple.monotone_sort slope
  have hminor_mono : ∀ i j : Fin N, i ≤ j → 0 ≤ minor2 W (σ i) (σ j) := by
    intro i j hij
    have hdiff : 0 ≤ slope (σ j) - slope (σ i) := sub_nonneg.mpr (hmono hij)
    rw [hslope_diff] at hdiff
    have hden : 0 < lval (σ i) * lval (σ j) := mul_pos (hlpos _) (hlpos _)
    have hnum : 0 ≤ (u ^ 2 + v ^ 2) * (minor2 W (σ i) (σ j) : ℝ) :=
      (div_nonneg_iff.mp hdiff).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le_of_gt hden))
    have hR : (0 : ℝ) ≤ (minor2 W (σ i) (σ j) : ℝ) := nonneg_of_mul_nonneg_right hnum huv_pos
    exact_mod_cast hR
  let i0 : Fin N := σ ⟨0, hN⟩
  let a0 : ℤ := W 0 i0
  let b0 : ℤ := W 1 i0
  let g : ℤ := (Int.gcd a0 b0 : ℤ)
  have hg_pos : 0 < g :=
    Int.natCast_pos.mpr (Int.gcd_pos_iff.mpr ((hasNonzeroColumns_iff W).mp hW.hasNonzeroColumns i0))
  let p : ℤ := a0 / g
  let q : ℤ := b0 / g
  have hp : p * g = a0 := Int.ediv_mul_cancel (Int.gcd_dvd_left a0 b0)
  have hq : q * g = b0 := Int.ediv_mul_cancel (Int.gcd_dvd_right a0 b0)
  let A : ℤ := Int.gcdA a0 b0
  let B : ℤ := Int.gcdB a0 b0
  have hbez : A * a0 + B * b0 = g := by
    have := Int.gcd_eq_gcd_ab a0 b0
    dsimp [g, A, B]
    linarith
  have hdet1 : A * p + B * q = 1 := by
    have hmul : (A * p + B * q) * g = 1 * g := by
      calc (A * p + B * q) * g = A * (p * g) + B * (q * g) := by ring
        _ = A * a0 + B * b0 := by rw [hp, hq]
        _ = 1 * g := by rw [hbez, one_mul]
    exact mul_right_cancel₀ hg_pos.ne' hmul
  let U1mat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![A, B], ![-q, p]]
  have hU1det : U1mat.det = 1 := by
    simp only [U1mat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  let U1 : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨U1mat, hU1det⟩
  let W1 : Matrix (Fin 2) (Fin N) ℤ := (U1.1 * W).submatrix id σ
  have hW1_0 : W1 0 ⟨0, hN⟩ = g ∧ W1 1 ⟨0, hN⟩ = 0 := by
    constructor
    · simp only [W1, U1, U1mat, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hbez
    · simp only [W1, U1, U1mat, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (-q) * a0 + p * b0 = (-q) * (p * g) + p * (q * g) := by rw [hp, hq]
        _ = 0 := by ring
  have hW1_minor : ∀ i j : Fin N, i ≤ j → 0 ≤ minor2 W1 i j := by
    intro i j hij
    have heq : minor2 W1 i j = minor2 (U1.1 * W) (σ i) (σ j) := by
      simp [W1, minor2_def]
    rw [heq, minor2_sl2_mul]
    exact hminor_mono i j hij
  have hW1_b_nonneg : ∀ j : Fin N, 0 ≤ W1 1 j := by
    intro j
    have hm := hW1_minor ⟨0, hN⟩ j (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
    rw [minor2_def, hW1_0.1, hW1_0.2, zero_mul, sub_zero] at hm
    exact nonneg_of_mul_nonneg_right hm hg_pos
  have hW1_a_pos_of_b_zero : ∀ j : Fin N, W1 1 j = 0 → 0 < W1 0 j := by
    intro j hjb
    have hW1_adm : IsAdmissibleWeight (U1.1 * W) :=
      (isAdmissibleWeight_sl2_mul_iff U1 W).mpr hW
    obtain ⟨u1, v1, huv1⟩ := (hasStrictlyConvexColumns_iff _).mp hW1_adm.strictlyConvex
    have hu1 : 0 < u1 := by
      have h0 := huv1 (σ ⟨0, hN⟩)
      have ha : (U1.1 * W) 0 (σ ⟨0, hN⟩) = g := hW1_0.1
      have hb : (U1.1 * W) 1 (σ ⟨0, hN⟩) = 0 := hW1_0.2
      rw [ha, hb] at h0
      simp only [Int.cast_zero, mul_zero, add_zero] at h0
      exact pos_of_mul_pos_left h0 (by exact_mod_cast hg_pos.le)
    have hjpos := huv1 (σ j)
    have hjb' : (U1.1 * W) 1 (σ j) = 0 := hjb
    rw [hjb'] at hjpos
    simp only [Int.cast_zero, mul_zero, add_zero] at hjpos
    have : (0 : ℝ) < ((U1.1 * W) 0 (σ j) : ℝ) := pos_of_mul_pos_right hjpos hu1.le
    exact_mod_cast this
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hW1_last_b_pos : 0 < W1 1 last := by
    by_contra hle
    have hlast0 : W1 1 last = 0 := le_antisymm (not_lt.mp hle) (hW1_b_nonneg last)
    have hall0 : ∀ j : Fin N, W1 1 j = 0 := by
      intro j
      by_cases hjb : W1 1 j = 0
      · exact hjb
      · have hjb_pos : 0 < W1 1 j := lt_of_le_of_ne (hW1_b_nonneg j) (Ne.symm hjb)
        have hm := hW1_minor j last (Nat.le_sub_one_of_lt j.2)
        rw [minor2_def, hlast0, mul_zero, zero_sub, neg_nonneg] at hm
        have hlast_a_le : W1 0 last ≤ 0 := by nlinarith
        have hlast_a_pos : 0 < W1 0 last := hW1_a_pos_of_b_zero last hlast0
        omega
    have hU1_b0 : ∀ k : Fin N, (U1.1 * W) 1 k = 0 := fun k ↦ by
      simpa [W1] using hall0 (σ.symm k)
    have hsumB0 : sumB (U1.1 * W) = 0 := by
      rw [sumB_def]; exact Finset.sum_eq_zero fun k _ ↦ hU1_b0 k
    have hdet0 : detColSum (U1.1 * W) ⟨0, hN⟩ = 0 := by
      rw [detColSum_def, hU1_b0, hsumB0]; ring
    exact (isSimplicialWeight_iff W).mp hW.simplicial ⟨0, hN⟩ (by rwa [detColSum_sl2_mul] at hdet0)
  let k : ℤ := W1 0 last / W1 1 last
  let U2mat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, -k], ![0, 1]]
  have hU2det : U2mat.det = 1 := by simp [U2mat, Matrix.det_fin_two]
  let U2 : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨U2mat, hU2det⟩
  refine ⟨U2 * U1, σ, ?_⟩
  let W2 : Matrix (Fin 2) (Fin N) ℤ := ((U2 * U1).1 * W).submatrix id σ
  have hW2_a : ∀ j : Fin N, W2 0 j = W1 0 j - k * W1 1 j := by
    intro j
    have hmul : W2 0 j = (U2.1 * (U1.1 * W)) 0 (σ j) := by
      simp [W2, SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    rw [hmul]
    simp only [U2, U2mat, W1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.submatrix_apply, id_eq]
    ring
  have hW2_b : ∀ j : Fin N, W2 1 j = W1 1 j := by
    intro j
    have hmul : W2 1 j = (U2.1 * (U1.1 * W)) 1 (σ j) := by
      simp [W2, SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    rw [hmul]
    simp only [U2, U2mat, W1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.submatrix_apply, id_eq]
    ring
  have hW2_last_a : 0 ≤ W2 0 last ∧ W2 0 last < W2 1 last := by
    rw [hW2_a, hW2_b]
    have hmod := Int.emod_add_mul_ediv (W1 0 last) (W1 1 last)
    have heq : W1 0 last - k * W1 1 last = W1 0 last % W1 1 last := by dsimp [k]; linarith
    rw [heq]
    exact ⟨Int.emod_nonneg _ hW1_last_b_pos.ne', Int.emod_lt_of_pos _ hW1_last_b_pos⟩
  have hW2_a_nonneg : ∀ j : Fin N, 0 ≤ W2 0 j := by
    intro j
    by_cases hjb : W1 1 j = 0
    · rw [hW2_a, hjb, mul_zero, sub_zero]
      exact (hW1_a_pos_of_b_zero j hjb).le
    · have hjb_pos : 0 < W1 1 j := lt_of_le_of_ne (hW1_b_nonneg j) (Ne.symm hjb)
      have hm : 0 ≤ minor2 W2 j last := by
        have : minor2 W2 j last = minor2 (U2.1 * (U1.1 * W)) (σ j) (σ last) := by
          simp [W2, minor2_def, SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [this, minor2_sl2_mul, minor2_sl2_mul]
        exact hminor_mono j last (Nat.le_sub_one_of_lt j.2)
      rw [minor2_def] at hm
      have hprod : 0 ≤ W2 1 j * W2 0 last := mul_nonneg (hW2_b j ▸ hjb_pos.le) hW2_last_a.1
      have hpos_b : 0 < W2 1 last := hW2_b last ▸ hW1_last_b_pos
      nlinarith
  exact {
    pos_cols := hN
    nonneg_a := hW2_a_nonneg
    nonneg_b := fun j ↦ show 0 ≤ W2 1 j from hW2_b j ▸ hW1_b_nonneg j
    first_b_zero := show W2 1 ⟨0, hN⟩ = 0 by rw [hW2_b]; exact hW1_0.2
    anticlockwise := fun i j hij ↦ by
      have : minor2 W2 i j = minor2 (U2.1 * (U1.1 * W)) (σ i) (σ j) := by
        simp [W2, minor2_def, SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      rw [this, minor2_sl2_mul, minor2_sl2_mul]
      exact hminor_mono i j hij
    last_a_lt_b := hW2_last_a.2
  }

end StandardForm

section KernelAndDuality

variable {N : ℕ}

private theorem finset_gcd_natAbs_eq_one_iff {α : Type*} (s : Finset α) (f : α → ℤ) :
    s.gcd (fun x ↦ (f x).natAbs) = 1 ↔ ∃ c : α → ℤ, ∑ x ∈ s, c x * f x = 1 := by
  classical
  constructor
  · intro hg
    have hmem : (1 : ℤ) ∈ Ideal.span (f '' (s : Set α)) := by
      have hgen : ∃ d : ℤ, Ideal.span (f '' (s : Set α)) = Ideal.span {d} :=
        ⟨Submodule.IsPrincipal.generator _, (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
      obtain ⟨d, hd⟩ := hgen
      have hdvd : ∀ x ∈ s, d ∣ f x := by
        intro x hx
        have hfx : f x ∈ Ideal.span {d} := hd ▸ Ideal.subset_span ⟨x, hx, rfl⟩
        exact Ideal.mem_span_singleton.mp hfx
      have hnat : d.natAbs ∣ s.gcd (fun x ↦ (f x).natAbs) :=
        Finset.dvd_gcd fun x hx ↦ Int.natAbs_dvd_natAbs.mpr (hdvd x hx)
      rw [hg] at hnat
      have hu : IsUnit d := Int.isUnit_iff_natAbs_eq.mpr (Nat.eq_one_of_dvd_one hnat)
      rw [hd, Ideal.span_singleton_eq_top.mpr hu]
      trivial
    change (1 : ℤ) ∈ Submodule.span ℤ (f '' (s : Set α)) at hmem
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
    obtain ⟨l, hl, hsum⟩ := hmem
    refine ⟨fun x ↦ l x, ?_⟩
    rw [Finsupp.linearCombination_apply] at hsum
    have hsupp : l.support ⊆ s := fun x hx ↦ hl hx
    rw [← hsum]
    symm
    refine Finset.sum_subset hsupp fun x _ hx ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hx]
  · rintro ⟨c, hc⟩
    set g := s.gcd (fun x ↦ (f x).natAbs)
    have hgdvd : (g : ℤ) ∣ 1 := by
      rw [← hc]
      refine Finset.dvd_sum fun x hx ↦ dvd_mul_of_dvd_right ?_ _
      exact Int.natCast_dvd.mpr (Finset.gcd_dvd hx)
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hgdvd))

/-- Helper: minor-gcd `1` on a subset `S ⊆ Fin N × Fin N` of pairs from `I ⊆ Fin N` is equivalent
to surjectivity of `W.mulVec` restricted to vectors supported on `I`. -/
private theorem finset_minor2_gcd_eq_one_iff (W : Matrix (Fin 2) (Fin N) ℤ) (I : Finset (Fin N)) :
    ((I ×ˢ I).gcd fun p ↦ (minor2 W p.1 p.2).natAbs) = 1 ↔
      ∀ y : Fin 2 → ℤ, ∃ x : Fin N → ℤ, (∀ j, j ∉ I → x j = 0) ∧ W.mulVec x = y := by
  classical
  rw [finset_gcd_natAbs_eq_one_iff]
  constructor
  · rintro ⟨c, hc⟩
    let x0 : Fin N → ℤ := fun k ↦
      ∑ p ∈ I ×ˢ I, c p * ((if k = p.1 then W 1 p.2 else 0) - (if k = p.2 then W 1 p.1 else 0))
    let x1 : Fin N → ℤ := fun k ↦
      ∑ p ∈ I ×ˢ I, c p * ((if k = p.2 then W 0 p.1 else 0) - (if k = p.1 then W 0 p.2 else 0))
    have hx0_supp : ∀ k, k ∉ I → x0 k = 0 := by
      intro k hk
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_product] at hp
      have h1 : k ≠ p.1 := fun h ↦ hk (h ▸ hp.1)
      have h2 : k ≠ p.2 := fun h ↦ hk (h ▸ hp.2)
      simp [h1, h2]
    have hx1_supp : ∀ k, k ∉ I → x1 k = 0 := by
      intro k hk
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_product] at hp
      have h1 : k ≠ p.1 := fun h ↦ hk (h ▸ hp.1)
      have h2 : k ≠ p.2 := fun h ↦ hk (h ▸ hp.2)
      simp [h1, h2]
    have hx0 : W.mulVec x0 = ![1, 0] := by
      ext r
      fin_cases r
      · change ∑ k : Fin N, W 0 k * x0 k = 1
        simp only [x0, Finset.mul_sum]
        rw [Finset.sum_comm, ← hc]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, minor2_def]
        ring
      · change ∑ k : Fin N, W 1 k * x0 k = 0
        simp only [x0, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
    have hx1 : W.mulVec x1 = ![0, 1] := by
      ext r
      fin_cases r
      · change ∑ k : Fin N, W 0 k * x1 k = 0
        simp only [x1, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
      · change ∑ k : Fin N, W 1 k * x1 k = 1
        simp only [x1, Finset.mul_sum]
        rw [Finset.sum_comm, ← hc]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, minor2_def]
        ring
    intro y
    refine ⟨y 0 • x0 + y 1 • x1, fun k hk ↦ ?_, ?_⟩
    · simp [hx0_supp k hk, hx1_supp k hk]
    · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hx0, hx1]
      ext r
      fin_cases r <;> simp
  · intro h
    obtain ⟨x0, hx0s, hx0⟩ := h ![1, 0]
    obtain ⟨x1, hx1s, hx1⟩ := h ![0, 1]
    have h00 : ∑ i ∈ I, W 0 i * x0 i = 1 := by
      have htot : ∑ i : Fin N, W 0 i * x0 i = 1 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hx0 0
      rw [← htot]
      exact Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hx0s i hi]
    have h10 : ∑ i ∈ I, W 1 i * x0 i = 0 := by
      have htot : ∑ i : Fin N, W 1 i * x0 i = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hx0 1
      rw [← htot]
      exact Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hx0s i hi]
    have h01 : ∑ j ∈ I, W 0 j * x1 j = 0 := by
      have htot : ∑ j : Fin N, W 0 j * x1 j = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hx1 0
      rw [← htot]
      exact Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by simp [hx1s j hj]
    have h11 : ∑ j ∈ I, W 1 j * x1 j = 1 := by
      have htot : ∑ j : Fin N, W 1 j * x1 j = 1 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hx1 1
      rw [← htot]
      exact Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by simp [hx1s j hj]
    refine ⟨fun p ↦ x0 p.1 * x1 p.2, ?_⟩
    have h1 : (∑ i ∈ I, W 0 i * x0 i) * (∑ j ∈ I, W 1 j * x1 j) -
        (∑ i ∈ I, W 1 i * x0 i) * (∑ j ∈ I, W 0 j * x1 j) = 1 := by
      rw [h00, h11, h10, h01]; ring
    rw [← h1, Finset.sum_product, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [minor2_def]
    ring

/-- A `2 × N` weight matrix `W` is standard (`gcd` of `2 × 2` minors is `1`) if and only if
`W.mulVecLin : (Fin N → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)` is surjective. -/
theorem isStandardWeight_iff_surjective_mulVecLin (W : Matrix (Fin 2) (Fin N) ℤ) :
    IsStandardWeight W ↔ Function.Surjective W.mulVecLin := by
  have h := finset_minor2_gcd_eq_one_iff W Finset.univ
  have huniv : (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N)) = Finset.univ := by
    ext ⟨a, b⟩; simp
  rw [huniv] at h
  rw [isStandardWeight_def, h]
  constructor
  · intro hy y; obtain ⟨x, _, hx⟩ := hy y; exact ⟨x, hx⟩
  · intro hsurj y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, fun _ hnot ↦ absurd (Finset.mem_univ _) hnot, hx⟩

private theorem exists_section_of_isStandardWeight {W : Matrix (Fin 2) (Fin N) ℤ}
    (hstd : IsStandardWeight W) :
    ∃ s : (Fin 2 → ℤ) →ₗ[ℤ] (Fin N → ℤ), W.mulVecLin.comp s = LinearMap.id := by
  have hsurj : Function.Surjective W.mulVecLin :=
    (isStandardWeight_iff_surjective_mulVecLin W).mp hstd
  obtain ⟨x0, hx0⟩ := hsurj (Pi.single 0 1)
  obtain ⟨x1, hx1⟩ := hsurj (Pi.single 1 1)
  refine ⟨(Pi.basisFun ℤ (Fin 2)).constr ℤ ![x0, x1], ?_⟩
  apply (Pi.basisFun ℤ (Fin 2)).ext
  intro r
  fin_cases r
  · simpa using hx0
  · simpa using hx1

/-- Existence of an integral kernel basis `M : Matrix (Fin N) (Fin (N - 2)) ℤ` for any standard
`2 × N` weight matrix `W` with `2 ≤ N`. -/
theorem exists_isKernelBasis {W : Matrix (Fin 2) (Fin N) ℤ} (hstd : IsStandardWeight W)
    (hN : 2 ≤ N) : ∃ M : Matrix (Fin N) (Fin (N - 2)) ℤ, IsKernelBasis W M := by
  obtain ⟨s, hWs⟩ := exists_section_of_isStandardWeight hstd
  let K := LinearMap.ker W.mulVecLin
  have : Module.Free ℤ K := inferInstance
  have : Module.Finite ℤ K := inferInstance
  have hWs_apply : ∀ y : Fin 2 → ℤ, W.mulVecLin (s y) = y := LinearMap.congr_fun hWs
  let e : (K × (Fin 2 → ℤ)) ≃ₗ[ℤ] (Fin N → ℤ) :=
    LinearEquiv.ofLinearMap
      (LinearMap.coprod K.subtype s)
      (LinearMap.prod
        (LinearMap.codRestrict K (LinearMap.id - s.comp W.mulVecLin) fun x ↦ by
          change W.mulVecLin (x - s (W.mulVecLin x)) = 0
          rw [map_sub, hWs_apply, sub_self])
        W.mulVecLin)
      (by ext x; simp)
      (by
        apply LinearMap.ext
        rintro ⟨⟨k, hk⟩, y⟩
        have hk0 : W.mulVecLin k = 0 := LinearMap.mem_ker.mp hk
        ext i
        · simp [hk0, hWs_apply]
        · change W.mulVecLin (k + s y) i = y i
          rw [map_add, hk0, hWs_apply, zero_add])
  have hrank : Module.finrank ℤ K = N - 2 := by
    have htot := e.finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at htot
    omega
  let b0 := Module.Free.chooseBasis ℤ K
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ K) = N - 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrank]
  let b : Module.Basis (Fin (N - 2)) ℤ K := b0.reindex (Fintype.equivFinOfCardEq hcard)
  let M : Matrix (Fin N) (Fin (N - 2)) ℤ := Matrix.of fun j c ↦ (b c : Fin N → ℤ) j
  refine ⟨M, ?_, ?_⟩
  · intro v1 v2 hv
    have hsum : (∑ c : Fin (N - 2), v1 c • (b c : Fin N → ℤ)) =
        ∑ c : Fin (N - 2), v2 c • (b c : Fin N → ℤ) := by
      ext j
      have hj := congrFun hv j
      simpa [M, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using hj
    have hK : (∑ c : Fin (N - 2), v1 c • b c) = ∑ c : Fin (N - 2), v2 c • b c :=
      Subtype.ext (by simpa using hsum)
    ext c
    have hrepr := congrArg (fun x : K ↦ b.repr x c) hK
    simpa [map_sum, map_smul, Finsupp.single_apply] using hrepr
  · ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨v, rfl⟩
      have hmem : M.mulVecLin v = ∑ c : Fin (N - 2), v c • (b c : Fin N → ℤ) := by
        ext j
        simp [M, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]
      rw [hmem, map_sum]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [map_smul, LinearMap.mem_ker.mp (b c).2, smul_zero]
    · intro hx
      let k : K := ⟨x, hx⟩
      refine ⟨fun c ↦ b.repr k c, ?_⟩
      have hk := b.sum_repr k
      ext j
      have hj : ((∑ c : Fin (N - 2), (b.repr k) c • b c : K) : Fin N → ℤ) j = x j :=
        congrArg (fun u : K ↦ (u : Fin N → ℤ) j) hk
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hj
      change ∑ c : Fin (N - 2), (b c : Fin N → ℤ) j * (b.repr k) c = x j
      simpa [mul_comm] using hj

/-- Dual exactness over `ℤ` (surjectivity): `Mᵀ.mulVecLin : (Fin N → ℤ) →ₗ[ℤ] (Fin (N - 2) → ℤ)`
is surjective, i.e., the rows `e₁, ..., e_N` span `ℤ^{N-2}` over `ℤ`. -/
theorem IsKernelBasis.surjective_transpose_mulVecLin {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hstd : IsStandardWeight W) (hM : IsKernelBasis W M) :
    Function.Surjective Mᵀ.mulVecLin := by
  obtain ⟨s, hWs⟩ := exists_section_of_isStandardWeight hstd
  have hWs_apply : ∀ y : Fin 2 → ℤ, W.mulVecLin (s y) = y := LinearMap.congr_fun hWs
  have hproj : ∀ x : Fin N → ℤ, ∃! v : Fin (N - 2) → ℤ,
      M.mulVecLin v = x - s (W.mulVecLin x) := by
    intro x
    have hmem : x - s (W.mulVecLin x) ∈ LinearMap.range M.mulVecLin := by
      rw [hM.range_eq_ker, LinearMap.mem_ker, map_sub, hWs_apply, sub_self]
    obtain ⟨v, hv⟩ := hmem
    exact ⟨v, hv, fun v' hv' ↦ hM.injective (hv'.trans hv.symm)⟩
  let pFun : (Fin N → ℤ) → (Fin (N - 2) → ℤ) := fun x ↦ (hproj x).choose
  have hpFun : ∀ x : Fin N → ℤ, M.mulVecLin (pFun x) = x - s (W.mulVecLin x) :=
    fun x ↦ (hproj x).choose_spec.1
  let p : (Fin N → ℤ) →ₗ[ℤ] (Fin (N - 2) → ℤ) :=
    { toFun := pFun
      map_add' := fun x y ↦ by
        apply hM.injective
        rw [map_add, hpFun (x + y), hpFun x, hpFun y, map_add, map_add]
        abel
      map_smul' := fun c x ↦ by
        apply hM.injective
        rw [RingHom.id_apply, map_smul, hpFun (c • x), hpFun x, map_smul, map_smul, smul_sub] }
  have hpM : ∀ v : Fin (N - 2) → ℤ, p (M.mulVecLin v) = v := fun v ↦ by
    apply hM.injective
    have h0 : W.mulVecLin (M.mulVecLin v) = 0 :=
      LinearMap.mem_ker.mp (hM.range_eq_ker ▸ ⟨v, rfl⟩)
    change M.mulVecLin (pFun (M.mulVecLin v)) = M.mulVecLin v
    rw [hpFun (M.mulVecLin v), h0, map_zero, sub_zero]
  intro y
  refine ⟨fun j ↦ dotProduct y (p (Pi.single j 1)), ?_⟩
  ext c
  have h1 : p (M.mulVecLin (Pi.single c 1)) = Pi.single c 1 := hpM (Pi.single c 1)
  have h2 : M.mulVecLin (Pi.single c 1) = ∑ j : Fin N, M j c • Pi.single j 1 := by
    ext j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h3 : dotProduct y (p (M.mulVecLin (Pi.single c 1))) = y c := by
    rw [h1]; simp [dotProduct, Pi.single_apply]
  rw [h2, map_sum] at h3
  simp only [map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul] at h3
  change (Mᵀ.mulVec fun j ↦ dotProduct y (p (Pi.single j 1))) c = y c
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simpa [dotProduct] using h3

/-- Dual exactness over `ℤ` (kernel = image): `ker Mᵀ.mulVecLin = range Wᵀ.mulVecLin`. -/
theorem IsKernelBasis.ker_transpose_eq_range_transpose {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hstd : IsStandardWeight W) (hM : IsKernelBasis W M) :
    LinearMap.ker Mᵀ.mulVecLin = LinearMap.range Wᵀ.mulVecLin := by
  obtain ⟨s, hWs⟩ := exists_section_of_isStandardWeight hstd
  have hWs_apply : ∀ y : Fin 2 → ℤ, W.mulVecLin (s y) = y := LinearMap.congr_fun hWs
  ext z
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hz
    have hz_ker : ∀ u : Fin N → ℤ, W.mulVecLin u = 0 → dotProduct z u = 0 := by
      intro u hu
      obtain ⟨v, rfl⟩ : u ∈ LinearMap.range M.mulVecLin := hM.range_eq_ker.symm ▸ hu
      have hdot : dotProduct z (M.mulVec v) = dotProduct (Mᵀ.mulVec z) v := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hz' : Mᵀ.mulVec z = 0 := hz
      change dotProduct z (M.mulVec v) = 0
      rw [hdot, hz', zero_dotProduct]
    refine ⟨fun r ↦ dotProduct z (s (Pi.single r 1)), ?_⟩
    ext j
    have hmem : W.mulVecLin (Pi.single j 1 - s (W.mulVecLin (Pi.single j 1))) = 0 := by
      rw [map_sub, hWs_apply, sub_self]
    have hdot := hz_ker _ hmem
    rw [dotProduct_sub, sub_eq_zero] at hdot
    have hsingle : dotProduct z (Pi.single j 1) = z j := by simp [dotProduct, Pi.single_apply]
    have hWsingle : W.mulVecLin (Pi.single j 1) =
        W 0 j • Pi.single 0 1 + W 1 j • Pi.single 1 1 := by
      ext r
      fin_cases r <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hsingle, hWsingle, map_add, map_smul, map_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
    change (Wᵀ.mulVec fun r ↦ dotProduct z (s (Pi.single r 1))) j = z j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
    simpa [dotProduct] using hdot.symm
  · rintro ⟨y, rfl⟩
    ext c
    have hmul : Mᵀ * Wᵀ = 0 := by
      rw [← Matrix.transpose_mul, hM.mul_eq_zero, Matrix.transpose_zero]
    have hvec : Mᵀ.mulVec (Wᵀ.mulVec y) = 0 := by
      rw [Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
    exact congrFun hvec c

/-- Dual exactness over any commutative ring `R` (in particular `ℚ` or `ℝ`):
`∑ j, z j • (M j : Fin (N - 2) → R) = 0` iff `z` is an `R`-linear combination of the rows of `W`. -/
theorem IsKernelBasis.sum_smul_row_eq_zero_iff {R : Type*} [CommRing R]
    {W : Matrix (Fin 2) (Fin N) ℤ} {M : Matrix (Fin N) (Fin (N - 2)) ℤ}
    (hstd : IsStandardWeight W) (hM : IsKernelBasis W M) (z : Fin N → R) :
    (∑ j : Fin N, z j • (fun c ↦ (M j c : R))) = 0 ↔
      ∃ s t : R, ∀ j : Fin N, z j = s * (W 0 j : R) + t * (W 1 j : R) := by
  obtain ⟨s, hWs⟩ := exists_section_of_isStandardWeight hstd
  have hWs_apply : ∀ y : Fin 2 → ℤ, W.mulVecLin (s y) = y := LinearMap.congr_fun hWs
  constructor
  · intro hz
    have hz_ker : ∀ u : Fin N → ℤ, W.mulVecLin u = 0 → ∑ j : Fin N, z j * (u j : R) = 0 := by
      intro u hu
      obtain ⟨v, rfl⟩ : u ∈ LinearMap.range M.mulVecLin := hM.range_eq_ker.symm ▸ hu
      calc ∑ j : Fin N, z j * ((M.mulVecLin v j : ℤ) : R)
          = ∑ j : Fin N, z j * ∑ c : Fin (N - 2), (M j c : R) * (v c : R) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Matrix.mulVec, dotProduct]
        _ = ∑ c : Fin (N - 2), (∑ j : Fin N, z j * (M j c : R)) * (v c : R) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by
            refine Finset.sum_eq_zero fun c _ ↦ ?_
            have hc := congrFun hz c
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
            rw [hc, zero_mul]
    refine ⟨∑ k : Fin N, z k * (s (Pi.single 0 1) k : R),
      ∑ k : Fin N, z k * (s (Pi.single 1 1) k : R), fun j ↦ ?_⟩
    have hmem : W.mulVecLin (Pi.single j 1 - s (W.mulVecLin (Pi.single j 1))) = 0 := by
      rw [map_sub, hWs_apply, sub_self]
    have hdot := hz_ker _ hmem
    have hWsingle : W.mulVecLin (Pi.single j 1) =
        W 0 j • Pi.single 0 1 + W 1 j • Pi.single 1 1 := by
      ext r
      fin_cases r <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hWsingle, map_add, map_smul, map_smul] at hdot
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_add,
      Int.cast_mul, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hdot
    have hsingle : ∑ k : Fin N, z k * (((Pi.single j (1 : ℤ) : Fin N → ℤ) k : ℤ) : R) = z j := by
      simp [Pi.single_apply]
    rw [hsingle, sub_eq_zero] at hdot
    rw [hdot, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
  · rintro ⟨a, b, hab⟩
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h0 : ∑ j : Fin N, (W 0 j : R) * (M j c : R) = 0 := by
      have := congrArg (Int.cast : ℤ → R) (congrFun (congrFun hM.mul_eq_zero 0) c)
      simpa [Matrix.mul_apply] using this
    have h1 : ∑ j : Fin N, (W 1 j : R) * (M j c : R) = 0 := by
      have := congrArg (Int.cast : ℤ → R) (congrFun (congrFun hM.mul_eq_zero 1) c)
      simpa [Matrix.mul_apply] using this
    calc ∑ j : Fin N, z j * (M j c : R)
        = a * (∑ j : Fin N, (W 0 j : R) * (M j c : R)) +
            b * (∑ j : Fin N, (W 1 j : R) * (M j c : R)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hab j]; ring
      _ = 0 := by rw [h0, h1, mul_zero, mul_zero, add_zero]

/-- Well-formedness at column `k` is equivalent to primitivity of row `e_k = M k` in `ℤ^{N-2}`
(for any standard weight matrix `W` and kernel basis `M`). -/
theorem isWellFormedWeight_iff_forall_isPrimitive {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hstd : IsStandardWeight W) (hM : IsKernelBasis W M) :
    IsWellFormedWeight W ↔ ∀ k : Fin N, TauCeti.IsPrimitive (M k) := by
  classical
  have hsurj : Function.Surjective W.mulVecLin :=
    (isStandardWeight_iff_surjective_mulVecLin W).mp hstd
  rw [isWellFormedWeight_def]
  refine forall_congr' fun k ↦ ?_
  have hprod : (Finset.univ.erase k) ×ˢ (Finset.univ.erase k) =
      Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ k ∧ p.2 ≠ k := by
    ext ⟨a, b⟩; simp
  rw [← hprod, finset_minor2_gcd_eq_one_iff, TauCeti.isPrimitive_def]
  constructor
  · intro hk
    obtain ⟨x', hx's, hx'⟩ := hk (W.mulVec (Pi.single k 1))
    have hx'k : x' k = 0 := hx's k (by simp)
    have hker : Pi.single k 1 - x' ∈ LinearMap.range M.mulVecLin := by
      rw [hM.range_eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hx',
        sub_self]
    obtain ⟨v, hv⟩ := hker
    refine ⟨{ toFun := fun u ↦ dotProduct u v
              map_add' := fun u1 u2 ↦ add_dotProduct u1 u2 v
              map_smul' := fun c u ↦ smul_dotProduct c u v }, ?_⟩
    have hkj := congrFun hv k
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, hx'k] using hkj
  · rintro ⟨f, hf⟩ y
    let v : Fin (N - 2) → ℤ := fun c ↦ f (Pi.single c 1)
    have hMv : (M.mulVec v) k = 1 := by
      have hMk : M k = ∑ c : Fin (N - 2), M k c • Pi.single c 1 := by
        ext c; simp [Pi.single_apply]
      have h1 : f (M k) = ∑ c : Fin (N - 2), M k c * v c := by
        conv_lhs => rw [hMk]
        rw [map_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      simpa [Matrix.mulVec, dotProduct, hf] using h1.symm
    obtain ⟨x, hx⟩ := hsurj y
    refine ⟨x - x k • M.mulVec v, fun j hj ↦ ?_, ?_⟩
    · have hjk : j = k := by simpa using hj
      subst hjk; simp [hMv]
    · have h0 : W.mulVec (M.mulVec v) = 0 := by
        have hv : M.mulVecLin v ∈ LinearMap.ker W.mulVecLin := hM.range_eq_ker ▸ ⟨v, rfl⟩
        exact LinearMap.mem_ker.mp hv
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h0, smul_zero, sub_zero]
      exact hx

/-- Under admissibility, every row `e_j` of a kernel basis `M` is primitive in `ℤ^{N-2}`. -/
theorem IsAdmissibleWeight.isPrimitive_row {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (j : Fin N) : TauCeti.IsPrimitive (M j) :=
  (isWellFormedWeight_iff_forall_isPrimitive hW.isStandardWeight hM).mp hW.wellFormed j

/-- Under admissibility, no row vector `e_p` is a positive real scalar multiple of another row
vector `e_q` (`p ≠ q`). In particular, the `N` rows `e₁, ..., e_N` generate `N` pairwise distinct
rays in `ℝ^{N-2}`. -/
theorem IsAdmissibleWeight.row_not_pos_smul {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {p q : Fin N} (hpq : p ≠ q) {c : ℝ} (hc : 0 < c) :
    (fun k ↦ (M p k : ℝ)) ≠ c • (fun k ↦ (M q k : ℝ)) := by
  intro heq
  let z : Fin N → ℝ := fun j ↦ if j = p then 1 else if j = q then -c else 0
  have hz : (∑ j : Fin N, z j • (fun k ↦ (M j k : ℝ))) = 0 := by
    ext k
    simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h1 : ∀ j : Fin N,
        (if j = p then (1 : ℝ) else if j = q then -c else 0) * (M j k : ℝ) =
          (if j = p then (M p k : ℝ) else 0) + (if j = q then -c * (M q k : ℝ) else 0) := by
      intro j
      by_cases hjp : j = p
      · subst hjp; simp [hpq]
      · by_cases hjq : j = q
        · subst hjq; simp [hjp]
        · simp [hjp, hjq]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hk := congrFun heq k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    linarith
  obtain ⟨s, t, hst⟩ := (hM.sum_smul_row_eq_zero_iff hW.isStandardWeight z).mp hz
  have hphi_p : s * (W 0 p : ℝ) + t * (W 1 p : ℝ) = 1 := by
    have := hst p; simp [z] at this; linarith
  have hphi_q : s * (W 0 q : ℝ) + t * (W 1 q : ℝ) = -c := by
    have := hst q; simp [z, hpq.symm] at this; linarith
  have hphi_other : ∀ j : Fin N, j ≠ p → j ≠ q → s * (W 0 j : ℝ) + t * (W 1 j : ℝ) = 0 := by
    intro j hjp hjq
    have := hst j; simp [z, hjp, hjq] at this; linarith
  have hN : 4 ≤ N := hW.four_le
  have hex : ∃ j0 : Fin N, j0 ≠ p ∧ j0 ≠ q := by
    have hlt : ({p, q} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
      have hle : ({p, q} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj0
    exact ⟨j0, hj0.1, hj0.2⟩
  obtain ⟨j0, hj0p, hj0q⟩ := hex
  obtain ⟨u, v, huv⟩ := (hasStrictlyConvexColumns_iff W).mp hW.strictlyConvex
  have hcol_same : ∀ j : Fin N, j ≠ p → j ≠ q →
      ∃ r : ℝ, 0 < r ∧ (W 0 j : ℝ) = r * (W 0 j0 : ℝ) ∧ (W 1 j : ℝ) = r * (W 1 j0 : ℝ) := by
    intro j hjp hjq
    have h0 := hphi_other j hjp hjq
    have h00 := hphi_other j0 hj0p hj0q
    have hst_ne : s ≠ 0 ∨ t ≠ 0 := by
      by_contra h0'; push Not at h0'; rw [h0'.1, h0'.2] at hphi_p; norm_num at hphi_p
    have hdet : (W 0 j : ℝ) * (W 1 j0 : ℝ) - (W 1 j : ℝ) * (W 0 j0 : ℝ) = 0 := by
      rcases hst_ne with hs | ht
      · apply mul_left_cancel₀ hs
        linear_combination (W 1 j0 : ℝ) * h0 - (W 1 j : ℝ) * h00
      · apply mul_left_cancel₀ ht
        linear_combination -(W 0 j0 : ℝ) * h0 + (W 0 j : ℝ) * h00
    let r : ℝ := (u * (W 0 j : ℝ) + v * (W 1 j : ℝ)) / (u * (W 0 j0 : ℝ) + v * (W 1 j0 : ℝ))
    have hr_pos : 0 < r := div_pos (huv j) (huv j0)
    have hl0 : u * (W 0 j0 : ℝ) + v * (W 1 j0 : ℝ) ≠ 0 := (huv j0).ne'
    refine ⟨r, hr_pos, ?_, ?_⟩
    · dsimp [r]; rw [div_mul_eq_mul_div, eq_div_iff hl0]; linear_combination v * hdet
    · dsimp [r]; rw [div_mul_eq_mul_div, eq_div_iff hl0]; linear_combination -u * hdet
  have hsame_sign : ∀ j : Fin N, j ≠ p → j ≠ q →
      (0 < detColSum W j ↔ 0 < detColSum W j0) ∧ (detColSum W j < 0 ↔ detColSum W j0 < 0) := by
    intro j hjp hjq
    obtain ⟨r, hr, ha, hb⟩ := hcol_same j hjp hjq
    have hmul : (detColSum W j : ℝ) = r * (detColSum W j0 : ℝ) := by
      simp only [detColSum_def, Int.cast_sub, Int.cast_mul, ha, hb]; ring
    constructor
    · constructor <;> intro h
      · have hR : (0 : ℝ) < (detColSum W j : ℝ) := by exact_mod_cast h
        rw [hmul] at hR; exact_mod_cast pos_of_mul_pos_right hR hr.le
      · have hR : (0 : ℝ) < (detColSum W j0 : ℝ) := by exact_mod_cast h
        exact_mod_cast (hmul ▸ mul_pos hr hR : (0 : ℝ) < (detColSum W j : ℝ))
    · constructor <;> intro h
      · have hR : (detColSum W j : ℝ) < 0 := by exact_mod_cast h
        rw [hmul] at hR; exact_mod_cast (by nlinarith : (detColSum W j0 : ℝ) < 0)
      · have hR : (detColSum W j0 : ℝ) < 0 := by exact_mod_cast h
        exact_mod_cast (by nlinarith : (detColSum W j : ℝ) < 0)
  have hphi_sum : s * (sumA W : ℝ) + t * (sumB W : ℝ) = 1 - c := by
    have hsum : s * (sumA W : ℝ) + t * (sumB W : ℝ) =
        ∑ j : Fin N, (s * (W 0 j : ℝ) + t * (W 1 j : ℝ)) := by
      simp only [sumA_def, sumB_def, Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hsum]
    have hsub : ∑ j : Fin N, (s * (W 0 j : ℝ) + t * (W 1 j : ℝ)) =
        (s * (W 0 p : ℝ) + t * (W 1 p : ℝ)) + (s * (W 0 q : ℝ) + t * (W 1 q : ℝ)) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset (Fin N)))]
      · rw [Finset.sum_pair hpq]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hphi_other j hj.1 hj.2
    rw [hsub, hphi_p, hphi_q]; ring
  have hcramer : ∀ j : Fin N,
      (s * (W 0 j : ℝ) + t * (W 1 j : ℝ)) * (u * (sumA W : ℝ) + v * (sumB W : ℝ)) -
      (s * (sumA W : ℝ) + t * (sumB W : ℝ)) * (u * (W 0 j : ℝ) + v * (W 1 j : ℝ)) =
      (s * v - t * u) * (detColSum W j : ℝ) := by
    intro j; simp only [detColSum_def, Int.cast_sub, Int.cast_mul]; ring
  have hl_sum_pos : 0 < u * (sumA W : ℝ) + v * (sumB W : ℝ) := by
    have : u * (sumA W : ℝ) + v * (sumB W : ℝ) =
        ∑ j : Fin N, (u * (W 0 j : ℝ) + v * (W 1 j : ℝ)) := by
      simp only [sumA_def, sumB_def, Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [this]; exact Finset.sum_pos (fun j _ ↦ huv j) ⟨j0, Finset.mem_univ _⟩
  have hc0 := hcramer j0
  rw [hphi_other j0 hj0p hj0q, zero_mul, zero_sub, hphi_sum] at hc0
  have hcp := hcramer p
  rw [hphi_p, one_mul, hphi_sum] at hcp
  have hcq := hcramer q
  rw [hphi_q, hphi_sum] at hcq
  have hdet0_ne : (detColSum W j0 : ℝ) ≠ 0 := by
    exact_mod_cast (isSimplicialWeight_iff W).mp hW.simplicial j0
  have hsv_ne : s * v - t * u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc0
    have h1c : 1 - c = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hc0)).resolve_right (huv j0).ne'
    rw [h0, zero_mul, h1c, zero_mul, sub_zero] at hcp
    exact hl_sum_pos.ne' hcp
  have h1c_ne : 1 - c ≠ 0 := by
    intro h0
    rw [h0, zero_mul, neg_zero] at hc0
    exact mul_ne_zero hsv_ne hdet0_ne hc0.symm
  -- Helper: if one of `{p, q}` has the same `detColSum` sign as `j0`, then the opposite side has
  -- cardinality at most `1`, contradicting `HasPicardRankTwo`.
  have hcontra_of_same : ∀ r1 r2 : Fin N, ({r1, r2} : Set (Fin N)) = {p, q} →
      0 < (detColSum W j0 : ℝ) * (detColSum W r1 : ℝ) → False := by
    intro r1 r2 hrset hprod
    have hmem_other : ∀ j : Fin N, j ≠ r2 → j ≠ r1 → j ≠ p ∧ j ≠ q := by
      intro j hj2 hj1
      have hnot : j ∉ ({r1, r2} : Set (Fin N)) := by simp [hj1, hj2]
      rw [hrset] at hnot
      simpa [not_or] using hnot
    rcases lt_or_gt_of_ne ((isSimplicialWeight_iff W).mp hW.simplicial j0) with hj0_neg | hj0_pos
    · have hr1_neg : detColSum W r1 < 0 := by
        have hR : (detColSum W j0 : ℝ) < 0 := by exact_mod_cast hj0_neg
        exact_mod_cast (by nlinarith : (detColSum W r1 : ℝ) < 0)
      have hsub : sPos W ⊆ {r2} := by
        intro j hj
        rw [Finset.mem_singleton]
        by_contra hj2
        by_cases hj1 : j = r1
        · subst hj1; rw [mem_sPos] at hj; omega
        · obtain ⟨hjp, hjq⟩ := hmem_other j hj2 hj1
          have := (hsame_sign j hjp hjq).2.mpr hj0_neg
          rw [mem_sPos] at hj; omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hcard
      have := ((hasPicardRankTwo_iff W).mp hW.picardRankTwo).1
      omega
    · have hr1_pos : 0 < detColSum W r1 := by
        have hR : (0 : ℝ) < (detColSum W j0 : ℝ) := by exact_mod_cast hj0_pos
        exact_mod_cast (by nlinarith : (0 : ℝ) < (detColSum W r1 : ℝ))
      have hsub : sNeg W ⊆ {r2} := by
        intro j hj
        rw [Finset.mem_singleton]
        by_contra hj2
        by_cases hj1 : j = r1
        · subst hj1; rw [mem_sNeg] at hj; omega
        · obtain ⟨hjp, hjq⟩ := hmem_other j hj2 hj1
          have := (hsame_sign j hjp hjq).1.mpr hj0_pos
          rw [mem_sNeg] at hj; omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hcard
      have := ((hasPicardRankTwo_iff W).mp hW.picardRankTwo).2
      omega
  rcases lt_or_gt_of_ne h1c_ne with h1c_lt | h1c_gt
  · refine hcontra_of_same p q rfl ?_
    have h1 : 0 < (s * v - t * u) * (detColSum W j0 : ℝ) := by rw [← hc0]; nlinarith [huv j0]
    have h2 : 0 < (s * v - t * u) * (detColSum W p : ℝ) := by rw [← hcp]; nlinarith [huv p]
    exact pos_of_mul_pos_right (by nlinarith [mul_pos h1 h2]) (sq_nonneg (s * v - t * u))
  · refine hcontra_of_same q p (Set.pair_comm q p) ?_
    have h1 : (s * v - t * u) * (detColSum W j0 : ℝ) < 0 := by rw [← hc0]; nlinarith [huv j0]
    have h2 : (s * v - t * u) * (detColSum W q : ℝ) < 0 := by rw [← hcq]; nlinarith [huv q]
    exact pos_of_mul_pos_right (by nlinarith [mul_pos_of_neg_of_neg h1 h2])
      (sq_nonneg (s * v - t * u))

/-- Under admissibility, the `N` rows `e₁, ..., e_N` of any kernel basis `M` are pairwise
distinct. -/
theorem IsAdmissibleWeight.row_injective {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    Function.Injective M := by
  intro p q hpq
  by_contra hne
  apply hW.row_not_pos_smul hM hne zero_lt_one
  ext k
  simp [hpq]

end KernelAndDuality

end Papers.arxiv_2310_20458
