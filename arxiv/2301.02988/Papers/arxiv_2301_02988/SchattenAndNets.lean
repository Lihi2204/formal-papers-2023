module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabgyun Jeong, "Sample-size-reduction of
   quantum states for the noisy linear problem", arXiv:2301.02988v1,
   https://arxiv.org/abs/2301.02988v1, DOI: https://doi.org/10.1016/j.aop.2022.169215. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02988.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Schatten Norm Inequalities (Lemma 5) and Pure-State `ε`-Nets (Lemma 2)

This module proves:

1. Exact eigenvalue formulas for Schatten `p`-norms of Hermitian matrices and pure-state
   differences.
2. **Lemma 5** (`main.tex:288-297`, Eq. (18)):
   - Concrete counterexamples (`lemma_5_counterexample_r_gt_p_add_one` and
     `lemma_5_counterexample_r_lt_two`) showing that literal Eq. (18) fails whenever `r > p + 1`
     (at the maximally mixed state `𝟙_d / d`, `d ≥ 2`) or `1 < r < 2` (at a pure state for
     `d = 2, p = 1, r = 3/2`).
   - Sharp repair (`lemma_5_repaired`): for all `2 ≤ r`, `1 ≤ p ≤ r`, `d ≥ 1`, and any density
     matrix `ρ`, `‖ρ - 𝟙_d / d‖_p^r ≤ d^((r - p)/p) * ‖ρ‖_r^r - d^((r - p)/p) / d^(r - 1)`.
   - Exact coincidence with Eq. (18) whenever `r = p + 1` (`lemma_5_eq_paper_when_r_eq_p_add_one`),
     including both `(p = 1, r = 2)` and `(p = 2, r = 3)` used in Lemma 6.
3. **Lemma 2** (`main.tex:148-153`, Eq. (9)):
   - Concrete counterexample (`lemma_2_counterexample_gt_five`) showing that for `ε > 5` and
     `d ≥ 1`, `(5 / ε)^(2d) < 1`, so no pure-state `ε`-net can satisfy `|N| ≤ (5 / ε)^(2d)`.
   - Sharp `ε`-net construction for all `0 < ε ≤ 1` and all `d ≥ 1` (`lemma_2_eps_net_le_one`),
     and for all `0 < ε ≤ 5` and `d ≥ 16` (`lemma_2_eps_net`).
-/

public section

namespace Papers.arxiv_2301_02988

open scoped BigOperators ComplexOrder Matrix NNReal ENNReal
open Cslib.Quantum Matrix Matrix.OrderedSVD MeasureTheory

/-! ### Eigenvalue characterization of Hermitian Schatten norms -/

private theorem diagonal_schattenNorm_rpow {d : ℕ} {p : ℝ} (hp : 0 < p) (lam : Fin d → ℝ) :
    schattenNorm p (Matrix.diagonal (fun i : Fin d => (lam i : ℂ))) ^ p =
      ∑ i : Fin d, |lam i| ^ p := by
  let a : Fin d → ℝ := fun i => |lam i|
  let σ : Equiv.Perm (Fin d) := Tuple.sort (fun i => OrderDual.toDual (a i))
  have hanti : Antitone (a ∘ σ) := fun i j hij =>
    Tuple.monotone_sort (fun k => OrderDual.toDual (a k)) hij
  let Pmat : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => if i = σ j then 1 else 0
  have hPunit : Pmat ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Pmat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      have hne : i ≠ σ k := fun h => hk (by simp [h])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let P : Matrix.unitaryGroup (Fin d) ℂ := ⟨Pmat, hPunit⟩
  let sgn : Fin d → ℂ := fun i => if lam i < 0 then -1 else 1
  have hsgn_unit : Matrix.diagonal sgn ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; by_cases h : lam i < 0 <;> simp [sgn, h]
      · simp [hij, Ne.symm hij]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  let S : Matrix.unitaryGroup (Fin d) ℂ := ⟨Matrix.diagonal sgn, hsgn_unit⟩
  let d' : Fin (min d d) → ℝ := fun k => a (σ (k.cast (Nat.min_self d)))
  have hd'_nonneg : ∀ k, 0 ≤ d' k := fun k => abs_nonneg _
  have hd'_anti : Antitone d' := fun i j hij => hanti hij
  have hfac : Matrix.diagonal (fun i : Fin d => (lam i : ℂ)) =
      ((S * P : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
        rectDiag d d (fun k => (d' k : ℂ)) *
        (P : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    ext i j
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, rectDiag_apply, P, S, Pmat, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single (σ.symm j)]
      · have hcast : (⟨(σ.symm j).val, (σ.symm j).isLt.trans_eq (Nat.min_self d).symm⟩ :
            Fin (min d d)).cast (Nat.min_self d) = σ.symm j := by ext; rfl
        simp only [↓reduceDIte]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          by_cases hij : i = j
          · subst hij
            simp only [Equiv.apply_symm_apply, ↓reduceIte, d', a, hcast, mul_one]
            by_cases hneg : lam i < 0
            · simp [sgn, hneg, abs_of_neg hneg]
            · simp [sgn, hneg, abs_of_nonneg (not_lt.mp hneg)]
          · simp [hij]
        · intro k _ hki
          simp [Ne.symm hki]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        have hne : (k : ℕ) ≠ (σ.symm j : ℕ) := fun h => hk (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      have : j ≠ σ k := fun h => hk (by simp [h])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsing := singVal_eq_of_svd_factorization _ d' hd'_nonneg hd'_anti (S * P) P hfac
  have hrpow : schattenNorm p (Matrix.diagonal (fun i : Fin d => (lam i : ℂ))) ^ p =
      ∑ k : Fin (min d d), singVal (Matrix.diagonal (fun i : Fin d => (lam i : ℂ))) k ^ p := by
    rw [schattenNorm_def, ← Real.rpow_mul
      (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singVal_nonneg _ k) p),
      one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [hrpow, hsing]
  have heq : ∑ k : Fin (min d d), (d' k) ^ p = ∑ k : Fin d, a (σ k) ^ p :=
    Fintype.sum_equiv (finCongr (Nat.min_self d)) _ _ fun k => by rfl
  rw [heq]
  exact Equiv.sum_comp σ (fun i => |lam i| ^ p)

/-- For any Hermitian matrix `A` and `p > 0`, `‖A‖_p^p = ∑ i, |λ_i(A)|^p`. -/
theorem schattenNorm_rpow_eq_sum_abs_eigenvalues_rpow {d : ℕ} {p : ℝ} (hp : 0 < p)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    schattenNorm p A ^ p = ∑ i : Fin d, |hA.eigenvalues i| ^ p := by
  have hspec : A = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      ((star hA.eigenvectorUnitary : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  conv_lhs => rw [hspec]
  rw [schattenNorm_unitary_mul_mul_unitary]
  exact diagonal_schattenNorm_rpow hp hA.eigenvalues

/-- For a Hermitian matrix `A` and scalar `c : ℝ`, `‖A - c • 1‖_p^p = ∑ i, |λ_i(A) - c|^p`. -/
theorem schattenNorm_sub_scalar_rpow_eq_sum_abs_eigenvalues {d : ℕ} {p : ℝ} (hp : 0 < p)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (c : ℝ) :
    schattenNorm p (A - (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) ^ p =
      ∑ i : Fin d, |hA.eigenvalues i - c| ^ p := by
  let U := hA.eigenvectorUnitary
  have hU : (U : Matrix (Fin d) (Fin d) ℂ) *
      ((star U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.property
  have hspec : A = (U : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      ((star U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hsub : A - (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      (U : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => ((hA.eigenvalues i - c : ℝ) : ℂ)) *
        ((star U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := by
    have hdiag : Matrix.diagonal (fun i : Fin d => ((hA.eigenvalues i - c : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) - (c : ℂ) • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, ← hspec, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU]
  rw [hsub, schattenNorm_unitary_mul_mul_unitary]
  exact diagonal_schattenNorm_rpow hp (fun i => hA.eigenvalues i - c)

/-- For a positive semidefinite matrix `A`, `‖A‖_3^3 = Re(Tr(A^3))`. -/
theorem schattenNorm_three_cube_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) :
    schattenNorm 3 A ^ 3 = (A ^ 3).trace.re := by
  have hH : A.IsHermitian := hA.isHermitian
  have hpow : schattenNorm 3 A ^ (3 : ℝ) = ∑ i : Fin d, |hH.eigenvalues i| ^ (3 : ℝ) :=
    schattenNorm_rpow_eq_sum_abs_eigenvalues_rpow (by norm_num) hH
  have htr := hH.trace_pow_eq_sum_eigenvalues_pow 3
  have hre := congrArg Complex.re htr
  rw [hre, Complex.re_sum]
  have h3 : schattenNorm 3 A ^ (3 : ℕ) = schattenNorm 3 A ^ (3 : ℝ) :=
    (Real.rpow_natCast (schattenNorm 3 A) 3).symm
  rw [h3, hpow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnn : 0 ≤ hH.eigenvalues i := hA.eigenvalues_nonneg i
  rw [abs_of_nonneg hnn, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcast : ((hH.eigenvalues i : ℂ) ^ 3).re = hH.eigenvalues i ^ 3 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact hcast.symm

/-- For a `2 × 2` traceless Hermitian matrix `A` and `p > 0`,
`‖A‖_p = 2^(1/p - 1/2) * ‖A‖_2`. -/
theorem schattenNorm_two_by_two_traceless {p : ℝ} (hp : 0 < p)
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) (htr : A.trace = 0) :
    schattenNorm p A = (2 : ℝ) ^ (1 / p - 1 / 2) * schattenNorm 2 A := by
  have hsum_eig : hA.eigenvalues 0 + hA.eigenvalues 1 = 0 := by
    have ht := hA.trace_eq_sum_eigenvalues
    rw [htr, Fin.sum_univ_two] at ht
    have hre := congrArg Complex.re ht
    simpa using hre.symm
  have habs_eq : |hA.eigenvalues 1| = |hA.eigenvalues 0| := by
    have : hA.eigenvalues 1 = -hA.eigenvalues 0 := by linarith
    rw [this, abs_neg]
  have hp_eq : schattenNorm p A ^ p = 2 * |hA.eigenvalues 0| ^ p := by
    rw [schattenNorm_rpow_eq_sum_abs_eigenvalues_rpow hp hA, Fin.sum_univ_two, habs_eq, two_mul]
  have h2_eq : schattenNorm 2 A ^ (2 : ℝ) = 2 * |hA.eigenvalues 0| ^ (2 : ℝ) := by
    rw [schattenNorm_rpow_eq_sum_abs_eigenvalues_rpow (by norm_num) hA, Fin.sum_univ_two,
      habs_eq, two_mul]
  have hp_val : schattenNorm p A = (2 : ℝ) ^ (1 / p) * |hA.eigenvalues 0| := by
    have h := congrArg (fun x : ℝ => x ^ (1 / p)) hp_eq
    change (schattenNorm p A ^ p) ^ (1 / p) = (2 * |hA.eigenvalues 0| ^ p) ^ (1 / p) at h
    rw [← Real.rpow_mul (schattenNorm_nonneg p A), mul_one_div_cancel hp.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (abs_nonneg _) p),
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at h
    exact h
  have h2_val : schattenNorm 2 A = (2 : ℝ) ^ (1 / 2 : ℝ) * |hA.eigenvalues 0| := by
    have h := congrArg (fun x : ℝ => x ^ (1 / 2 : ℝ)) h2_eq
    change (schattenNorm 2 A ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      (2 * |hA.eigenvalues 0| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) at h
    have h21 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [← Real.rpow_mul (schattenNorm_nonneg 2 A), h21, Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (abs_nonneg _) 2),
      ← Real.rpow_mul (abs_nonneg _), h21, Real.rpow_one] at h
    exact h
  rw [hp_val, h2_val, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

/-- Rank-1 matrix `u ⊗ vᴴ` has Schatten `p`-norm equal to `‖u‖ * ‖v‖` (for `p > 0`). -/
theorem schattenNorm_vecMulVec {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u v : EuclideanSpace ℂ (Fin d)) :
    schattenNorm p (Matrix.of fun i j => u.ofLp i * star (v.ofLp j)) = ‖u‖ * ‖v‖ := by
  let A : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => u.ofLp i * star (v.ofLp j)
  change schattenNorm p A = ‖u‖ * ‖v‖
  by_cases hu : u = 0
  · subst hu
    have hA : A = 0 := by ext i j; simp [A]
    rw [hA, schattenNorm_zero hp, norm_zero, zero_mul]
  by_cases hv : v = 0
  · subst hv
    have hA : A = 0 := by ext i j; simp [A]
    rw [hA, schattenNorm_zero hp, norm_zero, mul_zero]
  have htr : RCLike.re (Aᴴ * A).trace = (‖u‖ * ‖v‖) ^ 2 := by
    simp only [A, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, RCLike.re_to_complex]
    rw [Complex.re_sum]
    have h1 : ∀ i : Fin d, ∑ j : Fin d,
        star (u.ofLp j * star (v.ofLp i)) * (u.ofLp j * star (v.ofLp i)) =
        (∑ j : Fin d, ((‖u.ofLp j‖ ^ 2 : ℝ) : ℂ)) * ((‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hu' : star (u.ofLp j) * u.ofLp j = ((‖u.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hv' : v.ofLp i * star (v.ofLp i) = ((‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc star (u.ofLp j * star (v.ofLp i)) * (u.ofLp j * star (v.ofLp i))
          = (star (u.ofLp j) * u.ofLp j) * (v.ofLp i * star (v.ofLp i)) := by
            simp only [star_mul, star_star]; ring
        _ = ((‖u.ofLp j‖ ^ 2 : ℝ) : ℂ) * ((‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by rw [hu', hv']
    have hsum_re : ∀ i : Fin d, (∑ j : Fin d,
        star (u.ofLp j * star (v.ofLp i)) * (u.ofLp j * star (v.ofLp i))).re =
        (∑ j : Fin d, ‖u.ofLp j‖ ^ 2) * ‖v.ofLp i‖ ^ 2 := fun i => by
      rw [h1 i, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hsum_re, ← Finset.mul_sum]
    rw [← EuclideanSpace.norm_sq_eq u, ← EuclideanSpace.norm_sq_eq v, mul_pow]
  have hrank : A.rank ≤ 1 := by
    have hrange : LinearMap.range (Matrix.toEuclideanLin A) ≤ Submodule.span ℂ {u} := by
      rintro y ⟨x, rfl⟩
      have hAx : Matrix.toEuclideanLin A x = (∑ j : Fin d, star (v.ofLp j) * x.ofLp j) • u := by
        ext i
        change (A *ᵥ x.ofLp) i = ((∑ j : Fin d, star (v.ofLp j) * x.ofLp j) • u).ofLp i
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hAx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact le_trans (Submodule.finrank_mono hrange) (finrank_span_le_card {u})
  have hzero : ∀ k : Fin (min d d), 1 ≤ (k : ℕ) → singVal A k = 0 := by
    intro k hk
    have h1 : A.rank ≤ (k : ℕ) := le_trans hrank hk
    exact (singVal_eq_zero_iff_rank_le A k).mpr h1
  have hd_pos : 0 < min d d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    exact hu (Subsingleton.elim u 0)
  have hsq_sum : ∑ k : Fin (min d d), singVal A k ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [sum_sq_singVal_eq_re_trace_conjTranspose_mul, htr]
  rw [Finset.sum_eq_single ⟨0, hd_pos⟩] at hsq_sum
  · have hs0 : singVal A ⟨0, hd_pos⟩ = ‖u‖ * ‖v‖ := by
      have hnn1 : 0 ≤ singVal A ⟨0, hd_pos⟩ := singVal_nonneg A _
      have hnn2 : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
      nlinarith
    rw [schattenNorm_def, Finset.sum_eq_single ⟨0, hd_pos⟩]
    · rw [hs0, ← Real.rpow_mul (mul_nonneg (norm_nonneg u) (norm_nonneg v)),
        mul_one_div_cancel hp.ne', Real.rpow_one]
    · intro k _ hk
      have hk1 : 1 ≤ (k : ℕ) := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
      rw [hzero k hk1, Real.zero_rpow hp.ne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have hk1 : 1 ≤ (k : ℕ) := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
    rw [hzero k hk1, zero_pow (by norm_num)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Trace distance between two pure states is bounded by `2 ‖ψ - φ‖`. -/
theorem schattenNorm_one_pureState_sub_le {d : ℕ} {ψ φ : EuclideanSpace ℂ (Fin d)}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    schattenNorm 1 (pureState ψ - pureState φ) ≤ 2 * ‖ψ - φ‖ := by
  let M₁ : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => (ψ - φ).ofLp i * star (ψ.ofLp j)
  let M₂ : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => φ.ofLp i * star ((ψ - φ).ofLp j)
  have hdecomp : pureState ψ - pureState φ = M₁ + M₂ := by
    ext i j
    simp only [M₁, M₂, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, pureState_apply,
      PiLp.sub_apply, star_sub]
    ring
  rw [hdecomp]
  calc schattenNorm 1 (M₁ + M₂)
      ≤ schattenNorm 1 M₁ + schattenNorm 1 M₂ := schattenNorm_add_le le_rfl M₁ M₂
    _ = ‖ψ - φ‖ * ‖ψ‖ + ‖φ‖ * ‖ψ - φ‖ := by
        rw [schattenNorm_vecMulVec zero_lt_one (ψ - φ) ψ,
          schattenNorm_vecMulVec zero_lt_one φ (ψ - φ)]
    _ = 2 * ‖ψ - φ‖ := by rw [hψ, hφ]; ring

/-- Schatten `p`-norm of the difference of two pure states is at most `2^(1/p)` (`main.tex:341`). -/
theorem schattenNorm_pureState_sub_le_two_rpow {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {ψ φ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    schattenNorm p (pureState ψ - pureState φ) ≤ (2 : ℝ) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let A : Matrix (Fin d) (Fin d) ℂ := pureState ψ - pureState φ
  have hH : A.IsHermitian :=
    (posSemidef_pureState ψ).isHermitian.sub (posSemidef_pureState φ).isHermitian
  have hrank : A.rank ≤ 2 := by
    have hrange : LinearMap.range (Matrix.toEuclideanLin A) ≤
        Submodule.span ℂ ({ψ, φ} : Set _) := by
      rintro y ⟨x, rfl⟩
      have hAx : Matrix.toEuclideanLin A x =
          (∑ j, star (ψ.ofLp j) * x.ofLp j) • ψ - (∑ j, star (φ.ofLp j) * x.ofLp j) • φ := by
        ext i
        change (A *ᵥ x.ofLp) i = _
        simp only [Matrix.mulVec, dotProduct, A, Matrix.sub_apply, pureState_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hAx]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert ψ {φ})))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem ψ rfl)))
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    let S : Finset (EuclideanSpace ℂ (Fin d)) := {ψ, φ}
    have hS : (S : Set (EuclideanSpace ℂ (Fin d))) = {ψ, φ} := by simp [S]
    rw [← hS] at hrange
    have hle : Module.finrank ℂ (Submodule.span ℂ (S : Set (EuclideanSpace ℂ (Fin d)))) ≤
        S.card := by
      simpa using finrank_span_le_card (R := ℂ) (S : Set (EuclideanSpace ℂ (Fin d)))
    have h2 : S.card ≤ 2 := (Finset.card_insert_le ψ {φ}).trans (by simp)
    exact le_trans (Submodule.finrank_mono hrange) (le_trans hle h2)
  have hop : spectralOpNorm A ≤ 1 := by
    rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have hre_le : ∀ w : EuclideanSpace ℂ (Fin d),
        |RCLike.re (inner ℂ w (Matrix.toEuclideanLin A w))| ≤ ‖w‖ ^ 2 := by
      intro w
      have hAw : Matrix.toEuclideanLin A w = inner ℂ ψ w • ψ - inner ℂ φ w • φ := by
        ext i
        change (A *ᵥ w.ofLp) i = _
        simp only [Matrix.mulVec, dotProduct, A, Matrix.sub_apply, pureState_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
          Pi.star_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hAw, inner_sub_right, inner_smul_right, inner_smul_right]
      have h1 : inner ℂ ψ w * inner ℂ w ψ = ((‖inner ℂ ψ w‖ ^ 2 : ℝ) : ℂ) := by
        have hc : inner ℂ w ψ = (starRingEnd ℂ) (inner ℂ ψ w) :=
          (inner_conj_symm (𝕜 := ℂ) w ψ).symm
        rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : inner ℂ φ w * inner ℂ w φ = ((‖inner ℂ φ w‖ ^ 2 : ℝ) : ℂ) := by
        have hc : inner ℂ w φ = (starRingEnd ℂ) (inner ℂ φ w) :=
          (inner_conj_symm (𝕜 := ℂ) w φ).symm
        rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre : RCLike.re (inner ℂ ψ w * inner ℂ w ψ - inner ℂ φ w * inner ℂ w φ) =
          ‖inner ℂ ψ w‖ ^ 2 - ‖inner ℂ φ w‖ ^ 2 := by
        rw [h1, h2]
        simp only [RCLike.re_to_complex, Complex.sub_re, Complex.ofReal_re]
      rw [hre]
      have hb1 : ‖inner ℂ ψ w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        have := norm_inner_le_norm (𝕜 := ℂ) ψ w
        rw [hψ, one_mul] at this
        nlinarith [norm_nonneg (inner ℂ ψ w), norm_nonneg w]
      have hb2 : ‖inner ℂ φ w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        have := norm_inner_le_norm (𝕜 := ℂ) φ w
        rw [hφ, one_mul] at this
        nlinarith [norm_nonneg (inner ℂ φ w), norm_nonneg w]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ‖inner ℂ ψ w‖, sq_nonneg ‖inner ℂ φ w‖]
    have heig_le : ∀ i : Fin d, |hH.eigenvalues i| ≤ 1 := by
      intro i
      have hi := hre_le (hH.eigenvectorBasis i)
      have hnorm_e : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have hmv : Matrix.toEuclideanLin A (hH.eigenvectorBasis i) =
          (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
        ext j
        change (A *ᵥ (hH.eigenvectorBasis i).ofLp) j = _
        have := congrFun (hH.mulVec_eigenvectorBasis i) j
        simpa [PiLp.smul_apply, Complex.real_smul] using this
      rw [hmv, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm_e] at hi
      simpa using hi
    have hAx_sq : ‖Matrix.toEuclideanLin A x‖ ^ 2 =
        ∑ i : Fin d, |hH.eigenvalues i| ^ 2 * ‖inner ℂ (hH.eigenvectorBasis i) x‖ ^ 2 := by
      rw [← hH.eigenvectorBasis.sum_sq_norm_inner_right (Matrix.toEuclideanLin A x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsym : inner ℂ (hH.eigenvectorBasis i) (Matrix.toEuclideanLin A x) =
          (hH.eigenvalues i : ℂ) * inner ℂ (hH.eigenvectorBasis i) x := by
        have hadj : LinearMap.adjoint (Matrix.toEuclideanLin A) = Matrix.toEuclideanLin A := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
        rw [← LinearMap.adjoint_inner_left, hadj]
        have hmv : Matrix.toEuclideanLin A (hH.eigenvectorBasis i) =
            (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
          ext j
          change (A *ᵥ (hH.eigenvectorBasis i).ofLp) j = _
          have := congrFun (hH.mulVec_eigenvectorBasis i) j
          simpa [PiLp.smul_apply, Complex.real_smul] using this
        rw [hmv, inner_smul_left]
        simp
      rw [hsym, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hnorm_sq : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hAx_sq, ← hH.eigenvectorBasis.sum_sq_norm_inner_right x]
      refine Finset.sum_le_sum fun i _ => ?_
      have hsq : |hH.eigenvalues i| ^ 2 ≤ 1 := by
        have := heig_le i
        nlinarith [abs_nonneg (hH.eigenvalues i)]
      nlinarith [sq_nonneg ‖inner ℂ (hH.eigenvectorBasis i) x‖]
    change ‖Matrix.toEuclideanLin A x‖ ≤ ‖x‖
    nlinarith [norm_nonneg (Matrix.toEuclideanLin A x), norm_nonneg x]
  have hsum : ∑ k : Fin (min d d), singVal A k ^ p ≤ 2 := by
    let S : Finset (Fin (min d d)) := Finset.univ.filter fun k => (k : ℕ) < 2
    have hcard : S.card ≤ 2 := by
      have hle : S.card ≤ (Finset.range 2).card := by
        refine Finset.card_le_card_of_injOn (fun k => (k : ℕ)) ?_ ?_
        · intro k hk
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        · intro a _ b _ h; exact Fin.ext h
      simpa using hle
    have hsplit : ∑ k : Fin (min d d), singVal A k ^ p = ∑ k ∈ S, singVal A k ^ p := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      have hk2 : 2 ≤ (k : ℕ) := not_lt.mp (by simpa [S] using hk)
      have hz : singVal A k = 0 :=
        (singVal_eq_zero_iff_rank_le A k).mpr (le_trans hrank hk2)
      rw [hz, Real.zero_rpow hp0.ne']
    rw [hsplit]
    calc ∑ k ∈ S, singVal A k ^ p
        ≤ ∑ _k ∈ S, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 : singVal A k ≤ 1 := le_trans (singVal_le_spectralOpNorm A k) hop
          exact Real.rpow_le_one (singVal_nonneg A k) h1 hp0.le
      _ = (S.card : ℝ) := by simp
      _ ≤ 2 := by exact_mod_cast hcard
  rw [schattenNorm_def]
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singVal_nonneg A k) p) hsum (by positivity)

/-! ### Lemma 5 (`main.tex:288-297`, Eq. (18)): Repair and Counterexamples -/

private theorem rpow_le_self_of_mem_Icc {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hα : 1 ≤ α) :
    x ^ α ≤ x := by
  by_cases h0 : x = 0
  · subst h0; rw [Real.zero_rpow (by linarith : α ≠ 0)]
  · have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hx1 hα

/-- Pointwise elementary inequality `|u|^r ≤ (1 + u)^r - 1 - r * u` for all `r ≥ 2` and `u ≥ -1`. -/
private theorem abs_rpow_le_one_add_rpow_sub {r u : ℝ} (hr : 2 ≤ r) (hu : -1 ≤ u) :
    |u| ^ r ≤ (1 + u) ^ r - 1 - r * u := by
  have hr1 : 1 ≤ r - 1 := by linarith
  by_cases h0 : 0 ≤ u
  · rw [abs_of_nonneg h0]
    let g : ℝ → ℝ := fun x => (1 + x) ^ r - 1 - r * x - x ^ r
    have hg0 : g 0 = 0 := by
      simp [g, Real.zero_rpow (by linarith : r ≠ 0)]
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact ((continuousOn_const.add continuousOn_id).rpow_const (fun _ _ => Or.inr (by linarith))
          |>.sub continuousOn_const |>.sub (continuousOn_const.mul continuousOn_id)
          |>.sub (continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith))))
      · intro x hx
        have hx0 : 0 < x := by simpa [interior_Ici] using hx
        have h1 : HasDerivAt (fun y : ℝ => (1 + y) ^ r) (r * (1 + x) ^ (r - 1)) x := by
          have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const (p := r)
            (Or.inl (by linarith : 1 + x ≠ 0))
          exact this.congr_deriv (by dsimp; ring)
        have h2 : HasDerivAt (fun y : ℝ => y ^ r) (r * x ^ (r - 1)) x := by
          have := (hasDerivAt_id x).rpow_const (p := r) (Or.inl hx0.ne')
          exact this.congr_deriv (by dsimp; ring)
        have hd : HasDerivAt g (r * ((1 + x) ^ (r - 1) - 1 - x ^ (r - 1))) x := by
          have h3 := (((h1.sub (hasDerivAt_const x (1 : ℝ))).sub
            ((hasDerivAt_id x).const_mul r)).sub h2)
          exact h3.congr_deriv (by ring)
        exact hd.differentiableAt.differentiableWithinAt
      · intro x hx
        have hx0 : 0 < x := by simpa [interior_Ici] using hx
        have h1 : HasDerivAt (fun y : ℝ => (1 + y) ^ r) (r * (1 + x) ^ (r - 1)) x := by
          have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const (p := r)
            (Or.inl (by linarith : 1 + x ≠ 0))
          exact this.congr_deriv (by dsimp; ring)
        have h2 : HasDerivAt (fun y : ℝ => y ^ r) (r * x ^ (r - 1)) x := by
          have := (hasDerivAt_id x).rpow_const (p := r) (Or.inl hx0.ne')
          exact this.congr_deriv (by dsimp; ring)
        have hd : HasDerivAt g (r * ((1 + x) ^ (r - 1) - 1 - x ^ (r - 1))) x := by
          have h3 := (((h1.sub (hasDerivAt_const x (1 : ℝ))).sub
            ((hasDerivAt_id x).const_mul r)).sub h2)
          exact h3.congr_deriv (by ring)
        rw [hd.deriv]
        have hsuper : 1 + x ^ (r - 1) ≤ (1 + x) ^ (r - 1) := by
          have h1x : 1 ≤ 1 + x := by linarith
          have ha : (1 / (1 + x)) ^ (r - 1) ≤ 1 / (1 + x) :=
            rpow_le_self_of_mem_Icc (by positivity) (div_le_one_of_le₀ h1x (by positivity)) hr1
          have hb : (x / (1 + x)) ^ (r - 1) ≤ x / (1 + x) :=
            rpow_le_self_of_mem_Icc (by positivity)
              (div_le_one_of_le₀ (by linarith) (by positivity)) hr1
          have hsum : (1 / (1 + x)) ^ (r - 1) + (x / (1 + x)) ^ (r - 1) ≤ 1 := by
            calc (1 / (1 + x)) ^ (r - 1) + (x / (1 + x)) ^ (r - 1)
                ≤ 1 / (1 + x) + x / (1 + x) := add_le_add ha hb
              _ = 1 := by field_simp
          rw [Real.div_rpow (by positivity) (by positivity), Real.one_rpow,
            Real.div_rpow hx0.le (by positivity), ← add_div,
            div_le_one (Real.rpow_pos_of_pos (by linarith) _)] at hsum
          exact hsum
        have hr0 : 0 ≤ r := by linarith
        nlinarith
    have hge := hmono (Set.mem_Ici.mpr le_rfl) h0 h0
    rw [hg0] at hge
    dsimp only [g] at hge
    linarith
  · push Not at h0
    let v : ℝ := -u
    have hv0 : 0 ≤ v := by linarith
    have hv1 : v ≤ 1 := by linarith
    have habs : |u| = v := by rw [abs_of_neg h0]
    rw [habs]
    have heq : (1 + u) ^ r - 1 - r * u = (1 - v) ^ r - 1 + r * v := by
      simp only [v]; ring_nf
    rw [heq]
    let h : ℝ → ℝ := fun x => (1 - x) ^ r - 1 + r * x - x ^ r
    have hh0 : h 0 = 0 := by simp [h, Real.zero_rpow (by linarith : r ≠ 0)]
    have hmono : MonotoneOn h (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact ((continuousOn_const.sub continuousOn_id).rpow_const
            (fun _ _ => Or.inr (by linarith))
          |>.sub continuousOn_const |>.add (continuousOn_const.mul continuousOn_id)
          |>.sub (continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith))))
      · intro x hx
        have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hx
        have h1x : 1 - x ≠ 0 := by linarith [hx'.2]
        have h1 : HasDerivAt (fun y : ℝ => (1 - y) ^ r) (-(r * (1 - x) ^ (r - 1))) x := by
          have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := r)
            (Or.inl h1x)
          exact this.congr_deriv (by dsimp; ring)
        have h2 : HasDerivAt (fun y : ℝ => y ^ r) (r * x ^ (r - 1)) x := by
          have := (hasDerivAt_id x).rpow_const (p := r) (Or.inl hx'.1.ne')
          exact this.congr_deriv (by dsimp; ring)
        have hd : HasDerivAt h (r * (1 - (1 - x) ^ (r - 1) - x ^ (r - 1))) x := by
          have h3 := (((h1.sub (hasDerivAt_const x (1 : ℝ))).add
            ((hasDerivAt_id x).const_mul r)).sub h2)
          exact h3.congr_deriv (by ring)
        exact hd.differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hx
        have h1x : 1 - x ≠ 0 := by linarith [hx'.2]
        have h1 : HasDerivAt (fun y : ℝ => (1 - y) ^ r) (-(r * (1 - x) ^ (r - 1))) x := by
          have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := r)
            (Or.inl h1x)
          exact this.congr_deriv (by dsimp; ring)
        have h2 : HasDerivAt (fun y : ℝ => y ^ r) (r * x ^ (r - 1)) x := by
          have := (hasDerivAt_id x).rpow_const (p := r) (Or.inl hx'.1.ne')
          exact this.congr_deriv (by dsimp; ring)
        have hd : HasDerivAt h (r * (1 - (1 - x) ^ (r - 1) - x ^ (r - 1))) x := by
          have h3 := (((h1.sub (hasDerivAt_const x (1 : ℝ))).add
            ((hasDerivAt_id x).const_mul r)).sub h2)
          exact h3.congr_deriv (by ring)
        rw [hd.deriv]
        have ha : (1 - x) ^ (r - 1) ≤ 1 - x :=
          rpow_le_self_of_mem_Icc (by linarith [hx'.2]) (by linarith [hx'.1]) hr1
        have hb : x ^ (r - 1) ≤ x :=
          rpow_le_self_of_mem_Icc hx'.1.le hx'.2.le hr1
        have hr0 : 0 ≤ r := by linarith
        nlinarith
    have hge := hmono ⟨le_rfl, zero_le_one⟩ ⟨hv0, hv1⟩ hv0
    rw [hh0] at hge
    dsimp only [h] at hge
    linarith

/-- **Lemma 5 (sharp repaired statement, `main.tex:288-297`)**:
For all `1 ≤ p ≤ r` with `2 ≤ r`, `d ≥ 1`, and any quantum state (density matrix) `ρ`,
`‖ρ - 𝟙_d / d‖_p^r ≤ d^((r - p)/p) * ‖ρ‖_r^r - d^((r - p)/p) / d^(r - 1)`. -/
theorem lemma_5_repaired {d : ℕ} (hd : 0 < d) {p r : ℝ} (hp : 1 ≤ p) (hpr : p ≤ r) (hr : 2 ≤ r)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    schattenNorm p (ρ - maximallyMixedState d) ^ r ≤
      (d : ℝ) ^ ((r - p) / p) * schattenNorm r ρ ^ r -
        (d : ℝ) ^ ((r - p) / p) / (d : ℝ) ^ (r - 1) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hr0 : 0 < r := lt_of_lt_of_le hp0 hpr
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  -- Step 1: Hölder's inequality between Schatten `p`-norm and Schatten `r`-norm:
  -- `‖A‖_p^r ≤ d^((r - p)/p) * ‖A‖_r^r`.
  have hholder : schattenNorm p (ρ - maximallyMixedState d) ^ r ≤
      (d : ℝ) ^ ((r - p) / p) * schattenNorm r (ρ - maximallyMixedState d) ^ r := by
    let A := ρ - maximallyMixedState d
    by_cases hpr_eq : p = r
    · subst hpr_eq
      rw [sub_self, zero_div, Real.rpow_zero, one_mul]
    have hpr_lt : p < r := lt_of_le_of_ne hpr hpr_eq
    have hq_gt : 1 < r / p := (one_lt_div hp0).mpr hpr_lt
    let q : ℝ := r / p
    let q' : ℝ := q / (q - 1)
    have hconj : q.HolderConjugate q' := by
      refine Real.holderConjugate_iff.mpr ⟨hq_gt, ?_⟩
      dsimp only [q']
      have hq0 : q ≠ 0 := by linarith
      have hq1 : q - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hsum_holder : ∑ k : Fin (min d d), singVal A k ^ p * (1 : ℝ) ≤
        (∑ k : Fin (min d d), (singVal A k ^ p) ^ q) ^ (1 / q) *
          (∑ _k : Fin (min d d), (1 : ℝ) ^ q') ^ (1 / q') := by
      have h := Real.inner_le_Lp_mul_Lq Finset.univ (fun k => singVal A k ^ p) (fun _ => (1 : ℝ))
        hconj
      simpa only [abs_of_nonneg (Real.rpow_nonneg (singVal_nonneg A _) p), abs_one] using h
    have hpow_q : ∀ k : Fin (min d d), (singVal A k ^ p) ^ q = singVal A k ^ r := fun k => by
      rw [← Real.rpow_mul (singVal_nonneg A k)]
      congr 1
      dsimp only [q]
      field_simp
    simp_rw [mul_one, hpow_q, Real.one_rpow] at hsum_holder
    have hcard : (∑ _k : Fin (min d d), (1 : ℝ)) = (d : ℝ) := by simp
    rw [hcard] at hsum_holder
    have hrpow_r : (∑ k : Fin (min d d), singVal A k ^ p) ^ (r / p) ≤
        (d : ℝ) ^ ((r - p) / p) * (∑ k : Fin (min d d), singVal A k ^ r) := by
      have h1 := Real.rpow_le_rpow
        (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singVal_nonneg A k) p)
        hsum_holder (by positivity : 0 ≤ r / p)
      rw [Real.mul_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singVal_nonneg A k) r) _)
        (Real.rpow_nonneg hd_pos.le _),
        ← Real.rpow_mul (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singVal_nonneg A k) r),
        ← Real.rpow_mul hd_pos.le] at h1
      have hq_inv : 1 / q * (r / p) = 1 := by dsimp only [q]; field_simp
      have hq'_exp : 1 / q' * (r / p) = (r - p) / p := by
        dsimp only [q', q]
        have : r - p ≠ 0 := by linarith
        field_simp
      rw [hq_inv, Real.rpow_one, hq'_exp, mul_comm] at h1
      exact h1
    have hL : schattenNorm p A ^ r = (∑ k : Fin (min d d), singVal A k ^ p) ^ (r / p) := by
      rw [schattenNorm_def, ← Real.rpow_mul
        (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singVal_nonneg A k) p), one_div_mul_eq_div]
    have hR : schattenNorm r A ^ r = ∑ k : Fin (min d d), singVal A k ^ r := by
      rw [schattenNorm_def, ← Real.rpow_mul
        (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singVal_nonneg A k) r),
        one_div_mul_cancel hr0.ne', Real.rpow_one]
    rw [hL, hR]
    exact hrpow_r
  -- Step 2: Eigenvalue bound `‖ρ - 𝟙_d / d‖_r^r ≤ ‖ρ‖_r^r - d^(1 - r)`.
  have heig_bound : schattenNorm r (ρ - maximallyMixedState d) ^ r ≤
      schattenNorm r ρ ^ r - 1 / (d : ℝ) ^ (r - 1) := by
    have hmax : maximallyMixedState d =
        (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [maximallyMixedState_eq_smul_one]
      push_cast; rfl
    rw [hmax, schattenNorm_sub_scalar_rpow_eq_sum_abs_eigenvalues hr0 hH,
      schattenNorm_rpow_eq_sum_abs_eigenvalues_rpow hr0 hH]
    have hsum_eig : ∑ i : Fin d, hH.eigenvalues i = 1 := by
      have htr := hH.trace_eq_sum_eigenvalues
      rw [hρ.trace_eq_one] at htr
      have hre := congrArg Complex.re htr
      simpa using hre.symm
    have hterm : ∀ i : Fin d,
        |hH.eigenvalues i - (d : ℝ)⁻¹| ^ r ≤
          |hH.eigenvalues i| ^ r - (d : ℝ) ^ (-r) -
            r * (d : ℝ) ^ (-(r - 1)) * (hH.eigenvalues i - (d : ℝ)⁻¹) := by
      intro i
      have hlam_nn : 0 ≤ hH.eigenvalues i := hρ.posSemidef.eigenvalues_nonneg i
      rw [abs_of_nonneg hlam_nn]
      let u : ℝ := d * hH.eigenvalues i - 1
      have hu : -1 ≤ u := by dsimp only [u]; nlinarith
      have hpt := abs_rpow_le_one_add_rpow_sub hr hu
      have hmul := mul_le_mul_of_nonneg_left hpt (Real.rpow_nonneg (inv_nonneg.mpr hd_pos.le) r)
      have h1 : ((d : ℝ)⁻¹) ^ r * |u| ^ r = |hH.eigenvalues i - (d : ℝ)⁻¹| ^ r := by
        rw [← Real.mul_rpow (inv_nonneg.mpr hd_pos.le) (abs_nonneg u)]
        congr 1
        conv_lhs => rw [← abs_of_pos (inv_pos.mpr hd_pos), ← abs_mul]
        congr 1
        dsimp only [u]
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        field_simp
      have h2 : ((d : ℝ)⁻¹) ^ r * (1 + u) ^ r = hH.eigenvalues i ^ r := by
        rw [← Real.mul_rpow (inv_nonneg.mpr hd_pos.le) (by linarith : 0 ≤ 1 + u)]
        congr 1
        dsimp only [u]
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        field_simp
        ring
      have h3 : ((d : ℝ)⁻¹) ^ r = (d : ℝ) ^ (-r) := by
        rw [Real.inv_rpow hd_pos.le, Real.rpow_neg hd_pos.le]
      have h4 : ((d : ℝ)⁻¹) ^ r * (r * u) =
          r * (d : ℝ) ^ (-(r - 1)) * (hH.eigenvalues i - (d : ℝ)⁻¹) := by
        rw [h3]
        have hd_split : (d : ℝ) ^ (-r) * (d : ℝ) = (d : ℝ) ^ (-(r - 1)) := by
          rw [show (d : ℝ) ^ (-r) * (d : ℝ) = (d : ℝ) ^ (-r) * (d : ℝ) ^ (1 : ℝ) by
              rw [Real.rpow_one], ← Real.rpow_add hd_pos]
          congr 1; ring
        have hu_eq : u = (d : ℝ) * (hH.eigenvalues i - (d : ℝ)⁻¹) := by
          dsimp only [u]
          have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
          field_simp
        rw [hu_eq]
        calc (d : ℝ) ^ (-r) * (r * ((d : ℝ) * (hH.eigenvalues i - (d : ℝ)⁻¹)))
            = r * ((d : ℝ) ^ (-r) * (d : ℝ)) * (hH.eigenvalues i - (d : ℝ)⁻¹) := by ring
          _ = r * (d : ℝ) ^ (-(r - 1)) * (hH.eigenvalues i - (d : ℝ)⁻¹) := by rw [hd_split]
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [hsum_eig, mul_inv_cancel₀ hd_pos.ne', sub_self, mul_zero, sub_zero] at hsum
    have hlast : (d : ℝ) * (d : ℝ) ^ (-r) = 1 / (d : ℝ) ^ (r - 1) := by
      rw [one_div, ← Real.rpow_neg hd_pos.le,
        show (d : ℝ) * (d : ℝ) ^ (-r) = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-r) by rw [Real.rpow_one],
        ← Real.rpow_add hd_pos]
      congr 1; ring
    linarith
  have hd_pow_nn : 0 ≤ (d : ℝ) ^ ((r - p) / p) := Real.rpow_nonneg hd_pos.le _
  calc schattenNorm p (ρ - maximallyMixedState d) ^ r
      ≤ (d : ℝ) ^ ((r - p) / p) * schattenNorm r (ρ - maximallyMixedState d) ^ r := hholder
    _ ≤ (d : ℝ) ^ ((r - p) / p) * (schattenNorm r ρ ^ r - 1 / (d : ℝ) ^ (r - 1)) :=
        mul_le_mul_of_nonneg_left heig_bound hd_pow_nn
    _ = (d : ℝ) ^ ((r - p) / p) * schattenNorm r ρ ^ r -
          (d : ℝ) ^ ((r - p) / p) / (d : ℝ) ^ (r - 1) := by ring

/-- When `r = p + 1` (including `(p = 1, r = 2)` and `(p = 2, r = 3)` used in Lemma 6),
the repaired Lemma 5 matches Eq. (18) (`main.tex:291`) verbatim. -/
theorem lemma_5_eq_paper_when_r_eq_p_add_one {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 1 ≤ p)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    schattenNorm p (ρ - maximallyMixedState d) ^ (p + 1) ≤
      (d : ℝ) ^ (((p + 1) - p) / p) * schattenNorm (p + 1) ρ ^ (p + 1) -
        (d : ℝ) ^ (((p + 1) - p) / p) / (d : ℝ) ^ p := by
  have h := lemma_5_repaired (r := p + 1) hd hp (by linarith) (by linarith) hρ
  simpa only [add_sub_cancel_right] using h

/-- Literal Eq. (18) (`main.tex:291`) holds on the full range `1 ≤ p ≤ r` with `2 ≤ r ≤ p + 1`
and `d ≥ 1`. -/
theorem lemma_5_valid_domain {d : ℕ} (hd : 0 < d) {p r : ℝ}
    (hp : 1 ≤ p) (hpr : p ≤ r) (hr : 2 ≤ r) (hr_le : r ≤ p + 1)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    schattenNorm p (ρ - maximallyMixedState d) ^ r ≤
      (d : ℝ) ^ ((r - p) / p) * schattenNorm r ρ ^ r -
        (d : ℝ) ^ ((r - p) / p) / (d : ℝ) ^ p := by
  have hrep := lemma_5_repaired hd hp hpr hr hρ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hpow : (d : ℝ) ^ (r - 1) ≤ (d : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  have hdiv : (d : ℝ) ^ ((r - p) / p) / (d : ℝ) ^ p ≤
      (d : ℝ) ^ ((r - p) / p) / (d : ℝ) ^ (r - 1) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hd_pos.le _) (Real.rpow_pos_of_pos hd_pos _) hpow
  linarith

/-- **Counterexample 1 to literal Lemma 5 (`main.tex:288-295`, Eq. (18))**:
For every `d ≥ 2`, `1 ≤ p`, and `r > p + 1`, the maximally mixed state `ρ = 𝟙_d / d` violates
Eq. (18) because the LHS is `0` while the RHS is strictly negative. -/
theorem lemma_5_counterexample_r_gt_p_add_one {d : ℕ} (hd : 2 ≤ d) {p r : ℝ}
    (hp : 1 ≤ p) (hr : p + 1 < r) :
    ¬ (schattenNorm p (maximallyMixedState d - maximallyMixedState d) ^ r ≤
        (d : ℝ) ^ ((r - p) / p) * schattenNorm r (maximallyMixedState d) ^ r -
          (d : ℝ) ^ ((r - p) / p) / (d : ℝ) ^ p) := by
  have hd_gt : (1 : ℝ) < d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hL : schattenNorm p (maximallyMixedState d - maximallyMixedState d) ^ r = 0 := by
    rw [sub_self, schattenNorm_zero hp0, Real.zero_rpow hr0.ne']
  have hR_norm : schattenNorm r (maximallyMixedState d) ^ r = (d : ℝ) ^ (1 - r) := by
    have hdiag : maximallyMixedState d =
        Matrix.diagonal (fun _ : Fin d => (((d : ℝ)⁻¹ : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [maximallyMixedState_apply, hij]
    rw [hdiag, diagonal_schattenNorm_rpow hr0]
    simp only [abs_of_pos (inv_pos.mpr hd_pos), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le]
    rw [show (d : ℝ) * (d : ℝ) ^ (-r) = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-r) by
        rw [Real.rpow_one],
      ← Real.rpow_add hd_pos, sub_eq_add_neg]
  rw [hL, hR_norm]
  push Not
  have hlt : (d : ℝ) ^ (1 - r) < (d : ℝ) ^ (-p) :=
    Real.rpow_lt_rpow_of_exponent_lt hd_gt (by linarith)
  have hfac_pos : 0 < (d : ℝ) ^ ((r - p) / p) := Real.rpow_pos_of_pos hd_pos _
  have hdiv : (d : ℝ) ^ ((r - p) / p) / (d : ℝ) ^ p =
      (d : ℝ) ^ ((r - p) / p) * (d : ℝ) ^ (-p) := by
    rw [div_eq_mul_inv, Real.rpow_neg hd_pos.le]
  rw [hdiv]
  nlinarith

/-- **Counterexample 2 to literal Lemma 5 (`main.tex:288-295`, Eq. (18))**:
For `1 < r < 2` (specifically `p = 1, r = 3/2, d = 2`), a pure state violates Eq. (18)
(`LHS = 1 > √2 / 2 = RHS`). -/
theorem lemma_5_counterexample_r_lt_two :
    let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    IsDensityMatrix (pureState e0) ∧
      ¬ (schattenNorm 1 (pureState e0 - maximallyMixedState 2) ^ ((3 : ℝ) / 2) ≤
          (2 : ℝ) ^ ((((3 : ℝ) / 2) - 1) / 1) * schattenNorm ((3 : ℝ) / 2) (pureState e0) ^
            ((3 : ℝ) / 2) - (2 : ℝ) ^ ((((3 : ℝ) / 2) - 1) / 1) / (2 : ℝ) ^ (1 : ℝ)) := by
  intro e0
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  refine ⟨isDensityMatrix_pureState he0_norm, ?_⟩
  have hpe : pureState e0 = Matrix.diagonal (fun i : Fin 2 => if i = 0 then (1 : ℂ) else 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e0, pureState_apply]
  have hdiff : pureState e0 - maximallyMixedState 2 =
      Matrix.diagonal (fun i : Fin 2 =>
        (((if i = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) : ℝ) : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hpe, maximallyMixedState_apply] <;> norm_num
  have hL1 : schattenNorm 1 (pureState e0 - maximallyMixedState 2) = 1 := by
    have h := diagonal_schattenNorm_rpow (d := 2) (p := 1) zero_lt_one
      (fun i : Fin 2 => if i = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ))
    rw [← hdiff, Real.rpow_one] at h
    rw [h, Fin.sum_univ_two]
    norm_num
  have hR_norm : schattenNorm ((3 : ℝ) / 2) (pureState e0) ^ ((3 : ℝ) / 2) = 1 := by
    have hpe' : pureState e0 =
        Matrix.diagonal (fun i : Fin 2 => (((if i = 0 then (1 : ℝ) else 0) : ℝ) : ℂ)) := by
      rw [hpe]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hpe', diagonal_schattenNorm_rpow (by norm_num), Fin.sum_univ_two]
    norm_num
  rw [hL1, hR_norm, Real.one_rpow, mul_one, Real.rpow_one]
  push Not
  have hsqrt : (2 : ℝ) ^ ((((3 : ℝ) / 2) - 1) / 1) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    congr 1; norm_num
  rw [hsqrt]
  have h2lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-! ### Lemma 2 (`main.tex:148-153`, Eq. (9)): Pure-State `ε`-Nets and Sharp Boundary -/

/-- **Counterexample to literal Lemma 2 for `ε > 5` (`main.tex:148-153`)**:
Whenever `ε > 5` and `d ≥ 1`, `(5 / ε)^(2d) < 1`, whereas any pure-state `ε`-net of `ℂ^d` is
nonempty (`|N| ≥ 1`). -/
theorem lemma_2_counterexample_gt_five {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 5 < ε) :
    ¬ ∃ N : Finset (EuclideanSpace ℂ (Fin d)),
        IsPureStateEpsNet d ε N ∧ (N.card : ℝ) ≤ (5 / ε) ^ (2 * d) := by
  rintro ⟨N, hnet, hcard⟩
  obtain ⟨_, hcov⟩ := (isPureStateEpsNet_iff d ε N).mp hnet
  have h0 : (0 : ℕ) < d := hd
  let e0 : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, h0⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  obtain ⟨φ, hφN, _⟩ := hcov e0 he0
  have h1le : (1 : ℝ) ≤ N.card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨φ, hφN⟩
  have hlt1 : (5 / ε) ^ (2 * d) < 1 :=
    pow_lt_one₀ (by positivity) ((div_lt_one (by linarith)).mpr hε) (by omega)
  linarith

/-- **Lemma 2 for all `0 < ε ≤ 1` and all `d ≥ 1` (`main.tex:148-153`, Eq. (9))**:
There exists a pure-state `ε`-net `N` in `ℂ^d` with `|N| ≤ (5 / ε)^(2d)`. -/
theorem lemma_2_eps_net_le_one {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset (EuclideanSpace ℂ (Fin d)),
      IsPureStateEpsNet d ε N ∧ (N.card : ℝ) ≤ (5 / ε) ^ (2 * d) := by
  let η : ℝ≥0 := ⟨ε / 2, by positivity⟩
  have hη : η ≠ 0 := by
    intro h
    have : ε / 2 = 0 := congrArg NNReal.toReal h
    linarith
  obtain ⟨N, hNsub, hNcov, hNcard⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℂ (Fin d)) hη
  refine ⟨N, (isPureStateEpsNet_iff d ε N).mpr ⟨?_, ?_⟩, ?_⟩
  · intro φ hφ
    have hmem : φ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 := hNsub hφ
    simpa [Metric.mem_sphere] using hmem
  · intro ψ hψ
    have hmem : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 := by
      simpa [Metric.mem_sphere] using hψ
    obtain ⟨φ, hφN, hdist⟩ := hNcov hmem
    have hφ1 : ‖φ‖ = 1 := by simpa [Metric.mem_sphere] using hNsub hφN
    refine ⟨φ, hφN, ?_⟩
    have hd_le : ‖ψ - φ‖ ≤ ε / 2 := by
      have hed : dist ψ φ ≤ (η : ℝ) := by
        simpa [edist_dist, ENNReal.ofReal_le_iff_le_toReal] using
          (show edist ψ φ ≤ (η : ℝ≥0∞) from hdist)
      rw [dist_eq_norm] at hed
      exact hed
    calc schattenNorm 1 (pureState ψ - pureState φ)
        ≤ 2 * ‖ψ - φ‖ := schattenNorm_one_pureState_sub_le hψ hφ1
      _ ≤ 2 * (ε / 2) := by linarith
      _ = ε := by ring
  · have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
      have h1 := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d))
      simp [Complex.finrank_real_complex] at h1
      omega
    rw [hdim] at hNcard
    have hbase : 1 + 2 / (η : ℝ) ≤ 5 / ε := by
      change 1 + 2 / (ε / 2) ≤ 5 / ε
      have : 1 + 2 / (ε / 2) = 1 + 4 / ε := by ring
      rw [this]
      have h1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1
      linarith [show (5 : ℝ) / ε = 1 / ε + 4 / ε by ring]
    exact le_trans hNcard (pow_le_pow_left₀ (by positivity) hbase (2 * d))

/-- Cone-volume packing bound on the real unit sphere of an `n`-dimensional real inner product
space (`n ≥ 2`): any `r`-separated finite subset (`0 < r < 1`) has cardinality at most
`4 * n / (c * s^(n - 1))` where `c = 1 - r^2 / 8` and `s = (r / 2) * √(1 - r^2 / 16)`. -/
private theorem card_separated_sphere_le_cone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hn : 2 ≤ Module.finrank ℝ E)
    (P : Finset E) (hP : ∀ x ∈ P, ‖x‖ = 1)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → r < ‖x - y‖) :
    (P.card : ℝ) ≤
      4 * (Module.finrank ℝ E : ℝ) /
        ((1 - r ^ 2 / 8) * ((r / 2) * Real.sqrt (1 - r ^ 2 / 16)) ^ (Module.finrank ℝ E - 1)) := by
  let n : ℕ := Module.finrank ℝ E
  let c : ℝ := 1 - r ^ 2 / 8
  let s : ℝ := (r / 2) * Real.sqrt (1 - r ^ 2 / 16)
  have hc_pos : 0 < c := by dsimp only [c]; nlinarith
  have hs_pos : 0 < s := by
    have h1 : 0 < 1 - r ^ 2 / 16 := by nlinarith
    exact mul_pos (by linarith) (Real.sqrt_pos.mpr h1)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    rw [mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - r ^ 2 / 16)]
    ring
  let K : E → Set E := fun x =>
    {v : E | 0 < inner ℝ x v ∧ ‖v‖ < 1 ∧ ‖v - inner ℝ x v • x‖ < (s / c) * inner ℝ x v}
  have hK_meas : ∀ x : E, MeasurableSet (K x) := fun x => by
    have h1 : Continuous fun v : E => inner ℝ x v := continuous_const.inner continuous_id
    have h2 : Continuous fun v : E => ‖v‖ := continuous_norm
    have h3 : Continuous fun v : E => ‖v - inner ℝ x v • x‖ :=
      (continuous_id.sub (h1.smul continuous_const)).norm
    exact (isOpen_lt continuous_const h1).measurableSet.inter
      ((isOpen_lt h2 continuous_const).measurableSet.inter
        (isOpen_lt h3 (continuous_const.mul h1)).measurableSet)
  have hK_sub : ∀ x : E, K x ⊆ Metric.ball (0 : E) 1 := fun x v hv => by
    simpa [Metric.mem_ball, dist_zero_right] using hv.2.1
  have hK_disj : Set.PairwiseDisjoint (P : Set E) K := by
    intro x hx y hy hxy
    change Disjoint (K x) (K y)
    rw [Set.disjoint_left]
    intro v hvx hvy
    have hx1 : ‖x‖ = 1 := hP x hx
    have hy1 : ‖y‖ = 1 := hP y hy
    have hv_ne : v ≠ 0 := by
      intro hv0
      have := hvx.1
      simp [hv0] at this
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u : E := ‖v‖⁻¹ • v
    have hu1 : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hdot_gt : ∀ z : E, ‖z‖ = 1 → v ∈ K z → c < inner ℝ z u := by
      intro z hz hvz
      have htz : 0 < inner ℝ z u := by
        simp only [u, inner_smul_right]
        exact mul_pos (inv_pos.mpr hv_pos) hvz.1
      have horth : ‖u - inner ℝ z u • z‖ ^ 2 = 1 - inner ℝ z u ^ 2 := by
        rw [norm_sub_sq_real, hu1, norm_smul, hz, mul_one, Real.norm_eq_abs, sq_abs,
          inner_smul_right, real_inner_comm u z]
        ring
      have hlt : ‖u - inner ℝ z u • z‖ < (s / c) * inner ℝ z u := by
        have hscale : u - inner ℝ z u • z = ‖v‖⁻¹ • (v - inner ℝ z v • z) := by
          simp only [u, inner_smul_right, smul_sub, smul_smul]
        rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos)]
        have hltv := mul_lt_mul_of_pos_left hvz.2.2 (inv_pos.mpr hv_pos)
        simpa [u, inner_smul_right, mul_left_comm] using hltv
      have hsq : 1 - inner ℝ z u ^ 2 < (s / c) ^ 2 * inner ℝ z u ^ 2 := by
        rw [← horth]
        have := sq_lt_sq' (by nlinarith [norm_nonneg (u - inner ℝ z u • z)]) hlt
        rwa [mul_pow] at this
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc_pos
      have hmul := mul_lt_mul_of_pos_left hsq hc2
      have hsimp : c ^ 2 * ((s / c) ^ 2 * inner ℝ z u ^ 2) = s ^ 2 * inner ℝ z u ^ 2 := by
        field_simp
      rw [hsimp] at hmul
      have hgt_sq : c ^ 2 < inner ℝ z u ^ 2 := by nlinarith [hcs]
      nlinarith
    have hux : ‖u - x‖ < r / 2 := by
      have h1 := hdot_gt x hx1 hvx
      have hsq : ‖u - x‖ ^ 2 < (r / 2) ^ 2 := by
        rw [norm_sub_sq_real, hu1, hx1, real_inner_comm x u]
        dsimp only [c] at h1
        nlinarith
      nlinarith [norm_nonneg (u - x)]
    have huy : ‖u - y‖ < r / 2 := by
      have h1 := hdot_gt y hy1 hvy
      have hsq : ‖u - y‖ ^ 2 < (r / 2) ^ 2 := by
        rw [norm_sub_sq_real, hu1, hy1, real_inner_comm y u]
        dsimp only [c] at h1
        nlinarith
      nlinarith [norm_nonneg (u - y)]
    have htri : ‖x - y‖ ≤ ‖u - x‖ + ‖u - y‖ := by
      calc ‖x - y‖ = ‖(u - y) - (u - x)‖ := by congr 1; abel
        _ ≤ ‖u - y‖ + ‖u - x‖ := norm_sub_le _ _
        _ = ‖u - x‖ + ‖u - y‖ := add_comm _ _
    have hgt := hsep x hx y hy hxy
    linarith
  have hm_eq : n = (n - 1) + 1 := by omega
  let m : ℕ := n - 1
  let F := EuclideanSpace ℝ (Fin m)
  have hvol_ratio : ∀ x ∈ P,
      ENNReal.ofReal (s ^ m * c / (4 * n)) * volume (Metric.ball (0 : E) 1) ≤
        volume (K x) := by
    intro x hx
    have hx1 : ‖x‖ = 1 := hP x hx
    have hdim_orth : Module.finrank ℝ (Submodule.span ℝ {x})ᗮ = m := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({x} : Set E))
      have hspan : Module.finrank ℝ (Submodule.span ℝ ({x} : Set E)) = 1 :=
        finrank_span_singleton (by intro h0; simp [h0] at hx1)
      omega
    let bOrth : OrthonormalBasis (Fin m) ℝ (Submodule.span ℝ ({x} : Set E))ᗮ :=
      stdOrthonormalBasis ℝ _ |>.reindex (finCongr hdim_orth)
    let vec : Fin (m + 1) → E := Fin.cons x (fun i => (bOrth i : E))
    have hvec_orth : Orthonormal ℝ vec := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [vec, hx1]
      · simp only [vec, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        exact (bOrth j').property x (Submodule.subset_span (Set.mem_singleton x))
      · simp only [vec, Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
        rw [real_inner_comm]
        exact (bOrth i').property x (Submodule.subset_span (Set.mem_singleton x))
      · simp only [vec, Fin.cons_succ, Fin.succ_inj]
        simpa using (orthonormal_iff_ite.mp bOrth.orthonormal) i' j'
    let b : OrthonormalBasis (Fin (m + 1)) ℝ E :=
      OrthonormalBasis.mkOfOrthogonalEqBot hvec_orth
        (by
          have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range vec)) = m + 1 := by
            rw [finrank_span_eq_card hvec_orth.linearIndependent, Fintype.card_fin]
          have htop : Submodule.span ℝ (Set.range vec) = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by omega)
          rw [htop]; exact Submodule.top_orthogonal_eq_bot)
    have hb0 : b 0 = x := by simp [b, vec]
    let e1 : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := b.repr
    have he1_mp : MeasurePreserving e1 volume volume := e1.measurePreserving
    let e2 : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
    have he2_mp : MeasurePreserving e2 volume volume :=
      PiLp.volume_preserving_ofLp (Fin (m + 1))
    let e3 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have he3_mp : MeasurePreserving e3 volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    let e4 : ℝ × (Fin m → ℝ) ≃ᵐ ℝ × F :=
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin m → ℝ))
    have he4_mp : MeasurePreserving e4 volume volume :=
      (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m))
    let eProd : E ≃ᵐ ℝ × F := ((e1.toMeasurableEquiv.trans e2).trans e3).trans e4
    have heProd_mp : MeasurePreserving eProd volume volume :=
      ((he4_mp.comp he3_mp).comp he2_mp).comp he1_mp
    have heProd_fst : ∀ v : E, (eProd v).1 = inner ℝ x v := fun v => by
      change (b.repr v).ofLp 0 = inner ℝ x v
      rw [b.repr_apply_apply, hb0]
    have heProd_snd : ∀ (v : E) (i : Fin m), (eProd v).2.ofLp i = (b.repr v).ofLp i.succ :=
      fun _ _ => rfl
    have heProd_norm_sq : ∀ v : E, ‖v‖ ^ 2 = (eProd v).1 ^ 2 + ‖(eProd v).2‖ ^ 2 := fun v => by
      have h1 : ‖v‖ ^ 2 = ∑ i : Fin (m + 1), (b.repr v).ofLp i ^ 2 := by
        rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
        simp
      rw [h1, Fin.sum_univ_succ, heProd_fst v, b.repr_apply_apply, hb0]
      congr 1
      · rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [heProd_snd]
    have heProd_orth_sq : ∀ v : E, ‖v - inner ℝ x v • x‖ ^ 2 = ‖(eProd v).2‖ ^ 2 := fun v => by
      rw [norm_sub_sq_real, norm_smul, hx1, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_right, real_inner_comm x v, heProd_norm_sq v, heProd_fst v]
      ring
    have hball_sub : Metric.ball (0 : E) 1 ⊆
        eProd ⁻¹' (Set.Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : F) 1) := by
      intro v hv
      have hv1 : ‖v‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hv
      have hvsq : (eProd v).1 ^ 2 + ‖(eProd v).2‖ ^ 2 < 1 := by
        rw [← heProd_norm_sq v]; nlinarith [norm_nonneg v]
      refine ⟨?_, ?_⟩
      · constructor <;> nlinarith [sq_nonneg ‖(eProd v).2‖]
      · simp only [Metric.mem_ball, dist_zero_right]
        nlinarith [sq_nonneg (eProd v).1, norm_nonneg (eProd v).2]
    have hball_le : volume (Metric.ball (0 : E) 1) ≤
        2 * volume (Metric.ball (0 : F) 1) := by
      calc volume (Metric.ball (0 : E) 1)
          ≤ volume (eProd ⁻¹' (Set.Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : F) 1)) :=
            measure_mono hball_sub
        _ = volume (Set.Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : F) 1) :=
            heProd_mp.measure_preimage
              (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet).nullMeasurableSet
        _ = volume (Set.Ioo (-1 : ℝ) 1) * volume (Metric.ball (0 : F) 1) :=
            Measure.volume_eq_prod ℝ F ▸ Measure.prod_prod _ _
        _ = 2 * volume (Metric.ball (0 : F) 1) := by
            rw [Real.volume_Ioo]
            norm_num
    let C : Set (ℝ × F) :=
      {p | p.1 ∈ Set.Ioo (0 : ℝ) c ∧ p.2 ∈ Metric.ball (0 : F) ((s / c) * p.1)}
    have hC_meas : MeasurableSet C := by
      have h1 : Continuous fun p : ℝ × F => p.1 := continuous_fst
      have h2 : Continuous fun p : ℝ × F => ‖p.2‖ := continuous_snd.norm
      have h3 : Continuous fun p : ℝ × F => (s / c) * p.1 := continuous_const.mul continuous_fst
      have hC_eq : C = {p : ℝ × F | 0 < p.1} ∩ {p : ℝ × F | p.1 < c} ∩
          {p : ℝ × F | ‖p.2‖ < (s / c) * p.1} := by
        ext ⟨t, w⟩
        simp only [C, Set.mem_ofPred_eq, Set.mem_Ioo, Metric.mem_ball, dist_zero_right,
          Set.mem_inter_iff]
      rw [hC_eq]
      exact ((isOpen_lt continuous_const h1).measurableSet.inter
        (isOpen_lt h1 continuous_const).measurableSet).inter
        (isOpen_lt h2 h3).measurableSet
    have hC_sub : eProd ⁻¹' C ⊆ K x := by
      intro v hv
      rcases hv with ⟨⟨ht0, htc⟩, hw⟩
      simp only [Metric.mem_ball, dist_zero_right] at hw
      have hinner : inner ℝ x v = (eProd v).1 := (heProd_fst v).symm
      have horth : ‖v - inner ℝ x v • x‖ = ‖(eProd v).2‖ := by
        have := heProd_orth_sq v
        nlinarith [norm_nonneg (v - inner ℝ x v • x), norm_nonneg (eProd v).2]
      refine ⟨by linarith, ?_, by rw [horth, hinner]; exact hw⟩
      have hsq : ‖v‖ ^ 2 < 1 := by
        rw [heProd_norm_sq v]
        have hw_sq : ‖(eProd v).2‖ ^ 2 < ((s / c) * (eProd v).1) ^ 2 :=
          sq_lt_sq' (by nlinarith [norm_nonneg (eProd v).2, mul_pos (div_pos hs_pos hc_pos) ht0]) hw
        have hsum_lt : (eProd v).1 ^ 2 + ‖(eProd v).2‖ ^ 2 <
            (1 + (s / c) ^ 2) * (eProd v).1 ^ 2 := by
          rw [mul_pow] at hw_sq; linarith
        have h1sc : 1 + (s / c) ^ 2 = 1 / c ^ 2 := by
          have hc0 : c ≠ 0 := hc_pos.ne'
          field_simp; linarith [hcs]
        rw [h1sc] at hsum_lt
        have ht_sq : (eProd v).1 ^ 2 < c ^ 2 := sq_lt_sq' (by linarith) htc
        have hlt1 : 1 / c ^ 2 * (eProd v).1 ^ 2 < 1 := by
          rw [one_div, inv_mul_lt_iff₀ (sq_pos_of_pos hc_pos), mul_one]
          exact ht_sq
        linarith
      nlinarith [norm_nonneg v]
    have hvol_C : volume C =
        ENNReal.ofReal (s ^ m * c / (n : ℝ)) * volume (Metric.ball (0 : F) 1) := by
      have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      rw [Measure.volume_eq_prod ℝ F, Measure.prod_apply hC_meas]
      have hslice : ∀ t : ℝ,
          volume (Prod.mk t ⁻¹' C) =
            (Set.Ioo (0 : ℝ) c).indicator
              (fun t => ENNReal.ofReal (((s / c) * t) ^ m) * volume (Metric.ball (0 : F) 1)) t := by
        intro t
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) c
        · simp only [Set.indicator_of_mem ht]
          have hpre : Prod.mk t ⁻¹' C = Metric.ball (0 : F) ((s / c) * t) := by
            ext w; exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
          have hpos_r : 0 ≤ (s / c) * t := mul_nonneg (div_nonneg hs_pos.le hc_pos.le) ht.1.le
          rw [hpre, EuclideanSpace.volume_ball, EuclideanSpace.volume_ball,
            ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin,
            ENNReal.ofReal_pow hpos_r]
        · simp only [Set.indicator_of_notMem ht]
          have hpre : Prod.mk t ⁻¹' C = ∅ := by
            ext w; exact ⟨fun h => ht h.1, False.elim⟩
          rw [hpre, measure_empty]
      simp_rw [hslice]
      rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const _
        (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (((s / c) * t) ^ m))]
      congr 1
      have hnn : ∀ t ∈ Set.Ioo (0 : ℝ) c, 0 ≤ ((s / c) * t) ^ m := fun t ht =>
        pow_nonneg (mul_nonneg (div_nonneg hs_pos.le hc_pos.le) ht.1.le) m
      have hcont : Continuous fun t : ℝ => ((s / c) * t) ^ m := by fun_prop
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnn))]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc_pos.le]
      simp_rw [mul_pow]
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m),
        sub_zero]
      congr 1
      have hm1 : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hm_eq.symm
      rw [hm1, div_pow]
      have hc0 : c ≠ 0 := hc_pos.ne'
      have hpow : c ^ (m + 1) = c ^ m * c := pow_succ c m
      rw [hpow]
      field_simp
    have hK_ge : volume C ≤ volume (K x) := by
      calc volume C = volume (eProd ⁻¹' C) :=
            (heProd_mp.measure_preimage hC_meas.nullMeasurableSet).symm
        _ ≤ volume (K x) := measure_mono hC_sub
    have hhalf : ENNReal.ofReal (s ^ m * c / (4 * n)) * 2 =
        ENNReal.ofReal (s ^ m * c / (2 * n)) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hle2 : ENNReal.ofReal (s ^ m * c / (2 * n)) ≤ ENNReal.ofReal (s ^ m * c / n) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hnum : 0 ≤ s ^ m * c := by positivity
      exact div_le_div_of_nonneg_left hnum hn_pos (by linarith)
    calc ENNReal.ofReal (s ^ m * c / (4 * n)) * volume (Metric.ball (0 : E) 1)
        ≤ ENNReal.ofReal (s ^ m * c / (4 * n)) * (2 * volume (Metric.ball (0 : F) 1)) := by
          gcongr
      _ = ENNReal.ofReal (s ^ m * c / (2 * n)) * volume (Metric.ball (0 : F) 1) := by
          rw [← mul_assoc, hhalf]
      _ ≤ ENNReal.ofReal (s ^ m * c / n) * volume (Metric.ball (0 : F) 1) := by
          gcongr
      _ = volume C := hvol_C.symm
      _ ≤ volume (K x) := hK_ge
  have hsum_le : ∑ x ∈ P, volume (K x) ≤ volume (Metric.ball (0 : E) 1) := by
    rw [← measure_biUnion_finset hK_disj (fun x _ => hK_meas x)]
    exact measure_mono (Set.iUnion₂_subset fun x _ => hK_sub x)
  have hcard_mul : (P.card : ℝ≥0∞) * ENNReal.ofReal (s ^ m * c / (4 * n)) *
      volume (Metric.ball (0 : E) 1) ≤ volume (Metric.ball (0 : E) 1) := by
    calc (P.card : ℝ≥0∞) * ENNReal.ofReal (s ^ m * c / (4 * n)) * volume (Metric.ball (0 : E) 1)
        = ∑ _x ∈ P, (ENNReal.ofReal (s ^ m * c / (4 * n)) * volume (Metric.ball (0 : E) 1)) := by
          simp [mul_assoc]
      _ ≤ ∑ x ∈ P, volume (K x) := Finset.sum_le_sum fun x hx => hvol_ratio x hx
      _ ≤ volume (Metric.ball (0 : E) 1) := hsum_le
  have hvol_pos : volume (Metric.ball (0 : E) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
  have hvol_ne_top : volume (Metric.ball (0 : E) 1) ≠ ⊤ :=
    (Metric.isBounded_ball.measure_lt_top).ne
  have hcard_enn : (P.card : ℝ≥0∞) * ENNReal.ofReal (s ^ m * c / (4 * n)) ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hgt : volume (Metric.ball (0 : E) 1) * 1 <
        volume (Metric.ball (0 : E) 1) *
          ((P.card : ℝ≥0∞) * ENNReal.ofReal (s ^ m * c / (4 * n))) :=
      ENNReal.mul_lt_mul_right hvol_pos hvol_ne_top hlt
    rw [mul_one, mul_comm] at hgt
    exact not_lt_of_ge hcard_mul hgt
  have hcard_real : (P.card : ℝ) * (s ^ m * c / (4 * n)) ≤ 1 := by
    have h1 : ENNReal.ofReal ((P.card : ℝ) * (s ^ m * c / (4 * n))) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      exact hcard_enn
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h1
  have hdenom_pos : 0 < c * s ^ m := mul_pos hc_pos (pow_pos hs_pos m)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [le_div_iff₀ hdenom_pos]
  have hfinal : (P.card : ℝ) * (c * s ^ m) ≤ 4 * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hcard_real (by positivity : (0 : ℝ) ≤ 4 * n)
    have h4n : (4 * (n : ℝ)) ≠ 0 := by positivity
    have hEq : (P.card : ℝ) * (s ^ m * c / (4 * n)) * (4 * n) = (P.card : ℝ) * (c * s ^ m) := by
      rw [mul_assoc, div_mul_cancel₀ _ h4n]; ring
    linarith
  exact hfinal

/-- **Lemma 2 (`main.tex:148-153`, Eq. (9))**:
For every `0 < ε ≤ 5` and sufficiently large dimension `d ≥ 16`, there exists a pure-state `ε`-net
`N` in `ℂ^d` satisfying `|N| ≤ (5 / ε)^(2d)`. -/
theorem lemma_2_eps_net {d : ℕ} (hd : 16 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε5 : ε ≤ 5) :
    ∃ N : Finset (EuclideanSpace ℂ (Fin d)),
      IsPureStateEpsNet d ε N ∧ (N.card : ℝ) ≤ (5 / ε) ^ (2 * d) := by
  by_cases hε1 : ε ≤ 1
  · exact lemma_2_eps_net_le_one hε0 hε1
  push Not at hε1
  by_cases hε2 : 2 ≤ ε
  · have hd0 : 0 < d := by omega
    let e0 : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hd0⟩ 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    refine ⟨{e0}, (isPureStateEpsNet_iff d ε {e0}).mpr
      ⟨fun φ hφ => by simp [Finset.mem_singleton.mp hφ, he0], fun ψ hψ => ?_⟩, ?_⟩
    · refine ⟨e0, Finset.mem_singleton_self e0, ?_⟩
      have h2 := schattenNorm_pureState_sub_le_two_rpow le_rfl hψ he0
      norm_num at h2
      linarith
    · simp only [Finset.card_singleton, Nat.cast_one]
      exact one_le_pow₀ ((one_le_div hε0).mpr hε5)
  push Not at hε2
  let r : ℝ := ε / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
    have h1 := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d))
    simp [Complex.finrank_real_complex] at h1
    omega
  let B : ℕ := Nat.ceil
    (4 * (2 * d : ℝ) / ((1 - r ^ 2 / 8) * ((r / 2) * Real.sqrt (1 - r ^ 2 / 16)) ^ (2 * d - 1)))
  have hsep_bdd : ∀ P : Finset (EuclideanSpace ℂ (Fin d)),
      (∀ x ∈ P, ‖x‖ = 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → r < ‖x - y‖) → P.card ≤ B := by
    intro P hP hsep
    have hle := card_separated_sphere_le_cone hr0 hr1 (by omega : 2 ≤ Module.finrank ℝ _) P hP hsep
    rw [hdim] at hle
    push_cast at hle
    have hleB : (P.card : ℝ) ≤ (B : ℝ) := le_trans hle (Nat.le_ceil _)
    exact_mod_cast hleB
  have hne_set : {k : ℕ | ∃ P : Finset (EuclideanSpace ℂ (Fin d)),
      P.card = k ∧ (∀ x ∈ P, ‖x‖ = 1) ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → r < ‖x - y‖}.Nonempty :=
    ⟨0, ∅, rfl, by simp, by simp⟩
  have hbdd_set : BddAbove {k : ℕ | ∃ P : Finset (EuclideanSpace ℂ (Fin d)),
      P.card = k ∧ (∀ x ∈ P, ‖x‖ = 1) ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → r < ‖x - y‖} :=
    ⟨B, by rintro _ ⟨P, rfl, hP, hsep⟩; exact hsep_bdd P hP hsep⟩
  let kMax := sSup {k : ℕ | ∃ P : Finset (EuclideanSpace ℂ (Fin d)),
      P.card = k ∧ (∀ x ∈ P, ‖x‖ = 1) ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → r < ‖x - y‖}
  have hkMax_mem : kMax ∈ {k : ℕ | ∃ P : Finset (EuclideanSpace ℂ (Fin d)),
      P.card = k ∧ (∀ x ∈ P, ‖x‖ = 1) ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → r < ‖x - y‖} :=
    Nat.sSup_mem hne_set hbdd_set
  obtain ⟨N, hNcard_eq, hNunit, hNsep⟩ := hkMax_mem
  refine ⟨N, (isPureStateEpsNet_iff d ε N).mpr ⟨hNunit, ?_⟩, ?_⟩
  · intro ψ hψ
    by_contra hno
    push Not at hno
    have hψ_not : ψ ∉ N := by
      intro hmem
      have h0 : schattenNorm 1 (pureState ψ - pureState ψ) = 0 := by
        rw [sub_self, schattenNorm_zero zero_lt_one]
      linarith [hno ψ hmem]
    have hsep' : ∀ x ∈ insert ψ N, ∀ y ∈ insert ψ N, x ≠ y → r < ‖x - y‖ := by
      intro x hx y hy hxy
      have hdist_of : ∀ z ∈ N, r < ‖ψ - z‖ := fun z hz => by
        have hlt := hno z hz
        have hle := schattenNorm_one_pureState_sub_le hψ (hNunit z hz)
        dsimp only [r]
        linarith
      rcases Finset.mem_insert.mp hx with rfl | hxN <;>
        rcases Finset.mem_insert.mp hy with rfl | hyN
      · exact absurd rfl hxy
      · exact hdist_of y hyN
      · rw [norm_sub_rev]; exact hdist_of x hxN
      · exact hNsep x hxN y hyN hxy
    have hunit' : ∀ x ∈ insert ψ N, ‖x‖ = 1 := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hxN
      · exact hψ
      · exact hNunit x hxN
    have hmem_succ : (insert ψ N).card ∈ {k : ℕ | ∃ P : Finset (EuclideanSpace ℂ (Fin d)),
        P.card = k ∧ (∀ x ∈ P, ‖x‖ = 1) ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → r < ‖x - y‖} :=
      ⟨insert ψ N, rfl, hunit', hsep'⟩
    have hle_max : (insert ψ N).card ≤ kMax := le_csSup hbdd_set hmem_succ
    rw [Finset.card_insert_of_notMem hψ_not, hNcard_eq] at hle_max
    omega
  · have hcone := card_separated_sphere_le_cone hr0 hr1 (by omega : 2 ≤ Module.finrank ℝ _)
      N hNunit hNsep
    rw [hdim] at hcone
    push_cast at hcone
    let c : ℝ := 1 - r ^ 2 / 8
    let s : ℝ := (r / 2) * Real.sqrt (1 - r ^ 2 / 16)
    have hc_ge : (7 : ℝ) / 8 ≤ c := by dsimp only [c, r]; nlinarith
    have hs_ge : (15 : ℝ) / 64 * ε ≤ s := by
      have hsq : ((15 : ℝ) / 16) ^ 2 ≤ 1 - r ^ 2 / 16 := by dsimp only [r]; nlinarith
      have hrt : (15 : ℝ) / 16 ≤ Real.sqrt (1 - r ^ 2 / 16) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15 / 16)]
        exact Real.sqrt_le_sqrt hsq
      dsimp only [s, r]
      nlinarith
    have hs_pos : 0 < s := by linarith
    have hc_pos : 0 < c := by linarith
    have hstep1 : 4 * (2 * d : ℝ) / (c * s ^ (2 * d - 1)) ≤
        (64 * (d : ℝ) / 7) * ((64 : ℝ) / 75) ^ (2 * d) * (5 / ε) ^ (2 * d) := by
      have hs_pow : ((15 : ℝ) / 64 * ε) ^ (2 * d - 1) ≤ s ^ (2 * d - 1) :=
        pow_le_pow_left₀ (by positivity) hs_ge (2 * d - 1)
      have hden_ge : (7 : ℝ) / 8 * ((15 : ℝ) / 64 * ε) ^ (2 * d - 1) ≤ c * s ^ (2 * d - 1) :=
        mul_le_mul hc_ge hs_pow (by positivity) hc_pos.le
      have hle1 : 4 * (2 * d : ℝ) / (c * s ^ (2 * d - 1)) ≤
          4 * (2 * d : ℝ) / ((7 : ℝ) / 8 * ((15 : ℝ) / 64 * ε) ^ (2 * d - 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      have hpow_split : ((15 : ℝ) / 64 * ε) ^ (2 * d) =
          ((15 : ℝ) / 64 * ε) ^ (2 * d - 1) * ((15 : ℝ) / 64 * ε) := by
        have hsub : (2 * d - 1) + 1 = 2 * d := by omega
        conv_lhs => rw [← hsub, pow_succ]
      have hident : 4 * (2 * d : ℝ) / ((7 : ℝ) / 8 * ((15 : ℝ) / 64 * ε) ^ (2 * d - 1)) =
          ((15 : ℝ) / 7 * (d : ℝ) * ε) * (((64 : ℝ) / 75) ^ (2 * d) * (5 / ε) ^ (2 * d)) := by
        have hmul : ((64 : ℝ) / 75) ^ (2 * d) * (5 / ε) ^ (2 * d) =
            (((15 : ℝ) / 64 * ε) ^ (2 * d))⁻¹ := by
          rw [← mul_pow, ← inv_pow]
          congr 1; field_simp; ring
        rw [hmul, hpow_split]
        have hne1 : ((15 : ℝ) / 64 * ε) ^ (2 * d - 1) ≠ 0 := by positivity
        have hne2 : ε ≠ 0 := hε0.ne'
        field_simp
        ring
      rw [hident] at hle1
      have hcoeff : (15 : ℝ) / 7 * (d : ℝ) * ε ≤ 64 * (d : ℝ) / 7 := by nlinarith
      have hle2 : ((15 : ℝ) / 7 * (d : ℝ) * ε) * (((64 : ℝ) / 75) ^ (2 * d) * (5 / ε) ^ (2 * d)) ≤
          (64 * (d : ℝ) / 7) * ((64 : ℝ) / 75) ^ (2 * d) * (5 / ε) ^ (2 * d) := by
        rw [mul_assoc (64 * (d : ℝ) / 7)]
        exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
      exact le_trans hle1 hle2
    have hdecay : (64 * (d : ℝ) / 7) * ((64 : ℝ) / 75) ^ (2 * d) ≤ 1 := by
      have hstep : ∀ k : ℕ, 16 ≤ k →
          (64 * (k : ℝ) / 7) * ((4096 : ℝ) / 5625) ^ k ≤ 1 := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hratio : ((m + 1 : ℝ) / (m : ℝ)) * ((4096 : ℝ) / 5625) ≤ 1 := by
            have hm16 : (16 : ℝ) ≤ m := by exact_mod_cast hm
            rw [div_mul_eq_mul_div, div_le_one (by linarith)]
            linarith
          have hrew : (64 * ((m + 1 : ℕ) : ℝ) / 7) * ((4096 : ℝ) / 5625) ^ (m + 1) =
              ((64 * (m : ℝ) / 7) * ((4096 : ℝ) / 5625) ^ m) *
                (((m + 1 : ℝ) / (m : ℝ)) * ((4096 : ℝ) / 5625)) := by
            push_cast
            rw [pow_succ]
            have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
            field_simp
          rw [hrew]
          calc ((64 * (m : ℝ) / 7) * ((4096 : ℝ) / 5625) ^ m) *
                (((m + 1 : ℝ) / (m : ℝ)) * ((4096 : ℝ) / 5625))
              ≤ 1 * 1 := mul_le_mul ih hratio (by positivity) zero_le_one
            _ = 1 := one_mul 1
      have hsq_eq : ((64 : ℝ) / 75) ^ (2 * d) = ((4096 : ℝ) / 5625) ^ d := by
        rw [pow_mul]
        norm_num
      rw [hsq_eq]
      exact hstep d hd
    have hfinal : (64 * (d : ℝ) / 7) * ((64 : ℝ) / 75) ^ (2 * d) * (5 / ε) ^ (2 * d) ≤
        (5 / ε) ^ (2 * d) := by
      simpa using mul_le_mul_of_nonneg_right hdecay (by positivity : 0 ≤ (5 / ε) ^ (2 * d))
    exact le_trans hcone (le_trans hstep1 hfinal)

end Papers.arxiv_2301_02988
