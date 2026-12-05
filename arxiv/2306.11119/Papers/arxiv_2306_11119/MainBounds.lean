module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Tariq Osman, "Bounds
   for smooth theta sums with rational parameters", arXiv:2306.11119v2,
   https://arxiv.org/abs/2306.11119v2, DOI: https://doi.org/10.1016/j.jnt.2024.10.002. Original
   paper copyright (c) 2023 Francesco Cellarosi, Tariq Osman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11119.Basic
public import Papers.arxiv_2306_11119.HeisenbergRegular
public import Papers.arxiv_2306_11119.AffineDomainOrbits
public import Papers.arxiv_2306_11119.GaussianAndWindow
public import Papers.arxiv_2306_11119.SmoothWindow
public import Papers.arxiv_2306_11119.UniformBounds

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Headline Uniform Bounds for Smooth Theta Sums, Jacobi Theta, and Sharp Weyl Sums

This module combines the $\Gamma$-orbit analysis (`AffineDomainOrbits`), Heisenberg regularity
theory (`HeisenbergRegular`), Gaussian and zeta constant optimization (`GaussianAndWindow`),
smooth window estimates (`SmoothWindow`), and cusp-domain bounds (`UniformBounds`) to establish all
headline theorems and corollaries of Cellarosi and Osman's paper *Bounds for Smooth Theta Sums with
Rational Parameters* (`arXiv:2306.11119`), under standard Lean axioms only:

- The Main Theorem for regular cut-offs (`main_theorem_regular`, `main_theorem_regular_explicit`,
  `main_theorem_regular_large_N`, `main_theorem_regular_coord`,
  `main_theorem_regular_coord_explicit`, `main_theorem_regular_coord_large_N`) and its explicit
  one-dimensional Riemann zeta specialization (`oneDim_regular_explicit_bound`,
  `oneDim_regular_explicit_bound_large_N`).
- The Main Theorem for real- and complex-valued Schwartz cut-offs (`main_theorem_schwartz_real`,
  `main_theorem_schwartz_real_inf_const`, `main_theorem_schwartz`) and the one-dimensional
  Schwartz corollaries (`main_corollary_one_dim`, `main_corollary_one_dim_inf_const`,
  `main_corollary_one_dim_real`).
- Uniform boundary bounds for the classical Jacobi theta function `jacobiTheta₂`
  (`jacobiTheta₂_bound_explicit`, `jacobiTheta₂_bound`), together with the counterexample
  `jacobiTheta₂_unbounded_as_im_tendsto_top` confirming that the boundary-approach condition
  (`0 < ε ≤ 1` / `ε * β² ≤ 1`) is essential.
- Uniform $O_\varepsilon(N^{1/2 + \varepsilon})$ estimates for sharp quadratic Weyl sums
  `sharpThetaSum` (`sharpThetaSum_bound`).
- Concrete intended-domain joint non-vacuity witnesses (`nonvacuity_one_dim_m3`,
  `nonvacuity_two_dim_schwartz`) matching Figures 1 and 3 of the paper ($m = 3$, $J_2(3) = 8$) and
  a nonzero 2D Schwartz bump function.

## Main declarations

- `mFun_neg_ge_inv_two_m_of_coord`, `main_theorem_regular_explicit`,
  `main_theorem_regular_large_N`, `main_theorem_regular`, `main_theorem_regular_coord_explicit`,
  `main_theorem_regular_coord`, `main_theorem_regular_coord_large_N`,
  `oneDim_regular_explicit_bound`, `oneDim_regular_explicit_bound_large_N`.
- `main_theorem_schwartz_real`, `main_theorem_schwartz_real_inf_const`, `main_theorem_schwartz`.
- `main_corollary_one_dim`, `main_corollary_one_dim_inf_const`, `thetaSum_fin1_eq_tsum_int`,
  `main_corollary_one_dim_real`.
- `jacobiTheta₂_bound_explicit`, `jacobiTheta₂_bound`, `jacobiTheta₂_unbounded_as_im_tendsto_top`.
- `sharpThetaSum_bound`.
- `nonvacuity_one_dim_m3`, `nonvacuity_two_dim_schwartz`.

## Source correspondence

- `introduction.tex`: Theorem `\label{thm:main-thm-intro}`
  (lines 9–17), Corollary `\label{cor:main-cor-intro}` (lines 21–27), Theorem
  `\label{thm:jacobi-theta-bound-intro}` (lines 39–48), Figures 1–3.
- `study-of-the-orbits.tex`: Theorem `\label{thm:main-theorem}`
  (lines 45–55), Proof of Theorem `\label{thm:main-thm-intro}` (lines 56–61), Remark
  `\label{remark:k=1}` (`\eqref{eq:k=1_constant}`, lines 63–78), Remark
  `\label{remark:additional-assumption2}` (lines 80–82).
- `theta-function-bounds.tex`: Proof of Theorem
  `\label{thm:jacobi-theta-bound-intro}` and `\eqref{statement-thm-bound-theta3-implied-constant}`
  (lines 36–88), Remark `\label{abundance-of-pairs-with-same-bound}` (lines 90–92), Corollary
  `\label{cor:S_N-bound}` (lines 116–135).
-/

public section

namespace Papers.arxiv_2306_11119

open Complex Real MeasureTheory Set UpperHalfPlane
open scoped RealInnerProductSpace

/-! ### Internal Helpers -/

private lemma riemannZeta_re_pos {η : ℝ} (hη : 1 < η) :
    0 < (riemannZeta (η : ℂ)).re := by
  have hsum : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-η) := by
    have h1 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-η) :=
      Real.summable_nat_rpow.mpr (by linarith)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
  have hre : 1 < (η : ℂ).re := by simpa using hη
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hre
  have hterm : (fun k : ℕ ↦ (1 : ℂ) / ((k : ℂ) + 1) ^ (η : ℂ)) =
      fun k : ℕ ↦ ((((k : ℝ) + 1) ^ (-η) : ℝ) : ℂ) := by
    ext k
    have hk : 0 < (k : ℝ) + 1 := by positivity
    rw [show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hk.le, one_div, ← Complex.ofReal_inv, Real.rpow_neg hk.le]
  rw [hterm, ← Complex.ofReal_tsum] at hzeta
  rw [hzeta, Complex.ofReal_re, hsum.tsum_eq_zero_add]
  have h0 : (((0 : ℕ) : ℝ) + 1) ^ (-η) = 1 := by norm_num
  have hnn : 0 ≤ ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) ^ (-η) :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  linarith

private lemma zeta_factor_pos {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 1 < η) :
    0 < 2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1) := by
  have h2η : (1 : ℝ) < (2 : ℝ) ^ η - 1 := by
    have : (2 : ℝ) < (2 : ℝ) ^ η := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hη
    linarith
  have hz := riemannZeta_re_pos hη
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  nlinarith

private lemma neg_toLp_fin1 (β : ℝ) :
    -(WithLp.toLp 2 ![β] : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 ![-β] := by
  ext i; rw [Fin.eq_zero i]; simp

private lemma norm_sq_toLp_fin1 (β : ℝ) :
    ‖(WithLp.toLp 2 ![β] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = β ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inv_two_m_rpow_neg {m : ℕ} (hm : 0 < m) (η : ℝ) :
    ((1 : ℝ) / (2 * (m : ℝ))) ^ (-η) = (2 * (m : ℝ)) ^ η := by
  have hpos : (0 : ℝ) < 2 * (m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    positivity
  rw [one_div, Real.inv_rpow hpos.le, Real.rpow_neg hpos.le, inv_inv]

private lemma oneDim_regular_bound_exact {η : ℝ} {f : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hη : 1 < η) (hf : IsRegularCutoff η f) {a b : ℤ} {m : ℕ}
    (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1) (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖thetaSum f N x (WithLp.toLp 2 ![(a : ℝ) / (2 * (m : ℝ))])
        (WithLp.toLp 2 ![(b : ℝ) / (2 * (m : ℝ))])‖ ≤
      (2 : ℝ) ^ ((2 * η - 1) / 4) * (3 : ℝ) ^ η *
        (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) *
        (1 + ((b : ℝ) / (2 * (m : ℝ))) ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) *
        kappaNorm η f * Real.sqrt (N : ℝ) := by
  set α : ℝ := (a : ℝ) / (2 * (m : ℝ))
  set β : ℝ := (b : ℝ) / (2 * (m : ℝ))
  set αv : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![α]
  set βv : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![β]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hη1 : ((1 : ℕ) : ℝ) < η := by simpa using hη
  let h_shift : HeisenbergRk 1 := ⟨0, (N : ℝ)⁻¹ • βv, 0⟩
  let f_N : EuclideanSpace ℝ (Fin 1) → ℂ := schrodingerOp h_shift f
  have hf_N : IsRegularCutoff η f_N :=
    isRegularCutoff_schrodingerOp hf (hf.integrable hη1) (by linarith) h_shift
  have hrel := thetaMod_shift_eq_thetaSum f x N hN αv βv
  have hsum_eq : ‖thetaSum f N x αv βv‖ =
      thetaMod f_N (horocyclePoint x N hN) 0 (αv, WithLp.toLp 2 ![-β]) * Real.sqrt (N : ℝ) := by
    have hpow : Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos,
        show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hrel' : thetaMod f_N (horocyclePoint x N hN) 0 (αv, WithLp.toLp 2 ![-β]) =
        (N : ℝ) ^ (-(1 : ℝ) / 2) * ‖thetaSum f N x αv βv‖ := by
      rw [← neg_toLp_fin1 β]
      simpa [f_N, h_shift, βv, Nat.cast_one] using hrel
    calc ‖thetaSum f N x αv βv‖
        = (Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2)) * ‖thetaSum f N x αv βv‖ := by
            rw [hpow, one_mul]
      _ = ((N : ℝ) ^ (-(1 : ℝ) / 2) * ‖thetaSum f N x αv βv‖) * Real.sqrt (N : ℝ) := by ring
      _ = thetaMod f_N (horocyclePoint x N hN) 0 (αv, WithLp.toLp 2 ![-β]) *
            Real.sqrt (N : ℝ) := by rw [← hrel']
  have hdist : (1 : ℝ) / (2 * m) ≤ mFunOne α (-β) := by
    rw [← (mFunOne_symm α β).1]
    exact mFunOne_ge_inv_two_m ha hb hm hgcd
  have hmod := thetaMod_le_zeta_of_mFunOne_ge hη hf_N hm.pos hdist (horocyclePoint x N hN) 0
  have hkap : kappaNorm η f_N ≤
      (3 : ℝ) ^ η * (1 + β ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) * kappaNorm η f := by
    have hbd := kappaNorm_schrodingerOp_le_of_lt hf hη1 h_shift
    have hxi : 1 + ‖h_shift.xi₁‖ ^ 2 + ‖h_shift.xi₂‖ ^ 2 = 1 + β ^ 2 / (N : ℝ) ^ 2 := by
      dsimp only [h_shift]
      rw [norm_zero, sq, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hNpos.le), mul_pow, norm_sq_toLp_fin1, inv_pow,
        inv_mul_eq_div]
    rwa [hxi] at hbd
  have hpre_nn : 0 ≤ (2 : ℝ) ^ ((2 * η - 1) / 4) *
      (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (zeta_factor_pos hm.pos hη).le
  rw [hsum_eq]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc thetaMod f_N (horocyclePoint x N hN) 0 (αv, WithLp.toLp 2 ![-β])
      ≤ (2 : ℝ) ^ ((2 * η - 1) / 4) *
          (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) *
          kappaNorm η f_N := hmod
    _ ≤ (2 : ℝ) ^ ((2 * η - 1) / 4) *
          (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) *
          ((3 : ℝ) ^ η * (1 + β ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) * kappaNorm η f) :=
        mul_le_mul_of_nonneg_left hkap hpre_nn
    _ = (2 : ℝ) ^ ((2 * η - 1) / 4) * (3 : ℝ) ^ η *
          (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) *
          (1 + β ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) * kappaNorm η f := by ring

private lemma oneDim_regular_bound_of_ratio_le {η : ℝ} {f : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hη : 1 < η) (hf : IsRegularCutoff η f) {a b : ℤ} {m : ℕ}
    (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1) (x : ℝ) {N : ℕ} (hN : 0 < N)
    {B : ℝ} (hB : 1 + ((b : ℝ) / (2 * (m : ℝ))) ^ 2 / (N : ℝ) ^ 2 ≤ B) :
    ‖thetaSum f N x (WithLp.toLp 2 ![(a : ℝ) / (2 * (m : ℝ))])
        (WithLp.toLp 2 ![(b : ℝ) / (2 * (m : ℝ))])‖ ≤
      (2 : ℝ) ^ ((2 * η - 1) / 4) * (3 : ℝ) ^ η *
        (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) *
        B ^ (η / 2) * kappaNorm η f * Real.sqrt (N : ℝ) := by
  have hrpow : (1 + ((b : ℝ) / (2 * (m : ℝ))) ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) ≤ B ^ (η / 2) :=
    Real.rpow_le_rpow (by positivity) hB (by linarith)
  have hpre_nn : 0 ≤ (2 : ℝ) ^ ((2 * η - 1) / 4) * (3 : ℝ) ^ η *
      (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (Real.rpow_nonneg (by norm_num) _)) (zeta_factor_pos hm.pos hη).le
  refine (oneDim_regular_bound_exact hη hf ha hb hm hgcd x hN).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hpre_nn) (kappaNorm_nonneg hf))
    (Real.sqrt_nonneg _)

private noncomputable def fin1EquivReal : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := WithLp.toLp 2 ![x]
  left_inv v := by ext i; rw [Fin.eq_zero i]; simp
  right_inv _ := rfl
  continuous_toFun := PiLp.continuous_apply 2 _ 0
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by rw [Fin.eq_zero i]; simpa using continuous_id')

/-! ### Section 1: Main Bounds for Regular Cut-offs -/

/-- If at least one coordinate pair `(α i, β i)` equals `(a / (2m), b / (2m))` with `a, b, m` odd
and `gcd(|a|, |b|, m) = 1`, then the higher-dimensional orbit infimum satisfies
`1 / (2m) ≤ m_k(α, -β)`. -/
theorem mFun_neg_ge_inv_two_m_of_coord {k : ℕ} (α β : EuclideanSpace ℝ (Fin k))
    {i : Fin k} {a b : ℤ} {m : ℕ} (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1)
    (hα : α i = (a : ℝ) / (2 * (m : ℝ))) (hβ : β i = (b : ℝ) / (2 * (m : ℝ))) :
    (1 : ℝ) / (2 * (m : ℝ)) ≤ mFun α (-β) := by
  have h1 : (1 : ℝ) / (2 * (m : ℝ)) ≤ mFunOne (α i) (β i) := by
    rw [hα, hβ]
    exact mFunOne_ge_inv_two_m ha hb hm hgcd
  have h2 : mFunOne (α i) (β i) = mFunOne (α i) ((-β) i) := by
    simpa [PiLp.neg_apply] using (mFunOne_symm (α i) (β i)).1
  exact h1.trans (h2.le.trans (mFun_ge_coord α (-β) i))

/-- Explicit-constant `N^{k/2}` upper bound for smooth theta sums with regular cut-offs:
the implied constant depends only on `k`, `m`, `η`, `‖β‖`, and `f`, uniformly across all
`x ∈ ℝ`, `N ≥ 1`, and admissible rational pairs `(a / (2m), b / (2m))`. -/
theorem main_theorem_regular_explicit {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) (α β : EuclideanSpace ℝ (Fin k))
    {i : Fin k} {a b : ℤ} {m : ℕ} (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1)
    (hα : α i = (a : ℝ) / (2 * (m : ℝ))) (hβ : β i = (b : ℝ) / (2 * (m : ℝ)))
    (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖thetaSum f N x α β‖ ≤
      ((2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η) *
        (3 : ℝ) ^ η * (1 + ‖β‖ ^ 2) ^ (η / 2) * kappaNorm η f) *
        (N : ℝ) ^ ((k : ℝ) / 2) := by
  have hδ : (0 : ℝ) < (1 : ℝ) / (2 * (m : ℝ)) := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.pos
    positivity
  have hm_ge := mFun_neg_ge_inv_two_m_of_coord α β ha hb hm hgcd hα hβ
  have hm_pos : 0 < mFun α (-β) := lt_of_lt_of_le hδ hm_ge
  have horb := orbitConst_le_of_mFun_ge hη hδ hm_ge
  rw [inv_two_m_rpow_neg hm.pos η] at horb
  refine (thetaSum_bound_of_mFun_pos hη hf hm_pos x hN).trans ?_
  have hfac_nn : 0 ≤ (3 : ℝ) ^ η * (1 + ‖β‖ ^ 2) ^ (η / 2) * kappaNorm η f :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (by positivity) _)) (kappaNorm_nonneg hf)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  calc orbitConst k α (-β) η * (3 : ℝ) ^ η * (1 + ‖β‖ ^ 2) ^ (η / 2) * kappaNorm η f
      = orbitConst k α (-β) η * ((3 : ℝ) ^ η * (1 + ‖β‖ ^ 2) ^ (η / 2) * kappaNorm η f) := by
          ring
    _ ≤ ((2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η)) *
          ((3 : ℝ) ^ η * (1 + ‖β‖ ^ 2) ^ (η / 2) * kappaNorm η f) :=
        mul_le_mul_of_nonneg_right horb hfac_nn
    _ = (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η) *
          (3 : ℝ) ^ η * (1 + ‖β‖ ^ 2) ^ (η / 2) * kappaNorm η f := by ring

/-- Under the additional assumption `‖β‖ ≤ N`, the explicit dependence on `‖β‖` is eliminated from
the constant in `main_theorem_regular_explicit`, replacing `(1 + ‖β‖²)^{η/2}` by `2^{η/2}`. -/
theorem main_theorem_regular_large_N {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) (α β : EuclideanSpace ℝ (Fin k))
    {i : Fin k} {a b : ℤ} {m : ℕ} (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1)
    (hα : α i = (a : ℝ) / (2 * (m : ℝ))) (hβ : β i = (b : ℝ) / (2 * (m : ℝ)))
    (x : ℝ) {N : ℕ} (hN : 0 < N) (hβN : ‖β‖ ≤ (N : ℝ)) :
    ‖thetaSum f N x α β‖ ≤
      ((2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η) *
        (3 : ℝ) ^ η * (2 : ℝ) ^ (η / 2) * kappaNorm η f) *
        (N : ℝ) ^ ((k : ℝ) / 2) := by
  have hδ : (0 : ℝ) < (1 : ℝ) / (2 * (m : ℝ)) := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.pos
    positivity
  have hm_ge := mFun_neg_ge_inv_two_m_of_coord α β ha hb hm hgcd hα hβ
  have hm_pos : 0 < mFun α (-β) := lt_of_lt_of_le hδ hm_ge
  have horb := orbitConst_le_of_mFun_ge hη hδ hm_ge
  rw [inv_two_m_rpow_neg hm.pos η] at horb
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiv_le : ‖β‖ ^ 2 / (N : ℝ) ^ 2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg β) hβN 2)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hrpow : (1 + ‖β‖ ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) ≤ (2 : ℝ) ^ (η / 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  refine (thetaSum_bound_of_mFun_pos_exact hη hf hm_pos x hN).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
  have h0 : 0 ≤ orbitConst k α (-β) η * (3 : ℝ) ^ η :=
    mul_nonneg (orbitConst_nonneg k α (-β) η) (Real.rpow_nonneg (by norm_num) _)
  have hfac_nn : 0 ≤ (3 : ℝ) ^ η * (2 : ℝ) ^ (η / 2) * kappaNorm η f :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg zero_le_two _)) (kappaNorm_nonneg hf)
  calc orbitConst k α (-β) η * (3 : ℝ) ^ η * (1 + ‖β‖ ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) *
          kappaNorm η f
      ≤ orbitConst k α (-β) η * (3 : ℝ) ^ η * (2 : ℝ) ^ (η / 2) * kappaNorm η f :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow h0) (kappaNorm_nonneg hf)
    _ = orbitConst k α (-β) η * ((3 : ℝ) ^ η * (2 : ℝ) ^ (η / 2) * kappaNorm η f) := by ring
    _ ≤ ((2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η)) *
          ((3 : ℝ) ^ η * (2 : ℝ) ^ (η / 2) * kappaNorm η f) :=
        mul_le_mul_of_nonneg_right horb hfac_nn
    _ = (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η) *
          (3 : ℝ) ^ η * (2 : ℝ) ^ (η / 2) * kappaNorm η f := by ring

/-- Uniform `N^{k/2}` upper bound for smooth theta sums with regular cut-offs: for `f ∈ S_η(ℝ^k)`
with `k < η`, `β ∈ ℝ^k`, and odd `m`, there exists `C > 0` (depending only on `k`, `m`, `η`, `β`,
and `f`) such that `‖S_N^f(x; α, β)‖ ≤ C N^{k/2}` for every `α ∈ ℝ^k` having a coordinate `i` with
`(α i, β i) = (a / (2m), b / (2m))` (`a, b` odd, `gcd(|a|, |b|, m) = 1`), every `x ∈ ℝ`, and every
`N ≥ 1`. -/
theorem main_theorem_regular {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) (β : EuclideanSpace ℝ (Fin k))
    {m : ℕ} (hm : Odd m) :
    ∃ C > 0, ∀ (α : EuclideanSpace ℝ (Fin k)) {i : Fin k} {a b : ℤ},
      Odd a → Odd b → Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1 →
      α i = (a : ℝ) / (2 * (m : ℝ)) → β i = (b : ℝ) / (2 * (m : ℝ)) →
      ∀ x : ℝ, ∀ N : ℕ, 0 < N →
        ‖thetaSum f N x α β‖ ≤ C * (N : ℝ) ^ ((k : ℝ) / 2) := by
  set C : ℝ := (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η) *
    (3 : ℝ) ^ η * (1 + ‖β‖ ^ 2) ^ (η / 2) * (kappaNorm η f + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.pos
  have htail_nn : 0 ≤ latticeTailBound k η := latticeTailBound_nonneg k η
  have hkap_nn : 0 ≤ kappaNorm η f := kappaNorm_nonneg hf
  have hsum_pos : 0 < (2 * (m : ℝ)) ^ η + latticeTailBound k η := by
    have : 0 < (2 * (m : ℝ)) ^ η := Real.rpow_pos_of_pos (by positivity) _
    linarith
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun α {i a b} ha hb hgcd hα hβ x N hN ↦ ?_⟩
  refine (main_theorem_regular_explicit hη hf α β ha hb hm hgcd hα hβ x hN).trans ?_
  have hpre_nn : 0 ≤ (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) *
      ((2 * (m : ℝ)) ^ η + latticeTailBound k η) * (3 : ℝ) ^ η *
      (1 + ‖β‖ ^ 2) ^ (η / 2) := by positivity
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  exact mul_le_mul_of_nonneg_left (by linarith) hpre_nn

private lemma main_theorem_regular_coord_exact {k : ℕ} {η : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) (α β : EuclideanSpace ℝ (Fin k))
    {i : Fin k} {a b : ℤ} {m : ℕ} (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1)
    (hα : α i = (a : ℝ) / (2 * (m : ℝ))) (hβ : β i = (b : ℝ) / (2 * (m : ℝ)))
    (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖thetaSum f N x α β‖ ≤
      ((2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η) *
        (3 : ℝ) ^ η * (1 + (β i) ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) * kappaNorm η f) *
        (N : ℝ) ^ ((k : ℝ) / 2) := by
  set v : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i (β i)
  set α' : EuclideanSpace ℝ (Fin k) := α + x • (β - v)
  set β' : EuclideanSpace ℝ (Fin k) := -v
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let h_shift : HeisenbergRk k := ⟨0, (N : ℝ)⁻¹ • v, 0⟩
  let f_N : EuclideanSpace ℝ (Fin k) → ℂ := schrodingerOp h_shift f
  have hf_N : IsRegularCutoff η f_N :=
    isRegularCutoff_schrodingerOp hf (hf.integrable hη) (le_trans (Nat.cast_nonneg k) hη.le) h_shift
  have hrel := thetaMod_shift_coord_eq_thetaSum f x N hN α β i
  have hsum_eq : ‖thetaSum f N x α β‖ =
      thetaMod f_N (horocyclePoint x N hN) 0 (α', β') * (N : ℝ) ^ ((k : ℝ) / 2) := by
    have hpow : (N : ℝ) ^ ((k : ℝ) / 2) * (N : ℝ) ^ (-(k : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hNpos, show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    calc ‖thetaSum f N x α β‖
        = ((N : ℝ) ^ ((k : ℝ) / 2) * (N : ℝ) ^ (-(k : ℝ) / 2)) * ‖thetaSum f N x α β‖ := by
            rw [hpow, one_mul]
      _ = ((N : ℝ) ^ (-(k : ℝ) / 2) * ‖thetaSum f N x α β‖) * (N : ℝ) ^ ((k : ℝ) / 2) := by ring
      _ = thetaMod f_N (horocyclePoint x N hN) 0 (α', β') * (N : ℝ) ^ ((k : ℝ) / 2) := by
        rw [← hrel]
  have hv_i : v i = β i := by
    change (PiLp.single 2 i (β i) : EuclideanSpace ℝ (Fin k)) i = β i
    simp
  have hα'_i : α' i = (a : ℝ) / (2 * (m : ℝ)) := by
    simp only [α', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hv_i, sub_self,
      mul_zero, add_zero, hα]
  have hβ'_i : β' i = -((b : ℝ) / (2 * (m : ℝ))) := by
    simp only [β', PiLp.neg_apply, hv_i, hβ]
  have hm'_ge : (1 : ℝ) / (2 * (m : ℝ)) ≤ mFun α' β' := by
    have h1 : (1 : ℝ) / (2 * (m : ℝ)) ≤
        mFunOne ((a : ℝ) / (2 * (m : ℝ))) ((b : ℝ) / (2 * (m : ℝ))) :=
      mFunOne_ge_inv_two_m ha hb hm hgcd
    have h2 : mFunOne ((a : ℝ) / (2 * (m : ℝ))) ((b : ℝ) / (2 * (m : ℝ))) =
        mFunOne (α' i) (β' i) := by
      rw [hα'_i, hβ'_i]
      exact (mFunOne_symm ((a : ℝ) / (2 * (m : ℝ))) ((b : ℝ) / (2 * (m : ℝ)))).1
    exact h1.trans (h2.le.trans (mFun_ge_coord α' β' i))
  have hδ : (0 : ℝ) < (1 : ℝ) / (2 * (m : ℝ)) := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.pos
    positivity
  have hm'_pos : 0 < mFun α' β' := lt_of_lt_of_le hδ hm'_ge
  have horb := orbitConst_le_of_mFun_ge hη hδ hm'_ge
  rw [inv_two_m_rpow_neg hm.pos η] at horb
  have hkap_le : kappaNorm η f_N ≤
      (3 : ℝ) ^ η * (1 + (β i) ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) * kappaNorm η f := by
    have hbd := kappaNorm_schrodingerOp_le_of_lt hf hη h_shift
    have hv_norm : ‖v‖ = |β i| := by
      change ‖(PiLp.single 2 i (β i) : EuclideanSpace ℝ (Fin k))‖ = |β i|
      rw [PiLp.norm_single, Real.norm_eq_abs]
    have hxi : 1 + ‖h_shift.xi₁‖ ^ 2 + ‖h_shift.xi₂‖ ^ 2 =
        1 + (β i) ^ 2 / (N : ℝ) ^ 2 := by
      dsimp only [h_shift]
      rw [norm_zero, sq, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hNpos.le), hv_norm, mul_pow, sq_abs, inv_pow,
        inv_mul_eq_div]
    rwa [hxi] at hbd
  have hmod : thetaMod f_N (horocyclePoint x N hN) 0 (α', β') ≤
      (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η) *
        (3 : ℝ) ^ η * (1 + (β i) ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) * kappaNorm η f := by
    have hfac_nn : 0 ≤ (3 : ℝ) ^ η * (1 + (β i) ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) * kappaNorm η f :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (by positivity) _)) (kappaNorm_nonneg hf)
    calc thetaMod f_N (horocyclePoint x N hN) 0 (α', β')
        ≤ orbitConst k α' β' η * kappaNorm η f_N :=
          thetaMod_le_orbitConst hη hf_N hm'_pos (horocyclePoint x N hN) 0
      _ ≤ orbitConst k α' β' η *
            ((3 : ℝ) ^ η * (1 + (β i) ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) * kappaNorm η f) :=
          mul_le_mul_of_nonneg_left hkap_le (orbitConst_nonneg k α' β' η)
      _ ≤ ((2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η)) *
            ((3 : ℝ) ^ η * (1 + (β i) ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) * kappaNorm η f) :=
          mul_le_mul_of_nonneg_right horb hfac_nn
      _ = (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η) *
            (3 : ℝ) ^ η * (1 + (β i) ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) * kappaNorm η f := by ring
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_right hmod (Real.rpow_nonneg hNpos.le _)

/-- Sharp single-coordinate `N^{k/2}` upper bound for smooth theta sums with regular cut-offs:
shifting only along an admissible coordinate `i` yields a constant depending only on `k`, `m`,
`η`, `|β i|`, and `f`, independent of all other coordinates of `α` and `β`. -/
theorem main_theorem_regular_coord_explicit {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) (α β : EuclideanSpace ℝ (Fin k))
    {i : Fin k} {a b : ℤ} {m : ℕ} (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1)
    (hα : α i = (a : ℝ) / (2 * (m : ℝ))) (hβ : β i = (b : ℝ) / (2 * (m : ℝ)))
    (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖thetaSum f N x α β‖ ≤
      ((2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η) *
        (3 : ℝ) ^ η * (1 + (β i) ^ 2) ^ (η / 2) * kappaNorm η f) *
        (N : ℝ) ^ ((k : ℝ) / 2) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
  have hdiv : (β i) ^ 2 / (N : ℝ) ^ 2 ≤ (β i) ^ 2 := div_le_self (sq_nonneg (β i)) hN1
  have hrpow : (1 + (β i) ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) ≤ (1 + (β i) ^ 2) ^ (η / 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  refine (main_theorem_regular_coord_exact hη hf α β ha hb hm hgcd hα hβ x hN).trans ?_
  have hpre_nn : 0 ≤ (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) *
      ((2 * (m : ℝ)) ^ η + latticeTailBound k η) * (3 : ℝ) ^ η :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (add_nonneg (Real.rpow_nonneg (by positivity) _) (latticeTailBound_nonneg k η)))
      (Real.rpow_nonneg (by norm_num) _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hpre_nn) (kappaNorm_nonneg hf))
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- Uniform `N^{k/2}` upper bound for regular cut-offs matching Theorem `\label{thm:main-theorem}`:
the constant `C > 0` depends only on `k`, `m`, `η`, `β₀` (a bound on `|β i|` at an admissible
coordinate `i`, in particular the smallest `|β i|` among admissible coordinates), and `f`,
uniformly over all `α, β ∈ ℝ^k`, `x ∈ ℝ`, and `N ≥ 1`. -/
theorem main_theorem_regular_coord {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) (β₀ : ℝ) {m : ℕ} (hm : Odd m) :
    ∃ C > 0, ∀ (α β : EuclideanSpace ℝ (Fin k)) {i : Fin k} {a b : ℤ},
      Odd a → Odd b → Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1 →
      α i = (a : ℝ) / (2 * (m : ℝ)) → β i = (b : ℝ) / (2 * (m : ℝ)) →
      |β i| ≤ |β₀| →
      ∀ x : ℝ, ∀ N : ℕ, 0 < N →
        ‖thetaSum f N x α β‖ ≤ C * (N : ℝ) ^ ((k : ℝ) / 2) := by
  set C : ℝ := (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η) *
    (3 : ℝ) ^ η * (1 + β₀ ^ 2) ^ (η / 2) * (kappaNorm η f + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.pos
  have htail_nn : 0 ≤ latticeTailBound k η := latticeTailBound_nonneg k η
  have hkap_nn : 0 ≤ kappaNorm η f := kappaNorm_nonneg hf
  have hsum_pos : 0 < (2 * (m : ℝ)) ^ η + latticeTailBound k η := by
    have : 0 < (2 * (m : ℝ)) ^ η := Real.rpow_pos_of_pos (by positivity) _
    linarith
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun α β {i a b} ha hb hgcd hα hβ hβ_le x N hN ↦ ?_⟩
  refine (main_theorem_regular_coord_explicit hη hf α β ha hb hm hgcd hα hβ x hN).trans ?_
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsq : (β i) ^ 2 ≤ β₀ ^ 2 := by
    rw [← sq_abs (β i), ← sq_abs β₀]
    exact pow_le_pow_left₀ (abs_nonneg (β i)) hβ_le 2
  have hrpow : (1 + (β i) ^ 2) ^ (η / 2) ≤ (1 + β₀ ^ 2) ^ (η / 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have hpre_nn : 0 ≤ (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) *
      ((2 * (m : ℝ)) ^ η + latticeTailBound k η) * (3 : ℝ) ^ η :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hsum_pos.le)
      (Real.rpow_nonneg (by norm_num) _)
  have h1 : (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η) *
      (3 : ℝ) ^ η * (1 + (β i) ^ 2) ^ (η / 2) * kappaNorm η f ≤ C :=
    mul_le_mul (mul_le_mul_of_nonneg_left hrpow hpre_nn) (by linarith) hkap_nn
      (mul_nonneg hpre_nn (Real.rpow_nonneg (by positivity) _))
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- Under the single-coordinate large-`N` condition `|β i| ≤ N`, the explicit `β`-dependence is
eliminated from `main_theorem_regular_coord_explicit`, replacing `(1 + (β i)²)^{η/2}` by
`2^{η/2}`. -/
theorem main_theorem_regular_coord_large_N {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) (α β : EuclideanSpace ℝ (Fin k))
    {i : Fin k} {a b : ℤ} {m : ℕ} (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1)
    (hα : α i = (a : ℝ) / (2 * (m : ℝ))) (hβ : β i = (b : ℝ) / (2 * (m : ℝ)))
    (x : ℝ) {N : ℕ} (hN : 0 < N) (hβN : |β i| ≤ (N : ℝ)) :
    ‖thetaSum f N x α β‖ ≤
      ((2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((2 * (m : ℝ)) ^ η + latticeTailBound k η) *
        (3 : ℝ) ^ η * (2 : ℝ) ^ (η / 2) * kappaNorm η f) *
        (N : ℝ) ^ ((k : ℝ) / 2) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiv_le : (β i) ^ 2 / (N : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity), ← sq_abs (β i)]
    exact pow_le_pow_left₀ (abs_nonneg (β i)) hβN 2
  have hrpow : (1 + (β i) ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) ≤ (2 : ℝ) ^ (η / 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  refine (main_theorem_regular_coord_exact hη hf α β ha hb hm hgcd hα hβ x hN).trans ?_
  have hpre_nn : 0 ≤ (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) *
      ((2 * (m : ℝ)) ^ η + latticeTailBound k η) * (3 : ℝ) ^ η :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (add_nonneg (Real.rpow_nonneg (by positivity) _) (latticeTailBound_nonneg k η)))
      (Real.rpow_nonneg (by norm_num) _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hpre_nn) (kappaNorm_nonneg hf))
    (Real.rpow_nonneg hNpos.le _)

/-- Explicit one-dimensional bound with Riemann zeta infimum constant: for `1 < η`, `f ∈ S_η(ℝ)`,
and `(α, β) = (a / (2m), b / (2m))` with `a, b, m` odd and `gcd(|a|, |b|, m) = 1`,
`‖S_N^f(x; α, β)‖ ≤ C √N` where `C` is the infimum over `η' ∈ (1, η]` of the explicit Riemann zeta
constant. -/
theorem oneDim_regular_explicit_bound {η : ℝ} {f : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hη : 1 < η) (hf : IsRegularCutoff η f) {a b : ℤ} {m : ℕ}
    (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1) (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖thetaSum f N x (WithLp.toLp 2 ![(a : ℝ) / (2 * (m : ℝ))])
        (WithLp.toLp 2 ![(b : ℝ) / (2 * (m : ℝ))])‖ ≤
      sInf ((fun η' : ℝ ↦
        (2 : ℝ) ^ ((2 * η' - 1) / 4) * (3 : ℝ) ^ η' *
          (2 * (m : ℝ) + 2 * (riemannZeta (η' : ℂ)).re * ((2 : ℝ) ^ η' - 1)) *
          (1 + ((b : ℝ) / (2 * (m : ℝ))) ^ 2) ^ (η' / 2) * kappaNorm η' f) ''
        Set.Ioc (1 : ℝ) η) * Real.sqrt (N : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
  have hB : 1 + ((b : ℝ) / (2 * (m : ℝ))) ^ 2 / (N : ℝ) ^ 2 ≤
      1 + ((b : ℝ) / (2 * (m : ℝ))) ^ 2 := by
    linarith [div_le_self (sq_nonneg ((b : ℝ) / (2 * (m : ℝ)))) hN1]
  rw [← div_le_iff₀ hsqrt_pos]
  refine le_csInf ⟨_, η, ⟨hη, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨η', ⟨hη'_gt, hη'_le⟩, rfl⟩
  rw [div_le_iff₀ hsqrt_pos]
  exact oneDim_regular_bound_of_ratio_le hη'_gt (hf.mono hη'_le) ha hb hm hgcd x hN hB

/-- Large-`N` sharpening of `oneDim_regular_explicit_bound`: when `|b / (2m)| ≤ N`, the factor
`(1 + (b / (2m))²)^{η'/2}` inside the Riemann zeta infimum constant may be replaced by
`2^{η'/2}`. -/
theorem oneDim_regular_explicit_bound_large_N {η : ℝ} {f : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hη : 1 < η) (hf : IsRegularCutoff η f) {a b : ℤ} {m : ℕ}
    (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1) (x : ℝ) {N : ℕ} (hN : 0 < N)
    (hβN : |(b : ℝ) / (2 * (m : ℝ))| ≤ (N : ℝ)) :
    ‖thetaSum f N x (WithLp.toLp 2 ![(a : ℝ) / (2 * (m : ℝ))])
        (WithLp.toLp 2 ![(b : ℝ) / (2 * (m : ℝ))])‖ ≤
      sInf ((fun η' : ℝ ↦
        (2 : ℝ) ^ ((2 * η' - 1) / 4) * (3 : ℝ) ^ η' *
          (2 * (m : ℝ) + 2 * (riemannZeta (η' : ℂ)).re * ((2 : ℝ) ^ η' - 1)) *
          (2 : ℝ) ^ (η' / 2) * kappaNorm η' f) ''
        Set.Ioc (1 : ℝ) η) * Real.sqrt (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hdiv_le : ((b : ℝ) / (2 * (m : ℝ))) ^ 2 / (N : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity), ← sq_abs ((b : ℝ) / (2 * (m : ℝ)))]
    exact pow_le_pow_left₀ (abs_nonneg _) hβN 2
  rw [← div_le_iff₀ hsqrt_pos]
  refine le_csInf ⟨_, η, ⟨hη, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨η', ⟨hη'_gt, hη'_le⟩, rfl⟩
  rw [div_le_iff₀ hsqrt_pos]
  exact oneDim_regular_bound_of_ratio_le hη'_gt (hf.mono hη'_le) ha hb hm hgcd x hN (by linarith)

/-! ### Section 2: Main Bounds for Schwartz Cut-offs -/

/-- Uniform `N^{k/2}` upper bound for real-valued Schwartz cut-offs: for any
`f : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℝ`, `β ∈ ℝ^k`, and odd `m`, there exists `C > 0`
(depending only on `k`, `m`, `β`, and `f`) such that `‖S_N^f(x; α, β)‖ ≤ C N^{k/2}` for every
`α ∈ ℝ^k` having a coordinate `i` with `(α i, β i) = (a / (2m), b / (2m))` (`a, b` odd,
`gcd(|a|, |b|, m) = 1`), every `x ∈ ℝ`, and every `N ≥ 1`. -/
theorem main_theorem_schwartz_real {k : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℝ)
    (β : EuclideanSpace ℝ (Fin k)) {m : ℕ} (hm : Odd m) :
    ∃ C > 0, ∀ (α : EuclideanSpace ℝ (Fin k)) {i : Fin k} {a b : ℤ},
      Odd a → Odd b → Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1 →
      α i = (a : ℝ) / (2 * (m : ℝ)) → β i = (b : ℝ) / (2 * (m : ℝ)) →
      ∀ x : ℝ, ∀ N : ℕ, 0 < N →
        ‖thetaSum (fun w ↦ (f w : ℂ)) N x α β‖ ≤ C * (N : ℝ) ^ ((k : ℝ) / 2) :=
  main_theorem_regular (η := (k : ℝ) + 1) (by linarith)
    (schwartzMap_real_isRegularCutoff f ((k : ℝ) + 1)) β hm

/-- Infimum-over-`η' > k` explicit-constant form of the Schwartz cut-off bound, eliminating any
choice of regularity exponent `η` from the implied constant. -/
theorem main_theorem_schwartz_real_inf_const {k : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℝ)
    (α β : EuclideanSpace ℝ (Fin k)) {i : Fin k} {a b : ℤ} {m : ℕ}
    (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1)
    (hα : α i = (a : ℝ) / (2 * (m : ℝ))) (hβ : β i = (b : ℝ) / (2 * (m : ℝ)))
    (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖thetaSum (fun w ↦ (f w : ℂ)) N x α β‖ ≤
      sInf ((fun η' : ℝ ↦
        orbitConst k α (-β) η' * (3 : ℝ) ^ η' * (1 + ‖β‖ ^ 2) ^ (η' / 2) *
          kappaNorm η' (fun w ↦ (f w : ℂ))) '' Set.Ioi (k : ℝ)) *
        (N : ℝ) ^ ((k : ℝ) / 2) := by
  have hδ : (0 : ℝ) < (1 : ℝ) / (2 * (m : ℝ)) := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.pos
    positivity
  have hm_pos : 0 < mFun α (-β) :=
    lt_of_lt_of_le hδ (mFun_neg_ge_inv_two_m_of_coord α β ha hb hm hgcd hα hβ)
  have hNpow : 0 < (N : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  rw [← div_le_iff₀ hNpow]
  refine le_csInf ⟨_, (k : ℝ) + 1, by simp, rfl⟩ ?_
  rintro _ ⟨η', hη', rfl⟩
  rw [div_le_iff₀ hNpow]
  exact thetaSum_bound_of_mFun_pos hη' (schwartzMap_real_isRegularCutoff f η') hm_pos x hN

/-- Uniform `N^{k/2}` upper bound for complex-valued Schwartz cut-offs
`f : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ`, with implied constant depending only on
`k`, `m`, `β`, and `f`. -/
theorem main_theorem_schwartz {k : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℂ)
    (β : EuclideanSpace ℝ (Fin k)) {m : ℕ} (hm : Odd m) :
    ∃ C > 0, ∀ (α : EuclideanSpace ℝ (Fin k)) {i : Fin k} {a b : ℤ},
      Odd a → Odd b → Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1 →
      α i = (a : ℝ) / (2 * (m : ℝ)) → β i = (b : ℝ) / (2 * (m : ℝ)) →
      ∀ x : ℝ, ∀ N : ℕ, 0 < N →
        ‖thetaSum (fun w ↦ f w) N x α β‖ ≤ C * (N : ℝ) ^ ((k : ℝ) / 2) :=
  main_theorem_regular (η := (k : ℝ) + 1) (by linarith)
    (schwartzMap_isRegularCutoff f ((k : ℝ) + 1)) β hm

/-! ### Section 3: One-Dimensional Schwartz Specialization -/

/-- Uniform `√N` upper bound for one-dimensional real-valued Schwartz cut-offs on `ℝ¹`: for fixed
`f`, odd `b`, and odd `m`, there exists `C > 0` (depending only on `m`, `b`, and `f`) such that
`‖S_N^f(x; a/(2m), b/(2m))‖ ≤ C √N` for all odd `a` with `gcd(|a|, |b|, m) = 1`, all `x ∈ ℝ`,
and all `N ≥ 1`. -/
theorem main_corollary_one_dim
    (f : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℝ) {b : ℤ} {m : ℕ}
    (hb : Odd b) (hm : Odd m) :
    ∃ C > 0, ∀ {a : ℤ}, Odd a → Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1 →
      ∀ x : ℝ, ∀ N : ℕ, 0 < N →
        ‖thetaSum (fun w ↦ (f w : ℂ)) N x
            (WithLp.toLp 2 ![(a : ℝ) / (2 * (m : ℝ))])
            (WithLp.toLp 2 ![(b : ℝ) / (2 * (m : ℝ))])‖ ≤ C * Real.sqrt (N : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := main_theorem_schwartz_real f
    (WithLp.toLp 2 ![(b : ℝ) / (2 * (m : ℝ))]) hm
  refine ⟨C, hCpos, fun {a} ha hgcd x N hN ↦ ?_⟩
  simpa [Nat.cast_one, Real.sqrt_eq_rpow] using
    hC (WithLp.toLp 2 ![(a : ℝ) / (2 * (m : ℝ))]) (i := 0) ha hb hgcd rfl rfl x N hN

/-- Explicit infimum constant over all `η' > 1` for one-dimensional real-valued Schwartz cut-offs,
expressed via `riemannZeta`. -/
theorem main_corollary_one_dim_inf_const
    (f : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℝ) {a b : ℤ} {m : ℕ}
    (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1) (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖thetaSum (fun w ↦ (f w : ℂ)) N x
        (WithLp.toLp 2 ![(a : ℝ) / (2 * (m : ℝ))])
        (WithLp.toLp 2 ![(b : ℝ) / (2 * (m : ℝ))])‖ ≤
      sInf ((fun η' : ℝ ↦
        (2 : ℝ) ^ ((2 * η' - 1) / 4) * (3 : ℝ) ^ η' *
          (2 * (m : ℝ) + 2 * (riemannZeta (η' : ℂ)).re * ((2 : ℝ) ^ η' - 1)) *
          (1 + ((b : ℝ) / (2 * (m : ℝ))) ^ 2) ^ (η' / 2) *
          kappaNorm η' (fun w ↦ (f w : ℂ))) '' Set.Ioi (1 : ℝ)) * Real.sqrt (N : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
  have hB : 1 + ((b : ℝ) / (2 * (m : ℝ))) ^ 2 / (N : ℝ) ^ 2 ≤
      1 + ((b : ℝ) / (2 * (m : ℝ))) ^ 2 := by
    linarith [div_le_self (sq_nonneg ((b : ℝ) / (2 * (m : ℝ)))) hN1]
  rw [← div_le_iff₀ hsqrt_pos]
  refine le_csInf ⟨_, (2 : ℝ), by norm_num, rfl⟩ ?_
  rintro _ ⟨η', hη', rfl⟩
  rw [div_le_iff₀ hsqrt_pos]
  exact oneDim_regular_bound_of_ratio_le hη' (schwartzMap_real_isRegularCutoff f η') ha hb hm
    hgcd x hN hB

/-- Identification of the 1D `EuclideanSpace ℝ (Fin 1)` theta sum `thetaSum` with the direct
integer series `∑' n : ℤ, g (n / N) * e(((1/2) n² + β n) x + α n)`. -/
theorem thetaSum_fin1_eq_tsum_int (g : ℝ → ℂ) (N : ℕ) (x α β : ℝ) :
    thetaSum (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w 0)) N x
        (WithLp.toLp 2 ![α]) (WithLp.toLp 2 ![β]) =
      ∑' n : ℤ, g ((n : ℝ) / (N : ℝ)) *
        eChar (((1 / 2) * (n : ℝ) ^ 2 + β * (n : ℝ)) * x + α * (n : ℝ)) := by
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  rw [thetaSum_def, ← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hcoord : ((N : ℝ)⁻¹ • intVec (e n)) 0 = (n : ℝ) / (N : ℝ) := by
    simp [e, div_eq_inv_mul]
  have hnorm : ‖intVec (e n)‖ ^ 2 = (n : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [e, Real.norm_eq_abs, sq_abs]
  have hinner (c : ℝ) : inner ℝ (WithLp.toLp 2 ![c]) (intVec (e n)) = c * (n : ℝ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [e, mul_comm]
  rw [hcoord, hnorm, hinner β, hinner α]

/-- Uniform `√N` upper bound stated directly for a real-valued Schwartz function
`f : SchwartzMap ℝ ℝ` on `ℝ`, with implied constant depending only on `m`, `b`, and `f`. -/
theorem main_corollary_one_dim_real (f : SchwartzMap ℝ ℝ) {b : ℤ} {m : ℕ}
    (hb : Odd b) (hm : Odd m) :
    ∃ C > 0, ∀ {a : ℤ}, Odd a → Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1 →
      ∀ x : ℝ, ∀ N : ℕ, 0 < N →
        ‖∑' n : ℤ, (f ((n : ℝ) / (N : ℝ)) : ℂ) *
            eChar (((1 / 2) * (n : ℝ) ^ 2 + ((b : ℝ) / (2 * (m : ℝ))) * (n : ℝ)) * x +
              ((a : ℝ) / (2 * (m : ℝ))) * (n : ℝ))‖ ≤ C * Real.sqrt (N : ℝ) := by
  let f1 : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℝ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ fin1EquivReal f
  obtain ⟨C, hCpos, hC⟩ := main_corollary_one_dim f1 hb hm
  refine ⟨C, hCpos, fun {a} ha hgcd x N hN ↦ ?_⟩
  have hfun : (fun w : EuclideanSpace ℝ (Fin 1) ↦ (f1 w : ℂ)) =
      fun w : EuclideanSpace ℝ (Fin 1) ↦ (f (w 0) : ℂ) := rfl
  rw [← thetaSum_fin1_eq_tsum_int (fun t ↦ (f t : ℂ)) N x
    ((a : ℝ) / (2 * (m : ℝ))) ((b : ℝ) / (2 * (m : ℝ))), ← hfun]
  exact hC ha hgcd x N hN

/-! ### Section 4: Uniform Bound for Classical Jacobi Theta `ϑ_3` -/

/-- Explicit upper bound for `jacobiTheta₂` along rational shifts with the optimized constant
`jacobiThetaMinConst m = min_{1 < η < 4/3} 2^{-1/4} 6^η (2m + 2ζ(η)(2^η - 1))`, valid for all
`ε > 0` satisfying `ε * (b / (2m))² ≤ 1`. -/
theorem jacobiTheta₂_bound_explicit {a b : ℤ} {m : ℕ} (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1) (x : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hεβ : ε * ((b : ℝ) / (2 * (m : ℝ))) ^ 2 ≤ 1) :
    ‖jacobiTheta₂ ((((a : ℝ) / (2 * (m : ℝ)) + ((b : ℝ) / (2 * (m : ℝ))) * x : ℝ) : ℂ))
        ((x : ℂ) + Complex.I * (ε : ℂ))‖ ≤
      jacobiThetaMinConst m * ε ^ (-(1 / 4 : ℝ)) := by
  set α : ℝ := (a : ℝ) / (2 * (m : ℝ))
  set β : ℝ := (b : ℝ) / (2 * (m : ℝ))
  obtain ⟨η, hη, hmin⟩ := jacobiThetaMinConst_attained hm.pos
  have hη0 : 0 ≤ η := by linarith [hη.1]
  have hη1 : ((1 : ℕ) : ℝ) < η := by simpa using hη.1
  have hη2pi : η ≤ 2 * Real.pi := by linarith [hη.2, Real.pi_gt_three]
  have hg_reg : IsRegularCutoff η gaussian1D := isRegularCutoff_gaussian1D hη0
  have hg_kap : kappaNorm η gaussian1D = 1 := kappaNorm_gaussian1D_of_le_two_pi hη0 hη2pi
  let h_shift : HeisenbergRk 1 := ⟨0, Real.sqrt ε • WithLp.toLp 2 ![β], 0⟩
  let f_ε : EuclideanSpace ℝ (Fin 1) → ℂ := schrodingerOp h_shift gaussian1D
  have hf_ε : IsRegularCutoff η f_ε :=
    isRegularCutoff_schrodingerOp hg_reg (hg_reg.integrable hη1) hη0 h_shift
  have hdist : (1 : ℝ) / (2 * m) ≤ mFunOne α (-β) := by
    rw [← (mFunOne_symm α β).1]
    exact mFunOne_ge_inv_two_m ha hb hm hgcd
  have hrel := thetaMod_shift_gaussian1D_eq_jacobiTheta₂ x hε α β
  have hmod : ε ^ ((1 : ℝ) / 4) *
        ‖jacobiTheta₂ ((α + β * x : ℝ) : ℂ) ((x : ℂ) + Complex.I * ε)‖ ≤
      (2 : ℝ) ^ ((2 * η - 1) / 4) *
        (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) * kappaNorm η f_ε := by
    rw [← hrel, neg_toLp_fin1]
    exact thetaMod_le_zeta_of_mFunOne_ge hη.1 hf_ε hm.pos hdist ⟨⟨x, ε⟩, hε⟩ 0
  have hkap : kappaNorm η f_ε ≤ (3 : ℝ) ^ η * (2 : ℝ) ^ (η / 2) := by
    have hbd := kappaNorm_schrodingerOp_le_of_lt hg_reg hη1 h_shift
    have hxi : 1 + ‖h_shift.xi₁‖ ^ 2 + ‖h_shift.xi₂‖ ^ 2 = 1 + ε * β ^ 2 := by
      dsimp only [h_shift]
      rw [norm_zero, sq, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg ε), mul_pow, Real.sq_sqrt hε.le, norm_sq_toLp_fin1]
    rw [hxi, hg_kap, mul_one] at hbd
    have hrpow : (1 + ε * β ^ 2) ^ (η / 2) ≤ (2 : ℝ) ^ (η / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    exact hbd.trans (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg (by norm_num) _))
  have hpow_alg : (2 : ℝ) ^ ((2 * η - 1) / 4) * ((3 : ℝ) ^ η * (2 : ℝ) ^ (η / 2)) =
      (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (6 : ℝ) ^ η := by
    have h2split : (2 : ℝ) ^ ((2 * η - 1) / 4) * (2 : ℝ) ^ (η / 2) =
        (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ η := by
      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    have h6 : (2 : ℝ) ^ η * (3 : ℝ) ^ η = (6 : ℝ) ^ η := by
      rw [← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
    calc (2 : ℝ) ^ ((2 * η - 1) / 4) * ((3 : ℝ) ^ η * (2 : ℝ) ^ (η / 2))
        = ((2 : ℝ) ^ ((2 * η - 1) / 4) * (2 : ℝ) ^ (η / 2)) * (3 : ℝ) ^ η := by ring
      _ = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * ((2 : ℝ) ^ η * (3 : ℝ) ^ η) := by rw [h2split]; ring
      _ = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (6 : ℝ) ^ η := by rw [h6]
  have hpre_nn : 0 ≤ (2 : ℝ) ^ ((2 * η - 1) / 4) *
      (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (zeta_factor_pos hm.pos hη.1).le
  have hprod : ε ^ ((1 : ℝ) / 4) *
        ‖jacobiTheta₂ ((α + β * x : ℝ) : ℂ) ((x : ℂ) + Complex.I * ε)‖ ≤
      jacobiThetaMinConst m := by
    calc ε ^ ((1 : ℝ) / 4) * ‖jacobiTheta₂ ((α + β * x : ℝ) : ℂ) ((x : ℂ) + Complex.I * ε)‖
        ≤ (2 : ℝ) ^ ((2 * η - 1) / 4) *
            (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) *
            ((3 : ℝ) ^ η * (2 : ℝ) ^ (η / 2)) :=
          hmod.trans (mul_le_mul_of_nonneg_left hkap hpre_nn)
      _ = ((2 : ℝ) ^ ((2 * η - 1) / 4) * ((3 : ℝ) ^ η * (2 : ℝ) ^ (η / 2))) *
            (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) := by ring
      _ = jacobiThetaConst m η := by rw [hpow_alg, jacobiThetaConst_def]
      _ = jacobiThetaMinConst m := hmin
  have hcancel : ε ^ (-(1 / 4 : ℝ)) * ε ^ ((1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add hε, show -(1 / 4 : ℝ) + (1 : ℝ) / 4 = 0 by ring, Real.rpow_zero]
  have hstep := mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hε.le (-(1 / 4 : ℝ)))
  rw [← mul_assoc, hcancel, one_mul, mul_comm (ε ^ (-(1 / 4 : ℝ)))] at hstep
  exact hstep

/-- Uniform `ε^{-1/4}` upper bound for `jacobiTheta₂` near the real axis: for any odd `m`, there is
a constant `C > 0` depending only on `m` such that
`‖ϑ_3(a/(2m) + (b/(2m)) x, x + iε)‖ ≤ C ε^{-1/4}` for all odd `a, b` with `gcd(|a|, |b|, m) = 1`
and `|b / (2m)| ≤ 1`, all `x ∈ ℝ`, and all `0 < ε ≤ 1`. -/
theorem jacobiTheta₂_bound {m : ℕ} (hm : Odd m) :
    ∃ C > 0, ∀ {a b : ℤ}, Odd a → Odd b →
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1 →
      |(b : ℝ) / (2 * (m : ℝ))| ≤ 1 →
      ∀ (x : ℝ) {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ‖jacobiTheta₂ ((((a : ℝ) / (2 * (m : ℝ)) + ((b : ℝ) / (2 * (m : ℝ))) * x : ℝ) : ℂ))
            ((x : ℂ) + Complex.I * (ε : ℂ))‖ ≤ C * ε ^ (-(1 / 4 : ℝ)) := by
  refine ⟨jacobiThetaMinConst m, jacobiThetaMinConst_pos hm.pos,
    fun {a b} ha hb hgcd hβ x {ε} hε0 hε1 ↦ ?_⟩
  have hβ_sq : ((b : ℝ) / (2 * (m : ℝ))) ^ 2 ≤ 1 := by
    rw [← sq_abs ((b : ℝ) / (2 * (m : ℝ)))]
    nlinarith [abs_nonneg ((b : ℝ) / (2 * (m : ℝ)))]
  have hεβ : ε * ((b : ℝ) / (2 * (m : ℝ))) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((b : ℝ) / (2 * m))]
  exact jacobiTheta₂_bound_explicit ha hb hm hgcd x hε0 hεβ

/-- Sharpness of the boundary-approach condition `ε ≤ 1` for `jacobiTheta₂_bound`:
as `ε → +∞`, `ϑ_3(α + β x, x + iε) → 1` while `ε^{-1/4} → 0`, so for every `C > 0` and every
`α, β, x ∈ ℝ` there exists `ε > 1` violating the upper bound `C ε^{-1/4}`. -/
theorem jacobiTheta₂_unbounded_as_im_tendsto_top {C : ℝ} (hC : 0 < C) (α β x : ℝ) :
    ∃ ε : ℝ, 1 < ε ∧
      C * ε ^ (-(1 / 4 : ℝ)) <
        ‖jacobiTheta₂ ((α + β * x : ℝ) : ℂ) ((x : ℂ) + Complex.I * ε)‖ := by
  set ε : ℝ := max 2 ((3 * C + 1) ^ 4)
  have hε2 : 2 ≤ ε := le_max_left _ _
  have hε1 : 1 < ε := by linarith
  have hε0 : 0 < ε := by linarith
  set z : ℂ := ((α + β * x : ℝ) : ℂ)
  set τ : ℂ := (x : ℂ) + Complex.I * (ε : ℂ)
  have hz_im : z.im = 0 := Complex.ofReal_im _
  have hτ_im : τ.im = ε := by simp [τ]
  set r : ℝ := Real.exp (-Real.pi * ε)
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_le : r ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    have h3 : -Real.pi * ε ≤ -3 := by nlinarith [Real.pi_gt_three]
    calc r ≤ Real.exp (-3) := Real.exp_le_exp.mpr h3
      _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
      _ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
      _ = 1 / 4 := by norm_num
  have hr_lt1 : r < 1 := by linarith
  have hgeom : Summable fun k : ℕ ↦ r * r ^ k :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left r
  let g : ℤ → ℂ := fun n ↦ jacobiTheta₂_term n z τ
  have hterm_le (n : ℤ) (k : ℕ) (hn : (k : ℝ) + 1 ≤ (n : ℝ) ^ 2) : ‖g n‖ ≤ r * r ^ k := by
    dsimp only [g]
    rw [norm_jacobiTheta₂_term, hz_im, hτ_im, mul_zero, sub_zero,
      show r * r ^ k = r ^ (k + 1) by ring, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hpiε : 0 < Real.pi * ε := mul_pos Real.pi_pos hε0
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith
  have hpos_le : ∀ k : ℕ, ‖g ((k : ℤ) + 1)‖ ≤ r * r ^ k := fun k ↦ by
    refine hterm_le ((k : ℤ) + 1) k ?_
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast; nlinarith
  have hneg_le : ∀ k : ℕ, ‖g (-((k : ℤ) + 1))‖ ≤ r * r ^ k := fun k ↦ by
    refine hterm_le (-((k : ℤ) + 1)) k ?_
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast; nlinarith
  have hpos_sum : Summable fun k : ℕ ↦ g ((k : ℤ) + 1) := .of_norm_bounded hgeom hpos_le
  have hneg_sum : Summable fun k : ℕ ↦ g (-((k : ℤ) + 1)) := .of_norm_bounded hgeom hneg_le
  have hgeom_val : ∑' k : ℕ, r * r ^ k ≤ 1 / 3 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1, ← div_eq_mul_inv]
    have h1r : 3 / 4 ≤ 1 - r := by linarith
    calc r / (1 - r) ≤ (1 / 4) / (3 / 4) :=
          div_le_div₀ (by norm_num) hr_le (by norm_num) h1r
      _ = 1 / 3 := by norm_num
  have hnorm_pos : ‖∑' k : ℕ, g ((k : ℤ) + 1)‖ ≤ 1 / 3 :=
    (norm_tsum_le_tsum_norm hpos_sum.norm).trans
      ((hpos_sum.norm.tsum_le_tsum hpos_le hgeom).trans hgeom_val)
  have hnorm_neg : ‖∑' k : ℕ, g (-((k : ℤ) + 1))‖ ≤ 1 / 3 :=
    (norm_tsum_le_tsum_norm hneg_sum.norm).trans
      ((hneg_sum.norm.tsum_le_tsum hneg_le hgeom).trans hgeom_val)
  have hsplit : jacobiTheta₂ z τ =
      (∑' k : ℕ, g ((k : ℤ) + 1)) + 1 + (∑' k : ℕ, g (-((k : ℤ) + 1))) := by
    have h0 : g 0 = 1 := by simp [g, jacobiTheta₂_term]
    have ht : ∑' n : ℤ, g n =
        (∑' k : ℕ, g ((k : ℤ) + 1)) + g 0 + ∑' k : ℕ, g (-((k : ℤ) + 1)) :=
      tsum_of_add_one_of_neg_add_one (f := g) hpos_sum hneg_sum
    rw [jacobiTheta₂]
    change ∑' n : ℤ, g n = _
    rw [ht, h0]
  have htheta_ge : (1 / 3 : ℝ) ≤ ‖jacobiTheta₂ z τ‖ := by
    set S₁ : ℂ := ∑' k : ℕ, g ((k : ℤ) + 1)
    set S₂ : ℂ := ∑' k : ℕ, g (-((k : ℤ) + 1))
    have hone : (1 : ℂ) = jacobiTheta₂ z τ - (S₁ + S₂) := by rw [hsplit]; ring
    have htri : (1 : ℝ) ≤ ‖jacobiTheta₂ z τ‖ + ‖S₁ + S₂‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖jacobiTheta₂ z τ - (S₁ + S₂)‖ := by rw [hone]
        _ ≤ ‖jacobiTheta₂ z τ‖ + ‖S₁ + S₂‖ := norm_sub_le _ _
    have hS : ‖S₁ + S₂‖ ≤ 2 / 3 := (norm_add_le S₁ S₂).trans (by linarith)
    linarith
  have hε_rpow : 3 * C + 1 ≤ ε ^ ((1 : ℝ) / 4) := by
    have hbase : (3 * C + 1) ^ 4 ≤ ε := le_max_right _ _
    have h1 : ((3 * C + 1) ^ 4) ^ ((1 : ℝ) / 4) = 3 * C + 1 := by
      rw [← Real.rpow_natCast (3 * C + 1) 4, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  have hupper : C * ε ^ (-(1 / 4 : ℝ)) < 1 / 3 := by
    have hpos4 : 0 < ε ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hε0 _
    rw [Real.rpow_neg hε0.le, ← div_eq_mul_inv, div_lt_iff₀ hpos4]
    linarith
  exact ⟨ε, hε1, lt_of_lt_of_le hupper htheta_ge⟩

/-! ### Section 5: Uniform Estimate for Sharp Weyl Sums `S_N` -/

/-- For odd `a, b, m` with `gcd(|a|, |b|, m) = 1` and every `0 < ε ≤ 1`, the sharp quadratic Weyl
sum satisfies `‖S_N(x; a/(2m), b/(2m))‖ ≤ C N^{1/2 + ε}` uniformly in `x ∈ ℝ` and `N ≥ 1`. -/
theorem sharpThetaSum_bound {a b : ℤ} {m : ℕ} (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C > 0, ∀ x : ℝ, ∀ N : ℕ, 0 < N →
      ‖sharpThetaSum N x ((a : ℝ) / (2 * (m : ℝ))) ((b : ℝ) / (2 * (m : ℝ)))‖ ≤
        C * (N : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  set η : ℝ := 1 + ε
  have hη_gt1 : 1 < η := by linarith
  have hη_mem : η ∈ Set.Ioc (1 : ℝ) 2 := ⟨hη_gt1, by linarith⟩
  obtain ⟨Cw, hCw_pos, hCw⟩ := exists_kappaNorm_smoothWindow_bound
  set β : ℝ := (b : ℝ) / (2 * (m : ℝ))
  set A : ℝ := (2 : ℝ) ^ ((2 * η - 1) / 4) * (3 : ℝ) ^ η *
    (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) *
    (1 + β ^ 2) ^ (η / 2)
  have hA_pos : 0 < A := by
    have hzf := zeta_factor_pos hm.pos hη_gt1
    positivity
  refine ⟨A * Cw, mul_pos hA_pos hCw_pos, fun x N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
  have hB : 1 + β ^ 2 / (N : ℝ) ^ 2 ≤ 1 + β ^ 2 := by
    linarith [div_le_self (sq_nonneg β) hN1]
  have hwin := isRegularCutoff_smoothWindow hN hη_mem
  have hkap : kappaNorm η (smoothWindow N) ≤ Cw * (N : ℝ) ^ ε := by
    simpa [η] using hCw N hN η hη_mem
  have hpow : (N : ℝ) ^ ε * Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos, add_comm]
  rw [← thetaSum_smoothWindow_eq_sharpThetaSum hN]
  calc ‖thetaSum (smoothWindow N) N x (WithLp.toLp 2 ![(a : ℝ) / (2 * (m : ℝ))])
          (WithLp.toLp 2 ![β])‖
      ≤ A * kappaNorm η (smoothWindow N) * Real.sqrt (N : ℝ) :=
        oneDim_regular_bound_of_ratio_le hη_gt1 hwin ha hb hm hgcd x hN hB
    _ ≤ A * (Cw * (N : ℝ) ^ ε) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkap hA_pos.le) (Real.sqrt_nonneg _)
    _ = (A * Cw) * ((N : ℝ) ^ ε * Real.sqrt (N : ℝ)) := by ring
    _ = (A * Cw) * (N : ℝ) ^ ((1 / 2 : ℝ) + ε) := by rw [hpow]

/-! ### Section 6: Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Concrete intended-domain joint non-vacuity witness for `k = 1`, `m = 3`, `a = 3`, `b = 1`,
corresponding to `(α, β) = (1/2, 1/6)`: jointly verifies all hypotheses and conclusions of
`jacobiTheta₂_bound_explicit`, `sharpThetaSum_bound`, `main_theorem_regular` (with nonzero
`gaussian1D`), and `card_goodRationalPairs_eq_jordanTotient` (`J_2(3) = 8`). -/
theorem nonvacuity_one_dim_m3 :
    Odd (3 : ℤ) ∧ Odd (1 : ℤ) ∧ Odd (3 : ℕ) ∧
    Nat.gcd (Nat.gcd (3 : ℤ).natAbs (1 : ℤ).natAbs) 3 = 1 ∧
    |((1 : ℤ) : ℝ) / (2 * (3 : ℕ))| ≤ 1 ∧
    gaussian1D 0 = 1 ∧
    IsRegularCutoff (2 : ℝ) gaussian1D ∧
    ArithmeticFunction.jordanTotient 2 3 = 8 ∧
    (Finset.univ.filter (fun p : ZMod (2 * 3) × ZMod (2 * 3) ↦
      Odd p.1.val ∧ Odd p.2.val ∧ Nat.gcd (Nat.gcd p.1.val p.2.val) 3 = 1)).card = 8 ∧
    (0 < jacobiThetaMinConst 3 ∧
      ∀ (x : ℝ) {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ‖jacobiTheta₂ (((1 / 2 + (1 / 6) * x : ℝ) : ℂ)) ((x : ℂ) + Complex.I * (ε : ℂ))‖ ≤
          jacobiThetaMinConst 3 * ε ^ (-(1 / 4 : ℝ))) ∧
    (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ C > 0, ∀ x : ℝ, ∀ N : ℕ, 0 < N →
        ‖sharpThetaSum N x (1 / 2) (1 / 6)‖ ≤ C * (N : ℝ) ^ ((1 / 2 : ℝ) + ε)) ∧
    (∃ C > 0, ∀ x : ℝ, ∀ N : ℕ, 0 < N →
      ‖thetaSum gaussian1D N x (WithLp.toLp 2 ![(1 / 2 : ℝ)]) (WithLp.toLp 2 ![(1 / 6 : ℝ)])‖ ≤
        C * Real.sqrt (N : ℝ)) := by
  have ha : Odd (3 : ℤ) := ⟨1, by norm_num⟩
  have hb : Odd (1 : ℤ) := ⟨0, by norm_num⟩
  have hm : Odd (3 : ℕ) := ⟨1, by norm_num⟩
  have hgcd : Nat.gcd (Nat.gcd (3 : ℤ).natAbs (1 : ℤ).natAbs) 3 = 1 := by decide
  have hα : ((3 : ℤ) : ℝ) / (2 * ((3 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  have hβ : ((1 : ℤ) : ℝ) / (2 * ((3 : ℕ) : ℝ)) = 1 / 6 := by norm_num
  have hβ_abs : |((1 : ℤ) : ℝ) / (2 * (3 : ℕ))| ≤ 1 := by rw [hβ]; norm_num
  have hgauss0 : gaussian1D 0 = 1 := by simp [gaussian1D_def]
  have hgauss_reg : IsRegularCutoff (2 : ℝ) gaussian1D := isRegularCutoff_gaussian1D (by norm_num)
  have hj3 : ArithmeticFunction.jordanTotient 2 3 = 8 := by
    rw [ArithmeticFunction.jordanTotient_apply_prime (by decide : Nat.Prime 3)]
    norm_num
  have hcard : (Finset.univ.filter (fun p : ZMod (2 * 3) × ZMod (2 * 3) ↦
      Odd p.1.val ∧ Odd p.2.val ∧ Nat.gcd (Nat.gcd p.1.val p.2.val) 3 = 1)).card = 8 := by
    rw [card_goodRationalPairs_eq_jordanTotient hm, hj3]
  refine ⟨ha, hb, hm, hgcd, hβ_abs, hgauss0, hgauss_reg, hj3, hcard, ?_, ?_, ?_⟩
  · refine ⟨jacobiThetaMinConst_pos hm.pos, fun x {ε} hε0 hε1 ↦ ?_⟩
    have hεβ : ε * (((1 : ℤ) : ℝ) / (2 * ((3 : ℕ) : ℝ))) ^ 2 ≤ 1 := by
      rw [hβ]; nlinarith
    have hbd := jacobiTheta₂_bound_explicit ha hb hm hgcd x hε0 hεβ
    rwa [hα, hβ] at hbd
  · intro ε hε0 hε1
    have hbd := sharpThetaSum_bound ha hb hm hgcd hε0 hε1
    rwa [hα, hβ] at hbd
  · have hα0 : (WithLp.toLp 2 ![(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 =
        ((3 : ℤ) : ℝ) / (2 * ((3 : ℕ) : ℝ)) := by norm_num
    have hβ0 : (WithLp.toLp 2 ![(1 / 6 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 =
        ((1 : ℤ) : ℝ) / (2 * ((3 : ℕ) : ℝ)) := by norm_num
    obtain ⟨C, hCpos, hC⟩ := main_theorem_regular (k := 1) (η := 2) (by norm_num) hgauss_reg
      (WithLp.toLp 2 ![(1 / 6 : ℝ)]) hm
    exact ⟨C, hCpos, fun x N hN ↦ by
      simpa [Nat.cast_one, Real.sqrt_eq_rpow] using
        hC (WithLp.toLp 2 ![(1 / 2 : ℝ)]) (i := 0) ha hb hgcd hα0 hβ0 x N hN⟩

/-- Concrete intended-domain joint non-vacuity witness for `k = 2`, `α = (1/2, 0)`,
`β = (1/6, 1/3)` (`m = 3`, `a = 3`, `b = 1`, coordinate `i = 0`), with an explicit nonzero 2D
Schwartz bump function `f` satisfying `f 0 = 1`, jointly witnessing `main_theorem_regular_coord`,
`main_theorem_regular`, and `main_theorem_schwartz_real`. -/
theorem nonvacuity_two_dim_schwartz :
    ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ,
      f 0 = 1 ∧
      IsRegularCutoff (3 : ℝ) (fun w ↦ (f w : ℂ)) ∧
      (∃ C > 0, ∀ x : ℝ, ∀ N : ℕ, 0 < N →
        ‖thetaSum (fun w ↦ (f w : ℂ)) N x
            (WithLp.toLp 2 ![(1 / 2 : ℝ), 0])
            (WithLp.toLp 2 ![(1 / 6 : ℝ), 1 / 3])‖ ≤ C * (N : ℝ)) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, one_pos, one_lt_two⟩
  let f : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ :=
    b.hasCompactSupport.toSchwartzMap b.contDiff
  have hf0 : f 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have hf_reg : IsRegularCutoff (3 : ℝ) (fun w ↦ (f w : ℂ)) :=
    schwartzMap_real_isRegularCutoff f 3
  have ha : Odd (3 : ℤ) := ⟨1, by norm_num⟩
  have hb : Odd (1 : ℤ) := ⟨0, by norm_num⟩
  have hm : Odd (3 : ℕ) := ⟨1, by norm_num⟩
  have hgcd : Nat.gcd (Nat.gcd (3 : ℤ).natAbs (1 : ℤ).natAbs) 3 = 1 := by decide
  have hα0 : (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 =
      ((3 : ℤ) : ℝ) / (2 * ((3 : ℕ) : ℝ)) := by norm_num
  have hβ0 : (WithLp.toLp 2 ![(1 / 6 : ℝ), 1 / 3] : EuclideanSpace ℝ (Fin 2)) 0 =
      ((1 : ℤ) : ℝ) / (2 * ((3 : ℕ) : ℝ)) := by norm_num
  obtain ⟨C, hCpos, hC⟩ := main_theorem_regular_coord (k := 2) (η := 3) (by norm_num) hf_reg
    (1 / 6 : ℝ) hm
  have _hreg := main_theorem_regular (k := 2) (η := 3) (by norm_num) hf_reg
    (WithLp.toLp 2 ![(1 / 6 : ℝ), 1 / 3]) hm
  have _hsch := main_theorem_schwartz_real f
    (WithLp.toLp 2 ![(1 / 6 : ℝ), 1 / 3]) hm
  refine ⟨f, hf0, hf_reg, C, hCpos, fun x N hN ↦ ?_⟩
  have hpow : (N : ℝ) ^ (((2 : ℕ) : ℝ) / 2) = (N : ℝ) := by norm_num
  simpa [hpow] using
    hC (WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) (WithLp.toLp 2 ![(1 / 6 : ℝ), 1 / 3])
      (i := 0) ha hb hgcd hα0 hβ0 (by rw [hβ0]; norm_num) x N hN

end Papers.arxiv_2306_11119
