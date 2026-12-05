module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiğit Can Acar, Lorena Acevedo, Şengül
   Kuru, "Unusual isospectral factorizations of shape invariant Hamiltonians with Scarf II
   potential", arXiv:2309.06044, https://arxiv.org/abs/2309.06044v2, DOI:
   https://doi.org/10.1088/1402-4896/ad081c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06044.AdjointsAndLattice
public import Papers.arxiv_2309_06044.ShiftActions

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Scarf II Real Bound-State Regularity, $L^2(\mathbb{R})$ Orthogonality, and Norm Positivity

Formalization of the sharp $L^2(\mathbb{R})$ and $H^1(\mathbb{R})$ bound-state theory,
Sturm–Liouville formal symmetry, Hermitian $L^2(\mathbb{R})$ orthogonality and norm positivity,
and real-parameter nonvanishing of the complex bilinear self-pairing from Section 2.1 of Acar,
Acevedo, and Kuru (`arXiv:2309.06044v2`).

## Main declarations

* **Ground-state & excited-state regularity**: `memLp_scarfGroundState_iff_re`,
  `memLp_scarfGroundState_iff`, `scarfEigenfun_ne_zero`, `memLp_scarfEigenfun`,
  `memLp_deriv_scarfEigenfun`, `scarfEigenvalue_inj_of_bound`.
* **$L^2(\mathbb{R})$ orthogonality, norm positivity & bilinear pairing**:
  `integral_star_scarfHamiltonian_scarfEigenfun`,
  `integral_star_scarfEigenfun_mul_eq_zero_of_ne`, `integral_norm_sq_scarfEigenfun_pos`,
  `integral_star_scarfEigenfun_self_ne_zero`, `complexBilinearPairing_scarfEigenfun_ofReal_ne_zero`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, `\label{psi0}` and line 138: ground-state
  square-integrability threshold $\beta > 1$ (`memLp_scarfGroundState_iff_re`,
  `memLp_scarfGroundState_iff`).
- `\label{h11}`, line 98, and `\label{prod1}`: excited bound-state nonvanishing,
  $L^2(\mathbb{R}) \cap H^1(\mathbb{R})$ regularity, distinct eigenvalues, Hermitian symmetry and
  orthogonality, and real bilinear self-pairing nonvanishing (`scarfEigenfun_ne_zero`,
  `memLp_scarfEigenfun`, `memLp_deriv_scarfEigenfun`, `scarfEigenvalue_inj_of_bound`,
  `integral_star_scarfHamiltonian_scarfEigenfun`,
  `integral_star_scarfEigenfun_mul_eq_zero_of_ne`, `integral_norm_sq_scarfEigenfun_pos`,
  `complexBilinearPairing_scarfEigenfun_ofReal_ne_zero`).

## Formalization Notes

None (see `LeftHierarchy.lean` for `\label{psin}` and `\label{e1}` errata).
-/

public section

open MeasureTheory Set Filter Finset Polynomial
open scoped ContDiff Topology

namespace Papers.arxiv_2309_06044

/-! ### 1. Ground-State & Excited-State $L^2(\mathbb{R})$ and $H^1(\mathbb{R})$ Regularity -/

private lemma integrable_cosh_two_mul_rpow_of_neg {p : ℝ} (hp : p < 0) :
    Integrable (fun x : ℝ ↦ (Real.cosh (2 * x)) ^ p) volume := by
  have hcont : Continuous (fun x : ℝ ↦ (Real.cosh (2 * x)) ^ p) :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).rpow_const
      fun x ↦ Or.inl (Real.cosh_pos (2 * x)).ne'
  have hpos : IntegrableOn (fun x : ℝ ↦ (Real.cosh (2 * x)) ^ p) (Ioi 0) volume := by
    have hexp : IntegrableOn (fun x : ℝ ↦ (2 : ℝ) ^ (-p) * Real.exp ((2 * p) * x))
        (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : 2 * p < 0) 0).const_mul _
    refine hexp.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.cosh_pos (2 * x)).le p)]
    have hlow : Real.exp (2 * x) / 2 ≤ Real.cosh (2 * x) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(2 * x))]
    have h1 : (Real.cosh (2 * x)) ^ p ≤ (Real.exp (2 * x) / 2) ^ p :=
      Real.rpow_le_rpow_of_nonpos (div_pos (Real.exp_pos (2 * x)) two_pos) hlow hp.le
    refine h1.trans (le_of_eq ?_)
    rw [Real.div_rpow (Real.exp_pos (2 * x)).le two_pos.le, ← Real.exp_mul, div_eq_mul_inv,
      ← Real.rpow_neg two_pos.le]
    ring_nf
  have hneg : IntegrableOn (fun x : ℝ ↦ (Real.cosh (2 * x)) ^ p) (Iic 0) volume := by
    have hexp : IntegrableOn (fun x : ℝ ↦ (2 : ℝ) ^ (-p) * Real.exp ((-2 * p) * x))
        (Iic 0) volume :=
      (integrableOn_exp_mul_Iic (by linarith : 0 < -2 * p) 0).const_mul _
    refine hexp.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.cosh_pos (2 * x)).le p)]
    have hlow : Real.exp (-(2 * x)) / 2 ≤ Real.cosh (2 * x) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (2 * x)]
    have h1 : (Real.cosh (2 * x)) ^ p ≤ (Real.exp (-(2 * x)) / 2) ^ p :=
      Real.rpow_le_rpow_of_nonpos (div_pos (Real.exp_pos (-(2 * x))) two_pos) hlow hp.le
    refine h1.trans (le_of_eq ?_)
    rw [Real.div_rpow (Real.exp_pos (-(2 * x))).le two_pos.le, ← Real.exp_mul, div_eq_mul_inv,
      ← Real.rpow_neg two_pos.le]
    ring_nf
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private lemma not_integrableOn_Ioi_of_pos_le {f : ℝ → ℝ} {a c : ℝ} (hc : 0 < c)
    (hle : ∀ x ∈ Ioi a, c ≤ f x) : ¬ IntegrableOn f (Ioi a) volume := fun hint ↦ by
  have hconst : IntegrableOn (fun _ : ℝ ↦ c) (Ioi a) volume := by
    refine hint.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg hc.le]
    exact hle x hx
  rw [IntegrableOn, integrable_const_iff] at hconst
  rcases hconst with rfl | hfin
  · exact lt_irrefl 0 hc
  · have hlt := hfin.measure_univ_lt_top
    rw [Measure.restrict_apply_univ, Real.volume_Ioi] at hlt
    exact lt_irrefl ⊤ hlt

private lemma norm_exp_arctan_bounds (α : ℂ) (y : ℝ) :
    Real.exp (-|α.re| * Real.pi) ≤ ‖Complex.exp (-(α / 2) * (Real.arctan y : ℂ))‖ ∧
      ‖Complex.exp (-(α / 2) * (Real.arctan y : ℂ))‖ ≤ Real.exp (|α.re| * Real.pi) := by
  rw [Complex.norm_exp]
  have hre : (-(α / 2) * (Real.arctan y : ℂ)).re = -(α.re / 2) * Real.arctan y := by
    simp [div_eq_mul_inv]
  rw [hre]
  have harc : |Real.arctan y| ≤ Real.pi := by
    rw [abs_le]
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan y, Real.pi_pos],
      by linarith [Real.arctan_lt_pi_div_two y, Real.pi_pos]⟩
  have habs : |-(α.re / 2) * Real.arctan y| ≤ |α.re| * Real.pi := by
    rw [abs_mul, abs_neg, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
    calc |α.re| / 2 * |Real.arctan y| ≤ |α.re| * |Real.arctan y| :=
          mul_le_mul_of_nonneg_right (half_le_self (abs_nonneg _)) (abs_nonneg _)
      _ ≤ |α.re| * Real.pi := mul_le_mul_of_nonneg_left harc (abs_nonneg _)
  exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).1]),
    Real.exp_le_exp.mpr (abs_le.mp habs).2⟩

/-- Sharp square-integrability characterization for general complex parameters
$\alpha, \beta \in \mathbb{C}$ and $N_0 \neq 0$: $\psi_{\alpha,\beta}^0 \in L^2(\mathbb{R})$
if and only if $1 < \mathrm{Re}\,\beta$. -/
theorem memLp_scarfGroundState_iff_re {α β : ℂ} {N₀ : ℂ} (hN : N₀ ≠ 0) :
    MemLp (scarfGroundState α β N₀).val 2 volume ↔ 1 < β.re := by
  rw [memLp_two_iff_integrable_sq_norm
    (continuous_val (scarfGroundState α β N₀)).aestronglyMeasurable]
  have hnorm : ∀ x : ℝ, ‖(scarfGroundState α β N₀).val x‖ ^ 2 =
      ‖N₀‖ ^ 2 * ‖Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ))‖ ^ 2 *
        (Real.cosh (2 * x)) ^ (-β.re + 1) := fun x ↦ by
    rw [val_scarfGroundState_eq_gudermannian, gudermannian_two_mul_eq_arctan_sinh,
      norm_mul, norm_mul, mul_pow, mul_pow]
    congr 1
    rw [Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_ofNat,
      Real.rpow_def_of_pos (Real.cosh_pos (2 * x))]
    congr 1
    simp [div_eq_mul_inv]; ring
  constructor
  · intro hint
    by_contra hle
    push Not at hle
    set c : ℝ := ‖N₀‖ ^ 2 * Real.exp (-|α.re| * Real.pi) ^ 2
    have hc : 0 < c := mul_pos (pow_pos (norm_pos_iff.mpr hN) 2) (pow_pos (Real.exp_pos _) 2)
    refine not_integrableOn_Ioi_of_pos_le (a := 0) hc (fun x _ ↦ ?_) hint.integrableOn
    rw [hnorm x]
    have h1 : Real.exp (-|α.re| * Real.pi) ^ 2 ≤
        ‖Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ))‖ ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (norm_exp_arctan_bounds α _).1 2
    have h2 : (1 : ℝ) ≤ (Real.cosh (2 * x)) ^ (-β.re + 1) :=
      Real.one_le_rpow (Real.one_le_cosh (2 * x)) (by linarith)
    calc c = c * 1 := (mul_one c).symm
      _ ≤ (‖N₀‖ ^ 2 *
            ‖Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ))‖ ^ 2) *
          (Real.cosh (2 * x)) ^ (-β.re + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2 zero_le_one (by positivity)
  · intro hβ
    set C : ℝ := ‖N₀‖ ^ 2 * Real.exp (|α.re| * Real.pi) ^ 2
    refine ((integrable_cosh_two_mul_rpow_of_neg (by linarith : -β.re + 1 < 0)).const_mul C).mono'
      ((continuous_val (scarfGroundState α β N₀)).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hnorm x]
    have h1 : ‖Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ))‖ ^ 2 ≤
        Real.exp (|α.re| * Real.pi) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_exp_arctan_bounds α _).2 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
      (Real.rpow_nonneg (Real.cosh_pos (2 * x)).le _)

/-- Sharp square-integrability characterization for real parameters $\alpha, \beta \in \mathbb{R}$
and $N_0 \neq 0$: $\psi_{\alpha,\beta}^0 \in L^2(\mathbb{R})$ if and only if $1 < \beta$. -/
theorem memLp_scarfGroundState_iff {α β : ℝ} {N₀ : ℂ} (hN : N₀ ≠ 0) :
    MemLp (scarfGroundState α β N₀).val 2 volume ↔ 1 < β := by
  simpa using memLp_scarfGroundState_iff_re (α := (α : ℂ)) (β := (β : ℂ)) hN

/-- Nonvanishing of `scarfEigenfun` in the bound-state regime $0 < \beta - 2n - 1$ whenever
$N \neq 0$. -/
theorem scarfEigenfun_ne_zero (α : ℂ) {β : ℝ} {n : ℕ} {N : ℂ} (hN : N ≠ 0)
    (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    scarfEigenfun α β n N ≠ 0 := by
  intro hz
  let μ : ℂ := -Complex.I * (α / 2) - ((β : ℂ) - 1) / 2 - 1 / 2
  let ν : ℂ := Complex.I * (α / 2) - ((β : ℂ) - 1) / 2 - 1 / 2
  let P : ℂ[X] := Polynomial.jacobiPoly ℂ μ ν n
  have hPeval : ∀ x : ℝ, P.eval (Complex.I * (Real.sinh (2 * x) : ℂ)) = 0 := fun x ↦ by
    have hv := congr_fun (congr_arg Subtype.val hz) x
    rw [ZeroMemClass.coe_zero, Pi.zero_apply, val_scarfEigenfun_apply] at hv
    have hpre : N * Complex.I ^ n *
        Complex.exp (-(((β : ℂ) - 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) *
        Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hN (pow_ne_zero n Complex.I_ne_zero))
        (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp hv).resolve_left hpre
  have hPzero : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (f := fun k : Fin (n + 1) ↦ Complex.I * (Real.sinh (2 * (k : ℝ)) : ℂ))
      (fun k₁ k₂ heq ↦ by
        have him := congr_arg Complex.im heq
        simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul, zero_add] at him
        exact Fin.ext (Nat.cast_injective (by linarith [Real.sinh_injective him] : (k₁ : ℝ) = k₂)))
      (fun k ↦ hPeval (k : ℝ)) <| by
        rw [Fintype.card_fin]
        exact Nat.lt_succ_of_le (Polynomial.natDegree_jacobiPoly_le ℂ μ ν n)
  have hcoeff : P.coeff n ≠ 0 := by
    refine Polynomial.coeff_jacobiPoly_self_ne_zero μ ν n fun k hk ↦ ?_
    have hsum : (k : ℂ) + (n : ℂ) + μ + ν + 1 = (((k + n : ℕ) : ℝ) - β + 1 : ℝ) := by
      dsimp [μ, ν]; push_cast; ring
    rw [hsum]
    refine Complex.ofReal_ne_zero.mpr (ne_of_lt ?_)
    have hknR : ((k + n : ℕ) : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      exact_mod_cast (show (k + n : ℕ) + 1 ≤ 2 * n by omega)
    linarith
  exact hcoeff (by rw [hPzero, coeff_zero])

private lemma memLp_cosh_rpow_mul_sinh_pow {p : ℝ} {k : ℕ} (hp : p + 2 * (k : ℝ) < 0) :
    MemLp (fun x : ℝ ↦ ((Real.cosh (2 * x) ^ (p / 2) : ℝ) : ℂ) * (Real.sinh (2 * x) : ℂ) ^ k)
      2 volume := by
  have hcont : Continuous (fun x : ℝ ↦
      ((Real.cosh (2 * x) ^ (p / 2) : ℝ) : ℂ) * (Real.sinh (2 * x) : ℂ) ^ k) :=
    (Complex.continuous_ofReal.comp
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).rpow_const
        fun x ↦ Or.inl (Real.cosh_pos (2 * x)).ne')).mul
      ((Complex.continuous_ofReal.comp
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).pow k)
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine (integrable_cosh_two_mul_rpow_of_neg hp).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Real.cosh_pos (2 * x)).le _), Real.norm_eq_abs,
    mul_pow, ← Real.rpow_natCast ((Real.cosh (2 * x)) ^ (p / 2)) 2,
    ← Real.rpow_mul (Real.cosh_pos (2 * x)).le, Nat.cast_ofNat, div_mul_cancel₀ p two_ne_zero]
  have hsh : |Real.sinh (2 * x)| ^ 2 ≤ Real.cosh (2 * x) ^ 2 := by
    rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq (2 * x)]
  have hshk : (|Real.sinh (2 * x)| ^ k) ^ 2 ≤ Real.cosh (2 * x) ^ (2 * (k : ℝ)) := by
    rw [← pow_mul, mul_comm k 2, pow_mul]
    have hc : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    calc (|Real.sinh (2 * x)| ^ 2) ^ k
        ≤ (Real.cosh (2 * x) ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg _) hsh k
      _ = Real.cosh (2 * x) ^ (2 * k) := by rw [← pow_mul]
      _ = (Real.cosh (2 * x)) ^ ((2 * k : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (Real.cosh (2 * x)) ^ (2 * (k : ℝ)) := by rw [hc]
  calc (Real.cosh (2 * x)) ^ p * (|Real.sinh (2 * x)| ^ k) ^ 2
      ≤ (Real.cosh (2 * x)) ^ p * (Real.cosh (2 * x)) ^ (2 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hshk (Real.rpow_nonneg (Real.cosh_pos (2 * x)).le _)
    _ = (Real.cosh (2 * x)) ^ (p + 2 * (k : ℝ)) :=
        (Real.rpow_add (Real.cosh_pos (2 * x)) p (2 * (k : ℝ))).symm

private lemma memLp_scarfGroundState_mul_poly {α : ℂ} {β : ℝ} {N₀ : ℂ} {P : ℂ[X]}
    (hdeg : (P.natDegree : ℝ) < (β - 1) / 2) :
    MemLp (fun x : ℝ ↦ (scarfGroundState α (β : ℂ) N₀).val x *
        P.eval (Complex.I * (Real.sinh (2 * x) : ℂ))) 2 volume := by
  have hpow : ∀ k : ℕ, k ≤ P.natDegree →
      MemLp (fun x : ℝ ↦ (scarfGroundState α (β : ℂ) N₀).val x *
          (Complex.I * (Real.sinh (2 * x) : ℂ)) ^ k) 2 volume := fun k hk ↦ by
    have hk_bound : (-β + 1) + 2 * (k : ℝ) < 0 := by
      have hk_le : (k : ℝ) ≤ P.natDegree := by exact_mod_cast hk
      linarith
    have hbase := memLp_cosh_rpow_mul_sinh_pow (p := -β + 1) (k := k) hk_bound
    set C : ℝ := ‖N₀‖ * Real.exp (|α.re| * Real.pi)
    refine hbase.of_le_mul (c := C)
      (((continuous_val (scarfGroundState α (β : ℂ) N₀)).mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_sinh.comp
            (continuous_const.mul continuous_id)))).pow k)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_I, one_mul,
      val_scarfGroundState_eq_gudermannian, gudermannian_two_mul_eq_arctan_sinh, norm_mul, norm_mul]
    have hexp_r : ‖Complex.exp (((-(β : ℂ) + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ))‖ =
        (Real.cosh (2 * x)) ^ ((-β + 1) / 2) := by
      rw [Complex.norm_exp, Real.rpow_def_of_pos (Real.cosh_pos (2 * x)),
        show ((-(β : ℂ) + 1) / 2 * (Real.log (Real.cosh (2 * x)) : ℂ)).re =
          ((-β + 1) / 2) * Real.log (Real.cosh (2 * x)) by
          rw [show (-(β : ℂ) + 1) / 2 = (((-β + 1) / 2 : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_mul, Complex.ofReal_re]]
      congr 1; ring
    have hexp_c : ‖((Real.cosh (2 * x) ^ ((-β + 1) / 2) : ℝ) : ℂ)‖ =
        (Real.cosh (2 * x)) ^ ((-β + 1) / 2) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Real.cosh_pos (2 * x)).le _)]
    rw [hexp_r, hexp_c, mul_assoc (‖N₀‖ * _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_exp_arctan_bounds α (Real.sinh (2 * x))).2 (norm_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (Real.cosh_pos (2 * x)).le _) (pow_nonneg (norm_nonneg _) k))
  have hsum_eq : (fun x : ℝ ↦ (scarfGroundState α (β : ℂ) N₀).val x *
        P.eval (Complex.I * (Real.sinh (2 * x) : ℂ))) =
      ∑ k ∈ range (P.natDegree + 1), fun x : ℝ ↦
        P.coeff k • ((scarfGroundState α (β : ℂ) N₀).val x *
          (Complex.I * (Real.sinh (2 * x) : ℂ)) ^ k) := by
    ext x; rw [eval_eq_sum_range, Finset.sum_apply, mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [smul_eq_mul]; ring
  rw [hsum_eq]
  have hmem_sum : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ P.natDegree) →
      MemLp (∑ k ∈ s, fun x : ℝ ↦ P.coeff k • ((scarfGroundState α (β : ℂ) N₀).val x *
        (Complex.I * (Real.sinh (2 * x) : ℂ)) ^ k)) 2 volume := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [MemLp.zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((hpow a (hs a (Finset.mem_insert_self a s))).const_smul (P.coeff a)).add
        (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
  exact hmem_sum (range (P.natDegree + 1)) fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

/-- Every bound-state eigenfunction $\psi_{\alpha,\beta}^n$ ($0 < \beta - 2n - 1$) belongs to
$L^2(\mathbb{R})$ for all $\alpha \in \mathbb{C}$, $\beta \in \mathbb{R}$, $n \in \mathbb{N}$,
and $N \in \mathbb{C}$. -/
theorem memLp_scarfEigenfun (α : ℂ) {β : ℝ} {n : ℕ} (N : ℂ) (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    MemLp (scarfEigenfun α β n N).val 2 volume := by
  rw [funext (val_scarfEigenfun_eq_ground_mul_poly α (β : ℂ) n N)]
  refine memLp_scarfGroundState_mul_poly ?_
  have hnd : ((Polynomial.jacobiPoly ℂ (-Complex.I * (α / 2) - ((β : ℂ) - 1) / 2 - 1 / 2)
      (Complex.I * (α / 2) - ((β : ℂ) - 1) / 2 - 1 / 2) n).natDegree : ℝ) ≤ n := by
    exact_mod_cast Polynomial.natDegree_jacobiPoly_le ℂ _ _ n
  linarith

/-- Every bound-state eigenfunction $\psi_{\alpha,\beta}^n$ ($0 < \beta - 2n - 1$) belongs to
$H^1(\mathbb{R})$ (its derivative lies in $L^2(\mathbb{R})$) for all $\alpha \in \mathbb{C}$,
$\beta \in \mathbb{R}$, $n \in \mathbb{N}$, and $N \in \mathbb{C}$. -/
theorem memLp_deriv_scarfEigenfun (α : ℂ) {β : ℝ} {n : ℕ} (N : ℂ)
    (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    MemLp (deriv (scarfEigenfun α β n N).val) 2 volume := by
  have hsum : deriv (scarfEigenfun α (β : ℂ) n N).val = fun x : ℝ ↦
      (realShiftMinus α (β : ℂ) (scarfEigenfun α (β : ℂ) n N)).val x -
        (α / (Real.cosh (2 * x) : ℂ) + ((β : ℂ) - 1) * (Real.tanh (2 * x) : ℂ)) *
          (scarfEigenfun α (β : ℂ) n N).val x := by
    ext x; rw [val_realShiftMinus_apply]; ring
  rw [hsum]
  have hshift : MemLp (realShiftMinus α (β : ℂ) (scarfEigenfun α (β : ℂ) n N)).val 2 volume := by
    cases n with
    | zero =>
      rw [realShiftMinus_scarfEigenfun_zero]
      have hz : (0 : SmoothFun).val = 0 := ZeroMemClass.coe_zero _
      rw [hz]
      exact MemLp.zero
    | succ m =>
      rw [realShiftMinus_scarfEigenfun_succ]
      have hm := memLp_scarfEigenfun α (β := β - 2) (n := m) N (by push_cast at hβ; linarith)
      rw [show ((β - 2 : ℝ) : ℂ) = (β : ℂ) - 2 by push_cast; ring] at hm
      have hval : (((β : ℂ) - 2 - (m : ℂ)) • scarfEigenfun α ((β : ℂ) - 2) m N).val =
          ((β : ℂ) - 2 - (m : ℂ)) • (scarfEigenfun α ((β : ℂ) - 2) m N).val :=
        funext fun x ↦ by rw [Submodule.coe_smul_of_tower, Pi.smul_apply]
      rw [hval]
      exact hm.const_smul _
  have hmul : MemLp (fun x : ℝ ↦
      (α / (Real.cosh (2 * x) : ℂ) + ((β : ℂ) - 1) * (Real.tanh (2 * x) : ℂ)) *
        (scarfEigenfun α (β : ℂ) n N).val x) 2 volume := by
    refine (memLp_scarfEigenfun α N hβ).of_le_mul (c := ‖α‖ + ‖(β : ℂ) - 1‖) ?_
      (Eventually.of_forall fun x ↦ ?_)
    · have hw : ContDiff ℝ ∞ (fun x : ℝ ↦
          α * ((Real.cosh (2 * x) : ℂ))⁻¹ + ((β : ℂ) - 1) * (Real.tanh (2 * x) : ℂ)) :=
        (contDiff_const.mul (contDiff_inv_ofReal_cosh_mul 2)).add
          (contDiff_const.mul (contDiff_ofReal_tanh_mul 2))
      exact (hw.continuous.mul
        (continuous_val (scarfEigenfun α (β : ℂ) n N))).aestronglyMeasurable.congr
          (Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply, div_eq_mul_inv])
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        (norm_nonneg _)
      · rw [div_eq_mul_inv, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.cosh_pos (2 * x)).le]
        exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (Real.one_le_cosh _))
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have ht : |Real.tanh (2 * x)| ≤ 1 := by
          rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos (2 * x))]
          exact div_le_one_of_le₀ (by
            simpa only [abs_of_pos (Real.cosh_pos (2 * x))] using
              sq_le_sq.mp (show Real.sinh (2 * x) ^ 2 ≤ Real.cosh (2 * x) ^ 2 by
                linarith [Real.cosh_sq_sub_sinh_sq (2 * x)])) (Real.cosh_pos (2 * x)).le
        exact mul_le_of_le_one_right (norm_nonneg _) ht
  exact hshift.sub hmul

/-- Distinctness of bound-state eigenvalues: for $0 < \beta - 2n_1 - 1$ and $0 < \beta - 2n_2 - 1$,
$E_{\alpha,\beta}^{n_1} = E_{\alpha,\beta}^{n_2}$ implies $n_1 = n_2$. -/
theorem scarfEigenvalue_inj_of_bound {β : ℝ} {n₁ n₂ : ℕ}
    (h₁ : 0 < β - 2 * (n₁ : ℝ) - 1) (h₂ : 0 < β - 2 * (n₂ : ℝ) - 1)
    (hE : scarfEigenvalue β n₁ = scarfEigenvalue β n₂) :
    n₁ = n₂ := by
  rw [scarfEigenvalue_def, scarfEigenvalue_def] at hE
  have heqR : (β - 1 - 2 * (n₁ : ℝ)) ^ 2 = (β - 1 - 2 * (n₂ : ℝ)) ^ 2 := by
    exact_mod_cast congr_arg Complex.re (neg_inj.mp hE)
  have hlin : β - 1 - 2 * (n₁ : ℝ) = β - 1 - 2 * (n₂ : ℝ) := by nlinarith
  exact Nat.cast_injective (by linarith : (n₁ : ℝ) = n₂)

/-! ### 2. $L^2(\mathbb{R})$ Orthogonality, Norm Positivity & Complex-Bilinear Nonvanishing -/

private lemma memLp_and_deriv_realShiftMinus_scarfEigenfun (α : ℂ) {β : ℝ} {n : ℕ} (N : ℂ)
    (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    MemLp (realShiftMinus α β (scarfEigenfun α β n N)).val 2 volume ∧
      MemLp (deriv (realShiftMinus α β (scarfEigenfun α β n N)).val) 2 volume := by
  cases n with
  | zero =>
    rw [realShiftMinus_scarfEigenfun_zero]
    have hz : (0 : SmoothFun).val = 0 := ZeroMemClass.coe_zero _
    rw [hz, deriv_zero]
    exact ⟨MemLp.zero, MemLp.zero⟩
  | succ m =>
    rw [realShiftMinus_scarfEigenfun_succ]
    have hβ2 : 0 < (β - 2) - 2 * (m : ℝ) - 1 := by push_cast at hβ; linarith
    have hm := memLp_scarfEigenfun α (β := β - 2) (n := m) N hβ2
    have hdm := memLp_deriv_scarfEigenfun α (β := β - 2) (n := m) N hβ2
    rw [show ((β - 2 : ℝ) : ℂ) = (β : ℂ) - 2 by push_cast; ring] at hm hdm
    have hval : (((β : ℂ) - 2 - (m : ℂ)) • scarfEigenfun α ((β : ℂ) - 2) m N).val =
        ((β : ℂ) - 2 - (m : ℂ)) • (scarfEigenfun α ((β : ℂ) - 2) m N).val :=
      funext fun x ↦ by rw [Submodule.coe_smul_of_tower, Pi.smul_apply]
    have hder : deriv (((β : ℂ) - 2 - (m : ℂ)) • (scarfEigenfun α ((β : ℂ) - 2) m N).val) =
        ((β : ℂ) - 2 - (m : ℂ)) • deriv (scarfEigenfun α ((β : ℂ) - 2) m N).val := by
      ext x; exact deriv_const_mul _ (differentiable_val _ x)
    rw [hval, hder]
    exact ⟨hm.const_smul _, hdm.const_smul _⟩

/-- Formal $L^2(\mathbb{R})$ symmetry of the real Scarf II Hamiltonian $H_{\alpha,\beta}$ on bound
states $\psi_{\alpha,\beta}^{n_1}, \psi_{\alpha,\beta}^{n_2}$ for $\alpha, \beta \in \mathbb{R}$
with $0 < \beta - 2n_1 - 1$ and $0 < \beta - 2n_2 - 1$. -/
theorem integral_star_scarfHamiltonian_scarfEigenfun (α : ℝ) {β : ℝ} {n₁ n₂ : ℕ}
    (N₁ N₂ : ℂ) (h₁ : 0 < β - 2 * (n₁ : ℝ) - 1) (h₂ : 0 < β - 2 * (n₂ : ℝ) - 1) :
    ∫ x : ℝ, star ((scarfHamiltonian α β (scarfEigenfun α β n₁ N₁)).val x) *
        (scarfEigenfun α β n₂ N₂).val x =
      ∫ x : ℝ, star ((scarfEigenfun α β n₁ N₁).val x) *
        (scarfHamiltonian α β (scarfEigenfun α β n₂ N₂)).val x := by
  let f₁ := scarfEigenfun (α : ℂ) (β : ℂ) n₁ N₁
  let f₂ := scarfEigenfun (α : ℂ) (β : ℂ) n₂ N₂
  let g₁ := realShiftMinus (α : ℂ) (β : ℂ) f₁
  let g₂ := realShiftMinus (α : ℂ) (β : ℂ) f₂
  have hf₁ := memLp_scarfEigenfun (α : ℂ) N₁ h₁
  have hdf₁ := memLp_deriv_scarfEigenfun (α : ℂ) N₁ h₁
  have hf₂ := memLp_scarfEigenfun (α : ℂ) N₂ h₂
  have hdf₂ := memLp_deriv_scarfEigenfun (α : ℂ) N₂ h₂
  obtain ⟨hg₁, hdg₁⟩ := memLp_and_deriv_realShiftMinus_scarfEigenfun (α : ℂ) N₁ h₁
  obtain ⟨hg₂, hdg₂⟩ := memLp_and_deriv_realShiftMinus_scarfEigenfun (α : ℂ) N₂ h₂
  have hstar_μ : star (realFactorEnergy (β : ℂ)) = realFactorEnergy (β : ℂ) := by
    rw [realFactorEnergy_def]; simp
  have hH_val : ∀ f : SmoothFun, ∀ x : ℝ,
      (scarfHamiltonian (α : ℂ) (β : ℂ) f).val x =
        (realShiftPlus (α : ℂ) (β : ℂ) (realShiftMinus (α : ℂ) (β : ℂ) f)).val x +
          realFactorEnergy (β : ℂ) * f.val x := fun f x ↦ by
    rw [scarfHamiltonian_eq_realShift, LinearMap.add_apply, mul_apply_eq_comp,
      Module.algebraMap_end_apply, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  have hL : (fun x : ℝ ↦ star ((scarfHamiltonian (α : ℂ) (β : ℂ) f₁).val x) * f₂.val x) =
      fun x : ℝ ↦ star ((realShiftPlus (α : ℂ) (β : ℂ) g₁).val x) * f₂.val x +
        realFactorEnergy (β : ℂ) * (star (f₁.val x) * f₂.val x) := by
    ext x; rw [hH_val f₁ x, star_add, star_mul, hstar_μ]; ring
  have hR : (fun x : ℝ ↦ star (f₁.val x) * (scarfHamiltonian (α : ℂ) (β : ℂ) f₂).val x) =
      fun x : ℝ ↦ star (f₁.val x) * (realShiftPlus (α : ℂ) (β : ℂ) g₂).val x +
        realFactorEnergy (β : ℂ) * (star (f₁.val x) * f₂.val x) := by
    ext x; rw [hH_val f₂ x]; ring
  have hint_μ : Integrable (fun x : ℝ ↦ realFactorEnergy (β : ℂ) * (star (f₁.val x) * f₂.val x))
      volume :=
    (hf₁.star.integrable_mul hf₂).const_mul _
  have hint_L1 : Integrable (fun x : ℝ ↦ star ((realShiftPlus (α : ℂ) (β : ℂ) g₁).val x) * f₂.val x)
      volume :=
    integrable_star_realShiftPlus_mul (α : ℂ) (β : ℂ) hg₁ hdg₁ hf₂
  have hint_R1 : Integrable (fun x : ℝ ↦ star (f₁.val x) * (realShiftPlus (α : ℂ) (β : ℂ) g₂).val x)
      volume :=
    hf₁.star.integrable_mul (memLp_realShiftPlus (α : ℂ) (β : ℂ) hg₂ hdg₂)
  rw [hL, hR, integral_add hint_L1 hint_μ, integral_add hint_R1 hint_μ]
  congr 1
  rw [integral_star_realShiftPlus_mul α β hg₁ hdg₁ hf₂ hdf₂]
  have hconj : ∀ u v : ℝ → ℂ,
      star (∫ x : ℝ, star (u x) * v x) = ∫ x : ℝ, star (v x) * u x := fun u v ↦ by
    rw [Complex.star_def, ← integral_conj]
    congr 1; ext x; rw [← Complex.star_def, star_mul, star_star, mul_comm]
  have hadj2 := congr_arg star (integral_star_realShiftPlus_mul α β hg₂ hdg₂ hf₁ hdf₁)
  rw [hconj, hconj] at hadj2
  exact hadj2.symm

/-- Mutual $L^2(\mathbb{R})$ orthogonality of distinct real Scarf II bound states: for
$\alpha, \beta \in \mathbb{R}$, $0 < \beta - 2n_1 - 1$, $0 < \beta - 2n_2 - 1$, and $n_1 \neq n_2$,
$\int_{\mathbb{R}} \overline{\psi_{\alpha,\beta}^{n_1}(x)} \psi_{\alpha,\beta}^{n_2}(x)\,dx = 0$. -/
theorem integral_star_scarfEigenfun_mul_eq_zero_of_ne (α : ℝ) {β : ℝ} {n₁ n₂ : ℕ}
    (N₁ N₂ : ℂ) (h₁ : 0 < β - 2 * (n₁ : ℝ) - 1) (h₂ : 0 < β - 2 * (n₂ : ℝ) - 1)
    (hne : n₁ ≠ n₂) :
    ∫ x : ℝ, star ((scarfEigenfun α β n₁ N₁).val x) * (scarfEigenfun α β n₂ N₂).val x = 0 := by
  have hsym := integral_star_scarfHamiltonian_scarfEigenfun α N₁ N₂ h₁ h₂
  rw [scarfHamiltonian_scarfEigenfun, scarfHamiltonian_scarfEigenfun] at hsym
  have hstar_E : star (scarfEigenvalue (β : ℂ) n₁) = scarfEigenvalue (β : ℂ) n₁ := by
    rw [scarfEigenvalue_def]; simp
  have hL : (fun x : ℝ ↦
      star ((scarfEigenvalue (β : ℂ) n₁ • scarfEigenfun (α : ℂ) (β : ℂ) n₁ N₁).val x) *
        (scarfEigenfun (α : ℂ) (β : ℂ) n₂ N₂).val x) =
      fun x : ℝ ↦ scarfEigenvalue (β : ℂ) n₁ *
        (star ((scarfEigenfun (α : ℂ) (β : ℂ) n₁ N₁).val x) *
          (scarfEigenfun (α : ℂ) (β : ℂ) n₂ N₂).val x) := by
    ext x
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, star_mul, hstar_E]; ring
  have hR : (fun x : ℝ ↦
      star ((scarfEigenfun (α : ℂ) (β : ℂ) n₁ N₁).val x) *
        (scarfEigenvalue (β : ℂ) n₂ • scarfEigenfun (α : ℂ) (β : ℂ) n₂ N₂).val x) =
      fun x : ℝ ↦ scarfEigenvalue (β : ℂ) n₂ *
        (star ((scarfEigenfun (α : ℂ) (β : ℂ) n₁ N₁).val x) *
          (scarfEigenfun (α : ℂ) (β : ℂ) n₂ N₂).val x) := by
    ext x
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]; ring
  rw [hL, hR, integral_const_mul, integral_const_mul] at hsym
  have hsub : (scarfEigenvalue (β : ℂ) n₁ - scarfEigenvalue (β : ℂ) n₂) *
      ∫ x : ℝ, star ((scarfEigenfun (α : ℂ) (β : ℂ) n₁ N₁).val x) *
        (scarfEigenfun (α : ℂ) (β : ℂ) n₂ N₂).val x = 0 := by
    linear_combination hsym
  have hEne : scarfEigenvalue (β : ℂ) n₁ - scarfEigenvalue (β : ℂ) n₂ ≠ 0 := fun h0 ↦
    hne (scarfEigenvalue_inj_of_bound h₁ h₂ (sub_eq_zero.mp h0))
  exact (mul_eq_zero.mp hsub).resolve_left hEne

/-- Strict positivity of the $L^2(\mathbb{R})$ squared norm of every bound state
$\psi_{\alpha,\beta}^n$ with $0 < \beta - 2n - 1$ and $N \neq 0$. -/
theorem integral_norm_sq_scarfEigenfun_pos (α : ℂ) {β : ℝ} {n : ℕ} {N : ℂ}
    (hN : N ≠ 0) (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    0 < ∫ x : ℝ, ‖(scarfEigenfun α β n N).val x‖ ^ 2 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, (scarfEigenfun α β n N).val x₀ ≠ 0 := by
    by_contra! hall
    exact scarfEigenfun_ne_zero α hN hβ (smoothFun_ext hall)
  exact integral_pos_of_integrable_nonneg_ne_zero
    ((continuous_val _).norm.pow 2)
    ((memLp_two_iff_integrable_sq_norm (continuous_val _).aestronglyMeasurable).mp
      (memLp_scarfEigenfun α N hβ))
    (fun _ ↦ sq_nonneg _)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀))

/-- Nonvanishing of the $L^2(\mathbb{R})$ Hermitian inner product
$\int_{\mathbb{R}} \overline{\psi_{\alpha,\beta}^n(x)}\,\psi_{\alpha,\beta}^n(x)\,dx \neq 0$ for
every bound state with $0 < \beta - 2n - 1$ and $N \neq 0$. -/
theorem integral_star_scarfEigenfun_self_ne_zero (α : ℂ) {β : ℝ} {n : ℕ} {N : ℂ}
    (hN : N ≠ 0) (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    ∫ x : ℝ, star ((scarfEigenfun α β n N).val x) * (scarfEigenfun α β n N).val x ≠ 0 := by
  have hfn : (fun x : ℝ ↦
      star ((scarfEigenfun α β n N).val x) * (scarfEigenfun α β n N).val x) =
      fun x : ℝ ↦ Complex.ofRealCLM (‖(scarfEigenfun α β n N).val x‖ ^ 2) := by
    ext x
    rw [Complex.ofRealCLM_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hint := (memLp_two_iff_integrable_sq_norm (continuous_val _).aestronglyMeasurable).mp
    (memLp_scarfEigenfun α N hβ)
  rw [hfn, Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply]
  exact Complex.ofReal_ne_zero.mpr (integral_norm_sq_scarfEigenfun_pos α hN hβ).ne'

/-- Nonvanishing of the unconjugated complex bilinear self-pairing
$\langle \psi_{\alpha,\beta}^n, \psi_{\alpha,\beta}^n \rangle =
\int_{\mathbb{R}} \psi_{\alpha,\beta}^n(x)^2\,dx \neq 0$ for real $\alpha, \beta \in \mathbb{R}$,
$0 < \beta - 2n - 1$, and $N \neq 0$. -/
theorem complexBilinearPairing_scarfEigenfun_ofReal_ne_zero (α : ℝ) {β : ℝ} {n : ℕ} {N : ℂ}
    (hN : N ≠ 0) (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    complexBilinearPairing (scarfEigenfun α β n N).val (scarfEigenfun α β n N).val ≠ 0 := by
  rw [complexBilinearPairing_def]
  let ψ₁ : SmoothFun := scarfEigenfun (α : ℂ) (β : ℂ) n ((1 : ℝ) : ℂ)
  have hscale : scarfEigenfun (α : ℂ) (β : ℂ) n N = N • ψ₁ := by
    rw [scarfEigenfun_smul, Complex.ofReal_one, mul_one]
  have hreal : ∀ x : ℝ, star (ψ₁.val x) = ψ₁.val x := fun x ↦ by
    simpa only [val_conjSmooth] using
      congr_fun (congr_arg Subtype.val (conjSmooth_scarfEigenfun_ofReal α β 1 n)) x
  have hfn : (fun x : ℝ ↦
      (scarfEigenfun (α : ℂ) (β : ℂ) n N).val x * (scarfEigenfun (α : ℂ) (β : ℂ) n N).val x) =
      fun x : ℝ ↦ N ^ 2 * (star (ψ₁.val x) * ψ₁.val x) := by
    ext x
    rw [hscale, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, hreal x]; ring
  rw [hfn, integral_const_mul]
  exact mul_ne_zero (pow_ne_zero 2 hN)
    (integral_star_scarfEigenfun_self_ne_zero (α : ℂ) (by norm_num) hβ)

end Papers.arxiv_2309_06044
