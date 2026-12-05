module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ridvan Ozdemir, Junshan Lin, "A rigorous
   mathematical theory for topological phases and edge modes in spring-mass mechanical systems",
   arXiv:2312.08518, https://arxiv.org/abs/2312.08518, DOI:
   https://doi.org/10.1098/rspa.2023.0910. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08518.Defs
public import Papers.arxiv_2312_08518.ArgAndZak

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Honeycomb Bloch Eigenpairs, Dirac Points, and Band Gap

Formalization of the periodic 2D honeycomb lattice model, Bloch eigenpairs, Brillouin-zone
vertices, Dirac points at `β = 0`, and band-gap opening for `β ≠ 0` from Section 2.1 of
`arXiv:2312.08518` (Ozdemir & Lin).

## Main declarations

* Reciprocal duality: `latticeVec_inner_recipVec`.
* Bloch ODE reduction: `periodic2D_harmonic_reduction`.
* Honeycomb eigenpairs: `honeycombEigvecPlus_weightedInner`, `honeycombEigvecMinus_weightedInner`,
  `honeycombMatrix_eigen`, `honeycombMatrix_eigen_d_eq_zero_pos`,
  `honeycombMatrix_eigen_d_eq_zero_neg`.
* Brillouin-zone vertices and periodicity: `remark_valley_d`, `honeycombCoupling_neg`,
  `honeycombCoupling_add_recipVec1`, `honeycombCoupling_add_recipVec2`.
* Dirac points and band gap: `honeycombCoupling_K1_linear_approx`, `diracPoint_at_vertices`,
  `band2DPlus_directional_deriv_K1`, `band2DMinus_directional_deriv_K1`, `remark_bandgap`.

## Source correspondence

* Section 2.1 (`paper.tex:488-625`): 2D honeycomb model, `M(κ)`, `λ_±`, `v_±`, Remark `valley_d`,
  Dirac points at `K₁, ..., K₆` for `β = 0`, and Remark `bandgap_remark`.

## Source notes

* At `d(κ) = 0` with `β ≠ 0`, one of the two denominators `3 - λ_±(κ)(1 + β)` in `evec_c`
  (`paper.tex:549`) vanishes (`v₋` for `β > 0`, `v₊` for `β < 0`). Whenever `d(κ) ≠ 0`, both
  `honeycombEigvecPlus` and `honeycombEigvecMinus` satisfy `M v_± = λ_± v_±`; at `d(κ) = 0`, the
  complementary eigenvector is `cvec2 (1 / √(1 + β)) 0`.
-/

public section

namespace Papers.arxiv_2312_08518

open Complex Real Matrix

/-! ### Direct and Reciprocal Lattice Duality -/

/-- Duality relations `a_i · b_j = 2π δ_{ij}` between direct and reciprocal honeycomb vectors. -/
theorem latticeVec_inner_recipVec {a : ℝ} (ha : a ≠ 0) :
    @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (latticeVec1 a) (recipVec1 a) = 2 * Real.pi ∧
    @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (latticeVec1 a) (recipVec2 a) = 0 ∧
    @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (latticeVec2 a) (recipVec1 a) = 0 ∧
    @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (latticeVec2 a) (recipVec2 a) = 2 * Real.pi := by
  rw [latticeVec1_def, latticeVec2_def, recipVec1_def, recipVec2_def]
  simp only [vec2_inner]
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · field_simp; ring

/-! ### 2D Bloch Time-Harmonic Reduction -/

private lemma hasDerivAt_harmonic_exp (c φ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((c * s + φ : ℝ) : ℂ)))
      (((c : ℝ) : ℂ) * Complex.I * Complex.exp (Complex.I * ((c * t + φ : ℝ) : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((c * s + φ : ℝ) : ℂ))
      (((c : ℝ) : ℂ) * Complex.I) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ c * s + φ) c t := by
      simpa using (hasDerivAt_id t).const_mul c |>.add_const φ
    simpa [mul_comm] using h1.ofReal_comp.const_mul Complex.I
  simpa [mul_comm] using hlin.cexp

private lemma second_deriv_harmonic (u : ℂ) (c φ t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ u * Complex.exp (Complex.I * ((c * s + φ : ℝ) : ℂ)))) t =
      -(((c ^ 2 : ℝ) : ℂ)) * (u * Complex.exp (Complex.I * ((c * t + φ : ℝ) : ℂ))) := by
  have h1 : deriv (fun s : ℝ ↦ u * Complex.exp (Complex.I * ((c * s + φ : ℝ) : ℂ))) =
      fun s : ℝ ↦ (u * (((c : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (Complex.I * ((c * s + φ : ℝ) : ℂ)) := by
    ext s; have hd := ((hasDerivAt_harmonic_exp c φ s).const_mul u).deriv; rwa [← mul_assoc] at hd
  rw [h1, ((hasDerivAt_harmonic_exp c φ t).const_mul (u * (((c : ℝ) : ℂ) * Complex.I))).deriv]
  have hI2 : (((c : ℝ) : ℂ) * Complex.I) * (((c : ℝ) : ℂ) * Complex.I) =
      -((c ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [show ((c : ℂ) * Complex.I) * ((c : ℂ) * Complex.I) =
      (c : ℂ) ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]; ring
  linear_combination u * hI2 * Complex.exp (Complex.I * ((c * t + φ : ℝ) : ℂ))

/-- Equivalence between the 2D periodic honeycomb ODEs under the Bloch ansatz `2dsoln` and the
`2 × 2` Bloch eigenvalue problem `M(κ) v = ω² v`. -/
theorem periodic2D_harmonic_reduction {m k a β ω : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hβ : |β| < 1) (κ : EuclideanSpace ℝ (Fin 2)) (ua ub : ℂ) :
    let Ua : ℤ → ℤ → ℝ → ℂ := fun p q t ↦
      ua * Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * t +
        @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ
          ((p : ℝ) • latticeVec1 a + (q : ℝ) • latticeVec2 a) : ℝ) : ℂ))
    let Ub : ℤ → ℤ → ℝ → ℂ := fun p q t ↦
      ub * Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * t +
        @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ
          ((p : ℝ) • latticeVec1 a + (q : ℝ) • latticeVec2 a) : ℝ) : ℂ))
    let ma : ℂ := m * (1 + β)
    let mb : ℂ := m * (1 - β)
    let kc : ℂ := k
    (∀ p q : ℤ, ∀ t : ℝ,
      ma * deriv (deriv (Ua p q)) t +
        kc * (3 * Ua p q t - Ub p q t - Ub (p - 1) q t - Ub p (q - 1) t) = 0 ∧
      mb * deriv (deriv (Ub p q)) t +
        kc * (3 * Ub p q t - Ua p q t - Ua (p + 1) q t - Ua p (q + 1) t) = 0) ↔
      honeycombMatrix a β κ *ᵥ cvec2 ua ub = ((ω ^ 2 : ℝ) : ℂ) • cvec2 ua ub := by
  intro Ua Ub ma mb kc
  have h1p : (1 + β : ℝ) ≠ 0 := by linarith [(abs_lt.mp hβ).1]
  have h1m : (1 - β : ℝ) ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  have h1pc : (1 + (β : ℂ)) ≠ 0 := by exact_mod_cast h1p
  have h1mc : (1 - (β : ℂ)) ≠ 0 := by exact_mod_cast h1m
  have hkm : Real.sqrt (k / m) ^ 2 = k / m := Real.sq_sqrt (div_pos hk hm).le
  have hkc : kc ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  set α₁ := @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ (latticeVec1 a)
  set α₂ := @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ (latticeVec2 a)
  have hstar_d : -1 - Complex.exp (-(Complex.I * (α₁ : ℂ))) -
      Complex.exp (-(Complex.I * (α₂ : ℂ))) = star (honeycombCoupling a κ) := by
    rw [honeycombCoupling_def]
    simp only [α₁, α₂, star_sub, star_neg, star_one, Complex.star_def, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have heq_point : ∀ p q : ℤ, ∀ t : ℝ,
      let E := Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * t +
        @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ
          ((p : ℝ) • latticeVec1 a + (q : ℝ) • latticeVec2 a) : ℝ) : ℂ))
      ma * deriv (deriv (Ua p q)) t +
          kc * (3 * Ua p q t - Ub p q t - Ub (p - 1) q t - Ub p (q - 1) t) =
        kc * (1 + (β : ℂ)) * E *
          ((honeycombMatrix a β κ *ᵥ cvec2 ua ub) 0 - ((ω ^ 2 : ℝ) : ℂ) * ua) ∧
      mb * deriv (deriv (Ub p q)) t +
          kc * (3 * Ub p q t - Ua p q t - Ua (p + 1) q t - Ua p (q + 1) t) =
        kc * (1 - (β : ℂ)) * E *
          ((honeycombMatrix a β κ *ᵥ cvec2 ua ub) 1 - ((ω ^ 2 : ℝ) : ℂ) * ub) := by
    intro p q t E
    have hd2a := second_deriv_harmonic ua (ω * Real.sqrt (k / m))
      (@inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ
        ((p : ℝ) • latticeVec1 a + (q : ℝ) • latticeVec2 a)) t
    have hd2b := second_deriv_harmonic ub (ω * Real.sqrt (k / m))
      (@inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ
        ((p : ℝ) • latticeVec1 a + (q : ℝ) • latticeVec2 a)) t
    have hsq : ((ω * Real.sqrt (k / m)) ^ 2 : ℝ) = ω ^ 2 * (k / m) := by rw [mul_pow, hkm]
    have hshift : ∀ (dp dq : ℤ) (u : ℂ),
        u * Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * t +
          @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ
            (((p + dp : ℤ) : ℝ) • latticeVec1 a +
              ((q + dq : ℤ) : ℝ) • latticeVec2 a) : ℝ) : ℂ)) =
        u * E * (Complex.exp (Complex.I * (((dp : ℝ) * α₁ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((dq : ℝ) * α₂ : ℝ) : ℂ))) := by
      intro dp dq u
      have hin : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ
          (((p + dp : ℤ) : ℝ) • latticeVec1 a + ((q + dq : ℤ) : ℝ) • latticeVec2 a) =
          @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ
            ((p : ℝ) • latticeVec1 a + (q : ℝ) • latticeVec2 a) +
            ((dp : ℝ) * α₁ + (dq : ℝ) * α₂) := by
        simp only [α₁, α₂, Int.cast_add, add_smul, inner_add_right, real_inner_smul_right]; ring
      rw [hin, show ω * Real.sqrt (k / m) * t + (@inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ
          ((p : ℝ) • latticeVec1 a + (q : ℝ) • latticeVec2 a) + ((dp : ℝ) * α₁ + (dq : ℝ) * α₂)) =
          (ω * Real.sqrt (k / m) * t + @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ
            ((p : ℝ) • latticeVec1 a + (q : ℝ) • latticeVec2 a)) +
          ((dp : ℝ) * α₁ + (dq : ℝ) * α₂) by ring]
      simp only [Complex.ofReal_add, mul_add, Complex.exp_add, E, mul_assoc]
    have hUb_pm1 : Ub (p - 1) q t = ub * E * Complex.exp (-(Complex.I * (α₁ : ℂ))) := by
      rw [show p - 1 = p + (-1 : ℤ) by ring]; simpa [Ub, add_zero] using hshift (-1) 0 ub
    have hUb_qm1 : Ub p (q - 1) t = ub * E * Complex.exp (-(Complex.I * (α₂ : ℂ))) := by
      rw [show q - 1 = q + (-1 : ℤ) by ring]; simpa [Ub, add_zero] using hshift 0 (-1) ub
    have hUa_pp1 : Ua (p + 1) q t = ua * E * Complex.exp (Complex.I * (α₁ : ℂ)) := by
      simpa [Ua] using hshift 1 0 ua
    have hUa_qp1 : Ua p (q + 1) t = ua * E * Complex.exp (Complex.I * (α₂ : ℂ)) := by
      simpa [Ua] using hshift 0 1 ua
    rw [honeycombMatrix_def]
    simp only [mat2_mulVec_zero, mat2_mulVec_one, cvec2_zero, cvec2_one]
    constructor
    · rw [hd2a, hsq, hUb_pm1, hUb_qm1]
      change ma * (-((ω ^ 2 * (k / m) : ℝ) : ℂ) * (ua * E)) +
          kc * (3 * (ua * E) - ub * E - ub * E * Complex.exp (-(Complex.I * (α₁ : ℂ))) -
            ub * E * Complex.exp (-(Complex.I * (α₂ : ℂ)))) = _
      rw [show 3 * (ua * E) - ub * E - ub * E * Complex.exp (-(Complex.I * (α₁ : ℂ))) -
          ub * E * Complex.exp (-(Complex.I * (α₂ : ℂ))) =
          3 * (ua * E) + ub * E * (-1 - Complex.exp (-(Complex.I * (α₁ : ℂ))) -
            Complex.exp (-(Complex.I * (α₂ : ℂ)))) by ring, hstar_d]
      dsimp [ma, kc]; push_cast; field_simp; ring
    · rw [hd2b, hsq, hUa_pp1, hUa_qp1]
      change mb * (-((ω ^ 2 * (k / m) : ℝ) : ℂ) * (ub * E)) +
          kc * (3 * (ub * E) - ua * E - ua * E * Complex.exp (Complex.I * (α₁ : ℂ)) -
            ua * E * Complex.exp (Complex.I * (α₂ : ℂ))) = _
      rw [show 3 * (ub * E) - ua * E - ua * E * Complex.exp (Complex.I * (α₁ : ℂ)) -
          ua * E * Complex.exp (Complex.I * (α₂ : ℂ)) =
          3 * (ub * E) + ua * E * (-1 - Complex.exp (Complex.I * (α₁ : ℂ)) -
            Complex.exp (Complex.I * (α₂ : ℂ))) by ring, ← honeycombCoupling_def]
      dsimp [mb, kc]; push_cast; field_simp; ring
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := h 0 0 0; obtain ⟨e0, e1⟩ := heq_point 0 0 0
    have hE : Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * (0 : ℝ) +
        @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ
          (((0 : ℤ) : ℝ) • latticeVec1 a + ((0 : ℤ) : ℝ) • latticeVec2 a) : ℝ) : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    rw [e0] at h0; rw [e1] at h1
    have hmul0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (mul_ne_zero hkc h1pc) hE))
    have hmul1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left
      (mul_ne_zero (mul_ne_zero hkc h1mc) hE))
    ext i; fin_cases i
    · simpa [Fin.isValue, cvec2_zero, smul_eq_mul] using hmul0
    · simpa [Fin.isValue, cvec2_one, smul_eq_mul] using hmul1
  · intro h p q t; obtain ⟨e0, e1⟩ := heq_point p q t
    have h0 : (honeycombMatrix a β κ *ᵥ cvec2 ua ub) 0 = ((ω ^ 2 : ℝ) : ℂ) * ua := by
      have := congrFun h 0; simpa [cvec2_zero, smul_eq_mul] using this
    have h1 : (honeycombMatrix a β κ *ᵥ cvec2 ua ub) 1 = ((ω ^ 2 : ℝ) : ℂ) * ub := by
      have := congrFun h 1; simpa [cvec2_one, smul_eq_mul] using this
    rw [e0, e1, h0, h1]; simp

/-! ### Eigenpairs and Normalization of `honeycombMatrix` -/

lemma weightedInner2D_self_real (β : ℝ) (u : Fin 2 → ℂ) :
    weightedInner2D β u u = (((1 + β) * ‖u 0‖ ^ 2 + (1 - β) * ‖u 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [weightedInner2D_def, mul_assoc, mul_assoc]
  have h0 : star (u 0) * u 0 = ((‖u 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, mul_comm, ← Complex.mul_conj, starRingEnd_apply]
  have h1 : star (u 1) * u 1 = ((‖u 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, mul_comm, ← Complex.mul_conj, starRingEnd_apply]
  rw [h0, h1]; push_cast; ring

lemma weightedInner2D_smul_left (β : ℝ) (c : ℂ) (u v : Fin 2 → ℂ) :
    weightedInner2D β (c • u) v = star c * weightedInner2D β u v := by
  simp only [weightedInner2D_def, Pi.smul_apply, smul_eq_mul, star_mul]; ring

lemma weightedInner2D_smul_right (β : ℝ) (c : ℂ) (u v : Fin 2 → ℂ) :
    weightedInner2D β u (c • v) = c * weightedInner2D β u v := by
  simp only [weightedInner2D_def, Pi.smul_apply, smul_eq_mul]; ring

lemma weightedInner2D_star_left_right (β : ℝ) (u v : Fin 2 → ℂ) :
    weightedInner2D β (fun i ↦ star (u i)) (fun i ↦ star (v i)) =
      star (weightedInner2D β u v) := by
  simp only [weightedInner2D_def, star_add, star_mul, Complex.star_def, Complex.conj_ofReal]; ring

lemma honeycombNormConstPlus_pos {a β : ℝ} (hβ : |β| < 1) (κ : EuclideanSpace ℝ (Fin 2)) :
    0 < honeycombNormConstPlus a β κ := by
  rw [honeycombNormConstPlus_def]; apply Real.sqrt_pos.mpr
  rw [weightedInner2D_self_real, Complex.ofReal_re, honeycombRawVecPlus_def, cvec2_one]
  have h1p : 0 < 1 + β := by linarith [(abs_lt.mp hβ).1]
  have h1m : 0 < 1 - β := by linarith [(abs_lt.mp hβ).2]
  simp only [norm_one, one_pow, mul_one]; positivity

lemma honeycombNormConstMinus_pos {a β : ℝ} (hβ : |β| < 1) (κ : EuclideanSpace ℝ (Fin 2)) :
    0 < honeycombNormConstMinus a β κ := by
  rw [honeycombNormConstMinus_def]; apply Real.sqrt_pos.mpr
  rw [weightedInner2D_self_real, Complex.ofReal_re, honeycombRawVecMinus_def, cvec2_one]
  have h1p : 0 < 1 + β := by linarith [(abs_lt.mp hβ).1]
  have h1m : 0 < 1 - β := by linarith [(abs_lt.mp hβ).2]
  simp only [norm_one, one_pow, mul_one]; positivity

private lemma weightedInner2D_normalize_unit {β : ℝ} (raw : Fin 2 → ℂ)
    (hpos : 0 < (weightedInner2D β raw raw).re) :
    let χ := Real.sqrt (weightedInner2D β raw raw).re
    weightedInner2D β (((1 / χ : ℝ) : ℂ) • raw) (((1 / χ : ℝ) : ℂ) • raw) = 1 := by
  intro χ
  have hχ : (χ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hreal : weightedInner2D β raw raw = ((χ ^ 2 : ℝ) : ℂ) := by
    rw [Real.sq_sqrt hpos.le, weightedInner2D_self_real, Complex.ofReal_re]
  rw [weightedInner2D_smul_left, weightedInner2D_smul_right, Complex.star_def,
    Complex.conj_ofReal, hreal]; push_cast; field_simp

/-- Weighted normalization `⟨v₊(κ), v₊(κ)⟩_{W_β} = 1` for all `|β| < 1`. -/
theorem honeycombEigvecPlus_weightedInner {a β : ℝ} (hβ : |β| < 1)
    (κ : EuclideanSpace ℝ (Fin 2)) :
    weightedInner2D β (honeycombEigvecPlus a β κ) (honeycombEigvecPlus a β κ) = 1 := by
  have hpos : 0 < (weightedInner2D β (honeycombRawVecPlus a β κ)
      (honeycombRawVecPlus a β κ)).re := by
    have := honeycombNormConstPlus_pos (a := a) hβ κ
    rwa [honeycombNormConstPlus_def, Real.sqrt_pos] at this
  simpa [honeycombEigvecPlus_def, honeycombNormConstPlus_def] using
    weightedInner2D_normalize_unit (honeycombRawVecPlus a β κ) hpos

/-- Weighted normalization `⟨v₋(κ), v₋(κ)⟩_{W_β} = 1` for all `|β| < 1`. -/
theorem honeycombEigvecMinus_weightedInner {a β : ℝ} (hβ : |β| < 1)
    (κ : EuclideanSpace ℝ (Fin 2)) :
    weightedInner2D β (honeycombEigvecMinus a β κ) (honeycombEigvecMinus a β κ) = 1 := by
  have hpos : 0 < (weightedInner2D β (honeycombRawVecMinus a β κ)
      (honeycombRawVecMinus a β κ)).re := by
    have := honeycombNormConstMinus_pos (a := a) hβ κ
    rwa [honeycombNormConstMinus_def, Real.sqrt_pos] at this
  simpa [honeycombEigvecMinus_def, honeycombNormConstMinus_def] using
    weightedInner2D_normalize_unit (honeycombRawVecMinus a β κ) hpos

lemma band2D_sqrt_eq {a β : ℝ} (hβ : |β| < 1) (κ : EuclideanSpace ℝ (Fin 2)) :
    Real.sqrt (9 * β ^ 2 / (1 - β ^ 2) ^ 2 + ‖honeycombCoupling a κ‖ ^ 2 / (1 - β ^ 2)) =
      Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2) / (1 - β ^ 2) := by
  have hden : 0 < 1 - β ^ 2 := by nlinarith [(abs_lt.mp hβ).1, (abs_lt.mp hβ).2]
  have heq : 9 * β ^ 2 / (1 - β ^ 2) ^ 2 + ‖honeycombCoupling a κ‖ ^ 2 / (1 - β ^ 2) =
      (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2) / (1 - β ^ 2) ^ 2 := by field_simp
  rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hden.le]

/-- Exact formula `3 - λ₊(κ)(1 + β) = -(3β + √(9β² + (1 - β²)|d(κ)|²)) / (1 - β)`. -/
lemma band2DPlus_sub_mul_add_one {a β : ℝ} (hβ : |β| < 1) (κ : EuclideanSpace ℝ (Fin 2)) :
    3 - band2DPlus a β κ * (1 + β) =
      -(3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2)) / (1 - β) := by
  have h1p : 1 + β ≠ 0 := by linarith [(abs_lt.mp hβ).1]
  have h1m : 1 - β ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  rw [band2DPlus_def, band2D_sqrt_eq hβ κ, show 1 - β ^ 2 = (1 - β) * (1 + β) by ring]
  field_simp; ring

/-- Exact formula `3 - λ₋(κ)(1 + β) = (-3β + √(9β² + (1 - β²)|d(κ)|²)) / (1 - β)`. -/
lemma band2DMinus_sub_mul_add_one {a β : ℝ} (hβ : |β| < 1) (κ : EuclideanSpace ℝ (Fin 2)) :
    3 - band2DMinus a β κ * (1 + β) =
      (-3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2)) / (1 - β) := by
  have h1p : 1 + β ≠ 0 := by linarith [(abs_lt.mp hβ).1]
  have h1m : 1 - β ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  rw [band2DMinus_def, band2D_sqrt_eq hβ κ, show 1 - β ^ 2 = (1 - β) * (1 + β) by ring]
  field_simp; ring

lemma sqrt_disc_gt_three_abs_beta {a β : ℝ} (hβ : |β| < 1) {κ : EuclideanSpace ℝ (Fin 2)}
    (hd : honeycombCoupling a κ ≠ 0) :
    3 * |β| < Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2) := by
  have hden : 0 < 1 - β ^ 2 := by nlinarith [(abs_lt.mp hβ).1, (abs_lt.mp hβ).2]
  have hd_pos : 0 < ‖honeycombCoupling a κ‖ := norm_pos_iff.mpr hd
  rw [← Real.sqrt_sq (show 0 ≤ 3 * |β| by positivity)]
  apply Real.sqrt_lt_sqrt (by positivity); rw [mul_pow, sq_abs]; nlinarith [sq_pos_of_pos hd_pos]

private lemma band2D_char_eq (a β : ℝ) (hβ : |β| < 1) (κ : EuclideanSpace ℝ (Fin 2))
    (lam : ℝ) (hchar : (3 - lam * (1 + β)) * (3 - lam * (1 - β)) = ‖honeycombCoupling a κ‖ ^ 2)
    (hden : 3 - lam * (1 + β) ≠ 0) :
    let raw := cvec2 (-(star (honeycombCoupling a κ)) / ((3 - lam * (1 + β) : ℝ) : ℂ)) 1
    honeycombMatrix a β κ *ᵥ raw = (lam : ℂ) • raw := by
  intro raw
  set denC : ℂ := ((3 - lam * (1 + β) : ℝ) : ℂ)
  have hdenC : denC ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  have h1pc : ((1 + β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [(abs_lt.mp hβ).1])
  have h1mc : ((1 - β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [(abs_lt.mp hβ).2])
  have hdd : honeycombCoupling a κ * star (honeycombCoupling a κ) =
      ((‖honeycombCoupling a κ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply]
  have hden_def : denC = 3 - (lam : ℂ) * ((1 + β : ℝ) : ℂ) := by dsimp [denC]; push_cast; rfl
  have hcharc : denC * (3 - (lam : ℂ) * ((1 - β : ℝ) : ℂ)) =
      honeycombCoupling a κ * star (honeycombCoupling a κ) := by
    rw [hdd, hden_def]; push_cast; exact_mod_cast hchar
  ext i; rw [honeycombMatrix_def]
  fin_cases i
  · change (mat2 _ _ _ _ *ᵥ raw) 0 = ((lam : ℂ) • raw) 0
    dsimp [raw]; simp only [mat2_mulVec_zero, cvec2_zero, cvec2_one]
    change ((3 / (1 + β : ℝ) : ℝ) : ℂ) * (-(star (honeycombCoupling a κ)) / denC) +
        (star (honeycombCoupling a κ) / ((1 + β : ℝ) : ℂ)) * 1 =
      (lam : ℂ) * (-(star (honeycombCoupling a κ)) / denC)
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]; field_simp; rw [hden_def]; ring
  · change (mat2 _ _ _ _ *ᵥ raw) 1 = ((lam : ℂ) • raw) 1
    dsimp [raw]; simp only [mat2_mulVec_one, cvec2_zero, cvec2_one]
    change (honeycombCoupling a κ / ((1 - β : ℝ) : ℂ)) * (-(star (honeycombCoupling a κ)) / denC) +
        ((3 / (1 - β : ℝ) : ℝ) : ℂ) * 1 = (lam : ℂ) * 1
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]; field_simp; linear_combination hcharc

/-- Eigenpair equations and normalization for `honeycombMatrix` whenever `d(κ) ≠ 0` and
`|β| < 1`. -/
theorem honeycombMatrix_eigen {a β : ℝ} (hβ : |β| < 1) {κ : EuclideanSpace ℝ (Fin 2)}
    (hd : honeycombCoupling a κ ≠ 0) :
    honeycombMatrix a β κ *ᵥ honeycombEigvecPlus a β κ =
      (band2DPlus a β κ : ℂ) • honeycombEigvecPlus a β κ ∧
    honeycombMatrix a β κ *ᵥ honeycombEigvecMinus a β κ =
      (band2DMinus a β κ : ℂ) • honeycombEigvecMinus a β κ ∧
    weightedInner2D β (honeycombEigvecPlus a β κ) (honeycombEigvecPlus a β κ) = 1 ∧
    weightedInner2D β (honeycombEigvecMinus a β κ) (honeycombEigvecMinus a β κ) = 1 := by
  set S := Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2)
  have hS : 3 * |β| < S := sqrt_disc_gt_three_abs_beta hβ hd
  have h1mb : 0 < 1 - β ^ 2 := by nlinarith [(abs_lt.mp hβ).1, (abs_lt.mp hβ).2]
  have hS_sq : S ^ 2 = 9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h1m : 1 - β ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  have h1p : 1 + β ≠ 0 := by linarith [(abs_lt.mp hβ).1]
  have hdenP : 3 - band2DPlus a β κ * (1 + β) ≠ 0 := by
    rw [band2DPlus_sub_mul_add_one hβ κ]; exact div_ne_zero (by linarith [neg_le_abs β]) h1m
  have hdenM : 3 - band2DMinus a β κ * (1 + β) ≠ 0 := by
    rw [band2DMinus_sub_mul_add_one hβ κ]; exact div_ne_zero (by linarith [le_abs_self β]) h1m
  have hcharP : (3 - band2DPlus a β κ * (1 + β)) * (3 - band2DPlus a β κ * (1 - β)) =
      ‖honeycombCoupling a κ‖ ^ 2 := by
    rw [band2DPlus_def, band2D_sqrt_eq hβ κ]
    change (3 - (3 / (1 - β ^ 2) + S / (1 - β ^ 2)) * (1 + β)) *
        (3 - (3 / (1 - β ^ 2) + S / (1 - β ^ 2)) * (1 - β)) = _
    rw [show 1 - β ^ 2 = (1 - β) * (1 + β) by ring]; field_simp; ring_nf; rw [hS_sq]; ring
  have hcharM : (3 - band2DMinus a β κ * (1 + β)) * (3 - band2DMinus a β κ * (1 - β)) =
      ‖honeycombCoupling a κ‖ ^ 2 := by
    rw [band2DMinus_def, band2D_sqrt_eq hβ κ]
    change (3 - (3 / (1 - β ^ 2) - S / (1 - β ^ 2)) * (1 + β)) *
        (3 - (3 / (1 - β ^ 2) - S / (1 - β ^ 2)) * (1 - β)) = _
    rw [show 1 - β ^ 2 = (1 - β) * (1 + β) by ring]; field_simp; ring_nf; rw [hS_sq]; ring
  refine ⟨?_, ?_, honeycombEigvecPlus_weightedInner hβ κ, honeycombEigvecMinus_weightedInner hβ κ⟩
  · rw [honeycombEigvecPlus_def, Matrix.mulVec_smul, smul_comm, honeycombRawVecPlus_def]
    exact congrArg _ (band2D_char_eq a β hβ κ (band2DPlus a β κ) hcharP hdenP)
  · rw [honeycombEigvecMinus_def, Matrix.mulVec_smul, smul_comm, honeycombRawVecMinus_def]
    exact congrArg _ (band2D_char_eq a β hβ κ (band2DMinus a β κ) hcharM hdenM)

private lemma weightedInner2D_vAlt {β : ℝ} (h1p : 0 < 1 + β) :
    let vAlt : Fin 2 → ℂ := cvec2 ((1 / Real.sqrt (1 + β) : ℝ) : ℂ) 0
    weightedInner2D β vAlt vAlt = 1 := by
  intro vAlt; rw [weightedInner2D_def]
  simp only [vAlt, cvec2_zero, cvec2_one, Complex.star_def, Complex.conj_ofReal, mul_zero,
    add_zero, ← Complex.ofReal_mul]
  exact_mod_cast (show (1 + β) * (1 / Real.sqrt (1 + β)) * (1 / Real.sqrt (1 + β)) = 1 by
    rw [mul_assoc, one_div_mul_one_div, ← sq, Real.sq_sqrt h1p.le, mul_one_div_cancel h1p.ne'])

/-- Eigenpairs at `d(κ) = 0` when `0 < β < 1` (`honeycombEigvecPlus` and `(1 / √(1 + β), 0)`). -/
theorem honeycombMatrix_eigen_d_eq_zero_pos {a β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {κ : EuclideanSpace ℝ (Fin 2)} (hd : honeycombCoupling a κ = 0) :
    let vAlt : Fin 2 → ℂ := cvec2 ((1 / Real.sqrt (1 + β) : ℝ) : ℂ) 0
    band2DPlus a β κ = 3 / (1 - β) ∧ band2DMinus a β κ = 3 / (1 + β) ∧
    honeycombMatrix a β κ *ᵥ honeycombEigvecPlus a β κ =
      (band2DPlus a β κ : ℂ) • honeycombEigvecPlus a β κ ∧
    honeycombMatrix a β κ *ᵥ vAlt = (band2DMinus a β κ : ℂ) • vAlt ∧
    weightedInner2D β vAlt vAlt = 1 := by
  intro vAlt
  have hβ : |β| < 1 := abs_lt.mpr ⟨by linarith, hβ1⟩
  have h1p : 0 < 1 + β := by linarith
  have h1m : 0 < 1 - β := by linarith
  have hS : Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2) = 3 * β := by
    rw [show 9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2 = (3 * β) ^ 2 by
      rw [hd, norm_zero]; ring, Real.sqrt_sq (by linarith)]
  have hP : band2DPlus a β κ = 3 / (1 - β) := by
    rw [band2DPlus_def, band2D_sqrt_eq hβ κ, hS, show 1 - β ^ 2 = (1 - β) * (1 + β) by ring]
    field_simp
  have hM : band2DMinus a β κ = 3 / (1 + β) := by
    rw [band2DMinus_def, band2D_sqrt_eq hβ κ, hS, show 1 - β ^ 2 = (1 - β) * (1 + β) by ring]
    field_simp
  refine ⟨hP, hM, ?_, ?_, weightedInner2D_vAlt h1p⟩
  · rw [honeycombEigvecPlus_def, honeycombRawVecPlus_def, hd, star_zero, neg_zero, zero_div, hP]
    ext i; rw [honeycombMatrix_def, hd, star_zero]; fin_cases i <;> simp [smul_eq_mul]
  · ext i; rw [honeycombMatrix_def, hd, star_zero, hM]; fin_cases i <;> simp [vAlt, smul_eq_mul]

/-- Eigenpairs at `d(κ) = 0` when `-1 < β < 0` (`(1 / √(1 + β), 0)` and `honeycombEigvecMinus`). -/
theorem honeycombMatrix_eigen_d_eq_zero_neg {a β : ℝ} (hβm : -1 < β) (hβ0 : β < 0)
    {κ : EuclideanSpace ℝ (Fin 2)} (hd : honeycombCoupling a κ = 0) :
    let vAlt : Fin 2 → ℂ := cvec2 ((1 / Real.sqrt (1 + β) : ℝ) : ℂ) 0
    band2DPlus a β κ = 3 / (1 + β) ∧ band2DMinus a β κ = 3 / (1 - β) ∧
    honeycombMatrix a β κ *ᵥ vAlt = (band2DPlus a β κ : ℂ) • vAlt ∧
    honeycombMatrix a β κ *ᵥ honeycombEigvecMinus a β κ =
      (band2DMinus a β κ : ℂ) • honeycombEigvecMinus a β κ ∧
    weightedInner2D β vAlt vAlt = 1 := by
  intro vAlt
  have hβ : |β| < 1 := abs_lt.mpr ⟨hβm, by linarith⟩
  have h1p : 0 < 1 + β := by linarith
  have h1m : 0 < 1 - β := by linarith
  have hS : Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2) = -3 * β := by
    rw [show 9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2 = (-3 * β) ^ 2 by
      rw [hd, norm_zero]; ring, Real.sqrt_sq (by linarith)]
  have hP : band2DPlus a β κ = 3 / (1 + β) := by
    rw [band2DPlus_def, band2D_sqrt_eq hβ κ, hS, show 1 - β ^ 2 = (1 - β) * (1 + β) by ring]
    field_simp; ring
  have hM : band2DMinus a β κ = 3 / (1 - β) := by
    rw [band2DMinus_def, band2D_sqrt_eq hβ κ, hS, show 1 - β ^ 2 = (1 - β) * (1 + β) by ring]
    field_simp; ring
  refine ⟨hP, hM, ?_, ?_, weightedInner2D_vAlt h1p⟩
  · ext i; rw [honeycombMatrix_def, hd, star_zero, hP]; fin_cases i <;> simp [vAlt, smul_eq_mul]
  · rw [honeycombEigvecMinus_def, honeycombRawVecMinus_def, hd, star_zero, neg_zero, zero_div, hM]
    ext i; rw [honeycombMatrix_def, hd, star_zero]; fin_cases i <;> simp [smul_eq_mul]

/-! ### Brillouin Zone Vertices, Conjugation, and Reciprocal Periodicity -/

/-- Conjugation symmetry `d(-κ) = star (d(κ))`. -/
lemma honeycombCoupling_neg (a : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) :
    honeycombCoupling a (-κ) = star (honeycombCoupling a κ) := by
  rw [honeycombCoupling_def, honeycombCoupling_def]
  simp only [inner_neg_left, Complex.ofReal_neg, mul_neg, star_sub, star_neg, star_one,
    Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

/-- Periodicity of `d` under `b₁`. -/
lemma honeycombCoupling_add_recipVec1 {a : ℝ} (ha : a ≠ 0) (κ : EuclideanSpace ℝ (Fin 2)) :
    honeycombCoupling a (κ + recipVec1 a) = honeycombCoupling a κ := by
  obtain ⟨h11, _, h21, _⟩ := latticeVec_inner_recipVec ha
  rw [real_inner_comm] at h11 h21
  rw [honeycombCoupling_def, honeycombCoupling_def, inner_add_left, inner_add_left, h11, h21,
    add_zero]; push_cast
  rw [mul_add, Complex.exp_add, show Complex.I * (2 * (Real.pi : ℂ)) =
    2 * Real.pi * Complex.I by ring, Complex.exp_two_pi_mul_I, mul_one]

/-- Periodicity of `d` under `b₂`. -/
lemma honeycombCoupling_add_recipVec2 {a : ℝ} (ha : a ≠ 0) (κ : EuclideanSpace ℝ (Fin 2)) :
    honeycombCoupling a (κ + recipVec2 a) = honeycombCoupling a κ := by
  obtain ⟨_, h12, _, h22⟩ := latticeVec_inner_recipVec ha
  rw [real_inner_comm] at h12 h22
  rw [honeycombCoupling_def, honeycombCoupling_def, inner_add_left, inner_add_left, h12, h22,
    add_zero]; push_cast
  rw [mul_add, Complex.exp_add, show Complex.I * (2 * (Real.pi : ℂ)) =
    2 * Real.pi * Complex.I by ring, Complex.exp_two_pi_mul_I, mul_one]

lemma brillouinVertex_three_eq_neg_zero (a : ℝ) :
    brillouinVertex a 3 = -brillouinVertex a 0 := by
  rw [brillouinVertex_def]; ext i; fin_cases i <;> simp

/-- Remark `valley_d` (`paper.tex:583-589`): vertex lattice shifts and vanishing of `d` at all
six Brillouin-zone corners `K₁, ..., K₆`. -/
theorem remark_valley_d {a : ℝ} (ha : a ≠ 0) :
    brillouinVertex a 0 = brillouinVertex a 2 + recipVec1 a ∧
    brillouinVertex a 2 = brillouinVertex a 4 + recipVec2 a ∧
    brillouinVertex a 1 = brillouinVertex a 5 + recipVec2 a ∧
    brillouinVertex a 5 = brillouinVertex a 3 + recipVec1 a ∧
    (∀ i : Fin 6, honeycombCoupling a (brillouinVertex a i) = 0) ∧
    (∀ δ : EuclideanSpace ℝ (Fin 2),
      honeycombCoupling a (brillouinVertex a 0 + δ) =
        honeycombCoupling a (brillouinVertex a 2 + δ) ∧
      honeycombCoupling a (brillouinVertex a 2 + δ) =
        honeycombCoupling a (brillouinVertex a 4 + δ) ∧
      honeycombCoupling a (brillouinVertex a 1 + δ) =
        honeycombCoupling a (brillouinVertex a 5 + δ) ∧
      honeycombCoupling a (brillouinVertex a 5 + δ) =
        honeycombCoupling a (brillouinVertex a 3 + δ)) := by
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have h02 : brillouinVertex a 0 = brillouinVertex a 2 + recipVec1 a := by
    rw [brillouinVertex_def, recipVec1_def, vec2_add]; ext i; fin_cases i <;> simp; field_simp; ring
  have h24 : brillouinVertex a 2 = brillouinVertex a 4 + recipVec2 a := by
    rw [brillouinVertex_def, recipVec2_def, vec2_add]; ext i; fin_cases i <;> simp; field_simp; ring
  have h15 : brillouinVertex a 1 = brillouinVertex a 5 + recipVec2 a := by
    rw [brillouinVertex_def, recipVec2_def, vec2_add]; ext i; fin_cases i <;> simp; field_simp; ring
  have h53 : brillouinVertex a 5 = brillouinVertex a 3 + recipVec1 a := by
    rw [brillouinVertex_def, recipVec1_def, vec2_add]; ext i; fin_cases i <;> simp; field_simp; ring
  have hd0 : honeycombCoupling a (brillouinVertex a 0) = 0 := by
    rw [honeycombCoupling_def, brillouinVertex_def, latticeVec1_def, latticeVec2_def,
      vec2_inner, vec2_inner]
    rw [show 4 * Real.pi / (3 * a) * a + 0 * 0 = 4 * Real.pi / 3 by field_simp; ring,
      show 4 * Real.pi / (3 * a) * (a / 2) + 0 * (a * Real.sqrt 3 / 2) = 2 * Real.pi / 3 by
        field_simp; ring]
    have h43 : Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) =
        -(1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
        Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
    have h23 : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
        -(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
    rw [h43, h23]; ring
  have hd3 : honeycombCoupling a (brillouinVertex a 3) = 0 := by
    rw [brillouinVertex_three_eq_neg_zero, honeycombCoupling_neg, hd0, star_zero]
  have hd_shift : ∀ δ : EuclideanSpace ℝ (Fin 2),
      honeycombCoupling a (brillouinVertex a 0 + δ) =
        honeycombCoupling a (brillouinVertex a 2 + δ) ∧
      honeycombCoupling a (brillouinVertex a 2 + δ) =
        honeycombCoupling a (brillouinVertex a 4 + δ) ∧
      honeycombCoupling a (brillouinVertex a 1 + δ) =
        honeycombCoupling a (brillouinVertex a 5 + δ) ∧
      honeycombCoupling a (brillouinVertex a 5 + δ) =
        honeycombCoupling a (brillouinVertex a 3 + δ) := fun δ ↦
    ⟨by rw [h02, add_right_comm, honeycombCoupling_add_recipVec1 ha],
     by rw [h24, add_right_comm, honeycombCoupling_add_recipVec2 ha],
     by rw [h15, add_right_comm, honeycombCoupling_add_recipVec2 ha],
     by rw [h53, add_right_comm, honeycombCoupling_add_recipVec1 ha]⟩
  refine ⟨h02, h24, h15, h53, ?_, hd_shift⟩
  intro i; obtain ⟨s02, s24, s15, s53⟩ := hd_shift 0; simp only [add_zero] at s02 s24 s15 s53
  fin_cases i
  · exact hd0
  · change honeycombCoupling a (brillouinVertex a 1) = 0; rw [s15, s53, hd3]
  · change honeycombCoupling a (brillouinVertex a 2) = 0; rw [← s02, hd0]
  · exact hd3
  · change honeycombCoupling a (brillouinVertex a 4) = 0; rw [← s24, ← s02, hd0]
  · change honeycombCoupling a (brillouinVertex a 5) = 0; rw [s53, hd3]

/-- Eigenvector conjugation symmetry `v₊(-κ) = star ∘ v₊(κ)` and `v₋(-κ) = star ∘ v₋(κ)`. -/
lemma honeycombEigvec_neg (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    honeycombEigvecPlus a β (-κ) i = star (honeycombEigvecPlus a β κ i) ∧
    honeycombEigvecMinus a β (-κ) i = star (honeycombEigvecMinus a β κ i) := by
  have hnorm : ‖honeycombCoupling a (-κ)‖ = ‖honeycombCoupling a κ‖ := by
    rw [honeycombCoupling_neg, norm_star]
  have hlamP : band2DPlus a β (-κ) = band2DPlus a β κ := by
    rw [band2DPlus_def, band2DPlus_def, hnorm]
  have hlamM : band2DMinus a β (-κ) = band2DMinus a β κ := by
    rw [band2DMinus_def, band2DMinus_def, hnorm]
  have hrawP : ∀ j, honeycombRawVecPlus a β (-κ) j = star (honeycombRawVecPlus a β κ j) := by
    intro j; fin_cases j <;> simp [Fin.isValue, honeycombRawVecPlus_def, honeycombCoupling_neg,
      hlamP]
  have hrawM : ∀ j, honeycombRawVecMinus a β (-κ) j = star (honeycombRawVecMinus a β κ j) := by
    intro j; fin_cases j <;> simp [Fin.isValue, honeycombRawVecMinus_def, honeycombCoupling_neg,
      hlamM]
  have hchiP : honeycombNormConstPlus a β (-κ) = honeycombNormConstPlus a β κ := by
    rw [honeycombNormConstPlus_def, honeycombNormConstPlus_def]; congr 1
    rw [show honeycombRawVecPlus a β (-κ) = fun j ↦ star (honeycombRawVecPlus a β κ j)
      from funext hrawP, weightedInner2D_star_left_right, Complex.star_def, Complex.conj_re]
  have hchiM : honeycombNormConstMinus a β (-κ) = honeycombNormConstMinus a β κ := by
    rw [honeycombNormConstMinus_def, honeycombNormConstMinus_def]; congr 1
    rw [show honeycombRawVecMinus a β (-κ) = fun j ↦ star (honeycombRawVecMinus a β κ j)
      from funext hrawM, weightedInner2D_star_left_right, Complex.star_def, Complex.conj_re]
  exact ⟨by simp only [honeycombEigvecPlus_def, Pi.smul_apply, smul_eq_mul, hchiP, hrawP i,
      star_mul, Complex.star_def, Complex.conj_ofReal]; ring,
    by simp only [honeycombEigvecMinus_def, Pi.smul_apply, smul_eq_mul, hchiM, hrawM i,
      star_mul, Complex.star_def, Complex.conj_ofReal]; ring⟩

lemma honeycombEigvec_eq_of_d_eq {a β : ℝ} {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2)}
    (hd : honeycombCoupling a κ₁ = honeycombCoupling a κ₂) :
    honeycombEigvecPlus a β κ₁ = honeycombEigvecPlus a β κ₂ ∧
    honeycombEigvecMinus a β κ₁ = honeycombEigvecMinus a β κ₂ := by
  have hnorm : ‖honeycombCoupling a κ₁‖ = ‖honeycombCoupling a κ₂‖ := by rw [hd]
  have hP : band2DPlus a β κ₁ = band2DPlus a β κ₂ := by rw [band2DPlus_def, band2DPlus_def, hnorm]
  have hM : band2DMinus a β κ₁ = band2DMinus a β κ₂ := by
    rw [band2DMinus_def, band2DMinus_def, hnorm]
  have hrawP : honeycombRawVecPlus a β κ₁ = honeycombRawVecPlus a β κ₂ := by
    rw [honeycombRawVecPlus_def, honeycombRawVecPlus_def, hd, hP]
  have hrawM : honeycombRawVecMinus a β κ₁ = honeycombRawVecMinus a β κ₂ := by
    rw [honeycombRawVecMinus_def, honeycombRawVecMinus_def, hd, hM]
  have hchiP : honeycombNormConstPlus a β κ₁ = honeycombNormConstPlus a β κ₂ := by
    rw [honeycombNormConstPlus_def, honeycombNormConstPlus_def, hrawP]
  have hchiM : honeycombNormConstMinus a β κ₁ = honeycombNormConstMinus a β κ₂ := by
    rw [honeycombNormConstMinus_def, honeycombNormConstMinus_def, hrawM]
  exact ⟨by rw [honeycombEigvecPlus_def, honeycombEigvecPlus_def, hchiP, hrawP],
    by rw [honeycombEigvecMinus_def, honeycombEigvecMinus_def, hchiM, hrawM]⟩

/-! ### Dirac Points at `β = 0` and Band Gap for `β ≠ 0` -/

private lemma honeycombCoupling_K1_rem_eq {a : ℝ} (ha : a ≠ 0) (h : EuclideanSpace ℝ (Fin 2)) :
    let L : ℂ := ((a * Real.sqrt 3 / 2 : ℝ) : ℂ) *
      (((-(1 / 2) * h 0 + Real.sqrt 3 / 2 * h 1 : ℝ) : ℂ) +
        ((Real.sqrt 3 / 2 * h 0 + 1 / 2 * h 1 : ℝ) : ℂ) * Complex.I)
    let t1 : ℝ := @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ h (latticeVec1 a)
    let t2 : ℝ := @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ h (latticeVec2 a)
    let w1 := Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ))
    let w2 := Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))
    honeycombCoupling a (brillouinVertex a 0 + h) - L =
      -w1 * (Complex.exp (Complex.I * (t1 : ℂ)) - 1 - Complex.I * (t1 : ℂ)) -
      w2 * (Complex.exp (Complex.I * (t2 : ℂ)) - 1 - Complex.I * (t2 : ℂ)) := by
  intro L t1 t2 w1 w2
  have hvec : h = vec2 (h 0) (h 1) := by ext i; fin_cases i <;> simp [Fin.isValue]
  have ht1_eq : t1 = a * h 0 := by
    dsimp [t1]; nth_rw 1 [hvec]; rw [latticeVec1_def, vec2_inner]; ring
  have ht2_eq : t2 = a * (h 0 / 2 + h 1 * Real.sqrt 3 / 2) := by
    dsimp [t2]; nth_rw 1 [hvec]; rw [latticeVec2_def, vec2_inner]; ring
  have hK1_i1 : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (brillouinVertex a 0) (latticeVec1 a) =
      4 * Real.pi / 3 := by rw [brillouinVertex_def, latticeVec1_def, vec2_inner]; field_simp; ring
  have hK1_i2 : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (brillouinVertex a 0) (latticeVec2 a) =
      2 * Real.pi / 3 := by rw [brillouinVertex_def, latticeVec2_def, vec2_inner]; field_simp; ring
  have hw1 : w1 = -(1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp [w1]; rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
  have hw2 : w2 = -(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp [w2]; rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
  have hw_sum : -1 - w1 - w2 = 0 := by rw [hw1, hw2]; ring
  have hL_eq : L = -w1 * (Complex.I * (t1 : ℂ)) - w2 * (Complex.I * (t2 : ℂ)) := by
    dsimp [L]; rw [hw1, hw2, ht1_eq, ht2_eq]
    have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    push_cast; ring_nf; rw [Complex.I_sq, hs3]; ring
  have hd_eq : honeycombCoupling a (brillouinVertex a 0 + h) =
      -1 - w1 * Complex.exp (Complex.I * (t1 : ℂ)) - w2 * Complex.exp (Complex.I * (t2 : ℂ)) := by
    rw [honeycombCoupling_def, inner_add_left, inner_add_left, hK1_i1, hK1_i2]
    change -1 - Complex.exp (Complex.I * ((4 * Real.pi / 3 + t1 : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((2 * Real.pi / 3 + t2 : ℝ) : ℂ)) = _
    rw [Complex.ofReal_add, Complex.ofReal_add, mul_add, mul_add, Complex.exp_add, Complex.exp_add]
  rw [hd_eq, hL_eq]; linear_combination hw_sum

private lemma latticeVec_norms {a : ℝ} (ha : 0 < a) :
    ‖latticeVec1 a‖ = a ∧ ‖latticeVec2 a‖ = a := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : ‖latticeVec1 a‖ = a := by
    rw [latticeVec1_def, ← Real.sqrt_sq (norm_nonneg _), vec2_norm_sq]
    simp [Real.sqrt_sq ha.le]
  have h2 : ‖latticeVec2 a‖ = a := by
    rw [latticeVec2_def, ← Real.sqrt_sq (norm_nonneg _), vec2_norm_sq,
      show (a / 2) ^ 2 + (a * Real.sqrt 3 / 2) ^ 2 = a ^ 2 by ring_nf; rw [hs3]; ring,
      Real.sqrt_sq ha.le]
  exact ⟨h1, h2⟩

/-- Linear approximation of `d(K₁ + h)` near `h = 0` with explicit quadratic remainder bound. -/
theorem honeycombCoupling_K1_linear_approx {a : ℝ} (ha : 0 < a) (h : EuclideanSpace ℝ (Fin 2))
    (hh : a * ‖h‖ ≤ 1) :
    let L : ℂ := ((a * Real.sqrt 3 / 2 : ℝ) : ℂ) *
      (((-(1 / 2) * h 0 + Real.sqrt 3 / 2 * h 1 : ℝ) : ℂ) +
        ((Real.sqrt 3 / 2 * h 0 + 1 / 2 * h 1 : ℝ) : ℂ) * Complex.I)
    ‖L‖ = a * Real.sqrt 3 / 2 * ‖h‖ ∧
    ‖honeycombCoupling a (brillouinVertex a 0 + h) - L‖ ≤ 2 * (a * ‖h‖) ^ 2 := by
  intro L
  have hnormL : ‖L‖ = a * Real.sqrt 3 / 2 * ‖h‖ := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrot : (-(1 / 2) * h 0 + Real.sqrt 3 / 2 * h 1) ^ 2 +
        (Real.sqrt 3 / 2 * h 0 + 1 / 2 * h 1) ^ 2 = h 0 ^ 2 + h 1 ^ 2 := by ring_nf; rw [hs3]; ring
    have hn : ‖h‖ ^ 2 = h 0 ^ 2 + h 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq]
    have hc : ‖(((-(1 / 2) * h 0 + Real.sqrt 3 / 2 * h 1 : ℝ) : ℂ) +
        ((Real.sqrt 3 / 2 * h 0 + 1 / 2 * h 1 : ℝ) : ℂ) * Complex.I)‖ ^ 2 = ‖h‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, hrot, hn]
    have hsq : ‖L‖ ^ 2 = (a * Real.sqrt 3 / 2 * ‖h‖) ^ 2 := by
      dsimp [L]; rw [norm_mul, mul_pow, hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    nlinarith [norm_nonneg L, show 0 ≤ a * Real.sqrt 3 / 2 * ‖h‖ by positivity]
  refine ⟨hnormL, ?_⟩
  obtain ⟨ha1, ha2⟩ := latticeVec_norms ha
  have hbd : ∀ t : ℝ, |t| ≤ a * ‖h‖ →
      ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤ (a * ‖h‖) ^ 2 := by
    intro t ht
    have hnorm : ‖Complex.I * (t : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith
    have h1 := Complex.exp_bound_sq 0 (Complex.I * (t : ℂ)) hnorm
    simp only [zero_add, Complex.exp_zero, norm_one, one_mul, smul_eq_mul, mul_one] at h1
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    exact h1.trans (by nlinarith [sq_abs t, abs_nonneg t])
  have hwn : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := fun x ↦ by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  calc
    ‖honeycombCoupling a (brillouinVertex a 0 + h) - L‖
        = ‖-Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (@inner ℝ _ _ h (latticeVec1 a) : ℂ)) - 1 -
              Complex.I * (@inner ℝ _ _ h (latticeVec1 a) : ℂ)) -
            Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (@inner ℝ _ _ h (latticeVec2 a) : ℂ)) - 1 -
              Complex.I * (@inner ℝ _ _ h (latticeVec2 a) : ℂ))‖ := by
          rw [honeycombCoupling_K1_rem_eq ha.ne' h]
    _ ≤ ‖-Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (@inner ℝ _ _ h (latticeVec1 a) : ℂ)) - 1 -
              Complex.I * (@inner ℝ _ _ h (latticeVec1 a) : ℂ))‖ +
        ‖Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (@inner ℝ _ _ h (latticeVec2 a) : ℂ)) - 1 -
              Complex.I * (@inner ℝ _ _ h (latticeVec2 a) : ℂ))‖ := norm_sub_le _ _
    _ = ‖Complex.exp (Complex.I * (@inner ℝ _ _ h (latticeVec1 a) : ℂ)) - 1 -
          Complex.I * (@inner ℝ _ _ h (latticeVec1 a) : ℂ)‖ +
        ‖Complex.exp (Complex.I * (@inner ℝ _ _ h (latticeVec2 a) : ℂ)) - 1 -
          Complex.I * (@inner ℝ _ _ h (latticeVec2 a) : ℂ)‖ := by
        rw [norm_mul, norm_neg, hwn, one_mul, norm_mul, hwn, one_mul]
    _ ≤ (a * ‖h‖) ^ 2 + (a * ‖h‖) ^ 2 := add_le_add
        (hbd _ (by simpa [ha1, mul_comm] using abs_real_inner_le_norm h (latticeVec1 a)))
        (hbd _ (by simpa [ha2, mul_comm] using abs_real_inner_le_norm h (latticeVec2 a)))
    _ = 2 * (a * ‖h‖) ^ 2 := by ring

/-- Lipschitz bound `‖exp (I * θ₁) - exp (I * θ₂)‖ ≤ |θ₁ - θ₂|` on the unit circle. -/
lemma complex_exp_I_lip (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤ |θ₁ - θ₂| := by
  have hda : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := fun x ↦ by
    simpa [mul_comm] using ((hasDerivAt_id x).ofReal_comp.const_mul Complex.I).cexp
  have hbd : ∀ x : ℝ, ‖deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) x‖ ≤ 1 := fun x ↦ by
    rw [(hda x).deriv, norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I]
  simpa [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ (hda x).differentiableAt)
      (fun x _ ↦ hbd x) (Set.mem_univ θ₂) (Set.mem_univ θ₁)

/-- Lipschitz bound on the quadratic remainder `d(K₁ + h) - L(h)` for `‖h₁‖, ‖h₂‖ ≤ R`. -/
lemma honeycombCoupling_K1_rem_diff_le {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (h₁ h₂ : EuclideanSpace ℝ (Fin 2)) (hh₁ : ‖h₁‖ ≤ R) (hh₂ : ‖h₂‖ ≤ R) :
    let L : EuclideanSpace ℝ (Fin 2) → ℂ := fun h ↦ ((a * Real.sqrt 3 / 2 : ℝ) : ℂ) *
      (((-(1 / 2) * h 0 + Real.sqrt 3 / 2 * h 1 : ℝ) : ℂ) +
        ((Real.sqrt 3 / 2 * h 0 + 1 / 2 * h 1 : ℝ) : ℂ) * Complex.I)
    ‖(honeycombCoupling a (brillouinVertex a 0 + h₁) - L h₁) -
      (honeycombCoupling a (brillouinVertex a 0 + h₂) - L h₂)‖ ≤
      2 * (a * R) * (a * ‖h₁ - h₂‖) := by
  intro L
  obtain ⟨ha1, ha2⟩ := latticeVec_norms ha
  have hg_lip : ∀ s₁ s₂ : ℝ, |s₁| ≤ a * R → |s₂| ≤ a * R →
      ‖(Complex.exp (Complex.I * (s₁ : ℂ)) - 1 - Complex.I * (s₁ : ℂ)) -
        (Complex.exp (Complex.I * (s₂ : ℂ)) - 1 - Complex.I * (s₂ : ℂ))‖ ≤
        (a * R) * |s₁ - s₂| := by
    intro s₁ s₂ hs₁ hs₂
    set g : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ)
    have hdg : ∀ x : ℝ, HasDerivWithinAt g
        (Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1))
        (Set.Icc (-(a * R)) (a * R)) x := by
      intro x
      have hd : HasDerivAt g (Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1)) x := by
        have h1 := (((hasDerivAt_id x).ofReal_comp.const_mul Complex.I).cexp.sub_const 1).sub
          ((hasDerivAt_id x).ofReal_comp.const_mul Complex.I)
        convert h1 using 1
        · ext s; dsimp [g]
        · dsimp [id]; ring
      exact hd.hasDerivWithinAt
    have hbd : ∀ x ∈ Set.Icc (-(a * R)) (a * R),
        ‖Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1)‖ ≤ a * R := by
      intro x hx
      rw [norm_mul, Complex.norm_I, one_mul]
      have hxe : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
        simpa using complex_exp_I_lip x 0
      exact hxe.trans (abs_le.mpr hx)
    simpa [g, Real.norm_eq_abs] using
      (convex_Icc (-(a * R)) (a * R)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ ↦ hdg x) hbd (abs_le.mp hs₂) (abs_le.mp hs₁)
  have hdiff_t : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = a →
      |@inner ℝ _ _ h₁ v| ≤ a * R ∧ |@inner ℝ _ _ h₂ v| ≤ a * R ∧
      |@inner ℝ _ _ h₁ v - @inner ℝ _ _ h₂ v| ≤ a * ‖h₁ - h₂‖ := by
    intro v hv
    refine ⟨(abs_real_inner_le_norm h₁ v).trans (by rw [hv]; nlinarith),
      (abs_real_inner_le_norm h₂ v).trans (by rw [hv]; nlinarith), ?_⟩
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm (h₁ - h₂) v).trans (by rw [hv, mul_comm])
  obtain ⟨h1a, h1b, h1d⟩ := hdiff_t (latticeVec1 a) ha1
  obtain ⟨h2a, h2b, h2d⟩ := hdiff_t (latticeVec2 a) ha2
  have hwn : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := fun x ↦ by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [honeycombCoupling_K1_rem_eq ha.ne' h₁, honeycombCoupling_K1_rem_eq ha.ne' h₂]
  set e1 := Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ))
  set e2 := Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))
  set g1a := Complex.exp (Complex.I * (@inner ℝ _ _ h₁ (latticeVec1 a) : ℂ)) - 1 -
    Complex.I * (@inner ℝ _ _ h₁ (latticeVec1 a) : ℂ)
  set g1b := Complex.exp (Complex.I * (@inner ℝ _ _ h₂ (latticeVec1 a) : ℂ)) - 1 -
    Complex.I * (@inner ℝ _ _ h₂ (latticeVec1 a) : ℂ)
  set g2a := Complex.exp (Complex.I * (@inner ℝ _ _ h₁ (latticeVec2 a) : ℂ)) - 1 -
    Complex.I * (@inner ℝ _ _ h₁ (latticeVec2 a) : ℂ)
  set g2b := Complex.exp (Complex.I * (@inner ℝ _ _ h₂ (latticeVec2 a) : ℂ)) - 1 -
    Complex.I * (@inner ℝ _ _ h₂ (latticeVec2 a) : ℂ)
  calc
    ‖(-e1 * g1a - e2 * g2a) - (-e1 * g1b - e2 * g2b)‖
        = ‖-(e1 * (g1a - g1b)) - e2 * (g2a - g2b)‖ := by congr 1; ring
    _ ≤ ‖-(e1 * (g1a - g1b))‖ + ‖e2 * (g2a - g2b)‖ := norm_sub_le _ _
    _ = ‖g1a - g1b‖ + ‖g2a - g2b‖ := by
      rw [norm_neg, norm_mul, hwn, one_mul, norm_mul, hwn, one_mul]
    _ ≤ (a * R) * |@inner ℝ _ _ h₁ (latticeVec1 a) - @inner ℝ _ _ h₂ (latticeVec1 a)| +
        (a * R) * |@inner ℝ _ _ h₁ (latticeVec2 a) - @inner ℝ _ _ h₂ (latticeVec2 a)| :=
          add_le_add (hg_lip _ _ h1a h1b) (hg_lip _ _ h2a h2b)
    _ ≤ (a * R) * (a * ‖h₁ - h₂‖) + (a * R) * (a * ‖h₁ - h₂‖) :=
          add_le_add (mul_le_mul_of_nonneg_left h1d (by positivity))
            (mul_le_mul_of_nonneg_left h2d (by positivity))
    _ = 2 * (a * R) * (a * ‖h₁ - h₂‖) := by ring

private lemma norm_coupling_K1_sub_linear_le {a : ℝ} (ha : 0 < a)
    (h : EuclideanSpace ℝ (Fin 2)) (hh : a * ‖h‖ ≤ 1) :
    |‖honeycombCoupling a (brillouinVertex a 0 + h)‖ - a * Real.sqrt 3 / 2 * ‖h‖| ≤
      2 * a ^ 2 * ‖h‖ ^ 2 := by
  obtain ⟨hL, hrem⟩ := honeycombCoupling_K1_linear_approx ha h hh
  have htri : |‖honeycombCoupling a (brillouinVertex a 0 + h)‖ -
      a * Real.sqrt 3 / 2 * ‖h‖| ≤
      ‖honeycombCoupling a (brillouinVertex a 0 + h) -
        (((a * Real.sqrt 3 / 2 : ℝ) : ℂ) *
          (((-(1 / 2) * h 0 + Real.sqrt 3 / 2 * h 1 : ℝ) : ℂ) +
            ((Real.sqrt 3 / 2 * h 0 + 1 / 2 * h 1 : ℝ) : ℂ) * Complex.I))‖ := by
    rw [← hL]; exact abs_norm_sub_norm_le _ _
  linarith [hrem, show 2 * (a * ‖h‖) ^ 2 = 2 * a ^ 2 * ‖h‖ ^ 2 by ring]

private lemma norm_coupling_sub_linear_at_vertex {a : ℝ} (ha : 0 < a) (i : Fin 6) :
    ∀ᶠ κ in nhds (brillouinVertex a i),
      |‖honeycombCoupling a κ‖ - a * Real.sqrt 3 / 2 * ‖κ - brillouinVertex a i‖| ≤
        2 * a ^ 2 * ‖κ - brillouinVertex a i‖ ^ 2 := by
  have hev : ∀ᶠ κ in nhds (brillouinVertex a i), a * ‖κ - brillouinVertex a i‖ ≤ 1 := by
    have hcont : Continuous (fun κ : EuclideanSpace ℝ (Fin 2) ↦
        a * ‖κ - brillouinVertex a i‖) :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    exact (hcont.continuousAt.eventually (gt_mem_nhds (by simp : a * ‖brillouinVertex a i -
      brillouinVertex a i‖ < 1))).mono fun _ h ↦ h.le
  obtain ⟨_, _, _, _, _, hshift⟩ := remark_valley_d ha.ne'
  filter_upwards [hev] with κ hκ
  set δ := κ - brillouinVertex a i
  have hκ_eq : κ = brillouinVertex a i + δ := by simp [δ]
  have hneg_eq : a * ‖-δ‖ ≤ 1 := by simpa [norm_neg] using hκ
  rw [hκ_eq]
  fin_cases i
  · exact norm_coupling_K1_sub_linear_le ha δ hκ
  · change |‖honeycombCoupling a (brillouinVertex a 1 + δ)‖ -
        a * Real.sqrt 3 / 2 * ‖δ‖| ≤ 2 * a ^ 2 * ‖δ‖ ^ 2
    rw [(hshift δ).2.2.1, (hshift δ).2.2.2, brillouinVertex_three_eq_neg_zero,
      show -brillouinVertex a 0 + δ = -(brillouinVertex a 0 + -δ) by abel,
      honeycombCoupling_neg, norm_star]
    simpa [norm_neg] using norm_coupling_K1_sub_linear_le ha (-δ) hneg_eq
  · change |‖honeycombCoupling a (brillouinVertex a 2 + δ)‖ -
        a * Real.sqrt 3 / 2 * ‖δ‖| ≤ 2 * a ^ 2 * ‖δ‖ ^ 2
    rw [← (hshift δ).1]; exact norm_coupling_K1_sub_linear_le ha δ hκ
  · change |‖honeycombCoupling a (brillouinVertex a 3 + δ)‖ -
        a * Real.sqrt 3 / 2 * ‖δ‖| ≤ 2 * a ^ 2 * ‖δ‖ ^ 2
    rw [brillouinVertex_three_eq_neg_zero,
      show -brillouinVertex a 0 + δ = -(brillouinVertex a 0 + -δ) by abel,
      honeycombCoupling_neg, norm_star]
    simpa [norm_neg] using norm_coupling_K1_sub_linear_le ha (-δ) hneg_eq
  · change |‖honeycombCoupling a (brillouinVertex a 4 + δ)‖ -
        a * Real.sqrt 3 / 2 * ‖δ‖| ≤ 2 * a ^ 2 * ‖δ‖ ^ 2
    rw [← (hshift δ).2.1, ← (hshift δ).1]; exact norm_coupling_K1_sub_linear_le ha δ hκ
  · change |‖honeycombCoupling a (brillouinVertex a 5 + δ)‖ -
        a * Real.sqrt 3 / 2 * ‖δ‖| ≤ 2 * a ^ 2 * ‖δ‖ ^ 2
    rw [(hshift δ).2.2.2, brillouinVertex_three_eq_neg_zero,
      show -brillouinVertex a 0 + δ = -(brillouinVertex a 0 + -δ) by abel,
      honeycombCoupling_neg, norm_star]
    simpa [norm_neg] using norm_coupling_K1_sub_linear_le ha (-δ) hneg_eq

/-- Every Brillouin-zone corner `(K_i, 3)` is a Dirac point at `β = 0` (`paper.tex:572-622`). -/
theorem diracPoint_at_vertices {a : ℝ} (ha : 0 < a) (i : Fin 6) :
    IsDiracPoint2D a 0 (brillouinVertex a i) 3 := by
  obtain ⟨_, _, _, _, hd0, _⟩ := remark_valley_d ha.ne'
  have hdi : honeycombCoupling a (brillouinVertex a i) = 0 := hd0 i
  have hbandP : ∀ κ, band2DPlus a 0 κ = 3 + ‖honeycombCoupling a κ‖ := by
    intro κ; rw [band2DPlus_def]; simp [Real.sqrt_sq (norm_nonneg _)]
  have hbandM : ∀ κ, band2DMinus a 0 κ = 3 - ‖honeycombCoupling a κ‖ := by
    intro κ; rw [band2DMinus_def]; simp [Real.sqrt_sq (norm_nonneg _)]
  rw [isDiracPoint2D_def]
  refine ⟨by rw [hbandP, hdi, norm_zero, add_zero], by rw [hbandM, hdi, norm_zero, sub_zero],
    ⟨a * Real.sqrt 3 / 2, by positivity, ?_, ?_⟩, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨2 * a ^ 2, ?_⟩
    filter_upwards [norm_coupling_sub_linear_at_vertex ha i] with κ hκ
    rw [hbandP]
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖κ - brillouinVertex a i‖),
      sub_sub, add_comm] using hκ
  · refine Asymptotics.isBigO_iff.mpr ⟨2 * a ^ 2, ?_⟩
    filter_upwards [norm_coupling_sub_linear_at_vertex ha i] with κ hκ
    rw [hbandM, show 3 - ‖honeycombCoupling a κ‖ - 3 +
      a * Real.sqrt 3 / 2 * ‖κ - brillouinVertex a i‖ =
      -(‖honeycombCoupling a κ‖ - a * Real.sqrt 3 / 2 * ‖κ - brillouinVertex a i‖) by ring,
      norm_neg]
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖κ - brillouinVertex a i‖)] using hκ
  · ext r c; rw [honeycombMatrix_def, hdi, star_zero]; fin_cases r <;> fin_cases c <;> simp

/-- Directional derivative of `λ₊` at `K₁` along any unit direction `w` is `a √3 / 2`. -/
theorem band2DPlus_directional_deriv_K1 {a : ℝ} (ha : 0 < a)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1) :
    Filter.Tendsto (fun h : ℝ ↦ (band2DPlus a 0 (brillouinVertex a 0 + h • w) - 3) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a * Real.sqrt 3 / 2)) := by
  have hbandP : ∀ κ, band2DPlus a 0 κ = 3 + ‖honeycombCoupling a κ‖ := by
    intro κ; rw [band2DPlus_def]; simp [Real.sqrt_sq (norm_nonneg _)]
  have hlin : Filter.Tendsto (fun h : ℝ ↦ 2 * a ^ 2 * h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun h : ℝ ↦ 2 * a ^ 2 * h) := continuous_const.mul continuous_id
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hlin)
  · filter_upwards with h; exact norm_nonneg _
  · have hsmall : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < h ∧ a * h ≤ 1 := by
      refine Filter.Eventually.and self_mem_nhdsWithin ?_
      exact ((continuous_const.mul continuous_id).continuousWithinAt.eventually
        (gt_mem_nhds (by simp : a * (0 : ℝ) < 1))).mono fun _ hh ↦ hh.le
    filter_upwards [hsmall] with h ⟨hh_pos, hh_le⟩
    have hnw : ‖h • w‖ = h := by rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hh_pos.le]
    have hbd := norm_coupling_K1_sub_linear_le ha (h • w) (by rwa [hnw])
    rw [hnw] at hbd
    rw [hbandP, Real.norm_eq_abs, show (3 + ‖honeycombCoupling a (brillouinVertex a 0 + h • w)‖ -
        3) / h - a * Real.sqrt 3 / 2 =
        (‖honeycombCoupling a (brillouinVertex a 0 + h • w)‖ - a * Real.sqrt 3 / 2 * h) / h by
      field_simp; ring, abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
    linarith [show 2 * a ^ 2 * h ^ 2 = 2 * a ^ 2 * h * h by ring]

/-- Directional derivative of `λ₋` at `K₁` along any unit direction `w` is `-a √3 / 2`. -/
theorem band2DMinus_directional_deriv_K1 {a : ℝ} (ha : 0 < a)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1) :
    Filter.Tendsto (fun h : ℝ ↦ (band2DMinus a 0 (brillouinVertex a 0 + h • w) - 3) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(a * Real.sqrt 3 / 2))) := by
  have hrel : ∀ h : ℝ, (band2DMinus a 0 (brillouinVertex a 0 + h • w) - 3) / h =
      -((band2DPlus a 0 (brillouinVertex a 0 + h • w) - 3) / h) := by
    intro h; rw [band2DMinus_def, band2DPlus_def]; simp [Real.sqrt_sq (norm_nonneg _)]; ring
  simp_rw [hrel]
  exact (band2DPlus_directional_deriv_K1 ha hw).neg

/-- Remark `bandgap_remark` (`paper.tex:623-625`): whenever `β ∈ (-1, 1) \ {0}`, the upper and
lower 2D honeycomb bands are strictly separated everywhere. -/
theorem remark_bandgap {a β : ℝ} (hβ : |β| < 1) (hβ0 : β ≠ 0)
    (κ : EuclideanSpace ℝ (Fin 2)) :
    band2DMinus a β κ < band2DPlus a β κ := by
  have hden : 0 < 1 - β ^ 2 := by nlinarith [(abs_lt.mp hβ).1, (abs_lt.mp hβ).2]
  have hrad : 0 < 9 * β ^ 2 / (1 - β ^ 2) ^ 2 + ‖honeycombCoupling a κ‖ ^ 2 / (1 - β ^ 2) := by
    have hβsq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ0
    linarith [div_pos (by linarith : 0 < 9 * β ^ 2) (pow_pos hden 2),
      div_nonneg (sq_nonneg ‖honeycombCoupling a κ‖) hden.le]
  rw [band2DMinus_def, band2DPlus_def]
  linarith [Real.sqrt_pos.mpr hrad]

end Papers.arxiv_2312_08518
