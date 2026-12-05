module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.BlockDecomp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Odd-Degree Boundary Parseval & Cyclotomic Helpers (Section 6)

Fourier-integral orthogonality, unit-circle polynomial divisibility, local-extremum derivative
vanishing, and shifted period index bijections supporting `OddBoundaryAlgebra` in Section 6 of
Benjamin Bedert, *"On the zeros of reciprocal Littlewood polynomials"* (`arXiv:2312.04454v1`),
proved under standard Lean axioms.

## Main declarations

- `integral_eUnit_int_mul_re` / `integral_eUnit_int_mul` / `integral_normSq_trigSum`: Fourier
  orthogonality and Parseval identities over `[0, 1]` for `eUnit`.
- `polynomial_dvd_of_eval_roots_of_unity`: integer-polynomial divisibility by `X ^ D - 1` from
  vanishing at `e(r / D)`.
- `intervalIntegral_sq_top_freq_eq_one`: extraction of the squared leading Fourier coefficient.
- `shifted_Icc_bijection` / `shifted_period_eps_neg`: block-index bijection and antisymmetry
  identities for `D = 2 * M`.

## Source correspondence

- `main.tex:130-135, 540-591`: Parseval over `ℝ / ℤ` and odd-degree boundary Fourier analysis.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Polynomial Complex Real Set Finset

public section

/-- Evaluation of a finite sum of complex polynomials commutes with `Polynomial.eval`. -/
theorem eval_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := map_sum (Polynomial.evalRingHom z) f s

/-- Coefficients of a finite sum of integer polynomials commute with summation. -/
theorem coeff_finset_sum_z {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := map_sum (Polynomial.lcoeff ℤ k) f s

/-- Continuity of `θ ↦ eUnit (ω * θ)` on `ℝ`. -/
theorem continuous_eUnit_mul_b (ω : ℝ) : Continuous (fun θ : ℝ ↦ eUnit (ω * θ)) := by
  simp_rw [eUnit_apply]
  exact Complex.continuous_exp.comp
    (((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id))).mul continuous_const))

/-- Fourier integral of `Re(c * e(k θ))` over `[0, 1]` vanishes for nonzero integer `k`. -/
theorem integral_eUnit_int_mul_re (k : ℤ) (c : ℂ) :
    ∫ θ in (0 : ℝ)..1, (c * eUnit ((k : ℝ) * θ)).re = if k = 0 then c.re else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, eUnit_zero, mul_one, ↓reduceIte,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  · simp only [hk, ↓reduceIte]
    have hkC : (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Int.cast_ne_zero.mpr hk))
        Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ ↦ c * eUnit ((k : ℝ) * θ) / (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I)
    have hF : ∀ θ : ℝ, HasDerivAt (fun x ↦ (F x).re) ((c * eUnit ((k : ℝ) * θ)).re) θ :=
      fun θ ↦ by
        have hl : HasDerivAt (fun x : ℝ ↦ (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * (x : ℂ))
            (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) θ := by
          simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul _
        have hFeq : F = fun x : ℝ ↦ c * Complex.exp ((2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) *
            (x : ℂ)) / (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) := by
          ext x; dsimp only [F]; rw [eUnit_apply]; congr 3; push_cast; ring
        have hc : HasDerivAt F (c * eUnit ((k : ℝ) * θ)) θ := by
          rw [hFeq]
          have h1 := ((hl.cexp).const_mul c).div_const (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I)
          refine h1.congr_deriv ?_
          have hexp : Complex.exp ((2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * (θ : ℂ)) =
              eUnit ((k : ℝ) * θ) := by
            rw [eUnit_apply]; congr 1; push_cast; ring
          rw [hexp]; field_simp [hkC]
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hc
    have hcont : Continuous (fun θ : ℝ ↦ (c * eUnit ((k : ℝ) * θ)).re) :=
      Complex.continuous_re.comp (continuous_const.mul (continuous_eUnit_mul_b k))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
      (hcont.intervalIntegrable 0 1)]
    have hF01 : F 1 = F 0 := by dsimp only [F]; rw [mul_one, mul_zero, eUnit_int, eUnit_zero]
    rw [hF01, sub_self]

/-- Complex Fourier integral of `e(k θ)` over `[0, 1]` equals `1` if `k = 0` and `0` otherwise. -/
theorem integral_eUnit_int_mul (k : ℤ) :
    ∫ θ in (0 : ℝ)..1, eUnit ((k : ℝ) * θ) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [intervalIntegral.integral_const]
  · simp only [hk, ↓reduceIte]
    have hkC : (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Int.cast_ne_zero.mpr hk))
        Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ ↦ eUnit ((k : ℝ) * θ) / (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I)
    have hF : ∀ θ : ℝ, HasDerivAt F (eUnit ((k : ℝ) * θ)) θ := fun θ ↦ by
      have hl : HasDerivAt (fun x : ℝ ↦ (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * (x : ℂ))
          (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) θ := by
        simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul _
      have hFeq : F = fun x : ℝ ↦ Complex.exp ((2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) *
          (x : ℂ)) / (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) := by
        ext x; dsimp only [F]; rw [eUnit_apply]; congr 2; push_cast; ring
      rw [hFeq]
      have h1 := (hl.cexp).div_const (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I)
      refine h1.congr_deriv ?_
      have hexp : Complex.exp ((2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * (θ : ℂ)) =
          eUnit ((k : ℝ) * θ) := by
        rw [eUnit_apply]; congr 1; push_cast; ring
      rw [hexp]; field_simp [hkC]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
      ((continuous_eUnit_mul_b k).intervalIntegrable 0 1)]
    have hF01 : F 1 = F 0 := by dsimp only [F]; rw [mul_one, mul_zero, eUnit_int, eUnit_zero]
    rw [hF01, sub_self]

/-- Parseval identity on `[0, 1]` for a trigonometric polynomial with injective integer
frequencies `f : ι → ℤ`. -/
theorem integral_normSq_trigSum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → ℤ)
    (hinj : Function.Injective f) :
    ∫ θ in (0 : ℝ)..1, ‖∑ i ∈ s, c i * eUnit ((f i : ℝ) * θ)‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  classical
  have hterm_eq : ∀ θ : ℝ, ‖∑ i ∈ s, c i * eUnit ((f i : ℝ) * θ)‖ ^ 2 =
      ∑ i₁ ∈ s, ∑ i₂ ∈ s,
        ((c i₁ * starRingEnd ℂ (c i₂)) * eUnit (((f i₁ - f i₂ : ℤ) : ℝ) * θ)).re := fun θ ↦ by
    apply Complex.ofReal_inj.mp
    have hnorm_sq : ((‖∑ i ∈ s, c i * eUnit ((f i : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ) =
        (∑ i ∈ s, c i * eUnit ((f i : ℝ) * θ)) *
          starRingEnd ℂ (∑ i ∈ s, c i * eUnit ((f i : ℝ) * θ)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h1 : ∀ i₁ ∈ s, (c i₁ * eUnit ((f i₁ : ℝ) * θ)) *
        (∑ i₂ ∈ s, starRingEnd ℂ (c i₂ * eUnit ((f i₂ : ℝ) * θ))) =
        ∑ i₂ ∈ s, (c i₁ * starRingEnd ℂ (c i₂)) * eUnit (((f i₁ - f i₂ : ℤ) : ℝ) * θ) := by
      intro i₁ _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [map_mul, ← eUnit_neg, show -((f i₂ : ℝ) * θ) = ((-f i₂ : ℤ) : ℝ) * θ by push_cast; ring]
      rw [mul_mul_mul_comm, ← eUnit_add]; congr 2; push_cast; ring
    have hsum : (∑ i ∈ s, c i * eUnit ((f i : ℝ) * θ)) *
        starRingEnd ℂ (∑ i ∈ s, c i * eUnit ((f i : ℝ) * θ)) =
        ∑ i₁ ∈ s, ∑ i₂ ∈ s,
          (c i₁ * starRingEnd ℂ (c i₂)) * eUnit (((f i₁ - f i₂ : ℤ) : ℝ) * θ) := by
      rw [map_sum, Finset.sum_mul]; exact Finset.sum_congr rfl h1
    have hre := congrArg Complex.re (hnorm_sq.trans hsum)
    rw [Complex.ofReal_re] at hre
    rw [hre]
    simp only [Complex.re_sum]
  simp_rw [hterm_eq]
  have hcont : ∀ i₁ i₂, Continuous (fun θ : ℝ ↦
      ((c i₁ * starRingEnd ℂ (c i₂)) * eUnit (((f i₁ - f i₂ : ℤ) : ℝ) * θ)).re) := fun i₁ i₂ ↦
    Complex.continuous_re.comp (continuous_const.mul (continuous_eUnit_mul_b _))
  have hint1 := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) (s := s)
    (fun i₁ _ ↦ (continuous_finsetSum s fun i₂ _ ↦ hcont i₁ i₂).intervalIntegrable 0 1)
  rw [hint1]
  refine Finset.sum_congr rfl fun i₁ hi₁ ↦ ?_
  have hint2 := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) (s := s)
    (fun i₂ _ ↦ (hcont i₁ i₂).intervalIntegrable 0 1)
  rw [hint2]
  have hterm_int : ∀ i₂ ∈ s,
      (∫ θ in (0 : ℝ)..1, ((c i₁ * starRingEnd ℂ (c i₂)) *
        eUnit (((f i₁ - f i₂ : ℤ) : ℝ) * θ)).re) =
      if i₂ = i₁ then ‖c i₁‖ ^ 2 else 0 := fun i₂ _ ↦ by
    rw [integral_eUnit_int_mul_re]
    have hiff : f i₁ - f i₂ = 0 ↔ i₂ = i₁ :=
      ⟨fun h ↦ (hinj (sub_eq_zero.mp h)).symm, fun h ↦ by simp [h]⟩
    rw [if_congr hiff rfl rfl]
    split_ifs with heq
    · subst heq; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    · rfl
  rw [Finset.sum_congr rfl hterm_int, Finset.sum_ite_eq', ite_eq_left hi₁]

/-- An integer polynomial vanishing at every `D`-th root of unity `e(r / D)` is divisible by
`X ^ D - 1` in `ℤ[X]`. -/
theorem polynomial_dvd_of_eval_roots_of_unity {D : ℕ} (hD : 0 < D) (P : ℤ[X])
    (hroots : ∀ r ∈ Finset.range D,
      (P.map (Int.castRingHom ℂ)).eval (eUnit ((r : ℝ) / D)) = 0) :
    (X ^ D - 1 : ℤ[X]) ∣ P := by
  classical
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  by_cases hP0 : Pc = 0
  · have hP : P = 0 := Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
      (by simpa [Pc] using hP0)
    subst hP; exact dvd_zero _
  · have hDne : D ≠ 0 := hD.ne'
    have : NeZero D := ⟨hDne⟩
    have hprim := Complex.isPrimitiveRoot_exp D hDne
    have hX : (X ^ D - 1 : ℂ[X]) = ∏ ζ ∈ Polynomial.nthRootsFinset D (1 : ℂ), (X - C ζ) :=
      Polynomial.X_pow_sub_one_eq_prod hD hprim
    have hmem_root : ∀ ζ ∈ Polynomial.nthRootsFinset D (1 : ℂ), ζ ∈ Pc.roots := fun ζ hζ ↦ by
      rw [Polynomial.mem_nthRootsFinset hD 1] at hζ
      rcases hprim.eq_pow_of_pow_eq_one hζ with ⟨r, hrD, rfl⟩
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      have hpow : (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) ^ r =
          eUnit ((r : ℝ) / D) := by
        rw [← Complex.exp_nat_mul, eUnit_apply]; congr 1; push_cast; ring
      rw [hpow]
      exact hroots r (Finset.mem_range.mpr hrD)
    have hle : (Polynomial.nthRootsFinset D (1 : ℂ)).val ≤ Pc.roots := by
      rw [Multiset.le_iff_count]; intro ζ
      by_cases hζ : ζ ∈ Polynomial.nthRootsFinset D (1 : ℂ)
      · have hc1 : (Polynomial.nthRootsFinset D (1 : ℂ)).val.count ζ = 1 :=
          Multiset.count_eq_one_of_mem (Polynomial.nthRootsFinset D (1 : ℂ)).nodup hζ
        rw [hc1]; exact Multiset.count_pos.mpr (hmem_root ζ hζ)
      · rw [Multiset.count_eq_zero.mpr hζ]; exact Nat.zero_le _
    have hdvdC : (X ^ D - 1 : ℂ[X]) ∣ Pc := by
      rw [hX, Finset.prod_eq_multiset_prod]
      exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hP0 _).mpr hle
    have hmapX : ((X ^ D - 1 : ℤ[X]).map (Int.castRingHom ℂ)) = (X ^ D - 1 : ℂ[X]) := by
      simp
    rw [← hmapX] at hdvdC
    exact (Polynomial.map_dvd_map (Int.castRingHom ℂ) Int.cast_injective
      (Polynomial.monic_X_pow_sub_one (R := ℤ) hDne)).mp hdvdC

/-- Laurent polynomial expansion of `e(K θ) * P(e(θ))` for `P : ℤ[X]`. -/
theorem eUnit_int_poly_eval_eq (P : ℤ[X]) (K : ℤ) (θ : ℝ) :
    eUnit ((K : ℝ) * θ) * (P.map (Int.castRingHom ℂ)).eval (eUnit θ) =
      ∑ m ∈ Finset.range (P.natDegree + 1), (P.coeff m : ℂ) * eUnit (((K + m : ℤ) : ℝ) * θ) := by
  have hsum : P = ∑ m ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff m) * X ^ m :=
    P.as_sum_range_C_mul_X_pow
  conv_lhs => rw [hsum]
  rw [Polynomial.map_sum, eval_finset_sum_c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hpow : (eUnit θ) ^ m = eUnit ((m : ℝ) * θ) := by
    rw [eUnit_apply, ← Complex.exp_nat_mul, eUnit_apply]; congr 1; push_cast; ring
  have hc : (Int.castRingHom ℂ) (P.coeff m) = (P.coeff m : ℂ) := rfl
  rw [hc, hpow, show eUnit ((K : ℝ) * θ) * ((P.coeff m : ℂ) * eUnit ((m : ℝ) * θ)) =
    (P.coeff m : ℂ) * (eUnit ((K : ℝ) * θ) * eUnit ((m : ℝ) * θ)) by ring, ← eUnit_add]
  congr 2; push_cast; ring

/-- Derivative of `t ↦ eUnit (ω * t)` at `θ`. -/
theorem deriv_eUnit_mul_at (ω θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ eUnit (ω * t))
      (2 * (Real.pi : ℂ) * (ω : ℂ) * Complex.I * eUnit (ω * θ)) θ := by
  have hl : HasDerivAt (fun t : ℝ ↦ (2 * (Real.pi : ℂ) * (ω : ℂ) * Complex.I) * (t : ℂ))
      (2 * (Real.pi : ℂ) * (ω : ℂ) * Complex.I) θ := by
    simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul _
  have hfun : (fun t : ℝ ↦ eUnit (ω * t)) =
      fun t : ℝ ↦ Complex.exp ((2 * (Real.pi : ℂ) * (ω : ℂ) * Complex.I) * (t : ℂ)) := by
    ext t; rw [eUnit_apply]; congr 1; push_cast; ring
  rw [hfun]
  have hce := hl.cexp
  refine hce.congr_deriv ?_
  rw [eUnit_apply]
  have hexp : (2 * (Real.pi : ℂ) * (ω : ℂ) * Complex.I) * (θ : ℂ) =
      2 * (Real.pi : ℂ) * ((ω * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp]; ring

/-- Value and cancellation of `eUnit (± M * (r / (2 * M)))` at `D`-th roots of unity. -/
theorem eUnit_sub_neg_at_div (M r : ℕ) (hM : 0 < M) :
    eUnit ((M : ℝ) * ((r : ℝ) / ((2 * M : ℕ) : ℝ))) -
        eUnit (-(M : ℝ) * ((r : ℝ) / ((2 * M : ℕ) : ℝ))) = 0 ∧
      eUnit ((M : ℝ) * ((r : ℝ) / ((2 * M : ℕ) : ℝ))) = (((-1 : ℝ) ^ r : ℝ) : ℂ) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hpos : (M : ℝ) * ((r : ℝ) / ((2 * M : ℕ) : ℝ)) = (r : ℝ) / 2 := by
    push_cast; field_simp [hMne]
  have hneg : -(M : ℝ) * ((r : ℝ) / ((2 * M : ℕ) : ℝ)) = -(r : ℝ) / 2 := by
    push_cast; field_simp [hMne]
  have hval : ∀ s : ℝ, s = (r : ℝ) / 2 ∨ s = -(r : ℝ) / 2 →
      eUnit s = (((-1 : ℝ) ^ r : ℝ) : ℂ) := fun s hs ↦ by
    rcases hs with rfl | rfl
    · rw [eUnit_apply, show 2 * (Real.pi : ℂ) * (((r : ℝ) / 2 : ℝ) : ℂ) * Complex.I =
        (((r : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I,
        Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; simp
    · rw [eUnit_apply, show 2 * (Real.pi : ℂ) * ((-(r : ℝ) / 2 : ℝ) : ℂ) * Complex.I =
        ((-((r : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I,
        Real.cos_neg, Real.sin_neg, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; simp
  have h1 := hval _ (Or.inl hpos)
  have h2 := hval _ (Or.inr hneg)
  exact ⟨by rw [h1, h2, sub_self], h1⟩

/-- If `f ≤ 0` everywhere and `f t₀ = 0`, then `f' t₀ = 0`. -/
theorem max_local_deriv_eq_zero {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    {t₀ : ℝ} (hle : ∀ t, f t ≤ 0) (h0 : f t₀ = 0) : f' t₀ = 0 := by
  have hright : ∀ᶠ t in nhdsWithin t₀ (Set.Ioi t₀), (f t - f t₀) / (t - t₀) ≤ 0 := by
    refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
    rw [h0, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg (hle t) (sub_pos.mpr ht).le
  have hleft : ∀ᶠ t in nhdsWithin t₀ (Set.Iio t₀), 0 ≤ (f t - f t₀) / (t - t₀) := by
    refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
    rw [h0, sub_zero]; exact div_nonneg_of_nonpos (hle t) (sub_neg.mpr ht).le
  have hdr := (hf t₀).hasDerivWithinAt (s := Set.Ioi t₀)
  have hdl := (hf t₀).hasDerivWithinAt (s := Set.Iio t₀)
  have hle0 : f' t₀ ≤ 0 := le_of_tendsto (by simpa [hasDerivWithinAt_iff_tendsto_slope] using hdr)
    (by simpa [slope_def_field] using hright)
  have hge0 : 0 ≤ f' t₀ := ge_of_tendsto (by simpa [hasDerivWithinAt_iff_tendsto_slope] using hdl)
    (by simpa [slope_def_field] using hleft)
  linarith

/-- Square of a `{±1}` integer equals `1`. -/
theorem odd_coeff_unit_sq {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> norm_num

/-- Truncated Cauchy product coefficient `(A * R).coeff k` when `deg A < D ≤ k + 1`. -/
theorem polynomial_coeff_mul_shifted (A R : ℤ[X]) (D k : ℕ)
    (hA : ∀ s, D ≤ s → A.coeff s = 0) (hDk : D ≤ k + 1) :
    (A * R).coeff k = ∑ s ∈ Finset.range D, A.coeff s * R.coeff (k - s) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ A.coeff i * R.coeff j) k]
  have hsub : Finset.range D ⊆ Finset.range (k + 1) := fun s hs ↦
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hs) hDk)
  symm
  exact Finset.sum_subset hsub fun s _ hsnot ↦ by
    rw [Finset.mem_range, not_lt] at hsnot
    rw [hA s hsnot, zero_mul]

/-- Unique block decomposition `n = 2 (j + 1) M - s` on `1 ≤ n ≤ (J + 1)(2M)`. -/
theorem shifted_Icc_bijection (M J : ℕ) (hM : 0 < M) :
    ∀ n ∈ Finset.Icc 1 ((J + 1) * (2 * M)),
      ∃! p, p ∈ (Finset.range (J + 1)) ×ˢ (Finset.range (2 * M)) ∧
        2 * (p.1 + 1) * M - p.2 = n := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  let j : ℕ := (n - 1) / (2 * M)
  let r : ℕ := (n - 1) % (2 * M)
  let s : ℕ := 2 * M - 1 - r
  have hr : r < 2 * M := Nat.mod_lt _ (by omega)
  have hn1 : 2 * M * j + r = n - 1 := Nat.div_add_mod (n - 1) (2 * M)
  have hj : j < J + 1 := by
    have hmul1 : 2 * M * j < (J + 1) * (2 * M) := by omega
    have hmul2 : j * (2 * M) < (J + 1) * (2 * M) := by rw [mul_comm]; exact hmul1
    exact (Nat.mul_lt_mul_right (by omega : 0 < 2 * M)).mp hmul2
  have hs : s < 2 * M := by omega
  have heq : 2 * (j + 1) * M - s = n := by
    dsimp [s]
    have hmul : 2 * (j + 1) * M = 2 * M * j + 2 * M := by ring
    omega
  refine ⟨(j, s), ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hs⟩,
    heq⟩, ?_⟩
  rintro ⟨j', s'⟩ ⟨hp', heq'⟩
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp'
  dsimp only at hp' heq'
  have hj'_eq : 2 * (j' + 1) * M = 2 * M * j' + 2 * M := by ring
  have hj_eq : 2 * (j + 1) * M = 2 * M * j + 2 * M := by ring
  have ha : 2 * M * j' + 2 * M - s' = n := by rw [← hj'_eq]; exact heq'
  have hb : 2 * M * j + 2 * M - s = n := by rw [← hj_eq]; exact heq
  have hs_lt : s < 2 * M := hs
  have hs'_lt : s' < 2 * M := hp'.2
  have h2M_j' : 2 * M ≤ 2 * M * j' + 2 * M := Nat.le_add_left _ _
  have h2M_j : 2 * M ≤ 2 * M * j + 2 * M := Nat.le_add_left _ _
  have h1 : 2 * M * j' + (2 * M - 1 - s') = 2 * M * j + (2 * M - 1 - s) := by omega
  have hdiv : j' = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hmul : 2 * M * (j' + 1) ≤ 2 * M * j := Nat.mul_le_mul_left (2 * M) h
      have : 2 * M * j' + (2 * M - 1 - s') < 2 * M * (j' + 1) := by rw [mul_add, mul_one]; omega
      omega
    · have hmul : 2 * M * (j + 1) ≤ 2 * M * j' := Nat.mul_le_mul_left (2 * M) h
      have : 2 * M * j + (2 * M - 1 - s) < 2 * M * (j + 1) := by rw [mul_add, mul_one]; omega
      omega
  subst hdiv
  ext
  · rfl
  · dsimp only; omega

/-- Periodicity and antisymmetry identity `-εZ s = εZ (2(j+1)M - s)`. -/
theorem shifted_period_eps_neg (M : ℕ) (εZ : ℤ → ℤ)
    (hper : ∀ k, εZ (k + (2 * M : ℤ)) = εZ k)
    (hsymm : ∀ k, εZ (-k) = -εZ k) (j s : ℕ) (hs : s < 2 * M) :
    -εZ (s : ℤ) = εZ ((2 * (j + 1) * M - s : ℕ) : ℤ) := by
  have hle : s ≤ 2 * (j + 1) * M := by nlinarith
  have hcast : ((2 * (j + 1) * M - s : ℕ) : ℤ) =
      -(s : ℤ) + (j + 1 : ℕ) * ((2 * M : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [hcast]
  have hper_mul : ∀ (q : ℕ) (x : ℤ), εZ (x + (q : ℕ) * ((2 * M : ℕ) : ℤ)) = εZ x := fun q ↦ by
    induction q with
    | zero => intro x; simp
    | succ q ih =>
      intro x
      rw [show x + ((q + 1 : ℕ) : ℤ) * ((2 * M : ℕ) : ℤ) =
        (x + (q : ℕ) * ((2 * M : ℕ) : ℤ)) + ((2 * M : ℕ) : ℤ) by push_cast; ring]
      exact (hper _).trans (ih x)
  rw [hper_mul (j + 1) (-(s : ℤ)), hsymm]

/-- A trigonometric polynomial with frequency span `hi - lo < K` has zero `K`-th Fourier
coefficient of its squared modulus. -/
theorem sum_eUnit_conj_prod_freq_bound (S : Finset ℤ) (c : ℤ → ℂ) (lo hi K : ℤ)
    (hbd : ∀ k ∈ S, lo ≤ k ∧ k ≤ hi) (hK : hi - lo < K) :
    ∫ θ in (0 : ℝ)..1,
      ((∑ k ∈ S, c k * eUnit ((k : ℝ) * θ)) *
        starRingEnd ℂ (∑ k ∈ S, c k * eUnit ((k : ℝ) * θ))) * eUnit (-(K : ℝ) * θ) = 0 := by
  have hrew : ∀ θ : ℝ, ((∑ k ∈ S, c k * eUnit ((k : ℝ) * θ)) *
        starRingEnd ℂ (∑ k ∈ S, c k * eUnit ((k : ℝ) * θ))) * eUnit (-(K : ℝ) * θ) =
      ∑ k₁ ∈ S, ∑ k₂ ∈ S, (c k₁ * starRingEnd ℂ (c k₂)) *
        eUnit (((k₁ - k₂ - K : ℤ) : ℝ) * θ) := fun θ ↦ by
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [map_mul, ← eUnit_neg, show -((k₂ : ℝ) * θ) = ((-k₂ : ℤ) : ℝ) * θ by push_cast; ring]
    rw [show c k₁ * eUnit ((k₁ : ℝ) * θ) * (starRingEnd ℂ (c k₂) * eUnit ((-k₂ : ℤ) * θ)) *
        eUnit (-(K : ℝ) * θ) =
      (c k₁ * starRingEnd ℂ (c k₂)) *
        ((eUnit ((k₁ : ℝ) * θ) * eUnit ((-k₂ : ℤ) * θ)) * eUnit ((-K : ℤ) * θ)) by
      push_cast; ring]
    rw [← eUnit_add, ← eUnit_add]; congr 2; push_cast; ring
  simp_rw [hrew]
  have hcont : ∀ k₁ k₂ : ℤ, Continuous (fun θ : ℝ ↦
      (c k₁ * starRingEnd ℂ (c k₂)) * eUnit (((k₁ - k₂ - K : ℤ) : ℝ) * θ)) := fun k₁ k₂ ↦
    continuous_const.mul (continuous_eUnit_mul_b _)
  have hint1 := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) (s := S)
    (fun k₁ _ ↦ (continuous_finsetSum S fun k₂ _ ↦ hcont k₁ k₂).intervalIntegrable 0 1)
  rw [hint1]
  refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
  have hint2 := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) (s := S)
    (fun k₂ _ ↦ (hcont k₁ k₂).intervalIntegrable 0 1)
  rw [hint2]
  refine Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_eUnit_int_mul]
  have hne : k₁ - k₂ - K ≠ 0 := by
    have h1 := hbd k₁ hk₁; have h2 := hbd k₂ hk₂; omega
  rw [ite_eq_right (fun h ↦ absurd h hne), mul_zero]

/-- The `(2 * nMax)`-th Fourier coefficient of `hfn ^ 2` equals `cTop ^ 2 = 1` when `hfn` has
top frequency `nMax` with coefficient `cTop`. -/
theorem intervalIntegral_sq_top_freq_eq_one {nMax : ℕ} {cTop : ℂ} (hcTop : cTop ^ 2 = 1)
    {sRest : Finset ℤ} {cRest : ℤ → ℂ} (hbd : ∀ k ∈ sRest, k < (nMax : ℤ))
    (hfn : ℝ → ℂ)
    (heq : ∀ θ : ℝ, hfn θ = cTop * eUnit ((nMax : ℝ) * θ) +
      ∑ k ∈ sRest, cRest k * eUnit ((k : ℝ) * θ)) :
    ∫ θ in (0 : ℝ)..1, (hfn θ) ^ 2 * eUnit (-((2 * nMax : ℤ) : ℝ) * θ) = 1 := by
  let R : ℝ → ℂ := fun θ ↦ ∑ k ∈ sRest, cRest k * eUnit ((k : ℝ) * θ)
  have hsplit : ∀ θ : ℝ, (hfn θ) ^ 2 * eUnit (-((2 * nMax : ℤ) : ℝ) * θ) =
      (cTop ^ 2 + 2 * cTop * (∑ k ∈ sRest, cRest k *
        eUnit (((k - (nMax : ℤ) : ℤ) : ℝ) * θ))) +
      ∑ k₁ ∈ sRest, ∑ k₂ ∈ sRest, (cRest k₁ * cRest k₂) *
        eUnit (((k₁ + k₂ - (2 * nMax : ℤ) : ℤ) : ℝ) * θ) := fun θ ↦ by
    rw [heq θ]
    have h1 : (cTop * eUnit ((nMax : ℝ) * θ)) ^ 2 * eUnit (-((2 * nMax : ℤ) : ℝ) * θ) =
        cTop ^ 2 := by
      have he : eUnit ((nMax : ℝ) * θ) * eUnit ((nMax : ℝ) * θ) *
          eUnit (-((2 * nMax : ℤ) : ℝ) * θ) = 1 := by
        rw [← eUnit_add, ← eUnit_add]
        rw [show (nMax : ℝ) * θ + (nMax : ℝ) * θ + -((2 * nMax : ℤ) : ℝ) * θ = 0 by
          push_cast; ring, eUnit_zero]
      calc (cTop * eUnit ((nMax : ℝ) * θ)) ^ 2 * eUnit (-((2 * nMax : ℤ) : ℝ) * θ)
          = cTop ^ 2 * (eUnit ((nMax : ℝ) * θ) * eUnit ((nMax : ℝ) * θ) *
              eUnit (-((2 * nMax : ℤ) : ℝ) * θ)) := by ring
        _ = cTop ^ 2 := by rw [he, mul_one]
    have h2 : (2 * (cTop * eUnit ((nMax : ℝ) * θ)) * R θ) *
        eUnit (-((2 * nMax : ℤ) : ℝ) * θ) =
        2 * cTop * ∑ k ∈ sRest, cRest k * eUnit (((k - (nMax : ℤ) : ℤ) : ℝ) * θ) := by
      dsimp only [R]
      rw [mul_assoc (2 * (cTop * eUnit ((nMax : ℝ) * θ))), Finset.sum_mul, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show 2 * (cTop * eUnit ((nMax : ℝ) * θ)) * (cRest k * eUnit ((k : ℝ) * θ) *
          eUnit (-((2 * nMax : ℤ) : ℝ) * θ)) =
          2 * cTop * (cRest k * ((eUnit ((nMax : ℝ) * θ) * eUnit ((k : ℝ) * θ)) *
            eUnit (-((2 * nMax : ℤ) : ℝ) * θ))) by ring, ← eUnit_add, ← eUnit_add]
      congr 3; push_cast; ring
    have h3 : (R θ) ^ 2 * eUnit (-((2 * nMax : ℤ) : ℝ) * θ) =
        ∑ k₁ ∈ sRest, ∑ k₂ ∈ sRest, (cRest k₁ * cRest k₂) *
          eUnit (((k₁ + k₂ - (2 * nMax : ℤ) : ℤ) : ℝ) * θ) := by
      dsimp only [R]; rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [show cRest k₁ * eUnit ((k₁ : ℝ) * θ) * (cRest k₂ * eUnit ((k₂ : ℝ) * θ)) *
          eUnit (-((2 * nMax : ℤ) : ℝ) * θ) =
          (cRest k₁ * cRest k₂) * ((eUnit ((k₁ : ℝ) * θ) * eUnit ((k₂ : ℝ) * θ)) *
            eUnit (-((2 * nMax : ℤ) : ℝ) * θ)) by ring, ← eUnit_add, ← eUnit_add]
      congr 2; push_cast; ring
    calc (cTop * eUnit ((nMax : ℝ) * θ) + R θ) ^ 2 * eUnit (-((2 * nMax : ℤ) : ℝ) * θ)
        = (cTop * eUnit ((nMax : ℝ) * θ)) ^ 2 * eUnit (-((2 * nMax : ℤ) : ℝ) * θ) +
            (2 * (cTop * eUnit ((nMax : ℝ) * θ)) * R θ) * eUnit (-((2 * nMax : ℤ) : ℝ) * θ) +
            (R θ) ^ 2 * eUnit (-((2 * nMax : ℤ) : ℝ) * θ) := by ring
      _ = _ := by rw [h1, h2, h3]
  simp_rw [hsplit]
  have hc2 : Continuous (fun θ : ℝ ↦ 2 * cTop * ∑ k ∈ sRest, cRest k *
      eUnit (((k - (nMax : ℤ) : ℤ) : ℝ) * θ)) :=
    continuous_const.mul (continuous_finsetSum sRest fun k _ ↦
      continuous_const.mul (continuous_eUnit_mul_b _))
  have hc3 : Continuous (fun θ : ℝ ↦ ∑ k₁ ∈ sRest, ∑ k₂ ∈ sRest, (cRest k₁ * cRest k₂) *
      eUnit (((k₁ + k₂ - (2 * nMax : ℤ) : ℤ) : ℝ) * θ)) :=
    continuous_finsetSum sRest fun k₁ _ ↦ continuous_finsetSum sRest fun k₂ _ ↦
      continuous_const.mul (continuous_eUnit_mul_b _)
  have hadd1 :
      ∫ θ in (0 : ℝ)..1,
        ((cTop ^ 2 + 2 * cTop * ∑ k ∈ sRest, cRest k * eUnit (((k - (nMax : ℤ) : ℤ) : ℝ) * θ)) +
          ∑ k₁ ∈ sRest, ∑ k₂ ∈ sRest, (cRest k₁ * cRest k₂) *
            eUnit (((k₁ + k₂ - (2 * nMax : ℤ) : ℤ) : ℝ) * θ)) =
      (∫ θ in (0 : ℝ)..1, cTop ^ 2 + 2 * cTop * ∑ k ∈ sRest, cRest k *
          eUnit (((k - (nMax : ℤ) : ℤ) : ℝ) * θ)) +
        ∫ θ in (0 : ℝ)..1, ∑ k₁ ∈ sRest, ∑ k₂ ∈ sRest, (cRest k₁ * cRest k₂) *
          eUnit (((k₁ + k₂ - (2 * nMax : ℤ) : ℤ) : ℝ) * θ) :=
    intervalIntegral.integral_add ((continuous_const.add hc2).intervalIntegrable 0 1)
      (hc3.intervalIntegrable 0 1)
  have hadd2 :
      ∫ θ in (0 : ℝ)..1, (cTop ^ 2 + 2 * cTop * ∑ k ∈ sRest, cRest k *
          eUnit (((k - (nMax : ℤ) : ℤ) : ℝ) * θ)) =
      (∫ _θ in (0 : ℝ)..1, cTop ^ 2) +
        ∫ θ in (0 : ℝ)..1, 2 * cTop * ∑ k ∈ sRest, cRest k *
          eUnit (((k - (nMax : ℤ) : ℤ) : ℝ) * θ) :=
    intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1)
      (hc2.intervalIntegrable 0 1)
  have hi1 : ∫ _θ in (0 : ℝ)..1, cTop ^ 2 = 1 := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul, hcTop]
  have hi2 : ∫ θ in (0 : ℝ)..1, 2 * cTop * ∑ k ∈ sRest, cRest k *
      eUnit (((k - (nMax : ℤ) : ℤ) : ℝ) * θ) = 0 := by
    have hint := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) (s := sRest)
      (f := fun k θ ↦ cRest k * eUnit (((k - (nMax : ℤ) : ℤ) : ℝ) * θ))
      (fun k _ ↦ (continuous_const.mul (continuous_eUnit_mul_b _)).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul, hint]
    rw [Finset.sum_eq_zero fun k hk ↦ ?_, mul_zero]
    rw [intervalIntegral.integral_const_mul, integral_eUnit_int_mul,
      ite_eq_right (fun h ↦ by have := hbd k hk; omega), mul_zero]
  have hi3 : ∫ θ in (0 : ℝ)..1, ∑ k₁ ∈ sRest, ∑ k₂ ∈ sRest, (cRest k₁ * cRest k₂) *
      eUnit (((k₁ + k₂ - (2 * nMax : ℤ) : ℤ) : ℝ) * θ) = 0 := by
    have hint1 := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) (s := sRest)
      (f := fun k₁ θ ↦ ∑ k₂ ∈ sRest, (cRest k₁ * cRest k₂) *
        eUnit (((k₁ + k₂ - (2 * nMax : ℤ) : ℤ) : ℝ) * θ))
      (fun k₁ _ ↦ (continuous_finsetSum sRest fun k₂ _ ↦
        continuous_const.mul (continuous_eUnit_mul_b _)).intervalIntegrable 0 1)
    rw [hint1]
    refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
    have hint2 := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) (s := sRest)
      (f := fun k₂ θ ↦ (cRest k₁ * cRest k₂) *
        eUnit (((k₁ + k₂ - (2 * nMax : ℤ) : ℤ) : ℝ) * θ))
      (fun k₂ _ ↦ (continuous_const.mul (continuous_eUnit_mul_b _)).intervalIntegrable 0 1)
    rw [hint2]
    refine Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_eUnit_int_mul,
      ite_eq_right (fun h ↦ by have := hbd k₁ hk₁; have := hbd k₂ hk₂; omega), mul_zero]
  rw [hadd1, hadd2, hi1, hi2, hi3, add_zero, add_zero]

/-- A continuous nonnegative function on `ℝ` whose integral over `[0, 1]` vanishes is identically
zero on `[0, 1]`. -/
theorem continuous_im_eq_zero_of_integral_zero_of_nonneg {f : ℝ → ℝ}
    (hf : Continuous f) (hnn : ∀ θ, 0 ≤ f θ) (hint : ∫ θ in (0 : ℝ)..1, f θ = 0) :
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, f θ = 0 := by
  by_contra! hex
  rcases hex with ⟨θ₀, hθ₀, hne⟩
  have hpos : 0 < f θ₀ := lt_of_le_of_ne (hnn θ₀) (Ne.symm hne)
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    continuousOn_const hf.continuousOn (fun x _ ↦ hnn x) ⟨θ₀, hθ₀, hpos⟩
  rw [intervalIntegral.integral_zero] at hlt
  linarith

end

end Papers.arxiv_2312_04454
