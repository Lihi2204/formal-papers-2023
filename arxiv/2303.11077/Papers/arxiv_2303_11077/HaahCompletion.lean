module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Laneve, "Quantum Signal Processing,
   Phase Extraction, and Proportional Sampling", arXiv:2303.11077,
   https://arxiv.org/abs/2303.11077. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11077.Defs
import Papers.arxiv_2303_11077.HaahAlgebra
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Haah's Completion Theorem and Fejér–Riesz Factorization (Appendix A, Theorem 10)

Formalization of **Theorem 10** (`\label{thm:haah-completion}`, `main.tex:698-731`) of
Lorenzo Laneve, *"Quantum Signal Processing, Phase Extraction, and Proportional Sampling"*
(`arXiv:2303.11077`): public counterexample to the literal `w̃` statement (`main.tex:705`),
unconditional Fejér–Riesz factorization of positive reciprocal real Laurent polynomials, the
sharp scalar-`w` completion matching `main.tex:710-731`, and the equivalent Haah-algebra `H`
completion preserving definite parity.
-/

open scoped Matrix ComplexOrder
open LaurentPolynomial

namespace Papers.arxiv_2303_11077

public section

/-! ## Section 3: Theorem 10 — Counterexample and Fejér–Riesz Completions (`main.tex:698-731`) -/

/-- **Counterexample to the literal `w̃` conclusion of Theorem 10**
(`\label{thm:haah-completion}`, `main.tex:698-708`):
Taking `a(w) = (1/(4i))(w - w⁻¹)` (so `a(e^{iθ}) = ½ sin θ ∈ ℝ`) and `d = 0` satisfies every
hypothesis of Theorem 10 (`a, d` real-valued on `U(1)`, `|f|² = a² + d²` reciprocal with real
coefficients and `< 1` on `U(1)`), yet there exist no complex Laurent polynomials `b, c` such that
`a(w̃) + b(w̃) iX + c(w̃) iY + d(w̃) iZ ∈ SU(2)` for all `w ∈ U(1)` (failing at `w = i`, where the
diagonal entries `a(i) = 1/2` and `a(-i) = -1/2` violate `M 1 1 = conj (M 0 0)`). -/
theorem haah_completion_tildeW_counterexample :
    let a : LaurentPolynomial ℂ := C (1 / (4 * Complex.I)) * (T 1 - T (-1))
    let d : LaurentPolynomial ℂ := 0
    IsRealValuedOnCircle a ∧
    IsRealValuedOnCircle d ∧
    IsReciprocal (a ^ 2 + d ^ 2) ∧
    HasRealCoeffs (a ^ 2 + d ^ 2) ∧
    (∀ w : Circle, (laurentEvalCircle (a ^ 2 + d ^ 2) w).re < 1) ∧
    ¬ ∃ b c : LaurentPolynomial ℂ, ∀ w : Circle,
        evalComplexAtTildeW a w + evalComplexAtTildeW b w * pauliIX +
          evalComplexAtTildeW c w * pauliIY + evalComplexAtTildeW d w * pauliIZ ∈
            Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  intro a d
  have ha_eval : ∀ w : Circle,
      laurentEvalCircle a w = ((w : ℂ).im / 2 : ℝ) := by
    intro w
    simp only [a, laurentEvalCircle_mul, laurentEvalCircle_sub, laurentEvalCircle_C,
      laurentEvalCircle_T, zpow_one, zpow_neg_one, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
    have hsub : (w : ℂ) - starRingEnd ℂ (w : ℂ) = 2 * Complex.I * ((w : ℂ).im : ℂ) := by
      have h := Complex.sub_conj (w : ℂ)
      push_cast at h
      linear_combination h
    rw [hsub]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast; field_simp [hI]; ring
  have ha2_eq : a ^ 2 + d ^ 2 = C (-1 / 16 : ℂ) * (T 2 - C (2 : ℂ) + T (-2)) := by
    simp only [a, d, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    have hI2 : (1 / (4 * Complex.I)) ^ 2 = (-1 / 16 : ℂ) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]; rw [Complex.I_sq]; ring
    have hsq : (T (1 : ℤ) - T (-1 : ℤ) : LaurentPolynomial ℂ) ^ 2 = T 2 - C (2 : ℂ) + T (-2) := by
      have h1 : T (1 : ℤ) * T (1 : ℤ) = (T 2 : LaurentPolynomial ℂ) := by
        rw [← T_add]; norm_num
      have h2 : T (-1 : ℤ) * T (-1 : ℤ) = (T (-2) : LaurentPolynomial ℂ) := by
        rw [← T_add]; norm_num
      have h3 : T (1 : ℤ) * T (-1 : ℤ) = (1 : LaurentPolynomial ℂ) := by
        rw [← T_add]; simp
      have hC2 : (1 : LaurentPolynomial ℂ) + 1 = C (2 : ℂ) := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
      calc
        (T (1 : ℤ) - T (-1 : ℤ)) ^ 2 =
            T 1 * T 1 - (T 1 * T (-1) + T 1 * T (-1)) + T (-1) * T (-1) := by ring
        _ = T 2 - C (2 : ℂ) + T (-2) := by rw [h1, h2, h3, hC2]
    rw [mul_pow, ← map_pow, hI2, hsq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; rw [ha_eval w]; simp
  · intro w; simp [d]
  · rw [ha2_eq]
    change LaurentPolynomial.invert (C (-1 / 16 : ℂ) * (T 2 - C (2 : ℂ) + T (-2))) =
      C (-1 / 16 : ℂ) * (T 2 - C (2 : ℂ) + T (-2))
    simp only [map_mul, map_add, map_sub, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
      neg_neg]
    ring
  · rw [ha2_eq]
    intro k
    have hc : ∀ m : ℤ, ((C (-1 / 16 : ℂ) * T m).coeff k).im = 0 := fun m ↦ by
      rw [coeff_C_mul_T_eq]; split_ifs <;> norm_num
    have hcc : ((C (-1 / 16 : ℂ) * C (2 : ℂ)).coeff k).im = 0 := by
      rw [← map_mul, laurentCoeff_C]; split_ifs <;> norm_num
    rw [mul_add, mul_sub, laurentCoeff_add, laurentCoeff_sub,
      Complex.add_im, Complex.sub_im, hc 2, hcc, hc (-2)]
    ring
  · intro w
    have hev : laurentEvalCircle (a ^ 2 + d ^ 2) w = (((w : ℂ).im / 2) ^ 2 : ℝ) := by
      simp only [d, zero_pow (by norm_num : 2 ≠ 0), add_zero, laurentEvalCircle_pow, ha_eval w]
      push_cast; rfl
    rw [hev, Complex.ofReal_re]
    have him : |(w : ℂ).im| ≤ 1 := by
      calc |(w : ℂ).im| ≤ ‖(w : ℂ)‖ := Complex.abs_im_le_norm _
        _ = 1 := Circle.norm_coe w
    nlinarith [sq_abs ((w : ℂ).im), abs_nonneg ((w : ℂ).im)]
  · rintro ⟨b, c, hSU⟩
    let wi : Circle := Circle.exp (Real.pi / 2)
    have hwi : (wi : ℂ) = Complex.I := by
      rw [Circle.coe_exp, Complex.exp_mul_I]; simp
    have hwinv : ((wi⁻¹ : Circle) : ℂ) = -Complex.I := by
      rw [Circle.coe_inv_eq_conj, hwi, Complex.conj_I]
    have hM := hSU wi
    let M : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨_, hM⟩
    have h11 := (su2_entries M).1
    have hM00 : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 / 2 : ℂ) := by
      have ha1 : laurentEvalCircle a wi = (1 / 2 : ℂ) := by
        rw [ha_eval wi, hwi]; norm_num
      simp [M, evalComplexAtTildeW_eq, d, pauliIX_apply, pauliIY_apply, pauliIZ_apply, ha1]
    have hM11 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(1 / 2 : ℂ) := by
      have ha2 : laurentEvalCircle a wi⁻¹ = -(1 / 2 : ℂ) := by
        rw [ha_eval wi⁻¹, hwinv]; norm_num
      simp [M, evalComplexAtTildeW_eq, d, pauliIX_apply, pauliIY_apply, pauliIZ_apply, ha2]
    rw [hM00, hM11] at h11
    simp only [map_div₀, map_one, map_ofNat] at h11
    norm_num at h11

private lemma isReciprocal_coeff {R : Type*} [CommSemiring R] {p : LaurentPolynomial R}
    (hrec : IsReciprocal p) (k : ℤ) : p.coeff (-k) = p.coeff k := by
  simpa [LaurentPolynomial.invert_apply] using
    congrArg (fun f : LaurentPolynomial R ↦ f.coeff k) hrec

private lemma toLaurent_coeff_ofNat (f : Polynomial ℝ) (n : ℕ) :
    f.toLaurent.coeff (n : ℤ) = f.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n

private lemma toLaurent_coeff_neg (f : Polynomial ℝ) (z : ℤ) (hz : z < 0) :
    f.toLaurent.coeff z = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  refine Finsupp.mapDomain_of_notMem_range _ z ?_
  rintro ⟨n, hn⟩
  have : (n : ℤ) = z := hn
  omega

private lemma realLaurentEvalCircle_eq_eval₂ (p : LaurentPolynomial ℝ) (w : Circle) :
    realLaurentEvalCircle p w =
      LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) (Units.mk0 (w : ℂ) (Circle.coe_ne_zero w)) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | C_mul_T n a =>
    simp [LaurentPolynomial.eval₂_C_mul_T]

private lemma coeff_comp_neg_X (f : Polynomial ℂ) (k : ℕ) :
    (f.comp (-Polynomial.X)).coeff k = (-1 : ℂ) ^ k * f.coeff k := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n a =>
    have hpow : (-1 : Polynomial ℂ) ^ n = Polynomial.C ((-1 : ℂ) ^ n) := by
      simp [map_pow, map_neg, map_one]
    rw [Polynomial.monomial_comp, Polynomial.coeff_monomial, neg_eq_neg_one_mul, mul_pow,
      hpow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; simp [Finsupp.single_eq_same, mul_comm]
    · simp [Ne.symm h]

/-- Convert a real Laurent polynomial `p` of degree `≤ m` into the shifted ordinary polynomial
`Q = ∑_{k=0}^{2m} p_{k - m} X^k` so that `p = T (-m) * Q.toLaurent`. -/
private noncomputable def laurentToPolyShifted (p : LaurentPolynomial ℝ) (m : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (2 * m + 1), Polynomial.C (p.coeff ((k : ℤ) - m)) * Polynomial.X ^ k

private lemma toLaurent_laurentToPolyShifted (p : LaurentPolynomial ℝ) {m : ℕ}
    (hm : laurentDegree p ≤ m) :
    T (-(m : ℤ)) * (laurentToPolyShifted p m).toLaurent = p := by
  ext j
  rw [laurentCoeff_T_mul, sub_neg_eq_add]
  have hcoeff : ∀ n : ℕ, (laurentToPolyShifted p m).coeff n =
      if n < 2 * m + 1 then p.coeff ((n : ℤ) - m) else 0 := by
    intro n
    simp only [laurentToPolyShifted, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    have hterm : ∀ k ∈ Finset.range (2 * m + 1),
        (if n = k then p.coeff ((k : ℤ) - m) else 0) =
        if k = n then p.coeff ((k : ℤ) - m) else 0 := fun k _ ↦ by simp [eq_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  by_cases hj : -(m : ℤ) ≤ j ∧ j ≤ (m : ℤ)
  · lift (j + m) to ℕ using (by omega) with n hn
    rw [toLaurent_coeff_ofNat, hcoeff n]
    have hlt : n < 2 * m + 1 := by omega
    simp only [hlt, ↓reduceIte]
    congr 1; omega
  · have hgt : m < j.natAbs := by omega
    rw [(laurentDegree_le_iff_gt_zero p m).mp hm j hgt]
    by_cases hneg : j + m < 0
    · exact toLaurent_coeff_neg _ (j + m) hneg
    · lift (j + m) to ℕ using (by omega) with n hn
      rw [toLaurent_coeff_ofNat, hcoeff n]
      have hge : ¬n < 2 * m + 1 := by omega
      simp only [hge, ↓reduceIte]

private lemma eval_map_laurentToPolyShifted (p : LaurentPolynomial ℝ) {m : ℕ}
    (hm : laurentDegree p ≤ m) (z : ℂ) (hz : z ≠ 0) :
    ((laurentToPolyShifted p m).map (algebraMap ℝ ℂ)).eval z =
      z ^ m * (LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) (Units.mk0 z hz) p) := by
  have h1 := congrArg (LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) (Units.mk0 z hz))
    (toLaurent_laurentToPolyShifted p hm)
  rw [map_mul, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_toLaurent,
    ← Polynomial.eval_map] at h1
  have hzpow : ((Units.mk0 z hz ^ (-(m : ℤ)) : ℂˣ) : ℂ) = (z ^ m)⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val]; simp [zpow_neg, zpow_natCast]
  simp only [hzpow, Units.val_mk0] at h1
  calc
    ((laurentToPolyShifted p m).map (algebraMap ℝ ℂ)).eval z
      = z ^ m * ((z ^ m)⁻¹ * ((laurentToPolyShifted p m).map (algebraMap ℝ ℂ)).eval z) := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hz), one_mul]
    _ = z ^ m * LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) (Units.mk0 z hz) p := by rw [h1]

/-- **Fejér–Riesz spectral factorization** for real-coefficient reciprocal Laurent polynomials
strictly positive on `Circle`, with optional even-polynomial definite-parity matching
(`main.tex:715-725`). -/
theorem fejer_riesz_real_laurent (p : LaurentPolynomial ℝ)
    (hrec : IsReciprocal p) (hpos : ∀ w : Circle, 0 < (realLaurentEvalCircle p w).re) :
    ∃ (α : ℝ) (e : LaurentPolynomial ℝ),
      0 < α ∧
      laurentDegree e ≤ (laurentDegree p + 1) / 2 ∧
      C α * e * LaurentPolynomial.invert e = p ∧
      (IsEvenLaurent p →
        (Even (laurentDegree p / 2) → IsEvenLaurent e) ∧
        (Odd (laurentDegree p / 2) → IsOddLaurent e)) := by
  set m := laurentDegree p
  by_cases hm0 : m = 0
  · have hpC : p = C (p.coeff 0) := by
      ext k
      by_cases hk : k = 0
      · subst hk; simp
      · rw [laurentCoeff_C]
        simp only [hk, ↓reduceIte]
        exact (laurentDegree_le_iff_gt_zero p 0).mp hm0.le k (by omega)
    have h0pos : 0 < p.coeff 0 := by
      have h1 := hpos 1
      rw [hpC, realLaurentEvalCircle_C, Complex.ofReal_re] at h1
      exact h1
    refine ⟨p.coeff 0, 1, h0pos, ?_, ?_, ?_⟩
    · rw [show (1 : LaurentPolynomial ℝ) = C 1 from (map_one C).symm, laurentDegree_C]
      exact Nat.zero_le _
    · rw [mul_one, map_one, mul_one, ← hpC]
    · intro _
      refine ⟨fun _ ↦ (isEvenLaurent_iff_odd_zero _).mpr fun k hk ↦ ?_,
        fun hodd ↦ by simp [hm0] at hodd⟩
      have hne : k ≠ 0 := by rcases hk with ⟨r, rfl⟩; omega
      rw [show (1 : LaurentPolynomial ℝ) = C 1 from (map_one C).symm, laurentCoeff_C]
      simp only [hne, ↓reduceIte]
  · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    -- p.coeff m ≠ 0 because p is reciprocal and laurentDegree p = m
    have hcm_ne : p.coeff (m : ℤ) ≠ 0 := by
      intro h0
      have h0neg : p.coeff (-(m : ℤ)) = 0 := by rw [isReciprocal_coeff hrec (m : ℤ)]; exact h0
      have hle : laurentDegree p ≤ m - 1 := by
        rw [laurentDegree_le_iff_gt_zero]
        intro k hk
        by_cases hkm : k.natAbs = m
        · rcases Int.natAbs_eq k with h1 | h1
          · rw [h1, hkm]; exact h0
          · rw [h1, hkm]; exact h0neg
        · exact (laurentDegree_le_iff_gt_zero p m).mp le_rfl k (by omega)
      omega
    let QR : Polynomial ℝ := laurentToPolyShifted p m
    let Q : Polynomial ℂ := QR.map (algebraMap ℝ ℂ)
    have hQR_coeff : ∀ k : ℕ, QR.coeff k =
        if k < 2 * m + 1 then p.coeff ((k : ℤ) - m) else 0 := by
      intro k
      simp only [QR, laurentToPolyShifted, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      have hterm : ∀ j ∈ Finset.range (2 * m + 1),
          (if k = j then p.coeff ((j : ℤ) - m) else 0) =
          if j = k then p.coeff ((j : ℤ) - m) else 0 := fun j _ ↦ by simp [eq_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [Finset.mem_range]
    have hQ_coeff : ∀ k : ℕ, Q.coeff k = ((QR.coeff k : ℝ) : ℂ) := fun k ↦ by
      simp [Q, Polynomial.coeff_map]
    have hQ_deg : Q.natDegree = 2 * m := by
      refine le_antisymm ?_ ?_
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        have hge : ¬k < 2 * m + 1 := by omega
        rw [hQ_coeff, hQR_coeff]
        simp only [hge, ↓reduceIte, Complex.ofReal_zero]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        have hlt : 2 * m < 2 * m + 1 := by omega
        rw [hQ_coeff, hQR_coeff]
        simp only [hlt, ↓reduceIte]
        have hsub : ((2 * m : ℕ) : ℤ) - (m : ℤ) = (m : ℤ) := by omega
        rw [hsub]
        exact Complex.ofReal_ne_zero.mpr hcm_ne
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hQ_deg, Polynomial.natDegree_zero] at this
      omega
    have hQ_zero_ne : Q.eval 0 ≠ 0 := by
      have hlt : 0 < 2 * m + 1 := by omega
      rw [← Polynomial.coeff_zero_eq_eval_zero, hQ_coeff, hQR_coeff]
      simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_sub, isReciprocal_coeff hrec (m : ℤ)]
      exact Complex.ofReal_ne_zero.mpr hcm_ne
    have hQ_rev : Q.reverse = Q := by
      ext k
      by_cases hk : k ≤ 2 * m
      · have hlt1 : 2 * m - k < 2 * m + 1 := by omega
        have hlt2 : k < 2 * m + 1 := by omega
        rw [Polynomial.coeff_reverse, hQ_deg, Polynomial.revAt_le hk, hQ_coeff, hQ_coeff,
          hQR_coeff, hQR_coeff]
        simp only [hlt1, hlt2, ↓reduceIte]
        have hsub : (((2 * m - k : ℕ) : ℤ) - (m : ℤ)) = -((k : ℤ) - (m : ℤ)) := by omega
        rw [hsub, isReciprocal_coeff hrec]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (Polynomial.reverse_natDegree_le Q) (by omega)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hQ_no_circle : ∀ z : ℂ, ‖z‖ = 1 → Q.eval z ≠ 0 := by
      intro z hz
      have hzne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
      let w : Circle := Circle.exp (Complex.arg z)
      have hwz : (w : ℂ) = z := by
        rw [Circle.coe_exp]
        simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
      have hev := eval_map_laurentToPolyShifted p le_rfl z hzne
      have hreal : LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) (Units.mk0 z hzne) p =
          realLaurentEvalCircle p w := by
        rw [realLaurentEvalCircle_eq_eval₂]
        have hu : Units.mk0 z hzne = Units.mk0 (w : ℂ) (Circle.coe_ne_zero w) :=
          Units.ext hwz.symm
        rw [hu]
      rw [hreal] at hev
      intro h0
      have hmul0 : z ^ m * realLaurentEvalCircle p w = 0 := by rw [← hev]; exact h0
      have hw0 : realLaurentEvalCircle p w = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero m hzne)
      have hre := hpos w
      rw [hw0, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    have hQ_splits : Q.Splits := IsAlgClosed.splits Q
    have hroots_card : Q.roots.card = 2 * m := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots hQ_splits, hQ_deg]
    -- Every root r of Q satisfies r ≠ 0 and ‖r‖ ≠ 1, and mult(r⁻¹) = mult(r).
    have hroot_ne0 : ∀ r ∈ Q.roots, r ≠ 0 := by
      intro r hr hr0
      rw [hr0, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def] at hr
      exact hQ_zero_ne hr
    have hroot_norm_ne1 : ∀ r ∈ Q.roots, ‖r‖ ≠ 1 := by
      intro r hr hn1
      rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def] at hr
      exact hQ_no_circle r hn1 hr
    have hroots_inv : Q.roots.map Inv.inv = Q.roots := by
      ext r
      rw [Polynomial.count_roots]
      by_cases hr0 : r = 0
      · subst hr0
        have hc0 : Q.rootMultiplicity 0 = 0 :=
          Polynomial.rootMultiplicity_eq_zero (by rwa [Polynomial.IsRoot.def])
        rw [hc0, Multiset.count_eq_zero]
        intro hmem
        rcases Multiset.mem_map.mp hmem with ⟨s, hs, hs0⟩
        exact hroot_ne0 s hs (inv_eq_zero.mp hs0)
      · have hcnt : Multiset.count r (Q.roots.map Inv.inv) = Multiset.count r⁻¹ Q.roots := by
          rw [Multiset.count_map]
          have hpred : (fun a : ℂ ↦ r = a⁻¹) = (fun a : ℂ ↦ a = r⁻¹) := by
            funext a; exact propext ⟨fun h ↦ by rw [h, inv_inv], fun h ↦ by rw [h, inv_inv]⟩
          simp only [hpred, Multiset.count, ← Multiset.countP_eq_card_filter]
          refine Multiset.countP_congr rfl fun a _ ↦ ?_
          simp [eq_comm]
        rw [hcnt, Polynomial.count_roots, ← Polynomial.rootMultiplicity_reverse Q hr0, hQ_rev]
    -- Conjugate symmetry of Q.roots
    have hQ_conj : Q.map (starRingEnd ℂ) = Q := by
      ext k; simp [Q, Polynomial.coeff_map]
    have hroots_conj : Q.roots.map (starRingEnd ℂ) = Q.roots := by
      have h := Polynomial.roots_map_of_injective_of_card_eq_natDegree
        (starRingEnd ℂ).injective (by rw [hroots_card, hQ_deg])
      rwa [hQ_conj] at h
    -- Partition roots into D = {‖r‖ < 1} and D_out = {1 < ‖r‖}
    let D : Multiset ℂ := Q.roots.filter (fun r ↦ ‖r‖ < 1)
    let Dout : Multiset ℂ := Q.roots.filter (fun r ↦ 1 < ‖r‖)
    have hDout_eq : Dout = D.map Inv.inv := by
      have h1 : Dout = (Q.roots.map Inv.inv).filter (fun r ↦ 1 < ‖r‖) := by rw [hroots_inv]
      rw [h1, Multiset.filter_map]
      congr 1
      refine Multiset.filter_congr fun r hr ↦ ?_
      dsimp only [Function.comp_apply]
      have hpos_r : 0 < ‖r‖ := norm_pos_iff.mpr (hroot_ne0 r hr)
      rw [norm_inv, one_lt_inv₀ hpos_r]
    have hroots_split : Q.roots = D + D.map Inv.inv := by
      rw [← hDout_eq]
      have hadd := Multiset.filter_add_not (fun r : ℂ ↦ ‖r‖ < 1) Q.roots
      rw [← hadd]
      congr 1
      refine Multiset.filter_congr fun r hr ↦ ?_
      have hne1 : ‖r‖ ≠ 1 := hroot_norm_ne1 r hr
      constructor
      · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne1.symm
      · intro h; linarith
    have hD_card : D.card = m := by
      have hc := congrArg Multiset.card hroots_split
      rw [hroots_card, Multiset.card_add, Multiset.card_map] at hc
      omega
    have hD_conj : D.map (starRingEnd ℂ) = D := by
      have h1 : D = (Q.roots.map (starRingEnd ℂ)).filter (fun r ↦ ‖r‖ < 1) := by rw [hroots_conj]
      conv_rhs => rw [h1, Multiset.filter_map]
      congr 1
      refine Multiset.filter_congr fun r _ ↦ ?_
      dsimp only [Function.comp_apply]; simp
    -- Define E(X) = ∏_{r ∈ D} (X - r) ∈ ℂ[X]
    let E : Polynomial ℂ := (D.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod
    have hE_monic : E.Monic :=
      Polynomial.monic_multiset_prod_of_monic D (fun r ↦ Polynomial.X - Polynomial.C r) fun r _ ↦
        Polynomial.monic_X_sub_C r
    have hE_deg : E.natDegree = m := by
      rw [Polynomial.natDegree_multiset_prod_of_monic _ fun f hf ↦ by
        rcases Multiset.mem_map.mp hf with ⟨r, _, rfl⟩
        exact Polynomial.monic_X_sub_C r]
      have hmap : (D.map (fun r ↦ Polynomial.X - Polynomial.C r)).map Polynomial.natDegree =
          D.map (fun _ ↦ 1) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun r _ ↦ by simp
      rw [hmap, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one, hD_card]
    have hE_conj : E.map (starRingEnd ℂ) = E := by
      simp only [E, Polynomial.map_multiset_prod, Multiset.map_map]
      have hcomp :
          ((Polynomial.map (starRingEnd ℂ)) ∘ (fun r : ℂ ↦ Polynomial.X - Polynomial.C r)) =
          (fun r : ℂ ↦ Polynomial.X - Polynomial.C r) ∘ (starRingEnd ℂ) := by
        funext r; simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rw [hcomp, ← Multiset.map_map, hD_conj]
    -- Extract real polynomial ER : ℝ[X] with ER.map (algebraMap ℝ ℂ) = E
    let ER : Polynomial ℝ :=
      ∑ k ∈ Finset.range (m + 1), Polynomial.C (E.coeff k).re * Polynomial.X ^ k
    have hER_map : ER.map (algebraMap ℝ ℂ) = E := by
      ext k
      have hE_im : (E.coeff k).im = 0 := by
        have h := congrArg (fun f : Polynomial ℂ ↦ f.coeff k) hE_conj
        rw [Polynomial.coeff_map, Complex.conj_eq_iff_im] at h
        exact h
      by_cases hk : k ≤ m
      · simp only [ER, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        have hterm : ∀ j ∈ Finset.range (m + 1),
            (if k = j then (algebraMap ℝ ℂ) (E.coeff j).re else 0) =
            if j = k then ((E.coeff j).re : ℂ) else 0 := fun j _ ↦ by simp [eq_comm]
        have hlt : k < m + 1 := by omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp only [Finset.mem_range, hlt, ↓reduceIte]
        exact Complex.ext rfl (by simp [hE_im])
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := E) (by rw [hE_deg]; omega)]
        simp only [ER, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hne : k ≠ j := by omega
        simp only [hne, ↓reduceIte]
    -- Relate Q to E * E.reverse via the root factorization!
    have hQ_fac : Q = Polynomial.C Q.leadingCoeff *
        (Q.roots.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod := by
      have h := Polynomial.Splits.eq_prod_roots hQ_splits
      simpa using h
    have hQ_eq_EE :
        Q = Polynomial.C (Q.leadingCoeff / (D.map (fun r ↦ -r)).prod) * (E * E.reverse) := by
      have hD_ne0 : ∀ r ∈ D, r ≠ 0 := fun r hr ↦ hroot_ne0 r (Multiset.mem_of_mem_filter hr)
      have hprod_ne0 : (D.map (fun r ↦ -r)).prod ≠ 0 := by
        refine Multiset.prod_ne_zero fun hmem ↦ ?_
        rcases Multiset.mem_map.mp hmem with ⟨r, hr, hr0⟩
        exact neg_ne_zero.mpr (hD_ne0 r hr) hr0
      have hE_rev : E.reverse = Polynomial.C (D.map (fun r ↦ -r)).prod *
          ((D.map Inv.inv).map (fun r ↦ Polynomial.X - Polynomial.C r)).prod := by
        rw [show E = (D.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod from rfl]
        rw [Polynomial.reverse_multiset_prod_of_monic fun f hf ↦ by
          rcases Multiset.mem_map.mp hf with ⟨r, _, rfl⟩; exact Polynomial.monic_X_sub_C r]
        rw [Multiset.map_map, Multiset.map_map]
        have hstep : D.map (Polynomial.reverse ∘ fun r ↦ Polynomial.X - Polynomial.C r) =
            D.map (fun r ↦ Polynomial.C (-r) * (Polynomial.X - Polynomial.C r⁻¹)) := by
          refine Multiset.map_congr rfl fun r hr ↦ ?_
          have hr0 := hD_ne0 r hr
          change (Polynomial.X - Polynomial.C r).reverse = _
          have h1 := Polynomial.reverse_X_pow_sub_C 1 r
          rw [pow_one] at h1
          rw [h1, mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hr0, map_neg, map_neg,
            map_one]
          ring
        rw [hstep]
        -- Factor out C (-r) from the multiset product
        have hmul_prod : ∀ s : Multiset ℂ,
            (s.map (fun r ↦ Polynomial.C (-r) * (Polynomial.X - Polynomial.C r⁻¹))).prod =
            Polynomial.C (s.map (fun r ↦ -r)).prod *
              (s.map (fun r ↦ Polynomial.X - Polynomial.C r⁻¹)).prod := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            simp only [Multiset.map_cons, Multiset.prod_cons, ih, map_mul]
            ring
        simpa [Function.comp_def] using hmul_prod D
      conv_lhs => rw [hQ_fac, hroots_split, Multiset.map_add, Multiset.prod_add]
      rw [hE_rev]
      have hCdiv : Polynomial.C (Q.leadingCoeff / (D.map (fun r ↦ -r)).prod) *
          Polynomial.C (D.map (fun r ↦ -r)).prod = Polynomial.C Q.leadingCoeff := by
        rw [← map_mul, div_mul_cancel₀ _ hprod_ne0]
      calc
        Polynomial.C Q.leadingCoeff *
            ((D.map fun r ↦ Polynomial.X - Polynomial.C r).prod *
              ((D.map Inv.inv).map fun r ↦ Polynomial.X - Polynomial.C r).prod)
          = (Polynomial.C (Q.leadingCoeff / (D.map (fun r ↦ -r)).prod) *
              Polynomial.C (D.map (fun r ↦ -r)).prod) *
            (E * ((D.map Inv.inv).map fun r ↦ Polynomial.X - Polynomial.C r).prod) := by rw [hCdiv]
        _ = Polynomial.C (Q.leadingCoeff / (D.map (fun r ↦ -r)).prod) *
            (E * (Polynomial.C (D.map (fun r ↦ -r)).prod *
              ((D.map Inv.inv).map fun r ↦ Polynomial.X - Polynomial.C r).prod)) := by ring
    -- Shift ER by -(m / 2) to get e : LaurentPolynomial ℝ of degree ≤ (m + 1) / 2
    let e : LaurentPolynomial ℝ := T (-((m / 2 : ℕ) : ℤ)) * ER.toLaurent
    -- Compute α = p(1) / (ER.eval 1)^2 > 0
    have hQ1 : Q.eval 1 = realLaurentEvalCircle p 1 := by
      have h := eval_map_laurentToPolyShifted p le_rfl 1 one_ne_zero
      rw [one_pow, one_mul] at h
      exact h.trans (realLaurentEvalCircle_eq_eval₂ p 1).symm
    have hE1_eq : E.eval 1 = ((ER.eval (1 : ℝ) : ℝ) : ℂ) := by
      rw [← hER_map, Polynomial.eval_map, ← map_one (algebraMap ℝ ℂ), Polynomial.eval₂_at_apply]
      rfl
    have hErev1 : E.reverse.eval 1 = E.eval 1 := Polynomial.eval_one_reverse E
    have hQ1_pos : 0 < (Q.eval 1).re := by rw [hQ1]; exact hpos 1
    have hQ1_real : (Q.eval 1).im = 0 := by
      have h := congrArg (fun f : Polynomial ℂ ↦ f.eval 1) hQ_conj
      rw [Polynomial.eval_map] at h
      have h1 : Polynomial.eval₂ (starRingEnd ℂ) 1 Q = starRingEnd ℂ (Q.eval 1) := by simp
      rw [h1, Complex.conj_eq_iff_im] at h
      exact h
    have hα_eval := congrArg (fun f : Polynomial ℂ ↦ f.eval 1) hQ_eq_EE
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hErev1, hE1_eq] at hα_eval
    have hER1_ne : ER.eval (1 : ℝ) ≠ 0 := by
      intro h0
      rw [h0, Complex.ofReal_zero, mul_zero, mul_zero] at hα_eval
      rw [hα_eval, Complex.zero_re] at hQ1_pos
      exact lt_irrefl 0 hQ1_pos
    let α : ℝ := (Q.eval 1).re / (ER.eval (1 : ℝ)) ^ 2
    have hα_pos : 0 < α := div_pos hQ1_pos (sq_pos_of_ne_zero hER1_ne)
    have hα_eq : Q.leadingCoeff / (D.map (fun r ↦ -r)).prod = (α : ℂ) := by
      have hQ1_ofReal : Q.eval 1 = ((Q.eval 1).re : ℂ) :=
        Complex.ext rfl (by simp [hQ1_real])
      rw [hQ1_ofReal] at hα_eval
      have hsq_ne : (((ER.eval (1 : ℝ) : ℝ) : ℂ) * ((ER.eval (1 : ℝ) : ℝ) : ℂ)) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hER1_ne) (Complex.ofReal_ne_zero.mpr hER1_ne)
      apply mul_right_cancel₀ hsq_ne
      rw [← hα_eval]
      simp only [α, Complex.ofReal_div]
      rw [Complex.ofReal_pow, sq]
      field_simp [Complex.ofReal_ne_zero.mpr hER1_ne]
    -- Verify C α * e * e.invert = p by evaluating on Circle!
    have hfac_p : C α * e * LaurentPolynomial.invert e = p := by
      rw [← sub_eq_zero, ← realLaurentEvalCircle_eq_zero_iff]
      intro w
      rw [realLaurentEvalCircle_sub, sub_eq_zero]
      have hw_ne : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
      have hQ_w := eval_map_laurentToPolyShifted p le_rfl (w : ℂ) hw_ne
      have hp_w : LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) (Units.mk0 (w : ℂ) hw_ne) p =
          realLaurentEvalCircle p w := (realLaurentEvalCircle_eq_eval₂ p w).symm
      rw [hp_w] at hQ_w
      have hQ_fac_w := congrArg (fun f : Polynomial ℂ ↦ f.eval (w : ℂ)) hQ_eq_EE
      rw [hα_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_reverse_of_ne_zero E hw_ne, hE_deg] at hQ_fac_w
      have he_eval : ∀ z : Circle, realLaurentEvalCircle ER.toLaurent z = E.eval (z : ℂ) := by
        intro z
        rw [realLaurentEvalCircle_eq_eval₂, LaurentPolynomial.eval₂_toLaurent,
          ← Polynomial.eval_map, hER_map]
        rfl
      have he_w : realLaurentEvalCircle ER.toLaurent w = E.eval (w : ℂ) := he_eval w
      have he_winv : realLaurentEvalCircle ER.toLaurent w⁻¹ = E.eval (w : ℂ)⁻¹ := by
        simpa [Circle.coe_inv] using he_eval w⁻¹
      have he_prod : realLaurentEvalCircle (e * LaurentPolynomial.invert e) w =
          E.eval (w : ℂ) * E.eval (w : ℂ)⁻¹ := by
        simp only [e, map_mul, LaurentPolynomial.invert_T, neg_neg, realLaurentEvalCircle_mul,
          realLaurentEvalCircle_T, realLaurentEvalCircle_invert, he_w, he_winv]
        have hTcancel : (w : ℂ) ^ (-((m / 2 : ℕ) : ℤ)) * (w : ℂ) ^ ((m / 2 : ℕ) : ℤ) = 1 := by
          rw [← zpow_add₀ hw_ne, neg_add_cancel, zpow_zero]
        linear_combination (E.eval (w : ℂ) * E.eval (w : ℂ)⁻¹) * hTcancel
      rw [mul_assoc, realLaurentEvalCircle_mul, realLaurentEvalCircle_C, he_prod]
      apply mul_left_cancel₀ (pow_ne_zero m hw_ne)
      rw [← hQ_w, hQ_fac_w]
      ring
    have he_deg : laurentDegree e ≤ (m + 1) / 2 := by
      rw [laurentDegree_le_iff_gt_zero]
      intro k hk
      simp only [e, laurentCoeff_T_mul, sub_neg_eq_add]
      by_cases hneg : k + ((m / 2 : ℕ) : ℤ) < 0
      · exact toLaurent_coeff_neg ER _ hneg
      · lift (k + ((m / 2 : ℕ) : ℤ)) to ℕ using (by omega) with j hj
        rw [toLaurent_coeff_ofNat]
        have hj_gt : m < j := by omega
        simp only [ER, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        have hne : j ≠ r := by omega
        simp only [hne, ↓reduceIte]
    refine ⟨α, e, hα_pos, he_deg, hfac_p, ?_⟩
    -- Definite parity when p is even!
    intro hpeven
    have hpeven' := (isEvenLaurent_iff_odd_zero p).mp hpeven
    have hm_even : Even m := by
      by_contra hodd
      have hm_odd : Odd (m : ℤ) := by
        rcases Nat.not_even_iff_odd.mp hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
      exact hcm_ne (hpeven' (m : ℤ) hm_odd)
    have hQ_even : Q.comp (-Polynomial.X) = Q := by
      ext k
      rw [coeff_comp_neg_X, hQ_coeff, hQR_coeff]
      by_cases hk : k < 2 * m + 1
      · simp only [hk, ↓reduceIte]
        rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · simp
        · have hodd_km : Odd (((2 * r + 1 : ℕ) : ℤ) - (m : ℤ)) := by
            rcases hm_even with ⟨s, hs⟩; exact ⟨(r : ℤ) - (s : ℤ), by omega⟩
          rw [hpeven' _ hodd_km]; simp
      · simp only [hk, ↓reduceIte]; simp
    have hroots_neg : Q.roots.map Neg.neg = Q.roots := by
      ext r
      rw [Polynomial.count_roots]
      have hcnt : Multiset.count r (Q.roots.map Neg.neg) = Multiset.count (-r) Q.roots := by
        rw [Multiset.count_map]
        have hpred : (fun a : ℂ ↦ r = -a) = (fun a : ℂ ↦ a = -r) := by
          funext a; exact propext ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩
        simp only [hpred, Multiset.count, ← Multiset.countP_eq_card_filter]
        refine Multiset.countP_congr rfl fun a _ ↦ ?_
        simp [eq_comm]
      rw [hcnt, Polynomial.count_roots]
      -- rootMultiplicity (-r) Q = rootMultiplicity r (Q.comp (-X)) = rootMultiplicity r Q
      have hrm : Q.rootMultiplicity (-r) = (Q.comp (-Polynomial.X)).rootMultiplicity r := by
        have h1 := Polynomial.rootMultiplicity_comp_C_mul_X_add_C Q (-1 : ℂ) (0 : ℂ) r
          (isUnit_iff_ne_zero.mpr (by norm_num : (-1 : ℂ) ≠ 0))
        simpa using h1.symm
      rw [hrm, hQ_even]
    have hD_neg : D.map Neg.neg = D := by
      have h1 : D = (Q.roots.map Neg.neg).filter (fun r ↦ ‖r‖ < 1) := by rw [hroots_neg]
      conv_rhs => rw [h1, Multiset.filter_map]
      congr 1
      refine Multiset.filter_congr fun r _ ↦ ?_
      dsimp only [Function.comp_apply]; simp
    have hE_even : E.comp (-Polynomial.X) = E := by
      simp only [E, Polynomial.multiset_prod_comp, Multiset.map_map]
      have hstep : D.map ((fun f : Polynomial ℂ ↦ f.comp (-Polynomial.X)) ∘
          fun r ↦ Polynomial.X - Polynomial.C r) =
          D.map (fun r ↦ Polynomial.C (-1 : ℂ) * (Polynomial.X - Polynomial.C (-r))) := by
        refine Multiset.map_congr rfl fun r _ ↦ ?_
        simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]; ring
      rw [hstep]
      have hmul_prod : ∀ s : Multiset ℂ,
          (s.map (fun r ↦ Polynomial.C (-1 : ℂ) * (Polynomial.X - Polynomial.C (-r)))).prod =
          Polynomial.C ((-1 : ℂ) ^ s.card) *
            ((s.map Neg.neg).map (fun r ↦ Polynomial.X - Polynomial.C r)).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ',
            map_mul]
          ring
      rw [hmul_prod D, hD_card, Even.neg_one_pow hm_even, map_one, one_mul, hD_neg]
    have hER_even_coeff : ∀ j : ℕ, Odd j → ER.coeff j = 0 := by
      intro j hj
      have hc := congrArg (fun f : Polynomial ℂ ↦ f.coeff j) hE_even
      rw [coeff_comp_neg_X, Odd.neg_one_pow hj] at hc
      have hE0 : E.coeff j = 0 := by
        have h2 : (2 : ℂ) * E.coeff j = 0 := by linear_combination -hc
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hmap_j := congrArg (fun f : Polynomial ℂ ↦ f.coeff j) hER_map
      rw [Polynomial.coeff_map, hE0] at hmap_j
      exact Complex.ofReal_eq_zero.mp hmap_j
    constructor
    · intro hhalf_ev
      rw [isEvenLaurent_iff_odd_zero]; intro k hk_odd
      simp only [e, laurentCoeff_T_mul, sub_neg_eq_add]
      by_cases hneg : k + ((m / 2 : ℕ) : ℤ) < 0
      · exact toLaurent_coeff_neg ER _ hneg
      · lift (k + ((m / 2 : ℕ) : ℤ)) to ℕ using (by omega) with j hj
        rw [toLaurent_coeff_ofNat]
        refine hER_even_coeff j ?_
        rcases hhalf_ev with ⟨a, ha⟩; rcases hk_odd with ⟨b, hb⟩
        exact ⟨(a + b).toNat, by omega⟩
    · intro hhalf_odd
      rw [isOddLaurent_iff_even_zero]; intro k hk_ev
      simp only [e, laurentCoeff_T_mul, sub_neg_eq_add]
      by_cases hneg : k + ((m / 2 : ℕ) : ℤ) < 0
      · exact toLaurent_coeff_neg ER _ hneg
      · lift (k + ((m / 2 : ℕ) : ℤ)) to ℕ using (by omega) with j hj
        rw [toLaurent_coeff_ofNat]
        refine hER_even_coeff j ?_
        rcases hhalf_odd with ⟨a, ha⟩; rcases hk_ev with ⟨b, hb⟩
        exact ⟨(a + b).toNat, by omega⟩

/-- Extract the real-coefficient real-part Laurent polynomial `∑ (P_k).re T^k`. -/
noncomputable def laurentRePart (P : LaurentPolynomial ℂ) : LaurentPolynomial ℝ :=
  ∑ k ∈ P.coeff.support, C (P.coeff k).re * T k

/-- Extract the real-coefficient imaginary-part Laurent polynomial `∑ (P_k).im T^k`. -/
noncomputable def laurentImPart (P : LaurentPolynomial ℂ) : LaurentPolynomial ℝ :=
  ∑ k ∈ P.coeff.support, C (P.coeff k).im * T k

private lemma laurentRePart_coeff (P : LaurentPolynomial ℂ) (k : ℤ) :
    (laurentRePart P).coeff k = (P.coeff k).re := by
  simp only [laurentRePart, coeff_finset_sum]
  have hterm : ∀ j ∈ P.coeff.support,
      (C (P.coeff j).re * T j).coeff k = if j = k then (P.coeff j).re else 0 := by
    intro j _; simp [coeff_C_mul_T_eq, eq_comm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ P.coeff.support
  · simp [hk]
  · simp [hk, Finsupp.notMem_support_iff.mp hk]

private lemma laurentImPart_coeff (P : LaurentPolynomial ℂ) (k : ℤ) :
    (laurentImPart P).coeff k = (P.coeff k).im := by
  simp only [laurentImPart, coeff_finset_sum]
  have hterm : ∀ j ∈ P.coeff.support,
      (C (P.coeff j).im * T j).coeff k = if j = k then (P.coeff j).im else 0 := by
    intro j _; simp [coeff_C_mul_T_eq, eq_comm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ P.coeff.support
  · simp [hk]
  · simp [hk, Finsupp.notMem_support_iff.mp hk]

private lemma laurent_eq_re_add_I_im (P : LaurentPolynomial ℂ) :
    P = mapRealToComplexLaurent (laurentRePart P) +
      C Complex.I * mapRealToComplexLaurent (laurentImPart P) := by
  ext k
  simp only [laurentCoeff_add, laurentCoeff_C_mul,
    mapRealToComplexLaurent_coeff, laurentRePart_coeff, laurentImPart_coeff]
  have := Complex.re_add_im (P.coeff k)
  linear_combination -this

private lemma isRealValuedOnCircle_coeff_symm {P : LaurentPolynomial ℂ}
    (hP : IsRealValuedOnCircle P) (k : ℤ) :
    starRingEnd ℂ (P.coeff k) = P.coeff (-k) := by
  let Q : LaurentPolynomial ℂ :=
    mapRealToComplexLaurent (laurentRePart P) -
      C Complex.I * mapRealToComplexLaurent (laurentImPart P)
  have hQ_eval : ∀ w : Circle, laurentEvalCircle (LaurentPolynomial.invert Q - P) w = 0 := by
    intro w
    rw [laurentEvalCircle_sub, laurentEvalCircle_invert]
    have hconj : starRingEnd ℂ (laurentEvalCircle P w) = laurentEvalCircle Q w⁻¹ := by
      conv_lhs => rw [laurent_eq_re_add_I_im P]
      simp only [Q, laurentEvalCircle_add, laurentEvalCircle_sub, laurentEvalCircle_mul,
        laurentEvalCircle_C, laurentEvalCircle_mapReal, map_add, map_mul,
        Complex.conj_I, conj_realLaurentEvalCircle]
      ring
    have hreal : starRingEnd ℂ (laurentEvalCircle P w) = laurentEvalCircle P w :=
      Complex.conj_eq_iff_im.mpr (hP w)
    rw [← hconj, hreal, sub_self]
  have hQP : LaurentPolynomial.invert Q = P :=
    sub_eq_zero.mp ((laurentEvalCircle_eq_zero_iff _).mp hQ_eval)
  have hc := congrArg (fun f : LaurentPolynomial ℂ ↦ f.coeff (-k)) hQP
  rw [LaurentPolynomial.invert_apply, neg_neg] at hc
  simp only [Q, laurentCoeff_sub, laurentCoeff_C_mul,
    mapRealToComplexLaurent_coeff, laurentRePart_coeff, laurentImPart_coeff] at hc
  rw [← hc]
  have := congrArg (starRingEnd ℂ) (Complex.re_add_im (P.coeff k))
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I] at this
  linear_combination -this

private lemma laurentRePart_invert_of_realValued {P : LaurentPolynomial ℂ}
    (hP : IsRealValuedOnCircle P) :
    LaurentPolynomial.invert (laurentRePart P) = laurentRePart P := by
  ext k
  rw [LaurentPolynomial.invert_apply, laurentRePart_coeff, laurentRePart_coeff,
    ← isRealValuedOnCircle_coeff_symm hP k, Complex.conj_re]

private lemma laurentImPart_invert_of_realValued {P : LaurentPolynomial ℂ}
    (hP : IsRealValuedOnCircle P) :
    LaurentPolynomial.invert (laurentImPart P) = -laurentImPart P := by
  ext k
  rw [LaurentPolynomial.invert_apply, laurentCoeff_neg, laurentImPart_coeff,
    laurentImPart_coeff, ← isRealValuedOnCircle_coeff_symm hP k, Complex.conj_im]

private lemma laurentDegree_rePart_le (P : LaurentPolynomial ℂ) :
    laurentDegree (laurentRePart P) ≤ laurentDegree P := by
  rw [laurentDegree_le_iff_gt_zero]; intro k hk
  rw [laurentRePart_coeff, (laurentDegree_le_iff_gt_zero P _).mp le_rfl k hk, Complex.zero_re]

private lemma laurentDegree_imPart_le (P : LaurentPolynomial ℂ) :
    laurentDegree (laurentImPart P) ≤ laurentDegree P := by
  rw [laurentDegree_le_iff_gt_zero]; intro k hk
  rw [laurentImPart_coeff, (laurentDegree_le_iff_gt_zero P _).mp le_rfl k hk, Complex.zero_im]

/-- **Theorem 10, Repair A (Scalar-`w` completion, matching proof `main.tex:710-731`)**:
Given `a, d : ℂ[T;T⁻¹]` real-valued on `Circle` such that `a² + d²` is reciprocal, has real
coefficients, and satisfies `(a² + d²)(w) < 1` on `Circle`, there exist `b, c : ℂ[T;T⁻¹]`
real-valued on `Circle` of degree `≤ max (laurentDegree a) (laurentDegree d)` such that
`a(w) I + b(w) iX + c(w) iY + d(w) iZ ∈ SU(2)` for every `w : Circle`. -/
theorem haah_completion_scalar (a d : LaurentPolynomial ℂ)
    (ha_real : IsRealValuedOnCircle a) (hd_real : IsRealValuedOnCircle d)
    (hrec : IsReciprocal (a ^ 2 + d ^ 2))
    (hreal_coeff : HasRealCoeffs (a ^ 2 + d ^ 2))
    (hstrict : ∀ w : Circle, (laurentEvalCircle (a ^ 2 + d ^ 2) w).re < 1) :
    ∃ b c : LaurentPolynomial ℂ,
      IsRealValuedOnCircle b ∧
      IsRealValuedOnCircle c ∧
      laurentDegree b ≤ max (laurentDegree a) (laurentDegree d) ∧
      laurentDegree c ≤ max (laurentDegree a) (laurentDegree d) ∧
      ∀ w : Circle,
        laurentEvalCircle a w • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          laurentEvalCircle b w • pauliIX +
          laurentEvalCircle c w • pauliIY +
          laurentEvalCircle d w • pauliIZ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  let p : LaurentPolynomial ℝ := 1 - laurentRePart (a ^ 2 + d ^ 2)
  have hp_map : mapRealToComplexLaurent p = 1 - (a ^ 2 + d ^ 2) := by
    ext k
    simp only [p, map_sub, map_one, laurentCoeff_sub, mapRealToComplexLaurent_coeff,
      laurentRePart_coeff]
    congr 1
    exact Complex.ext rfl (by simpa using (hreal_coeff k).symm)
  have hp_rec : IsReciprocal p := by
    ext k
    rw [LaurentPolynomial.invert_apply, laurentCoeff_sub, laurentCoeff_sub,
      laurentRePart_coeff, laurentRePart_coeff, isReciprocal_coeff hrec]
    have h1 : (1 : LaurentPolynomial ℝ).coeff (-k) = (1 : LaurentPolynomial ℝ).coeff k := by
      rw [show (1 : LaurentPolynomial ℝ) = C 1 from (map_one C).symm, laurentCoeff_C,
        laurentCoeff_C]
      simp only [neg_eq_zero]
    rw [h1]
  have hp_pos : ∀ w : Circle, 0 < (realLaurentEvalCircle p w).re := by
    intro w
    rw [← laurentEvalCircle_mapReal, hp_map, laurentEvalCircle_sub, laurentEvalCircle_one,
      Complex.sub_re, Complex.one_re]
    linarith [hstrict w]
  have hp_deg : laurentDegree p ≤ 2 * max (laurentDegree a) (laurentDegree d) := by
    have hsq : laurentDegree (a ^ 2 + d ^ 2) ≤ 2 * max (laurentDegree a) (laurentDegree d) := by
      have ha2 : laurentDegree (a ^ 2) ≤ 2 * laurentDegree a := by
        rw [sq]; exact le_trans (laurentDegree_mul_le a a) (by omega)
      have hd2 : laurentDegree (d ^ 2) ≤ 2 * laurentDegree d := by
        rw [sq]; exact le_trans (laurentDegree_mul_le d d) (by omega)
      exact le_trans (laurentDegree_add_le _ _) (max_le (by omega) (by omega))
    exact le_trans (laurentDegree_sub_le _ _)
      (max_le (by rw [show (1 : LaurentPolynomial ℝ) = C 1 from (map_one C).symm, laurentDegree_C]
                  exact Nat.zero_le _)
        (le_trans (laurentDegree_rePart_le _) hsq))
  rcases fejer_riesz_real_laurent p hp_rec hp_pos with ⟨α, e, hα_pos, he_deg, hfac, _⟩
  let eC : LaurentPolynomial ℂ := mapRealToComplexLaurent e
  let sα : ℂ := ((Real.sqrt α : ℝ) : ℂ)
  let b : LaurentPolynomial ℂ := C (sα / 2) * (eC + LaurentPolynomial.invert eC)
  let c : LaurentPolynomial ℂ := C (sα / (2 * Complex.I)) * (eC - LaurentPolynomial.invert eC)
  have he_deg_le : laurentDegree e ≤ max (laurentDegree a) (laurentDegree d) := by omega
  have heC_deg : laurentDegree eC ≤ max (laurentDegree a) (laurentDegree d) := by
    rw [laurentDegree_le_iff_gt_zero]; intro k hk
    rw [mapRealToComplexLaurent_coeff, (laurentDegree_le_iff_gt_zero e _).mp he_deg_le k hk,
      Complex.ofReal_zero]
  have hb_deg : laurentDegree b ≤ max (laurentDegree a) (laurentDegree d) :=
    le_trans (laurentDegree_C_mul_le _ _) (le_trans (laurentDegree_add_le _ _)
      (max_le heC_deg (by rwa [laurentDegree_invert])))
  have hc_deg : laurentDegree c ≤ max (laurentDegree a) (laurentDegree d) :=
    le_trans (laurentDegree_C_mul_le _ _) (le_trans (laurentDegree_sub_le _ _)
      (max_le heC_deg (by rwa [laurentDegree_invert])))
  have hb_real : IsRealValuedOnCircle b := by
    intro w
    rw [← Complex.conj_eq_iff_im]
    simp only [b, eC, laurentEvalCircle_mul, laurentEvalCircle_add, laurentEvalCircle_C,
      laurentEvalCircle_invert, laurentEvalCircle_mapReal, sα, map_mul, map_add,
      map_div₀, Complex.conj_ofReal, map_ofNat, conj_realLaurentEvalCircle, inv_inv]
    ring
  have hc_real : IsRealValuedOnCircle c := by
    intro w
    rw [← Complex.conj_eq_iff_im]
    simp only [c, eC, laurentEvalCircle_mul, laurentEvalCircle_sub, laurentEvalCircle_C,
      laurentEvalCircle_invert, laurentEvalCircle_mapReal, sα, map_mul, map_sub,
      map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat, conj_realLaurentEvalCircle,
      inv_inv]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]; ring
  refine ⟨b, c, hb_real, hc_real, hb_deg, hc_deg, ?_⟩
  intro w
  have hsum_sq : laurentEvalCircle a w ^ 2 + laurentEvalCircle b w ^ 2 +
      laurentEvalCircle c w ^ 2 + laurentEvalCircle d w ^ 2 = 1 := by
    have hfac_w : (α : ℂ) * realLaurentEvalCircle e w * realLaurentEvalCircle e w⁻¹ =
        1 - (laurentEvalCircle a w ^ 2 + laurentEvalCircle d w ^ 2) := by
      have h := congrArg (fun q : LaurentPolynomial ℝ ↦ realLaurentEvalCircle q w) hfac
      rw [realLaurentEvalCircle_mul, realLaurentEvalCircle_mul, realLaurentEvalCircle_C,
        realLaurentEvalCircle_invert, ← laurentEvalCircle_mapReal p w, hp_map,
        laurentEvalCircle_sub, laurentEvalCircle_one, laurentEvalCircle_add,
        laurentEvalCircle_pow, laurentEvalCircle_pow] at h
      exact h
    have hsα_sq : sα ^ 2 = (α : ℂ) := by
      simp only [sα]; exact_mod_cast Real.sq_sqrt hα_pos.le
    have hbc_sq : laurentEvalCircle b w ^ 2 + laurentEvalCircle c w ^ 2 =
        (α : ℂ) * realLaurentEvalCircle e w * realLaurentEvalCircle e w⁻¹ := by
      simp only [b, c, eC, laurentEvalCircle_mul, laurentEvalCircle_add, laurentEvalCircle_sub,
        laurentEvalCircle_C, laurentEvalCircle_invert, laurentEvalCircle_mapReal]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      rw [Complex.I_sq, hsα_sq]; ring
    linear_combination hbc_sq + hfac_w
  have hconj_a : starRingEnd ℂ (laurentEvalCircle a w) = laurentEvalCircle a w :=
    Complex.conj_eq_iff_im.mpr (ha_real w)
  have hconj_b : starRingEnd ℂ (laurentEvalCircle b w) = laurentEvalCircle b w :=
    Complex.conj_eq_iff_im.mpr (hb_real w)
  have hconj_c : starRingEnd ℂ (laurentEvalCircle c w) = laurentEvalCircle c w :=
    Complex.conj_eq_iff_im.mpr (hc_real w)
  have hconj_d : starRingEnd ℂ (laurentEvalCircle d w) = laurentEvalCircle d w :=
    Complex.conj_eq_iff_im.mpr (hd_real w)
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    simp only [pauliIX_apply, pauliIY_apply, pauliIZ_apply, Matrix.mul_apply, Matrix.star_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two,
      smul_eq_mul, RCLike.star_def, map_add, map_mul,
      hconj_a, hconj_b, hconj_c, hconj_d]
    fin_cases i <;> fin_cases j <;> simp <;>
      ring_nf <;> simp [Complex.I_sq] <;> linear_combination hsum_sq
  · rw [Matrix.det_fin_two]
    simp only [pauliIX_apply, pauliIY_apply, pauliIZ_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, Fin.isValue, ↓reduceIte, mul_one, mul_zero, add_zero,
      Fin.zero_ne_one, zero_add, (show (1 : Fin 2) ≠ 0 by decide)]
    ring_nf; simp [Complex.I_sq]; linear_combination hsum_sq

/-- Convert any scalar-`w` `SU(2)` tuple `(a, b, c, d)` of real-valued-on-`Circle` complex Laurent
polynomials into an identical `HaahElem` in the Haah algebra `H`. -/
noncomputable def scalarTupleToHaahElem (a b c d : LaurentPolynomial ℂ) : HaahElem :=
  ⟨laurentRePart a - laurentImPart d,
   laurentRePart b + laurentImPart c,
   laurentRePart c - laurentImPart b,
   laurentRePart d + laurentImPart a⟩

theorem scalarTupleToHaahElem_eval {a b c d : LaurentPolynomial ℂ}
    (ha : IsRealValuedOnCircle a) (hb : IsRealValuedOnCircle b)
    (hc : IsRealValuedOnCircle c) (hd : IsRealValuedOnCircle d) (w : Circle) :
    (scalarTupleToHaahElem a b c d).eval w =
      laurentEvalCircle a w • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        laurentEvalCircle b w • pauliIX +
        laurentEvalCircle c w • pauliIY +
        laurentEvalCircle d w • pauliIZ := by
  have hre : ∀ g : LaurentPolynomial ℂ, IsRealValuedOnCircle g →
      realLaurentEvalCircle (laurentRePart g) w⁻¹ = realLaurentEvalCircle (laurentRePart g) w := by
    intro g hg
    rw [← realLaurentEvalCircle_invert, laurentRePart_invert_of_realValued hg]
  have him : ∀ g : LaurentPolynomial ℂ, IsRealValuedOnCircle g →
      realLaurentEvalCircle (laurentImPart g) w⁻¹ = -realLaurentEvalCircle (laurentImPart g) w := by
    intro g hg
    rw [← realLaurentEvalCircle_invert, laurentImPart_invert_of_realValued hg,
      show -laurentImPart g = 0 - laurentImPart g from (zero_sub _).symm,
      realLaurentEvalCircle_sub, realLaurentEvalCircle_zero, zero_sub]
  have hsplit : ∀ g : LaurentPolynomial ℂ,
      laurentEvalCircle g w =
        realLaurentEvalCircle (laurentRePart g) w +
          Complex.I * realLaurentEvalCircle (laurentImPart g) w := by
    intro g
    conv_lhs => rw [laurent_eq_re_add_I_im g]
    simp only [laurentEvalCircle_add, laurentEvalCircle_mul, laurentEvalCircle_C,
      laurentEvalCircle_mapReal]
  rw [haahElem_eval_entries]
  ext i j
  simp only [scalarTupleToHaahElem, pauliIX_apply, pauliIY_apply, pauliIZ_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
    realLaurentEvalCircle_add, realLaurentEvalCircle_sub,
    hre a ha, hre b hb, hre c hc, hre d hd, him a ha, him b hb, him c hc, him d hd,
    hsplit a, hsplit b, hsplit c, hsplit d]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **Theorem 10, Repair B (Haah-algebra `H` completion)**:
Under the exact hypotheses of Theorem 10, there exists a unitary `HaahElem` `u` in the Haah
algebra `H` with `u.degree ≤ max (laurentDegree a) (laurentDegree d)`, `u.eval w ∈ SU(2)`, and
top-left entry `(u.eval w) 0 0 = a(w) + i d(w)` for all `w : Circle`. -/
theorem haah_completion_haah_algebra (a d : LaurentPolynomial ℂ)
    (ha_real : IsRealValuedOnCircle a) (hd_real : IsRealValuedOnCircle d)
    (hrec : IsReciprocal (a ^ 2 + d ^ 2))
    (hreal_coeff : HasRealCoeffs (a ^ 2 + d ^ 2))
    (hstrict : ∀ w : Circle, (laurentEvalCircle (a ^ 2 + d ^ 2) w).re < 1) :
    ∃ u : HaahElem,
      u.degree ≤ max (laurentDegree a) (laurentDegree d) ∧
      u.IsUnitaryOnCircle ∧
      ∀ w : Circle, (u.eval w) 0 0 = laurentEvalCircle a w + Complex.I * laurentEvalCircle d w := by
  rcases haah_completion_scalar a d ha_real hd_real hrec hreal_coeff hstrict with
    ⟨b, c, hb_real, hc_real, hb_deg, hc_deg, hSU⟩
  let u : HaahElem := scalarTupleToHaahElem a b c d
  set N := max (laurentDegree a) (laurentDegree d)
  have haN : laurentDegree a ≤ N := le_max_left _ _
  have hdN : laurentDegree d ≤ N := le_max_right _ _
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [haahElem_degree_eq]
    dsimp only [u, scalarTupleToHaahElem]
    simp only [max_le_iff]
    exact ⟨⟨le_trans (laurentDegree_sub_le _ _)
              (max_le (le_trans (laurentDegree_rePart_le _) haN)
                (le_trans (laurentDegree_imPart_le _) hdN)),
            le_trans (laurentDegree_add_le _ _)
              (max_le (le_trans (laurentDegree_rePart_le _) hb_deg)
                (le_trans (laurentDegree_imPart_le _) hc_deg))⟩,
           ⟨le_trans (laurentDegree_sub_le _ _)
              (max_le (le_trans (laurentDegree_rePart_le _) hc_deg)
                (le_trans (laurentDegree_imPart_le _) hb_deg)),
            le_trans (laurentDegree_add_le _ _)
              (max_le (le_trans (laurentDegree_rePart_le _) hdN)
                (le_trans (laurentDegree_imPart_le _) haN))⟩⟩
  · intro w
    rw [scalarTupleToHaahElem_eval ha_real hb_real hc_real hd_real w]
    exact Matrix.specialUnitaryGroup_le_unitaryGroup (hSU w)
  · intro w
    rw [scalarTupleToHaahElem_eval ha_real hb_real hc_real hd_real w]
    simp [pauliIX_apply, pauliIY_apply, pauliIZ_apply, mul_comm]

/-- **Definite-parity Haah completion (combining Theorem 10 with Theorem 9's parity condition)**:
If `a` and `d` are both even (resp. both odd) and satisfy Theorem 10's hypotheses, then the
completed `HaahElem` `u` also satisfies `u.HasDefiniteParity`, with
`u.degree ≤ max (laurentDegree a) (laurentDegree d)` in the even case and
`u.degree ≤ max (max (laurentDegree a) (laurentDegree d)) 1` in the odd case. -/
theorem haah_completion_definite_parity (a d : LaurentPolynomial ℂ)
    (ha_real : IsRealValuedOnCircle a) (hd_real : IsRealValuedOnCircle d)
    (hrec : IsReciprocal (a ^ 2 + d ^ 2))
    (hreal_coeff : HasRealCoeffs (a ^ 2 + d ^ 2))
    (hstrict : ∀ w : Circle, (laurentEvalCircle (a ^ 2 + d ^ 2) w).re < 1)
    (hpar : (IsEvenLaurent a ∧ IsEvenLaurent d) ∨ (IsOddLaurent a ∧ IsOddLaurent d)) :
    ∃ u : HaahElem,
      u.degree ≤ max (max (laurentDegree a) (laurentDegree d)) 1 ∧
      u.IsUnitaryOnCircle ∧
      u.HasDefiniteParity ∧
      ∀ w : Circle, (u.eval w) 0 0 = laurentEvalCircle a w + Complex.I * laurentEvalCircle d w := by
  let p : LaurentPolynomial ℝ := 1 - laurentRePart (a ^ 2 + d ^ 2)
  have hp_map : mapRealToComplexLaurent p = 1 - (a ^ 2 + d ^ 2) := by
    ext k
    simp only [p, map_sub, map_one, laurentCoeff_sub, mapRealToComplexLaurent_coeff,
      laurentRePart_coeff]
    congr 1; exact Complex.ext rfl (by simpa using (hreal_coeff k).symm)
  have hp_rec : IsReciprocal p := by
    ext k
    rw [LaurentPolynomial.invert_apply, laurentCoeff_sub, laurentCoeff_sub,
      laurentRePart_coeff, laurentRePart_coeff, isReciprocal_coeff hrec]
    have h1 : (1 : LaurentPolynomial ℝ).coeff (-k) = (1 : LaurentPolynomial ℝ).coeff k := by
      rw [show (1 : LaurentPolynomial ℝ) = C 1 from (map_one C).symm, laurentCoeff_C,
        laurentCoeff_C]
      simp only [neg_eq_zero]
    rw [h1]
  have hp_pos : ∀ w : Circle, 0 < (realLaurentEvalCircle p w).re := by
    intro w
    rw [← laurentEvalCircle_mapReal, hp_map, laurentEvalCircle_sub, laurentEvalCircle_one,
      Complex.sub_re, Complex.one_re]
    linarith [hstrict w]
  have hp_even : IsEvenLaurent p := by
    have hsq_even : IsEvenLaurent (a ^ 2 + d ^ 2) := by
      rcases hpar with ⟨ha, hd⟩ | ⟨ha, hd⟩
      · rw [sq, sq]
        exact isEvenLaurent_add (isEvenLaurent_mul_even ha ha) (isEvenLaurent_mul_even hd hd)
      · rw [sq, sq]
        exact isEvenLaurent_add (isEvenLaurent_mul_odd ha ha) (isEvenLaurent_mul_odd hd hd)
    have hsq_even' := (isEvenLaurent_iff_odd_zero _).mp hsq_even
    rw [isEvenLaurent_iff_odd_zero]; intro k hk
    simp only [p, laurentCoeff_sub, laurentRePart_coeff]
    have h1 : (1 : LaurentPolynomial ℝ).coeff k = 0 := by
      have hne : k ≠ 0 := by rcases hk with ⟨r, rfl⟩; omega
      rw [show (1 : LaurentPolynomial ℝ) = C 1 from (map_one C).symm, laurentCoeff_C]
      simp only [hne, ↓reduceIte]
    rw [h1, hsq_even' k hk, Complex.zero_re, sub_zero]
  set N := max (laurentDegree a) (laurentDegree d)
  have hp_deg : laurentDegree p ≤ 2 * N := by
    have hsq : laurentDegree (a ^ 2 + d ^ 2) ≤ 2 * N := by
      have ha2 : laurentDegree (a ^ 2) ≤ 2 * laurentDegree a := by
        rw [sq]; exact le_trans (laurentDegree_mul_le a a) (by omega)
      have hd2 : laurentDegree (d ^ 2) ≤ 2 * laurentDegree d := by
        rw [sq]; exact le_trans (laurentDegree_mul_le d d) (by omega)
      exact le_trans (laurentDegree_add_le _ _) (max_le (by omega) (by omega))
    exact le_trans (laurentDegree_sub_le _ _)
      (max_le (by rw [show (1 : LaurentPolynomial ℝ) = C 1 from (map_one C).symm, laurentDegree_C]
                  exact Nat.zero_le _)
        (le_trans (laurentDegree_rePart_le _) hsq))
  rcases fejer_riesz_real_laurent p hp_rec hp_pos with ⟨α, e₀, hα_pos, he₀_deg, hfac₀, hpar₀⟩
  rcases hpar₀ hp_even with ⟨he₀_ev, he₀_odd⟩
  have hexists_e : ∃ e : LaurentPolynomial ℝ,
      laurentDegree e ≤ max N 1 ∧
      C α * e * LaurentPolynomial.invert e = p ∧
      ((IsEvenLaurent a ∧ IsEvenLaurent d ∧ IsEvenLaurent e) ∨
       (IsOddLaurent a ∧ IsOddLaurent d ∧ IsOddLaurent e)) := by
    have hshift : ∀ (e : LaurentPolynomial ℝ),
        C α * (T 1 * e) * LaurentPolynomial.invert (T 1 * e) =
          C α * e * LaurentPolynomial.invert e := by
      intro e
      rw [map_mul, LaurentPolynomial.invert_T]
      have hT : T (1 : ℤ) * T (-1 : ℤ) = (1 : LaurentPolynomial ℝ) := by
        rw [← T_add]; simp
      calc
        C α * (T 1 * e) * (T (-1) * LaurentPolynomial.invert e)
          = (T 1 * T (-1)) * (C α * e * LaurentPolynomial.invert e) := by ring
        _ = C α * e * LaurentPolynomial.invert e := by rw [hT, one_mul]
    have hshift_even_to_odd :
        ∀ e : LaurentPolynomial ℝ, IsEvenLaurent e → IsOddLaurent (T 1 * e) := by
      intro e he
      rw [isOddLaurent_iff_even_zero]; intro k hk
      rw [laurentCoeff_T_mul]
      refine (isEvenLaurent_iff_odd_zero e).mp he (k - 1) ?_
      rcases hk with ⟨r, rfl⟩; exact ⟨r - 1, by omega⟩
    have hshift_odd_to_even :
        ∀ e : LaurentPolynomial ℝ, IsOddLaurent e → IsEvenLaurent (T 1 * e) := by
      intro e ho
      rw [isEvenLaurent_iff_odd_zero]; intro k hk
      rw [laurentCoeff_T_mul]
      refine (isOddLaurent_iff_even_zero e).mp ho (k - 1) ?_
      rcases hk with ⟨r, rfl⟩; exact ⟨r, by omega⟩
    have hm_even : Even (laurentDegree p) := by
      by_contra hodd
      have hp_lt : laurentDegree p ≤ laurentDegree p - 1 := by
        rw [laurentDegree_le_iff_gt_zero]; intro k hk
        by_cases hkeq : k.natAbs = laurentDegree p
        · have hkodd : Odd k := by
            rcases Nat.not_even_iff_odd.mp hodd with ⟨r, hr⟩
            rcases Int.natAbs_eq k with h1 | h1
            · exact ⟨r, by omega⟩
            · exact ⟨-(r : ℤ) - 1, by omega⟩
          exact (isEvenLaurent_iff_odd_zero p).mp hp_even k hkodd
        · exact (laurentDegree_le_iff_gt_zero p _).mp le_rfl k (by omega)
      have hm0 : laurentDegree p = 0 := by omega
      exact hodd (by rw [hm0]; exact Even.zero)
    have he0_half : laurentDegree e₀ ≤ laurentDegree p / 2 := by
      rcases hm_even with ⟨r, hr⟩; omega
    rcases hpar with ⟨ha_ev, hd_ev⟩ | ⟨ha_odd, hd_odd⟩
    · rcases Nat.even_or_odd (laurentDegree p / 2) with hev | hodd
      · exact ⟨e₀, by omega, hfac₀, Or.inl ⟨ha_ev, hd_ev, he₀_ev hev⟩⟩
      · have hbd : laurentDegree e₀ + 1 ≤ max N 1 := by
          by_cases hlt : laurentDegree p / 2 < N
          · omega
          · have heq : laurentDegree p / 2 = N := by omega
            have hN_odd : Odd N := by rwa [← heq]
            have ha_lt : laurentDegree a ≤ N - 1 := by
              rw [laurentDegree_le_iff_gt_zero]; intro k hk
              by_cases hkn : k.natAbs = N
              · exact (isEvenLaurent_iff_odd_zero a).mp ha_ev k (by
                  rcases hN_odd with ⟨r, hr⟩; rcases Int.natAbs_eq k with h1 | h1
                  · exact ⟨r, by omega⟩
                  · exact ⟨-(r : ℤ) - 1, by omega⟩)
              · exact (laurentDegree_le_iff_gt_zero a N).mp (le_max_left _ _) k (by omega)
            have hd_lt : laurentDegree d ≤ N - 1 := by
              rw [laurentDegree_le_iff_gt_zero]; intro k hk
              by_cases hkn : k.natAbs = N
              · exact (isEvenLaurent_iff_odd_zero d).mp hd_ev k (by
                  rcases hN_odd with ⟨r, hr⟩; rcases Int.natAbs_eq k with h1 | h1
                  · exact ⟨r, by omega⟩
                  · exact ⟨-(r : ℤ) - 1, by omega⟩)
              · exact (laurentDegree_le_iff_gt_zero d N).mp (le_max_right _ _) k (by omega)
            have hN0 : N = 0 := by omega
            rw [hN0] at hN_odd; exact absurd hN_odd (by decide)
        exact ⟨T 1 * e₀, le_trans (laurentDegree_T_mul_le 1 e₀) (by omega),
          (hshift e₀).trans hfac₀, Or.inl ⟨ha_ev, hd_ev, hshift_odd_to_even e₀ (he₀_odd hodd)⟩⟩
    · rcases Nat.even_or_odd (laurentDegree p / 2) with hev | hodd
      · have hbd : laurentDegree e₀ + 1 ≤ max N 1 := by
          by_cases hlt : laurentDegree p / 2 < N
          · omega
          · have heq : laurentDegree p / 2 = N := by omega
            by_cases hN0 : N = 0
            · have : laurentDegree e₀ = 0 := by omega
              omega
            · have hN_ev : Even N := by rwa [← heq]
              have ha_lt : laurentDegree a ≤ N - 1 := by
                rw [laurentDegree_le_iff_gt_zero]; intro k hk
                by_cases hkn : k.natAbs = N
                · exact (isOddLaurent_iff_even_zero a).mp ha_odd k (by
                    rcases hN_ev with ⟨r, hr⟩; rcases Int.natAbs_eq k with h1 | h1
                    · exact ⟨r, by omega⟩
                    · exact ⟨-(r : ℤ), by omega⟩)
                · exact (laurentDegree_le_iff_gt_zero a N).mp (le_max_left _ _) k (by omega)
              have hd_lt : laurentDegree d ≤ N - 1 := by
                rw [laurentDegree_le_iff_gt_zero]; intro k hk
                by_cases hkn : k.natAbs = N
                · exact (isOddLaurent_iff_even_zero d).mp hd_odd k (by
                    rcases hN_ev with ⟨r, hr⟩; rcases Int.natAbs_eq k with h1 | h1
                    · exact ⟨r, by omega⟩
                    · exact ⟨-(r : ℤ), by omega⟩)
                · exact (laurentDegree_le_iff_gt_zero d N).mp (le_max_right _ _) k (by omega)
              omega
        exact ⟨T 1 * e₀, le_trans (laurentDegree_T_mul_le 1 e₀) (by omega),
          (hshift e₀).trans hfac₀, Or.inr ⟨ha_odd, hd_odd, hshift_even_to_odd e₀ (he₀_ev hev)⟩⟩
      · exact ⟨e₀, by omega, hfac₀, Or.inr ⟨ha_odd, hd_odd, he₀_odd hodd⟩⟩
  rcases hexists_e with ⟨e, he_deg, hfac, hpar_e⟩
  let eC : LaurentPolynomial ℂ := mapRealToComplexLaurent e
  let sα : ℂ := ((Real.sqrt α : ℝ) : ℂ)
  let b : LaurentPolynomial ℂ := C (sα / 2) * (eC + LaurentPolynomial.invert eC)
  let c : LaurentPolynomial ℂ := C (sα / (2 * Complex.I)) * (eC - LaurentPolynomial.invert eC)
  have heC_deg : laurentDegree eC ≤ max N 1 := by
    rw [laurentDegree_le_iff_gt_zero]; intro k hk
    rw [mapRealToComplexLaurent_coeff, (laurentDegree_le_iff_gt_zero e _).mp he_deg k hk,
      Complex.ofReal_zero]
  have hb_deg : laurentDegree b ≤ max N 1 :=
    le_trans (laurentDegree_C_mul_le _ _) (le_trans (laurentDegree_add_le _ _)
      (max_le heC_deg (by rwa [laurentDegree_invert])))
  have hc_deg : laurentDegree c ≤ max N 1 :=
    le_trans (laurentDegree_C_mul_le _ _) (le_trans (laurentDegree_sub_le _ _)
      (max_le heC_deg (by rwa [laurentDegree_invert])))
  have hb_real : IsRealValuedOnCircle b := by
    intro w; rw [← Complex.conj_eq_iff_im]
    simp only [b, eC, laurentEvalCircle_mul, laurentEvalCircle_add, laurentEvalCircle_C,
      laurentEvalCircle_invert, laurentEvalCircle_mapReal, sα, map_mul, map_add,
      map_div₀, Complex.conj_ofReal, map_ofNat, conj_realLaurentEvalCircle, inv_inv]
    ring
  have hc_real : IsRealValuedOnCircle c := by
    intro w; rw [← Complex.conj_eq_iff_im]
    simp only [c, eC, laurentEvalCircle_mul, laurentEvalCircle_sub, laurentEvalCircle_C,
      laurentEvalCircle_invert, laurentEvalCircle_mapReal, sα, map_mul, map_sub,
      map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat, conj_realLaurentEvalCircle,
      inv_inv]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]; ring
  let u : HaahElem := scalarTupleToHaahElem a b c d
  have hre_even : ∀ g : LaurentPolynomial ℂ, IsEvenLaurent g → IsEvenLaurent (laurentRePart g) := by
    intro g hg
    rw [isEvenLaurent_iff_odd_zero]; intro k hk
    rw [laurentRePart_coeff, (isEvenLaurent_iff_odd_zero g).mp hg k hk, Complex.zero_re]
  have him_even : ∀ g : LaurentPolynomial ℂ, IsEvenLaurent g → IsEvenLaurent (laurentImPart g) := by
    intro g hg
    rw [isEvenLaurent_iff_odd_zero]; intro k hk
    rw [laurentImPart_coeff, (isEvenLaurent_iff_odd_zero g).mp hg k hk, Complex.zero_im]
  have hre_odd : ∀ g : LaurentPolynomial ℂ, IsOddLaurent g → IsOddLaurent (laurentRePart g) := by
    intro g hg
    rw [isOddLaurent_iff_even_zero]; intro k hk
    rw [laurentRePart_coeff, (isOddLaurent_iff_even_zero g).mp hg k hk, Complex.zero_re]
  have him_odd : ∀ g : LaurentPolynomial ℂ, IsOddLaurent g → IsOddLaurent (laurentImPart g) := by
    intro g hg
    rw [isOddLaurent_iff_even_zero]; intro k hk
    rw [laurentImPart_coeff, (isOddLaurent_iff_even_zero g).mp hg k hk, Complex.zero_im]
  have hC_even : ∀ z : ℂ, IsEvenLaurent (C z) := fun z ↦
    (isEvenLaurent_iff_odd_zero _).mpr fun k hk ↦ by
      have hne : k ≠ 0 := by rcases hk with ⟨r, rfl⟩; omega
      rw [laurentCoeff_C]; simp only [hne, ↓reduceIte]
  have hu_par : u.HasDefiniteParity := by
    rcases hpar_e with ⟨ha_ev, hd_ev, he_ev⟩ | ⟨ha_odd, hd_odd, he_odd⟩
    · have heC_ev : IsEvenLaurent eC :=
        (isEvenLaurent_iff_odd_zero _).mpr fun k hk ↦ by
          rw [mapRealToComplexLaurent_coeff, (isEvenLaurent_iff_odd_zero e).mp he_ev k hk,
            Complex.ofReal_zero]
      have hb_ev : IsEvenLaurent b :=
        isEvenLaurent_mul_even (hC_even _) (isEvenLaurent_add heC_ev (isEvenLaurent_invert heC_ev))
      have hc_ev : IsEvenLaurent c :=
        isEvenLaurent_mul_even (hC_even _) (isEvenLaurent_sub heC_ev (isEvenLaurent_invert heC_ev))
      exact Or.inl ⟨isEvenLaurent_sub (hre_even _ ha_ev) (him_even _ hd_ev),
        isEvenLaurent_add (hre_even _ hb_ev) (him_even _ hc_ev),
        isEvenLaurent_sub (hre_even _ hc_ev) (him_even _ hb_ev),
        isEvenLaurent_add (hre_even _ hd_ev) (him_even _ ha_ev)⟩
    · have heC_odd : IsOddLaurent eC :=
        (isOddLaurent_iff_even_zero _).mpr fun k hk ↦ by
          rw [mapRealToComplexLaurent_coeff, (isOddLaurent_iff_even_zero e).mp he_odd k hk,
            Complex.ofReal_zero]
      have hb_odd : IsOddLaurent b :=
        isOddLaurent_mul_even_odd (hC_even _)
          (isOddLaurent_add heC_odd (isOddLaurent_invert heC_odd))
      have hc_odd : IsOddLaurent c :=
        isOddLaurent_mul_even_odd (hC_even _)
          (isOddLaurent_sub heC_odd (isOddLaurent_invert heC_odd))
      exact Or.inr ⟨isOddLaurent_sub (hre_odd _ ha_odd) (him_odd _ hd_odd),
        isOddLaurent_add (hre_odd _ hb_odd) (him_odd _ hc_odd),
        isOddLaurent_sub (hre_odd _ hc_odd) (him_odd _ hb_odd),
        isOddLaurent_add (hre_odd _ hd_odd) (him_odd _ ha_odd)⟩
  have haM : laurentDegree a ≤ max N 1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hdM : laurentDegree d ≤ max N 1 := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨u, ?_, ?_, hu_par, ?_⟩
  · rw [haahElem_degree_eq]
    dsimp only [u, scalarTupleToHaahElem]
    simp only [max_le_iff]
    exact ⟨⟨le_trans (laurentDegree_sub_le _ _)
              (max_le (le_trans (laurentDegree_rePart_le _) haM)
                (le_trans (laurentDegree_imPart_le _) hdM)),
            le_trans (laurentDegree_add_le _ _)
              (max_le (le_trans (laurentDegree_rePart_le _) hb_deg)
                (le_trans (laurentDegree_imPart_le _) hc_deg))⟩,
           ⟨le_trans (laurentDegree_sub_le _ _)
              (max_le (le_trans (laurentDegree_rePart_le _) hc_deg)
                (le_trans (laurentDegree_imPart_le _) hb_deg)),
            le_trans (laurentDegree_add_le _ _)
              (max_le (le_trans (laurentDegree_rePart_le _) hdM)
                (le_trans (laurentDegree_imPart_le _) haM))⟩⟩
  · intro w
    rw [scalarTupleToHaahElem_eval ha_real hb_real hc_real hd_real w]
    have hsum_sq : laurentEvalCircle a w ^ 2 + laurentEvalCircle b w ^ 2 +
        laurentEvalCircle c w ^ 2 + laurentEvalCircle d w ^ 2 = 1 := by
      have hfac_w : (α : ℂ) * realLaurentEvalCircle e w * realLaurentEvalCircle e w⁻¹ =
          1 - (laurentEvalCircle a w ^ 2 + laurentEvalCircle d w ^ 2) := by
        have h := congrArg (fun q : LaurentPolynomial ℝ ↦ realLaurentEvalCircle q w) hfac
        rw [realLaurentEvalCircle_mul, realLaurentEvalCircle_mul, realLaurentEvalCircle_C,
          realLaurentEvalCircle_invert, ← laurentEvalCircle_mapReal p w, hp_map,
          laurentEvalCircle_sub, laurentEvalCircle_one, laurentEvalCircle_add,
          laurentEvalCircle_pow, laurentEvalCircle_pow] at h
        exact h
      have hsα_sq : sα ^ 2 = (α : ℂ) := by
        simp only [sα]; exact_mod_cast Real.sq_sqrt hα_pos.le
      have hbc_sq : laurentEvalCircle b w ^ 2 + laurentEvalCircle c w ^ 2 =
          (α : ℂ) * realLaurentEvalCircle e w * realLaurentEvalCircle e w⁻¹ := by
        simp only [b, c, eC, laurentEvalCircle_mul, laurentEvalCircle_add, laurentEvalCircle_sub,
          laurentEvalCircle_C, laurentEvalCircle_invert, laurentEvalCircle_mapReal]
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hI]; rw [Complex.I_sq, hsα_sq]; ring
      linear_combination hbc_sq + hfac_w
    have hconj_a : starRingEnd ℂ (laurentEvalCircle a w) = laurentEvalCircle a w :=
      Complex.conj_eq_iff_im.mpr (ha_real w)
    have hconj_b : starRingEnd ℂ (laurentEvalCircle b w) = laurentEvalCircle b w :=
      Complex.conj_eq_iff_im.mpr (hb_real w)
    have hconj_c : starRingEnd ℂ (laurentEvalCircle c w) = laurentEvalCircle c w :=
      Complex.conj_eq_iff_im.mpr (hc_real w)
    have hconj_d : starRingEnd ℂ (laurentEvalCircle d w) = laurentEvalCircle d w :=
      Complex.conj_eq_iff_im.mpr (hd_real w)
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [pauliIX_apply, pauliIY_apply, pauliIZ_apply, Matrix.mul_apply, Matrix.star_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two,
      smul_eq_mul, RCLike.star_def, map_add, map_mul,
      hconj_a, hconj_b, hconj_c, hconj_d]
    fin_cases i <;> fin_cases j <;> simp <;>
      ring_nf <;> simp [Complex.I_sq] <;> linear_combination hsum_sq
  · intro w
    rw [scalarTupleToHaahElem_eval ha_real hb_real hc_real hd_real w]
    simp [pauliIX_apply, pauliIY_apply, pauliIZ_apply, mul_comm]

end

end Papers.arxiv_2303_11077
