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

/-!
# Haah's Product Decomposition Theorem (Appendix A, Theorem 9)

Formalization of **Theorem 9** (`\label{thm:haah-construction}`, `main.tex:623-628`) of
Lorenzo Laneve, *"Quantum Signal Processing, Phase Extraction, and Proportional Sampling"*
(`arXiv:2303.11077`): existence of minimal-length `SU(2)` decompositions in `H` (and `X`-rotation
decompositions in `L`), exact uniqueness of primitive factors and `Q₀`, global-sign `±1`
uniqueness in `L`, and the right-`Z` phase gauge witness in `H`.
-/

open scoped Matrix ComplexOrder
open LaurentPolynomial

namespace Papers.arxiv_2303_11077

public section

/-- Helper: rewriting the degree-2n product sum for `exists_leading_su2_reduction` cleanly. -/
private lemma sum_laurent_product_Icc {n : ℕ}
    (A B : ℤ → Matrix (Fin 2) (Fin 2) ℂ) (w : Circle) :
    (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (w : ℂ) ^ k • A k) *
    (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (w : ℂ) ^ j • B j) =
    ∑ m ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ),
      (w : ℂ) ^ m • (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if m - k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then A k * B (m - k) else 0) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← zpow_add₀ (Circle.coe_ne_zero w)]
  trans ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    ∑ m ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ),
      if m - k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then (w : ℂ) ^ m • (A k * B (m - k)) else 0
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ k + j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      rw [Finset.mem_Icc] at hj
      exact ⟨by omega, by rw [add_sub_cancel_left, Finset.mem_Icc]; omega⟩
    · intro j₁ _ j₂ _ h; omega
    · intro m hm
      rw [Finset.mem_filter] at hm
      exact ⟨m - k, hm.2, by ring⟩
    · intro j _; rw [add_sub_cancel_left]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp

/-- Construct an `SU(2)` matrix whose first column is a nonzero column of `C_n`, choosing an
`X`-rotation whenever `u.InLowAlgebra`. -/
private lemma exists_leading_su2_reduction {u : HaahElem} {n : ℕ}
    (hu : u.IsUnitaryOnCircle) (hdeg : u.degree = n) (hn : 1 ≤ n) :
    ∃ Q : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (u.InLowAlgebra → IsXRotation Q) ∧
      (∀ j : Fin 2, (star (Q : Matrix (Fin 2) (Fin 2) ℂ) * u.coeffMat (n : ℤ)) 1 j = 0) ∧
      (∀ j : Fin 2, (star (Q : Matrix (Fin 2) (Fin 2) ℂ) * u.coeffMat (-(n : ℤ))) 0 j = 0) := by
  set Cn : Matrix (Fin 2) (Fin 2) ℂ := u.coeffMat (n : ℤ)
  set Cmn : Matrix (Fin 2) (Fin 2) ℂ := u.coeffMat (-(n : ℤ))
  rcases haahElem_coeffMat_top_ne_zero hdeg hn with ⟨hCn_ne, hCmn_ne⟩
  -- From u.eval w * star (u.eval w) = 1 and star (u.eval w) * u.eval w = 1, extract top coeffs.
  have hprod_eq_zero : Cn * star Cmn = 0 ∧ star Cmn * Cn = 0 := by
    have hU : ∀ w : Circle, u.eval w * star (u.eval w) = 1 ∧ star (u.eval w) * u.eval w = 1 :=
      fun w ↦ Matrix.mem_unitaryGroup_iff.mp (hu w) |> fun h1 ↦
        ⟨h1, Matrix.mem_unitaryGroup_iff'.mp (hu w)⟩
    have hcoeff_top : ∀ (A B : ℤ → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ w : Circle,
          (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (w : ℂ) ^ k • A k) *
          (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (w : ℂ) ^ k • B k) = 1) →
        A (n : ℤ) * B (n : ℤ) = 0 := by
      intro A B hAB
      let M : ℤ → Matrix (Fin 2) (Fin 2) ℂ := fun m ↦
        (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          if m - k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then A k * B (m - k) else 0) -
        (if m = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0)
      have hM : ∀ w : Circle,
          ∑ m ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ), (w : ℂ) ^ m • M m = 0 := by
        intro w
        simp only [M, smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
        rw [← sum_laurent_product_Icc A B w, hAB w]
        have h0mem : (0 : ℤ) ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ) := by
          rw [Finset.mem_Icc]; omega
        have hterm : ∀ m ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ),
            (w : ℂ) ^ m • (if m = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0) =
            if m = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := by
          intro m _; split_ifs with hm
          · subst hm; simp
          · simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp only [h0mem, ↓reduceIte]
      have htop := matrix_laurent_coeff_eq_zero M hM (k := ((2 * n : ℕ) : ℤ))
        (by rw [Finset.mem_Icc]; omega)
      have hne0 : ((2 * n : ℕ) : ℤ) ≠ 0 := by omega
      simp only [M, hne0, ↓reduceIte, sub_zero] at htop
      have hsingle : ∀ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (if ((2 * n : ℕ) : ℤ) - k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then
            A k * B (((2 * n : ℕ) : ℤ) - k) else 0) =
          if k = (n : ℤ) then A (n : ℤ) * B (n : ℤ) else 0 := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        by_cases hkn : k = (n : ℤ)
        · subst hkn
          have hsub : ((2 * n : ℕ) : ℤ) - (n : ℤ) = (n : ℤ) := by omega
          have hmem_n : (n : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by rw [Finset.mem_Icc]; omega
          rw [hsub]; simp only [hmem_n, ↓reduceIte]
        · have hnot : ((2 * n : ℕ) : ℤ) - k ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
            rw [Finset.mem_Icc]; omega
          simp only [hnot, hkn, ↓reduceIte]
      have hmem_n : (n : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by rw [Finset.mem_Icc]; omega
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq'] at htop
      simpa [hmem_n] using htop
    have hstar : ∀ w : Circle,
        star (u.eval w) = ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (w : ℂ) ^ k • star (u.coeffMat (-k)) := by
      intro w
      rw [haahElem_eval_eq_sum_coeffMat u hdeg.le w, star_sum]
      refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro k hk; exact ⟨-k, by rw [Finset.mem_Icc] at hk ⊢; omega, neg_neg k⟩
      · intro k _
        rw [star_smul, neg_neg, RCLike.star_def, map_zpow₀, ← Circle.coe_inv_eq_conj,
          Circle.coe_inv, inv_zpow, ← zpow_neg]
    constructor
    · exact hcoeff_top (fun k ↦ u.coeffMat k) (fun k ↦ star (u.coeffMat (-k))) fun w ↦ by
        rw [← haahElem_eval_eq_sum_coeffMat u hdeg.le w, ← hstar w]; exact (hU w).1
    · exact hcoeff_top (fun k ↦ star (u.coeffMat (-k))) (fun k ↦ u.coeffMat k) fun w ↦ by
        rw [← haahElem_eval_eq_sum_coeffMat u hdeg.le w, ← hstar w]; exact (hU w).2
  -- det Cn = 0 because Cn * star Cmn = 0 and star Cmn ≠ 0
  have hdet : Cn.det = 0 := by
    by_contra hdet_ne
    have hinv := Matrix.nonsing_inv_mul Cn (isUnit_iff_ne_zero.mpr hdet_ne)
    have h0 : star Cmn = 0 := by
      calc
        star Cmn = (Cn⁻¹ * Cn) * star Cmn := by rw [hinv, one_mul]
        _ = Cn⁻¹ * (Cn * star Cmn) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hprod_eq_zero.1, mul_zero]
    exact hCmn_ne (by simpa using congrArg star h0)
  -- Pick a unit column vector v = (v0, v1) spanning the column space of Cn
  -- (and if u.InLowAlgebra, choose v = (cos θ, i sin θ) with θ : ℝ).
  have hcol : ∃ v0 v1 : ℂ,
      Complex.normSq v0 + Complex.normSq v1 = 1 ∧
      (u.InLowAlgebra → ∃ θ : ℝ, v0 = (Real.cos θ : ℂ) ∧ v1 = (Real.sin θ : ℂ) * Complex.I) ∧
      (∀ j : Fin 2, (-v1) * Cn 0 j + v0 * Cn 1 j = 0) ∧
      (∀ j : Fin 2, starRingEnd ℂ v0 * Cmn 0 j + starRingEnd ℂ v1 * Cmn 1 j = 0) := by
    have hbuild : ∀ (w0 w1 : ℂ), (w0 ≠ 0 ∨ w1 ≠ 0) →
        (∃ c : ℂ, c ≠ 0 ∧ ((w0 = c * Cn 0 0 ∧ w1 = c * Cn 1 0) ∨
          (w0 = c * Cn 0 1 ∧ w1 = c * Cn 1 1))) →
        let r : ℝ := Real.sqrt (Complex.normSq w0 + Complex.normSq w1)
        Complex.normSq (w0 / (r : ℂ)) + Complex.normSq (w1 / (r : ℂ)) = 1 ∧
        (∀ j : Fin 2, (-(w1 / (r : ℂ))) * Cn 0 j + (w0 / (r : ℂ)) * Cn 1 j = 0) ∧
        (∀ j : Fin 2, starRingEnd ℂ (w0 / (r : ℂ)) * Cmn 0 j +
          starRingEnd ℂ (w1 / (r : ℂ)) * Cmn 1 j = 0) := by
      intro w0 w1 hwne ⟨c, hc, hcol_eq⟩ r
      have hr2_pos : 0 < Complex.normSq w0 + Complex.normSq w1 := by
        rcases hwne with h0 | h1
        · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h0) (Complex.normSq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h1)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hnorm : Complex.normSq (w0 / (r : ℂ)) + Complex.normSq (w1 / (r : ℂ)) = 1 := by
        rw [map_div₀, map_div₀, Complex.normSq_ofReal, ← add_div, ← sq, Real.sq_sqrt hr2_pos.le,
          div_self hr2_pos.ne']
      have hdet_eq : Cn 0 0 * Cn 1 1 - Cn 0 1 * Cn 1 0 = 0 := by
        simpa [Matrix.det_fin_two] using hdet
      have hrow1 : ∀ j : Fin 2, (-(w1 / (r : ℂ))) * Cn 0 j + (w0 / (r : ℂ)) * Cn 1 j = 0 := by
        intro j
        rcases hcol_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
          · field_simp [hr_ne]; ring
          · field_simp [hr_ne]; linear_combination c * hdet_eq
        · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
          · field_simp [hr_ne]; linear_combination -c * hdet_eq
          · field_simp [hr_ne]; ring
      have hrow0 : ∀ j : Fin 2, starRingEnd ℂ (w0 / (r : ℂ)) * Cmn 0 j +
          starRingEnd ℂ (w1 / (r : ℂ)) * Cmn 1 j = 0 := by
        intro j
        have hCmn_Cn : ∀ i k : Fin 2, (star Cmn * Cn) i k = 0 := fun i k ↦ by
          rw [hprod_eq_zero.2]; rfl
        have hstar_mul : ∀ k : Fin 2,
            starRingEnd ℂ (Cn 0 k) * Cmn 0 j + starRingEnd ℂ (Cn 1 k) * Cmn 1 j = 0 := by
          intro k
          have hjk := congrArg (starRingEnd ℂ) (hCmn_Cn j k)
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, RCLike.star_def,
            map_add, map_mul, RingHomCompTriple.comp_apply, map_zero] at hjk
          linear_combination hjk
        rcases hcol_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [map_div₀, map_mul, Complex.conj_ofReal]
          have := hstar_mul 0
          field_simp [hr_ne]; linear_combination starRingEnd ℂ c * this
        · simp only [map_div₀, map_mul, Complex.conj_ofReal]
          have := hstar_mul 1
          field_simp [hr_ne]; linear_combination starRingEnd ℂ c * this
      exact ⟨hnorm, hrow1, hrow0⟩
    by_cases hlow : u.InLowAlgebra
    · rcases hlow with ⟨huc, hud⟩
      have hCn00 : Cn 0 0 = (u.a.coeff (n : ℤ) : ℂ) := by
        simp [Cn, HaahElem.coeffMat_entries, hud]
      have hCn01 : Cn 0 1 = Complex.I * (u.b.coeff (n : ℤ) : ℂ) := by
        simp [Cn, HaahElem.coeffMat_entries, huc]
      have hCn10 : Cn 1 0 = Complex.I * (u.b.coeff (-(n : ℤ)) : ℂ) := by
        simp [Cn, HaahElem.coeffMat_entries, huc]
      have hCn11 : Cn 1 1 = (u.a.coeff (-(n : ℤ)) : ℂ) := by
        simp [Cn, HaahElem.coeffMat_entries, hud]
      have hpick : ∃ (x y : ℝ), (x ≠ 0 ∨ y ≠ 0) ∧
          ∃ c : ℂ, c ≠ 0 ∧ (((x : ℂ) = c * Cn 0 0 ∧ (y : ℂ) * Complex.I = c * Cn 1 0) ∨
            ((x : ℂ) = c * Cn 0 1 ∧ (y : ℂ) * Complex.I = c * Cn 1 1)) := by
        by_cases hc0 : Cn 0 0 ≠ 0 ∨ Cn 1 0 ≠ 0
        · refine ⟨u.a.coeff (n : ℤ), u.b.coeff (-(n : ℤ)), ?_, 1, one_ne_zero, Or.inl ⟨?_, ?_⟩⟩
          · rcases hc0 with h | h
            · left; intro hx; exact h (by simp [hCn00, hx])
            · right; intro hy; exact h (by simp [hCn10, hy])
          · simp [hCn00]
          · simp [hCn10, mul_comm]
        · push Not at hc0
          have hc1 : Cn 0 1 ≠ 0 ∨ Cn 1 1 ≠ 0 := by
            by_contra h1; push Not at h1
            exact hCn_ne (by
              ext i j
              change Cn i j = 0
              fin_cases i <;> fin_cases j <;> simp [hc0.1, hc0.2, h1.1, h1.2])
          refine ⟨u.b.coeff (n : ℤ), -u.a.coeff (-(n : ℤ)), ?_, -Complex.I,
            neg_ne_zero.mpr Complex.I_ne_zero, Or.inr ⟨?_, ?_⟩⟩
          · rcases hc1 with h | h
            · left; intro hx; exact h (by simp [hCn01, hx])
            · right; intro hy; exact h (by simp [hCn11, neg_eq_zero.mp hy])
          · simp [hCn01]; ring_nf; simp [Complex.I_sq]
          · simp [hCn11]; ring
      rcases hpick with ⟨x, y, hxy, c, hc, hceq⟩
      set w0 : ℂ := (x : ℂ)
      set w1 : ℂ := (y : ℂ) * Complex.I
      have hwne : w0 ≠ 0 ∨ w1 ≠ 0 := by
        rcases hxy with hx | hy
        · left; exact Complex.ofReal_ne_zero.mpr hx
        · right; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero
      set r : ℝ := Real.sqrt (Complex.normSq w0 + Complex.normSq w1)
      have hr2_pos : 0 < Complex.normSq w0 + Complex.normSq w1 := by
        rcases hwne with h0 | h1
        · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h0) (Complex.normSq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h1)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
      rcases hbuild w0 w1 hwne ⟨c, hc, hceq⟩ with ⟨hnorm, hrow1, hrow0⟩
      refine ⟨w0 / (r : ℂ), w1 / (r : ℂ), hnorm, ?_, hrow1, hrow0⟩
      intro _
      let z : ℂ := ((x / r : ℝ) : ℂ) + ((y / r : ℝ) : ℂ) * Complex.I
      have hz_norm : ‖z‖ = 1 := by
        have hns : Complex.normSq z = 1 := by
          rw [Complex.normSq_apply]
          simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
            Complex.mul_im, zero_add]
          have hnw0 : Complex.normSq w0 = x ^ 2 := by simp [w0, Complex.normSq_ofReal, sq]
          have hnw1 : Complex.normSq w1 = y ^ 2 := by
            simp [w1, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, sq]
          have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := by
            rw [Real.sq_sqrt hr2_pos.le, hnw0, hnw1]
          field_simp [hr_pos.ne']
          linarith
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        have : z.re * z.re + z.im * z.im = 1 := by simpa [Complex.normSq_apply] using hns
        rw [show z.re ^ 2 + z.im ^ 2 = z.re * z.re + z.im * z.im by ring, this, Real.sqrt_one]
      refine ⟨Complex.arg z, ?_, ?_⟩
      · have hzne : z ≠ 0 := by intro hz0; rw [hz0, norm_zero] at hz_norm; norm_num at hz_norm
        have hcos := Complex.cos_arg hzne
        rw [hz_norm, div_one] at hcos
        have hzre : z.re = x / r := by simp [z]
        rw [hcos, hzre]; simp [w0]
      · have hsin := Complex.sin_arg z
        rw [hz_norm, div_one] at hsin
        have hzim : z.im = y / r := by simp [z]
        rw [hsin, hzim]; simp [w1, div_mul_eq_mul_div]
    · by_cases hc0 : Cn 0 0 ≠ 0 ∨ Cn 1 0 ≠ 0
      · rcases hbuild (Cn 0 0) (Cn 1 0) hc0 ⟨1, one_ne_zero, Or.inl ⟨by simp, by simp⟩⟩ with
          ⟨hnorm, hrow1, hrow0⟩
        exact ⟨_, _, hnorm, fun h ↦ absurd h hlow, hrow1, hrow0⟩
      · push Not at hc0
        have hc1 : Cn 0 1 ≠ 0 ∨ Cn 1 1 ≠ 0 := by
          by_contra h1; push Not at h1
          exact hCn_ne (by
            ext i j
            change Cn i j = 0
            fin_cases i <;> fin_cases j <;> simp [hc0.1, hc0.2, h1.1, h1.2])
        rcases hbuild (Cn 0 1) (Cn 1 1) hc1 ⟨1, one_ne_zero, Or.inr ⟨by simp, by simp⟩⟩ with
          ⟨hnorm, hrow1, hrow0⟩
        exact ⟨_, _, hnorm, fun h ↦ absurd h hlow, hrow1, hrow0⟩
  rcases hcol with ⟨v0, v1, hnorm, hlow_rot, hrow1, hrow0⟩
  let Qmat : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![v0, -starRingEnd ℂ v1], ![v1, starRingEnd ℂ v0]]
  have hQmem : Qmat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    have hsum : v0 * starRingEnd ℂ v0 + v1 * starRingEnd ℂ v1 = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj]
      exact_mod_cast hnorm
    constructor
    · ext i j
      simp only [Qmat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.one_apply, RCLike.star_def]
      fin_cases i <;> fin_cases j
      · simp; linear_combination hsum
      · simp; ring
      · simp; ring
      · simp; linear_combination hsum
    · rw [Matrix.det_fin_two]
      simp only [Qmat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hsum
  let Q : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨Qmat, hQmem⟩
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro hlow
    rcases hlow_rot hlow with ⟨θ, rfl, rfl⟩
    refine ⟨θ, ?_⟩
    ext i j
    simp only [Q, Qmat, xRotationMatrix_eq_add, pauliIX_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    fin_cases i <;> fin_cases j <;> simp
  · intro j
    simp only [Q, Qmat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_neg,
      RingHomCompTriple.comp_apply]
    exact hrow1 j
  · intro j
    simp only [Q, Qmat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def]
    exact hrow0 j

/-- **Theorem 9 (Haah's decomposition, `main.tex:623-628`)**:
Every unitary definite-parity element `u` of the Haah algebra `H` of degree `n = u.degree` admits a
decomposition `u.eval w = Q_n w̃ Q_n† ⋯ Q_1 w̃ Q_1† Q_0 = haahProduct Qs Q₀ w` with `Qs.length = n`
and `Q_k ∈ SU(2)`. Moreover, if `u` lies in the Low sub-algebra `L`, then every `Q ∈ Qs` and `Q₀`
are `X`-rotations (`IsXRotation`). -/
theorem haah_decomposition (u : HaahElem)
    (hu_unit : u.IsUnitaryOnCircle) (hu_par : u.HasDefiniteParity) :
    ∃ (Qs : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (Q₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      Qs.length = u.degree ∧
      (∀ w : Circle, u.eval w = haahProduct Qs Q₀ w) ∧
      (u.InLowAlgebra → (∀ Q ∈ Qs, IsXRotation Q) ∧ IsXRotation Q₀) := by
  suffices h : ∀ n : ℕ, ∀ u : HaahElem, u.degree = n → u.IsUnitaryOnCircle →
      u.HasDefiniteParity →
      ∃ (Qs : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
        (Q₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ),
        Qs.length = n ∧
        (∀ w : Circle, u.eval w = haahProduct Qs Q₀ w) ∧
        (u.InLowAlgebra → (∀ Q ∈ Qs, IsXRotation Q) ∧ IsXRotation Q₀) from
    h u.degree u rfl hu_unit hu_par
  intro n
  induction n with
  | zero =>
    intro u hdeg hu_unit _
    let Q₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      ⟨u.eval 1, haahElem_eval_mem_specialUnitaryGroup (hu_unit 1)⟩
    refine ⟨[], Q₀, rfl, ?_, ?_⟩
    · intro w
      simp only [haahProduct_apply, List.map_nil, List.prod_nil, one_mul, Q₀]
      rw [haahElem_eval_eq_sum_coeffMat u hdeg.le w,
        haahElem_eval_eq_sum_coeffMat u hdeg.le 1]
      simp
    · intro hlow
      refine ⟨by simp, ?_⟩
      rcases hlow with ⟨huc, hud⟩
      have hQ1 : (Q₀ : Matrix (Fin 2) (Fin 2) ℂ) =
          (u.a.coeff 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (u.b.coeff 0 : ℂ) • pauliIX := by
        simp only [Q₀]
        rw [haahElem_eval_eq_sum_coeffMat u hdeg.le 1]
        ext i j
        simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, zpow_zero,
          HaahElem.coeffMat_entries, huc, hud, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
          Complex.ofReal_zero, mul_zero, add_zero, sub_zero, pauliIX_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
        fin_cases i <;> fin_cases j <;> simp [mul_comm]
      have hnorm : (u.a.coeff 0) ^ 2 + (u.b.coeff 0) ^ 2 = 1 := by
        have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp Q₀.2).2
        rw [hQ1, Matrix.det_fin_two] at hdet
        simp only [pauliIX_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, Fin.isValue, ↓reduceIte, mul_one, mul_zero, add_zero, Fin.zero_ne_one,
          zero_add, (show (1 : Fin 2) ≠ 0 by decide)] at hdet
        have hc : ((u.a.coeff 0 : ℝ) ^ 2 + (u.b.coeff 0 : ℝ) ^ 2 : ℂ) = 1 := by
          linear_combination hdet + (u.b.coeff 0 : ℂ) ^ 2 * Complex.I_sq
        exact_mod_cast hc
      let z : ℂ := (u.a.coeff 0 : ℂ) + (u.b.coeff 0 : ℂ) * Complex.I
      have hzn : ‖z‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        have : z.re ^ 2 + z.im ^ 2 = 1 := by simp [z, hnorm]
        rw [this, Real.sqrt_one]
      have hzne : z ≠ 0 := by intro hz0; rw [hz0, norm_zero] at hzn; norm_num at hzn
      refine ⟨Complex.arg z, ?_⟩
      rw [hQ1, xRotationMatrix_eq_add]
      have hcos : Real.cos (Complex.arg z) = u.a.coeff 0 := by
        rw [Complex.cos_arg hzne, hzn, div_one]; simp [z]
      have hsin : Real.sin (Complex.arg z) = u.b.coeff 0 := by
        rw [Complex.sin_arg, hzn, div_one]; simp [z]
      rw [hcos, hsin]
  | succ k ih =>
    intro u hdeg hu_unit hu_par
    rcases exists_leading_su2_reduction hu_unit hdeg (Nat.succ_pos k) with
      ⟨Q, hQ_low, hQ_row1, hQ_row0⟩
    let eQ : HaahElem := haahPrimitiveElem Q
    let u' : HaahElem := eQ.adjoint.mul u
    have hu'_eval : ∀ w : Circle, u'.eval w = star (haahPrimitiveFactor Q w) * u.eval w := by
      intro w
      rw [haahElem_eval_mul, haahElem_eval_adjoint, haahPrimitiveElem_eval]
    have hu'_unit : u'.IsUnitaryOnCircle := fun w ↦ by
      rw [hu'_eval w]
      exact Submonoid.mul_mem _ (Unitary.star_mem (haahPrimitiveFactor_mem_unitaryGroup Q w))
        (hu_unit w)
    have heQ_adj_odd : eQ.adjoint.HasDefiniteParity := by
      rcases haahPrimitiveElem_odd Q with ⟨ha, hb, hc, hd⟩
      right
      exact ⟨isOddLaurent_invert ha, isOddLaurent_neg hb, isOddLaurent_neg hc,
        isOddLaurent_neg (isOddLaurent_invert hd)⟩
    have hu'_par : u'.HasDefiniteParity := haahElem_mul_hasDefiniteParity heQ_adj_odd hu_par
    -- Compute the Laurent coefficients of u' via Qᴴ (star (haahPrimitiveFactor Q w) * u.eval w)
    -- = diag(w⁻¹, w) * Qᴴ * u.eval w to show u'.degree ≤ k.
    have hu'_deg_le : u'.degree ≤ k := by
      have heQ_deg : eQ.adjoint.degree ≤ 1 := by
        rcases eQ.adjoint_components with ⟨ha, hb, hc, hd⟩
        rw [haahElem_degree_eq, ha, hb, hc, hd]
        simp only [laurentDegree_invert, laurentDegree_neg]
        rw [← haahElem_degree_eq]
        exact haahPrimitiveElem_degree_le Q
      have hu'_deg_le2 : u'.degree ≤ k + 2 :=
        le_trans (haahElem_degree_mul_le _ _) (by omega)
      -- Show coeffMat m of u' vanishes for |m| ∈ {k+1, k+2}
      let Qm : Matrix (Fin 2) (Fin 2) ℂ := Q
      let e0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 0]
      let e1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), 1]
      have hfac_split : ∀ w : Circle,
          star (haahPrimitiveFactor Q w) =
            (w : ℂ)⁻¹ • (Qm * e0 * star Qm) + (w : ℂ) • (Qm * e1 * star Qm) := by
        intro w
        have hwi : (w : ℂ)⁻¹ = starRingEnd ℂ (w : ℂ) := by
          rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
        have htd : star (tildeW w) = (w : ℂ)⁻¹ • e0 + (w : ℂ) • e1 := by
          ext i j
          simp only [tildeW_eq, e0, e1, Matrix.star_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.diagonal_apply, smul_eq_mul, RCLike.star_def, Circle.coe_inv_eq_conj]
          fin_cases i <;> fin_cases j <;> simp [hwi]
        simp only [haahPrimitiveFactor_apply, star_mul, star_star, Matrix.mul_assoc, htd,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Qm]
      have hC_shift : ∀ m : ℤ, m ∈ Finset.Icc (-((k + 2 : ℕ) : ℤ)) ((k + 2 : ℕ) : ℤ) →
          u'.coeffMat m =
            (Qm * e0 * star Qm) * u.coeffMat (m + 1) +
            (Qm * e1 * star Qm) * u.coeffMat (m - 1) := by
        let D : ℤ → Matrix (Fin 2) (Fin 2) ℂ := fun m ↦
          u'.coeffMat m - ((Qm * e0 * star Qm) * u.coeffMat (m + 1) +
            (Qm * e1 * star Qm) * u.coeffMat (m - 1))
        have hD : ∀ w : Circle,
            ∑ m ∈ Finset.Icc (-((k + 2 : ℕ) : ℤ)) ((k + 2 : ℕ) : ℤ), (w : ℂ) ^ m • D m = 0 := by
          intro w
          simp only [D, smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
          rw [← haahElem_eval_eq_sum_coeffMat u' hu'_deg_le2 w, hu'_eval w, hfac_split w,
            haahElem_eval_eq_sum_coeffMat u hdeg.le w, add_mul, Finset.mul_sum, Finset.mul_sum]
          have hsum0 : ∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
              ((w : ℂ)⁻¹ • (Qm * e0 * star Qm)) * ((w : ℂ) ^ j • u.coeffMat j) =
              ∑ m ∈ Finset.Icc (-((k + 2 : ℕ) : ℤ)) ((k + 2 : ℕ) : ℤ),
                (w : ℂ) ^ m • ((Qm * e0 * star Qm) * u.coeffMat (m + 1)) := by
            have hsub0 : (Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)).image
                (fun j : ℤ ↦ j - 1) ⊆ Finset.Icc (-((k + 2 : ℕ) : ℤ)) ((k + 2 : ℕ) : ℤ) :=
              Finset.image_subset_iff.mpr fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega
            rw [← Finset.sum_subset hsub0]
            · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [sub_add_cancel, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                zpow_sub_one₀ (Circle.coe_ne_zero w), mul_comm ((w : ℂ)⁻¹)]
            · intro m hm hnot
              have hgt : u.degree < (m + 1).natAbs := by
                simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and] at hnot
                rw [Finset.mem_Icc] at hm
                have := hnot (m + 1)
                omega
              rw [haahElem_coeffMat_eq_zero_of_gt u hgt, mul_zero, smul_zero]
          have hsum1 : ∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
              ((w : ℂ) • (Qm * e1 * star Qm)) * ((w : ℂ) ^ j • u.coeffMat j) =
              ∑ m ∈ Finset.Icc (-((k + 2 : ℕ) : ℤ)) ((k + 2 : ℕ) : ℤ),
                (w : ℂ) ^ m • ((Qm * e1 * star Qm) * u.coeffMat (m - 1)) := by
            have hsub1 : (Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)).image
                (fun j : ℤ ↦ j + 1) ⊆ Finset.Icc (-((k + 2 : ℕ) : ℤ)) ((k + 2 : ℕ) : ℤ) :=
              Finset.image_subset_iff.mpr fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega
            rw [← Finset.sum_subset hsub1]
            · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [add_sub_cancel_right, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                zpow_add_one₀ (Circle.coe_ne_zero w), mul_comm (w : ℂ)]
            · intro m hm hnot
              have hgt : u.degree < (m - 1).natAbs := by
                simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and] at hnot
                rw [Finset.mem_Icc] at hm
                have := hnot (m - 1)
                omega
              rw [haahElem_coeffMat_eq_zero_of_gt u hgt, mul_zero, smul_zero]
          rw [hsum0, hsum1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ (smul_add _ _ _).symm
        intro m hm
        exact sub_eq_zero.mp (matrix_laurent_coeff_eq_zero D hD hm)
      have he1_kill : (Qm * e1 * star Qm) * u.coeffMat ((k + 1 : ℕ) : ℤ) = 0 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc]
        have hinner : e1 * (star Qm * u.coeffMat ((k + 1 : ℕ) : ℤ)) = 0 := by
          ext i j
          simp only [e1, Matrix.diagonal_mul, Matrix.zero_apply]
          fin_cases i
          · simp
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
            exact hQ_row1 j
        rw [hinner, mul_zero]
      have he0_kill : (Qm * e0 * star Qm) * u.coeffMat (-((k + 1 : ℕ) : ℤ)) = 0 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc]
        have hinner : e0 * (star Qm * u.coeffMat (-((k + 1 : ℕ) : ℤ))) = 0 := by
          ext i j
          simp only [e0, Matrix.diagonal_mul, Matrix.zero_apply]
          fin_cases i
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, one_mul]; exact hQ_row0 j
          · simp
        rw [hinner, mul_zero]
      -- By definite parity of u, u.coeffMat k = 0 and u.coeffMat (-k) = 0!
      have hpar_kill : u.coeffMat (k : ℤ) = 0 ∧ u.coeffMat (-(k : ℤ)) = 0 := by
        have htop_nz := (haahElem_coeffMat_top_ne_zero hdeg (Nat.succ_pos k)).1
        have hu_par_k : ∀ j : ℤ, (Even (k + 1 : ℤ) → Odd j → u.coeffMat j = 0) ∧
            (Odd (k + 1 : ℤ) → Even j → u.coeffMat j = 0) := by
          intro j
          rcases hu_par with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
          · rw [isEvenLaurent_iff_odd_zero] at ha hb hc hd
            constructor
            · intro _ hj
              have hj_neg : Odd (-j) := hj.neg
              ext r s
              fin_cases r <;> fin_cases s <;>
                simp only [HaahElem.coeffMat_entries, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply,
                  ha j hj, ha (-j) hj_neg, hb j hj, hb (-j) hj_neg,
                  hc j hj, hc (-j) hj_neg, hd j hj, hd (-j) hj_neg,
                  Complex.ofReal_zero, mul_zero, add_zero, sub_zero, neg_zero]
            · intro hodd _
              exfalso; apply htop_nz
              have hodd' : Odd ((k + 1 : ℕ) : ℤ) := by exact_mod_cast hodd
              have hodd_neg : Odd (-((k + 1 : ℕ) : ℤ)) := hodd'.neg
              ext r s
              fin_cases r <;> fin_cases s <;>
                simp only [HaahElem.coeffMat_entries, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply,
                  ha _ hodd', ha _ hodd_neg, hb _ hodd', hb _ hodd_neg,
                  hc _ hodd', hc _ hodd_neg, hd _ hodd', hd _ hodd_neg,
                  Complex.ofReal_zero, mul_zero, add_zero, sub_zero, neg_zero]
          · rw [isOddLaurent_iff_even_zero] at ha hb hc hd
            constructor
            · intro hev _
              exfalso; apply htop_nz
              have hev' : Even ((k + 1 : ℕ) : ℤ) := by exact_mod_cast hev
              have hev_neg : Even (-((k + 1 : ℕ) : ℤ)) := hev'.neg
              ext r s
              fin_cases r <;> fin_cases s <;>
                simp only [HaahElem.coeffMat_entries, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply,
                  ha _ hev', ha _ hev_neg, hb _ hev', hb _ hev_neg,
                  hc _ hev', hc _ hev_neg, hd _ hev', hd _ hev_neg,
                  Complex.ofReal_zero, mul_zero, add_zero, sub_zero, neg_zero]
            · intro _ hj
              have hj_neg : Even (-j) := hj.neg
              ext r s
              fin_cases r <;> fin_cases s <;>
                simp only [HaahElem.coeffMat_entries, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply,
                  ha j hj, ha (-j) hj_neg, hb j hj, hb (-j) hj_neg,
                  hc j hj, hc (-j) hj_neg, hd j hj, hd (-j) hj_neg,
                  Complex.ofReal_zero, mul_zero, add_zero, sub_zero, neg_zero]
        rcases Int.even_or_odd (k + 1 : ℤ) with hev | hodd
        · have hok : Odd (k : ℤ) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
          exact ⟨(hu_par_k k).1 hev hok, (hu_par_k (-k)).1 hev hok.neg⟩
        · have hek : Even (k : ℤ) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
          exact ⟨(hu_par_k k).2 hodd hek, (hu_par_k (-k)).2 hodd hek.neg⟩
      refine haahElem_degree_le_of_coeffMat_eq_zero u' k fun m hm ↦ ?_
      by_cases hm2 : k + 2 < m.natAbs
      · exact haahElem_coeffMat_eq_zero_of_gt u' (lt_of_le_of_lt hu'_deg_le2 hm2)
      · have hmem : m ∈ Finset.Icc (-((k + 2 : ℕ) : ℤ)) ((k + 2 : ℕ) : ℤ) := by
          rw [Finset.mem_Icc]; omega
        rw [hC_shift m hmem]
        have hcases : m = (k + 2 : ℕ) ∨ m = -((k + 2 : ℕ) : ℤ) ∨
            m = (k + 1 : ℕ) ∨ m = -((k + 1 : ℕ) : ℤ) := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [haahElem_coeffMat_eq_zero_of_gt u (by omega), mul_zero, zero_add]
          have hsub : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
          rw [hsub, he1_kill]
        · have hadd : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
          rw [hadd, he0_kill, zero_add, haahElem_coeffMat_eq_zero_of_gt u (by omega), mul_zero]
        · rw [haahElem_coeffMat_eq_zero_of_gt u (by omega), mul_zero, zero_add]
          have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
          rw [hsub, hpar_kill.1, mul_zero]
        · have hadd : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
          rw [hadd, hpar_kill.2, mul_zero, zero_add,
            haahElem_coeffMat_eq_zero_of_gt u (by omega), mul_zero]
    -- Also u'.degree ≥ k because u = eQ * u' has degree ≤ 1 + u'.degree
    have hu'_deg_eq : u'.degree = k := by
      have hu_eq : eQ.mul u' = u := by
        refine haahElem_eq_of_eval_eq fun w ↦ ?_
        rw [haahElem_eval_mul, hu'_eval w, haahPrimitiveElem_eval, ← Matrix.mul_assoc,
          Matrix.mem_unitaryGroup_iff.mp (haahPrimitiveFactor_mem_unitaryGroup Q w), one_mul]
      have hge : k + 1 ≤ 1 + u'.degree := by
        rw [← hdeg, ← hu_eq]
        exact le_trans (haahElem_degree_mul_le eQ u')
          (Nat.add_le_add_right (haahPrimitiveElem_degree_le Q) _)
      omega
    rcases ih u' hu'_deg_eq hu'_unit hu'_par with ⟨Qs', Q₀, hlen', heval', hlow'⟩
    refine ⟨Q :: Qs', Q₀, by simp [hlen'], ?_, ?_⟩
    · intro w
      rw [haahProduct_apply, List.map_cons, List.prod_cons, Matrix.mul_assoc, ← haahProduct_apply,
        ← heval' w, hu'_eval w, ← Matrix.mul_assoc,
        Matrix.mem_unitaryGroup_iff.mp (haahPrimitiveFactor_mem_unitaryGroup Q w), one_mul]
    · intro hlow
      have hQrot : IsXRotation Q := hQ_low hlow
      have hu'_low : u'.InLowAlgebra :=
        haahElem_mul_inLowAlgebra
          (haahElem_adjoint_inLowAlgebra (haahPrimitiveElem_inLowAlgebra hQrot)) hlow
      rcases hlow' hu'_low with ⟨hQs'_rot, hQ0_rot⟩
      refine ⟨?_, hQ0_rot⟩
      intro R hR
      rcases List.mem_cons.mp hR with rfl | hR'
      · exact hQrot
      · exact hQs'_rot R hR'

/-- Helper: Haah-element evaluation of `haahProduct Qs Q₀`. -/
private noncomputable def haahProductElem :
    List (Matrix.specialUnitaryGroup (Fin 2) ℂ) → Matrix.specialUnitaryGroup (Fin 2) ℂ → HaahElem
  | [], Q₀ =>
    let M : Matrix (Fin 2) (Fin 2) ℂ := Q₀
    ⟨C (M 0 0).re, C (M 0 1).im, C (M 0 1).re, C (M 0 0).im⟩
  | Q :: Qs, Q₀ => (haahPrimitiveElem Q).mul (haahProductElem Qs Q₀)

private lemma haahProductElem_eval (Qs : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (Q₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ) (w : Circle) :
    (haahProductElem Qs Q₀).eval w = haahProduct Qs Q₀ w := by
  induction Qs with
  | nil =>
    simp only [haahProductElem, haahProduct_apply, List.map_nil, List.prod_nil, one_mul]
    rcases su2_entries Q₀ with ⟨h11, h10, _⟩
    set M : Matrix (Fin 2) (Fin 2) ℂ := (Q₀ : Matrix (Fin 2) (Fin 2) ℂ)
    rw [haahElem_eval_entries]
    ext i j
    simp only [Matrix.of_apply, realLaurentEvalCircle_C]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · have := Complex.re_add_im (M 0 0); linear_combination this
    · have := Complex.re_add_im (M 0 1); linear_combination this
    · rw [h10]
      have := congrArg (starRingEnd ℂ) (Complex.re_add_im (M 0 1))
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I] at this
      linear_combination -this
    · rw [h11]
      have := congrArg (starRingEnd ℂ) (Complex.re_add_im (M 0 0))
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I] at this
      linear_combination this
  | cons Q Qs ih =>
    simp only [haahProductElem, haahProduct_apply, List.map_cons, List.prod_cons, Matrix.mul_assoc]
    rw [haahElem_eval_mul, haahPrimitiveElem_eval, ih, haahProduct_apply]

private lemma haahProductElem_degree_le (Qs : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (Q₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (haahProductElem Qs Q₀).degree ≤ Qs.length := by
  induction Qs with
  | nil =>
    rw [haahElem_degree_eq]
    simp only [haahProductElem, List.length_nil, laurentDegree_C, max_self, le_rfl]
  | cons Q Qs ih =>
    simp only [haahProductElem, List.length_cons]
    have heQ := haahPrimitiveElem_degree_le Q
    exact le_trans (haahElem_degree_mul_le _ _) (by omega)

/-- **Theorem 9 (Uniqueness of primitive factors)**:
In any minimal-length decomposition `haahProduct Qs Q₀` of a degree-`n` Haah element `u`
(`Qs.length = u.degree`), the list of primitive factors `Qs.map haahPrimitiveFactor` and the
trailing matrix `Q₀` are uniquely determined. -/
theorem haah_decomposition_factors_unique (u : HaahElem)
    (Qs₁ Qs₂ : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (Q₀₁ Q₀₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hlen₁ : Qs₁.length = u.degree) (hlen₂ : Qs₂.length = u.degree)
    (heq₁ : ∀ w : Circle, haahProduct Qs₁ Q₀₁ w = u.eval w)
    (heq₂ : ∀ w : Circle, haahProduct Qs₂ Q₀₂ w = u.eval w) :
    Qs₁.map haahPrimitiveFactor = Qs₂.map haahPrimitiveFactor ∧ Q₀₁ = Q₀₂ := by
  suffices h : ∀ n : ℕ, ∀ u : HaahElem, u.degree = n →
      ∀ (Qs₁ Qs₂ : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
        (Q₀₁ Q₀₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ),
        Qs₁.length = n → Qs₂.length = n →
        (∀ w : Circle, haahProduct Qs₁ Q₀₁ w = u.eval w) →
        (∀ w : Circle, haahProduct Qs₂ Q₀₂ w = u.eval w) →
        Qs₁.map haahPrimitiveFactor = Qs₂.map haahPrimitiveFactor ∧ Q₀₁ = Q₀₂ from
    h u.degree u rfl Qs₁ Qs₂ Q₀₁ Q₀₂ hlen₁ hlen₂ heq₁ heq₂
  intro n
  induction n with
  | zero =>
    intro u _ Qs₁ Qs₂ Q₀₁ Q₀₂ h1 h2 he1 he2
    rw [List.length_eq_zero_iff] at h1 h2
    subst h1; subst h2
    refine ⟨rfl, Subtype.ext ?_⟩
    have h := (he1 1).trans (he2 1).symm
    simpa [haahProduct_apply] using h
  | succ k ih =>
    intro u hdeg Qs₁ Qs₂ Q₀₁ Q₀₂ h1 h2 he1 he2
    cases Qs₁ with
    | nil => simp at h1
    | cons Q₁ tail₁ =>
      cases Qs₂ with
      | nil => simp at h2
      | cons Q₂ tail₂ =>
        simp only [List.length_cons, Nat.succ.injEq] at h1 h2
        -- Both projectors P_{Q₁} = Q₁ e₀ Q₁† and P_{Q₂} = Q₂ e₀ Q₂† contain the nonzero
        -- column space of u.coeffMat (k + 1), hence are equal!
        have hproj : ∀ Q : Matrix.specialUnitaryGroup (Fin 2) ℂ,
            ∀ tail : List (Matrix.specialUnitaryGroup (Fin 2) ℂ),
            ∀ Q₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ,
            tail.length = k →
            (∀ w : Circle, haahProduct (Q :: tail) Q₀ w = u.eval w) →
            let Qm : Matrix (Fin 2) (Fin 2) ℂ := Q
            let e1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), 1]
            (Qm * e1 * star Qm) * u.coeffMat ((k + 1 : ℕ) : ℤ) = 0 := by
          intro Q tail Q₀ htlen heq Qm e1
          let v : HaahElem := haahProductElem tail Q₀
          have hv_deg : v.degree ≤ k := by rw [← htlen]; exact haahProductElem_degree_le tail Q₀
          let e0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 0]
          have hfac : ∀ w : Circle, haahPrimitiveFactor Q w =
              (w : ℂ) • (Qm * e0 * star Qm) + (w : ℂ)⁻¹ • (Qm * e1 * star Qm) := by
            intro w
            have htd : tildeW w = (w : ℂ) • e0 + (w : ℂ)⁻¹ • e1 := by
              ext i j
              simp only [tildeW_eq, e0, e1, Matrix.add_apply, Matrix.smul_apply,
                Matrix.diagonal_apply, smul_eq_mul]
              fin_cases i <;> fin_cases j <;> simp [Circle.coe_inv]
            simp only [haahPrimitiveFactor_apply, htd, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_smul, Matrix.smul_mul, Qm]
          -- Compute the w^{k+1} coefficient of u.eval w = haahPrimitiveFactor Q w * v.eval w
          let D : ℤ → Matrix (Fin 2) (Fin 2) ℂ := fun m ↦
            u.coeffMat m - ((Qm * e0 * star Qm) * v.coeffMat (m - 1) +
              (Qm * e1 * star Qm) * v.coeffMat (m + 1))
          have hD : ∀ w : Circle,
              ∑ m ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ), (w : ℂ) ^ m • D m = 0 := by
            intro w
            simp only [D, smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
            rw [← haahElem_eval_eq_sum_coeffMat u hdeg.le w, ← heq w]
            rw [haahProduct_apply, List.map_cons, List.prod_cons, Matrix.mul_assoc,
              ← haahProduct_apply, ← haahProductElem_eval tail Q₀ w, hfac w,
              haahElem_eval_eq_sum_coeffMat v hv_deg w, add_mul, Finset.mul_sum, Finset.mul_sum]
            have hsum0 : ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
                ((w : ℂ) • (Qm * e0 * star Qm)) * ((w : ℂ) ^ j • v.coeffMat j) =
                ∑ m ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
                  (w : ℂ) ^ m • ((Qm * e0 * star Qm) * v.coeffMat (m - 1)) := by
              have hsub0 : (Finset.Icc (-(k : ℤ)) (k : ℤ)).image (fun j : ℤ ↦ j + 1) ⊆
                  Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) :=
                Finset.image_subset_iff.mpr fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega
              rw [← Finset.sum_subset hsub0]
              · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [add_sub_cancel_right, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                  zpow_add_one₀ (Circle.coe_ne_zero w), mul_comm (w : ℂ)]
              · intro m hm hnot
                have hgt : v.degree < (m - 1).natAbs := by
                  simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and] at hnot
                  rw [Finset.mem_Icc] at hm
                  have := hnot (m - 1)
                  omega
                rw [haahElem_coeffMat_eq_zero_of_gt v hgt, mul_zero, smul_zero]
            have hsum1 : ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
                ((w : ℂ)⁻¹ • (Qm * e1 * star Qm)) * ((w : ℂ) ^ j • v.coeffMat j) =
                ∑ m ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
                  (w : ℂ) ^ m • ((Qm * e1 * star Qm) * v.coeffMat (m + 1)) := by
              have hsub1 : (Finset.Icc (-(k : ℤ)) (k : ℤ)).image (fun j : ℤ ↦ j - 1) ⊆
                  Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) :=
                Finset.image_subset_iff.mpr fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega
              rw [← Finset.sum_subset hsub1]
              · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [sub_add_cancel, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                  zpow_sub_one₀ (Circle.coe_ne_zero w), mul_comm ((w : ℂ)⁻¹)]
              · intro m hm hnot
                have hgt : v.degree < (m + 1).natAbs := by
                  simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and] at hnot
                  rw [Finset.mem_Icc] at hm
                  have := hnot (m + 1)
                  omega
                rw [haahElem_coeffMat_eq_zero_of_gt v hgt, mul_zero, smul_zero]
            rw [hsum0, hsum1, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ (smul_add _ _ _).symm
          have htop := sub_eq_zero.mp (matrix_laurent_coeff_eq_zero D hD
            (k := ((k + 1 : ℕ) : ℤ)) (by rw [Finset.mem_Icc]; omega))
          have hzero : v.coeffMat (((k + 1 : ℕ) : ℤ) + 1) = 0 :=
            haahElem_coeffMat_eq_zero_of_gt v (by omega)
          rw [hzero, mul_zero, add_zero] at htop
          have hQu : star Qm * Qm = 1 :=
            Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup Q.2)
          have he10 : e1 * e0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e0, e1]
          have hzero_prod : (Qm * e1 * star Qm) * (Qm * e0 * star Qm) = 0 := by
            calc
              (Qm * e1 * star Qm) * (Qm * e0 * star Qm)
                = Qm * e1 * (star Qm * Qm) * e0 * star Qm := by simp [Matrix.mul_assoc]
              _ = Qm * (e1 * e0) * star Qm := by simp [hQu, Matrix.mul_assoc]
              _ = 0 := by rw [he10, mul_zero, zero_mul]
          rw [htop, ← Matrix.mul_assoc, hzero_prod, zero_mul]
        have hk1 := hproj Q₁ tail₁ Q₀₁ h1 he1
        have hk2 := hproj Q₂ tail₂ Q₀₂ h2 he2
        have htop_nz := (haahElem_coeffMat_top_ne_zero hdeg (Nat.succ_pos k)).1
        -- Since Q₁ e1 Q₁† C = 0 and Q₂ e1 Q₂† C = 0 for nonzero C, col 0 of Q₁ and col 0 of Q₂
        -- are proportional, hence Q₁ e0 Q₁† = Q₂ e0 Q₂†, hence haahPrimitiveFactor Q₁ = Q₂!
        have hfac_eq : haahPrimitiveFactor Q₁ = haahPrimitiveFactor Q₂ := by
          set C := u.coeffMat ((k + 1 : ℕ) : ℤ)
          have hcol : ∃ j : Fin 2, C 0 j ≠ 0 ∨ C 1 j ≠ 0 := by
            by_contra hall; push Not at hall
            exact htop_nz (by ext i j; fin_cases i <;> [exact (hall j).1; exact (hall j).2])
          rcases hcol with ⟨j₀, hj₀⟩
          set x0 := C 0 j₀; set x1 := C 1 j₀
          -- (star Q * C) 1 j₀ = 0 for both Q₁ and Q₂
          have hker : ∀ Q : Matrix.specialUnitaryGroup (Fin 2) ℂ,
              ((Q : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![(0 : ℂ), 1] *
                star (Q : Matrix (Fin 2) (Fin 2) ℂ)) * C = 0 →
              -((Q : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * x0 +
                (Q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * x1 = 0 := by
            intro Q hQ
            have hmul : Matrix.diagonal ![(0 : ℂ), 1] *
                (star (Q : Matrix (Fin 2) (Fin 2) ℂ) * C) = 0 := by
              have h1 := congrArg (fun M ↦ star (Q : Matrix (Fin 2) (Fin 2) ℂ) * M) hQ
              rw [mul_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
                Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup Q.2),
                one_mul, Matrix.mul_assoc] at h1
              exact h1
            have h1j := congrFun (congrFun hmul 1) j₀
            rw [Matrix.diagonal_mul] at h1j
            rcases su2_entries Q with ⟨h11, h10, _⟩
            simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
              Matrix.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul,
              RCLike.star_def] at h1j
            have hQ01 : starRingEnd ℂ ((Q : Matrix (Fin 2) (Fin 2) ℂ) 0 1) =
                -((Q : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
              rw [h10]; simp
            have hQ11 : starRingEnd ℂ ((Q : Matrix (Fin 2) (Fin 2) ℂ) 1 1) =
                (Q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
              rw [h11]; simp
            rw [hQ01, hQ11] at h1j
            exact h1j
          have hk1' := hker Q₁ hk1
          have hk2' := hker Q₂ hk2
          -- Therefore Q₁ 0 0 * Q₂ 1 0 = Q₁ 1 0 * Q₂ 0 0
          set a1 := (Q₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 0
          set b1 := (Q₁ : Matrix (Fin 2) (Fin 2) ℂ) 1 0
          set a2 := (Q₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 0
          set b2 := (Q₂ : Matrix (Fin 2) (Fin 2) ℂ) 1 0
          have hprop : a1 * b2 = b1 * a2 := by
            rcases hj₀ with hx0 | hx1
            · apply mul_right_cancel₀ hx0
              linear_combination a2 * hk1' - a1 * hk2'
            · apply mul_right_cancel₀ hx1
              linear_combination b2 * hk1' - b1 * hk2'
          -- Since |a1|^2 + |b1|^2 = 1 = |a2|^2 + |b2|^2 and a1 b2 = b1 a2,
          -- the rank-1 projectors !![|a|^2, a b̄; ā b, |b|^2] agree!
          rcases su2_entries Q₁ with ⟨h11_1, h10_1, hn1⟩
          rcases su2_entries Q₂ with ⟨h11_2, h10_2, hn2⟩
          have hnorm1 : a1 * starRingEnd ℂ a1 + b1 * starRingEnd ℂ b1 = 1 := by
            have hb1 : Complex.normSq b1 =
                Complex.normSq ((Q₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
              simp [b1, h10_1]
            rw [Complex.mul_conj, Complex.mul_conj, hb1]; exact_mod_cast hn1
          have hnorm2 : a2 * starRingEnd ℂ a2 + b2 * starRingEnd ℂ b2 = 1 := by
            have hb2 : Complex.normSq b2 =
                Complex.normSq ((Q₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
              simp [b2, h10_2]
            rw [Complex.mul_conj, Complex.mul_conj, hb2]; exact_mod_cast hn2
          have hprop_c : starRingEnd ℂ a1 * starRingEnd ℂ b2 =
              starRingEnd ℂ b1 * starRingEnd ℂ a2 := by
            simpa [map_mul] using congrArg (starRingEnd ℂ) hprop
          have ha_sq : a1 * starRingEnd ℂ a1 = a2 * starRingEnd ℂ a2 := by
            linear_combination
              -(a1 * starRingEnd ℂ a1) * hnorm2 + (a2 * starRingEnd ℂ a2) * hnorm1 +
              (starRingEnd ℂ a1 * starRingEnd ℂ b2) * hprop + (b1 * a2) * hprop_c
          have hb_sq : b1 * starRingEnd ℂ b1 = b2 * starRingEnd ℂ b2 := by
            linear_combination hnorm1 - hnorm2 - ha_sq
          have hab' : a1 * starRingEnd ℂ b1 = a2 * starRingEnd ℂ b2 := by
            linear_combination
              -(a1 * starRingEnd ℂ b1) * hnorm2 + (a2 * starRingEnd ℂ b2) * hnorm1 +
              (starRingEnd ℂ b1 * starRingEnd ℂ b2) * hprop - (a1 * a2) * hprop_c
          have hba' : b1 * starRingEnd ℂ a1 = b2 * starRingEnd ℂ a2 := by
            have := congrArg (starRingEnd ℂ) hab'
            simp only [map_mul, RingHomCompTriple.comp_apply] at this
            linear_combination this
          funext w
          ext i j
          simp only [haahPrimitiveFactor_apply, tildeW_eq, Matrix.mul_apply, Matrix.star_apply,
            Matrix.diagonal_apply, Fin.sum_univ_two, RCLike.star_def]
          fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.zero_ne_one,
              (show (1 : Fin 2) ≠ 0 by decide), ↓reduceIte, mul_zero, add_zero, zero_add,
              Matrix.cons_val_zero, Matrix.cons_val_one]
          · change a1 * (w : ℂ) * starRingEnd ℂ a1 +
              (Q₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * ((w⁻¹ : Circle) : ℂ) *
                starRingEnd ℂ ((Q₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 1) =
              a2 * (w : ℂ) * starRingEnd ℂ a2 +
              (Q₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * ((w⁻¹ : Circle) : ℂ) *
                starRingEnd ℂ ((Q₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
            have h01_1 : (Q₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -starRingEnd ℂ b1 := by
              simp [b1, h10_1]
            have h01_2 : (Q₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -starRingEnd ℂ b2 := by
              simp [b2, h10_2]
            rw [h01_1, h01_2]; simp only [map_neg, RingHomCompTriple.comp_apply]
            linear_combination (w : ℂ) * ha_sq + ((w⁻¹ : Circle) : ℂ) * hb_sq
          · change a1 * (w : ℂ) * starRingEnd ℂ b1 +
              (Q₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * ((w⁻¹ : Circle) : ℂ) *
                starRingEnd ℂ ((Q₁ : Matrix (Fin 2) (Fin 2) ℂ) 1 1) =
              a2 * (w : ℂ) * starRingEnd ℂ b2 +
              (Q₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * ((w⁻¹ : Circle) : ℂ) *
                starRingEnd ℂ ((Q₂ : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
            have h01_1 : (Q₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -starRingEnd ℂ b1 := by
              simp [b1, h10_1]
            have h01_2 : (Q₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -starRingEnd ℂ b2 := by
              simp [b2, h10_2]
            rw [h01_1, h01_2, h11_1, h11_2]
            simp only [RingHomCompTriple.comp_apply]
            linear_combination ((w : ℂ) - ((w⁻¹ : Circle) : ℂ)) * hab'
          · change b1 * (w : ℂ) * starRingEnd ℂ a1 +
              (Q₁ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * ((w⁻¹ : Circle) : ℂ) *
                starRingEnd ℂ ((Q₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 1) =
              b2 * (w : ℂ) * starRingEnd ℂ a2 +
              (Q₂ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * ((w⁻¹ : Circle) : ℂ) *
                starRingEnd ℂ ((Q₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
            have h01_1 : (Q₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -starRingEnd ℂ b1 := by
              simp [b1, h10_1]
            have h01_2 : (Q₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -starRingEnd ℂ b2 := by
              simp [b2, h10_2]
            rw [h01_1, h01_2, h11_1, h11_2]
            simp only [map_neg, RingHomCompTriple.comp_apply]
            linear_combination ((w : ℂ) - ((w⁻¹ : Circle) : ℂ)) * hba'
          · change b1 * (w : ℂ) * starRingEnd ℂ b1 +
              (Q₁ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * ((w⁻¹ : Circle) : ℂ) *
                starRingEnd ℂ ((Q₁ : Matrix (Fin 2) (Fin 2) ℂ) 1 1) =
              b2 * (w : ℂ) * starRingEnd ℂ b2 +
              (Q₂ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * ((w⁻¹ : Circle) : ℂ) *
                starRingEnd ℂ ((Q₂ : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
            rw [h11_1, h11_2]
            simp only [RingHomCompTriple.comp_apply]
            linear_combination (w : ℂ) * hb_sq + ((w⁻¹ : Circle) : ℂ) * ha_sq
        -- Cancel the first factor and apply IH to tail₁, tail₂!
        let u' : HaahElem := haahProductElem tail₁ Q₀₁
        have hu'_eq1 : ∀ w : Circle, haahProduct tail₁ Q₀₁ w = u'.eval w := fun w ↦
          (haahProductElem_eval tail₁ Q₀₁ w).symm
        have hu'_eq2 : ∀ w : Circle, haahProduct tail₂ Q₀₂ w = u'.eval w := by
          intro w
          have hsame := (he2 w).trans (he1 w).symm
          simp only [haahProduct_apply, List.map_cons, List.prod_cons, Matrix.mul_assoc] at hsame
          rw [← hfac_eq] at hsame
          have hcancel := congrArg (fun M ↦ star (haahPrimitiveFactor Q₁ w) * M) hsame
          simp only [← Matrix.mul_assoc,
            Matrix.mem_unitaryGroup_iff'.mp (haahPrimitiveFactor_mem_unitaryGroup Q₁ w),
            one_mul] at hcancel
          rw [← haahProduct_apply, ← haahProduct_apply] at hcancel
          exact hcancel.trans (hu'_eq1 w)
        have hu'_deg : u'.degree = k := by
          have hle : u'.degree ≤ k := by rw [← h1]; exact haahProductElem_degree_le tail₁ Q₀₁
          have hge : k + 1 ≤ 1 + u'.degree := by
            have hprod_eq : (haahPrimitiveElem Q₁).mul u' = u := by
              refine haahElem_eq_of_eval_eq fun w ↦ ?_
              rw [haahElem_eval_mul, haahPrimitiveElem_eval, ← hu'_eq1 w]
              simpa [haahProduct_apply, Matrix.mul_assoc] using he1 w
            rw [← hdeg, ← hprod_eq]
            exact le_trans (haahElem_degree_mul_le _ _)
              (Nat.add_le_add_right (haahPrimitiveElem_degree_le Q₁) _)
          omega
        rcases ih u' hu'_deg tail₁ tail₂ Q₀₁ Q₀₂ h1 h2 hu'_eq1 hu'_eq2 with ⟨htail, hQ0⟩
        exact ⟨by simp [hfac_eq, htail], hQ0⟩

/-- **Theorem 9 (Global-sign uniqueness in the Low algebra `L`)**:
For two minimal-length Low-algebra decompositions (`IsXRotation`), each `X`-rotation factor `Q_k`
is unique up to global sign `±1`, and `Q₀` is unique. -/
theorem haah_decomposition_low_unique (u : HaahElem)
    (Qs₁ Qs₂ : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (Q₀₁ Q₀₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hlen₁ : Qs₁.length = u.degree) (hlen₂ : Qs₂.length = u.degree)
    (hrot₁ : ∀ Q ∈ Qs₁, IsXRotation Q) (hrot₂ : ∀ Q ∈ Qs₂, IsXRotation Q)
    (heq₁ : ∀ w : Circle, haahProduct Qs₁ Q₀₁ w = u.eval w)
    (heq₂ : ∀ w : Circle, haahProduct Qs₂ Q₀₂ w = u.eval w) :
    List.Forall₂ (fun (Q₁ Q₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ) ↦
      (Q₁ : Matrix (Fin 2) (Fin 2) ℂ) = (Q₂ : Matrix (Fin 2) (Fin 2) ℂ) ∨
      (Q₁ : Matrix (Fin 2) (Fin 2) ℂ) = -(Q₂ : Matrix (Fin 2) (Fin 2) ℂ)) Qs₁ Qs₂ ∧ Q₀₁ = Q₀₂ := by
  rcases haah_decomposition_factors_unique u Qs₁ Qs₂ Q₀₁ Q₀₂ hlen₁ hlen₂ heq₁ heq₂ with
    ⟨hmap, hQ0⟩
  refine ⟨?_, hQ0⟩
  have hsingle : ∀ Q₁ Q₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      IsXRotation Q₁ → IsXRotation Q₂ →
      haahPrimitiveFactor Q₁ = haahPrimitiveFactor Q₂ →
      (Q₁ : Matrix (Fin 2) (Fin 2) ℂ) = Q₂ ∨ (Q₁ : Matrix (Fin 2) (Fin 2) ℂ) = -Q₂ := by
    rintro Q₁ Q₂ ⟨θ₁, h1⟩ ⟨θ₂, h2⟩ hfac
    let wi : Circle := Circle.exp (Real.pi / 2)
    have hwi : (wi : ℂ) = Complex.I := by
      rw [Circle.coe_exp, Complex.exp_mul_I]; simp
    have hwinv : ((wi⁻¹ : Circle) : ℂ) = -Complex.I := by
      rw [Circle.coe_inv_eq_conj, hwi, Complex.conj_I]
    have hfi := congrFun hfac wi
    have h00_eq : (Real.cos θ₁ ^ 2 - Real.sin θ₁ ^ 2 : ℝ) =
        Real.cos θ₂ ^ 2 - Real.sin θ₂ ^ 2 := by
      have h00 := congrFun (congrFun hfi 0) 0
      simp only [haahPrimitiveFactor_apply, tildeW_eq, h1, h2, xRotationMatrix_eq_add,
        pauliIX_apply, Matrix.mul_apply, Matrix.star_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two, smul_eq_mul,
        RCLike.star_def, hwi, hwinv, map_add, map_mul, map_zero, map_one, Complex.conj_ofReal,
        Complex.conj_I, Fin.isValue, ↓reduceIte, Fin.zero_ne_one,
        (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero, add_zero, zero_add,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h00
      have hc : (((Real.cos θ₁ ^ 2 - Real.sin θ₁ ^ 2 : ℝ) : ℂ) * Complex.I) =
          (((Real.cos θ₂ ^ 2 - Real.sin θ₂ ^ 2 : ℝ) : ℂ) * Complex.I) := by
        simp only [Complex.ofReal_sub, Complex.ofReal_pow]
        linear_combination h00 -
          ((Real.sin θ₁ : ℂ) ^ 2 - (Real.sin θ₂ : ℂ) ^ 2) * Complex.I * Complex.I_sq
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hc
    have hcos_sq : Real.cos θ₁ ^ 2 = Real.cos θ₂ ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq θ₁, Real.cos_sq_add_sin_sq θ₂, h00_eq]
    have hcs : Real.cos θ₁ * Real.sin θ₁ = Real.cos θ₂ * Real.sin θ₂ := by
      have h01 := congrFun (congrFun hfi 0) 1
      simp only [haahPrimitiveFactor_apply, tildeW_eq, h1, h2, xRotationMatrix_eq_add,
        pauliIX_apply, Matrix.mul_apply, Matrix.star_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two, smul_eq_mul,
        RCLike.star_def, hwi, hwinv, map_add, map_mul, map_zero, map_one, Complex.conj_ofReal,
        Complex.conj_I, Fin.isValue, ↓reduceIte, Fin.zero_ne_one,
        (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero, add_zero, zero_add,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h01
      have hc : ((2 * (Real.cos θ₁ * Real.sin θ₁) : ℝ) : ℂ) =
          ((2 * (Real.cos θ₂ * Real.sin θ₂) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
        linear_combination h01 +
          (2 * ((Real.cos θ₁ : ℂ) * (Real.sin θ₁ : ℂ) - (Real.cos θ₂ : ℂ) * (Real.sin θ₂ : ℂ))) *
            Complex.I_sq
      have h2 : 2 * (Real.cos θ₁ * Real.sin θ₁) = 2 * (Real.cos θ₂ * Real.sin θ₂) := by
        exact_mod_cast hc
      linarith
    have hsign : (Real.cos θ₁ = Real.cos θ₂ ∧ Real.sin θ₁ = Real.sin θ₂) ∨
        (Real.cos θ₁ = -Real.cos θ₂ ∧ Real.sin θ₁ = -Real.sin θ₂) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcos_sq with hc | hc
      · by_cases hc0 : Real.cos θ₁ = 0
        · have hc2 : Real.cos θ₂ = 0 := by linarith
          have hs_sq : Real.sin θ₁ ^ 2 = Real.sin θ₂ ^ 2 := by
            linarith [Real.cos_sq_add_sin_sq θ₁, Real.cos_sq_add_sin_sq θ₂, hcos_sq]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq with hs | hs
          · left; exact ⟨by linarith, hs⟩
          · right; exact ⟨by linarith, hs⟩
        · left; refine ⟨hc, ?_⟩
          rw [hc] at hcs
          exact mul_left_cancel₀ (by rwa [← hc]) hcs
      · by_cases hc0 : Real.cos θ₁ = 0
        · have hc2 : Real.cos θ₂ = 0 := by linarith
          have hs_sq : Real.sin θ₁ ^ 2 = Real.sin θ₂ ^ 2 := by
            linarith [Real.cos_sq_add_sin_sq θ₁, Real.cos_sq_add_sin_sq θ₂, hcos_sq]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq with hs | hs
          · left; exact ⟨by linarith, hs⟩
          · right; exact ⟨by linarith, hs⟩
        · right; refine ⟨hc, ?_⟩
          have hc2 : Real.cos θ₂ ≠ 0 := by intro h; apply hc0; linarith
          rw [hc] at hcs
          have : Real.cos θ₂ * (-Real.sin θ₁) = Real.cos θ₂ * Real.sin θ₂ := by linarith
          linarith [mul_left_cancel₀ hc2 this]
    rcases hsign with ⟨hc, hs⟩ | ⟨hc, hs⟩
    · left; rw [h1, h2, xRotationMatrix_eq_add, xRotationMatrix_eq_add, hc, hs]
    · right
      rw [h1, h2, xRotationMatrix_eq_add, xRotationMatrix_eq_add, hc, hs]
      ext i j; simp; ring
  clear hlen₁ hlen₂ heq₁ heq₂ hQ0
  induction Qs₁ generalizing Qs₂ with
  | nil =>
    cases Qs₂ with
    | nil => exact List.Forall₂.nil
    | cons _ _ => simp at hmap
  | cons Q₁ tail₁ ih =>
    cases Qs₂ with
    | nil => simp at hmap
    | cons Q₂ tail₂ =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      exact List.Forall₂.cons
        (hsingle Q₁ Q₂ (hrot₁ Q₁ (by simp)) (hrot₂ Q₂ (by simp)) hmap.1)
        (ih tail₂ (fun Q hQ ↦ hrot₁ Q (by simp [hQ])) (fun Q hQ ↦ hrot₂ Q (by simp [hQ])) hmap.2)

/-- Sharpness witness for Theorem 9 (`\label{thm:haah-construction}`, `main.tex:625`):
in the full Haah algebra `H`, the conjugation matrices `Q_k ∈ SU(2)` are determined only up to
right-multiplication by diagonal `Z`-rotations (not merely global scalar phases), witnessed by
`Q₁ = I` and `Q₂ = iZ ∈ SU(2)`, which yield identical primitive factors `Q₁ w̃ Q₁† = Q₂ w̃ Q₂†`
even though `Q₂` is not a scalar multiple of `Q₁`. -/
theorem haah_decomposition_z_gauge_witness :
    ∃ Q₁ Q₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      haahPrimitiveFactor Q₁ = haahPrimitiveFactor Q₂ ∧
      ∀ ζ : ℂ, (Q₂ : Matrix (Fin 2) (Fin 2) ℂ) ≠ ζ • (Q₁ : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hIZ : pauliIZ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliIZ_apply, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
          RCLike.star_def]
    · rw [Matrix.det_fin_two, pauliIZ_apply]; simp
  refine ⟨1, ⟨pauliIZ, hIZ⟩, ?_, ?_⟩
  · funext w
    ext i j
    fin_cases i <;> fin_cases j
    · simp [haahPrimitiveFactor_apply, tildeW_eq, pauliIZ_apply, Matrix.mul_apply,
        Matrix.star_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two,
        RCLike.star_def]
      linear_combination (w : ℂ) * Complex.I_sq
    · simp [haahPrimitiveFactor_apply, tildeW_eq, pauliIZ_apply, Matrix.mul_apply,
        Matrix.star_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two,
        RCLike.star_def]
    · simp [haahPrimitiveFactor_apply, tildeW_eq, pauliIZ_apply, Matrix.mul_apply,
        Matrix.star_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two,
        RCLike.star_def]
    · simp [haahPrimitiveFactor_apply, tildeW_eq, pauliIZ_apply, Matrix.mul_apply,
        Matrix.star_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two,
        RCLike.star_def]
      linear_combination ((w : ℂ)⁻¹) * Complex.I_sq
  · intro ζ hζ
    have h00 := congrFun (congrFun hζ 0) 0
    have h11 := congrFun (congrFun hζ 1) 1
    simp only [Submonoid.coe_one, pauliIZ_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one] at h00 h11
    have hcontra : Complex.I = -Complex.I := h00.trans h11.symm
    have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination hcontra
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero h2I


end

end Papers.arxiv_2303_11077
