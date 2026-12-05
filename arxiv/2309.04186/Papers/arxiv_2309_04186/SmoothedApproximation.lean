module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Chatzakos, Gergely Harcos, Ikuya
   Kaneko, "The Prime Geodesic Theorem in Arithmetic Progressions", arXiv:2309.04186 (v1),
   https://arxiv.org/abs/2309.04186v1 (DOI: https://doi.org/10.1093/imrn/rnae198). Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.NumberTheory.LFunctions.QuadraticConvexity
public import Papers.arxiv_2309_04186.HyperbolicGeodesics
public import Papers.arxiv_2309_04186.ZagierLSeries

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ContourShift
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.LSeries.SmoothedSum

/-!
# Zagier $L$-Series Reality, $\Psi_\Gamma^\star$, and Cahen--Mellin Smoothed Approximation

This module bridges the hyperbolic geodesic counting function $\Psi_\Gamma(x; p, a)$ and Zagier's
$L$-series $L(s, \delta)$ / $L^p(s, \delta)$:

1. **Reality at $s = 1$**: shows that $L(1, \delta)$ and $L^p(1, \delta)$ have vanishing imaginary
   part for every positive nonsquare discriminant $\delta \equiv 0, 1 \pmod 4$ and prime $p$.
2. **Zagier $L$-series expansion of $\Psi_\Gamma(x; p, a)$**: rewrites the class-number expansion
   of $\Psi_\Gamma(x; p, a)$ as
   $2 \sum_{3 \le t \le X,\, t \equiv a \pmod p} \sqrt{t^2 - 4}\, L(1, t^2 - 4)$ via the canonical
   bijection between Pell discriminants $d$ ($t^2 - d u^2 = 4$) and divisors $u$ of the conductor
   of $t^2 - 4$.
3. **Removed geodesic sum $\Psi_\Gamma^\star(x; p^n, r)$**: defines $\Psi_\Gamma^\star(x; p^n, r)$
   and proves its short-interval difference identity on $(X, X']$.
4. **Cahen--Mellin smoothed approximation**: defines the exponentially smoothed sum
   $\Lambda_V^p(\delta) = \sum_{q \ge 1,\, (q, p) = 1} (\lambda_q(\delta) / q) e^{-q/V}$, proves
   its vertical contour-shift representation across the simple pole of $\Gamma(s)$ at $s = 0$, and
   deduces the uniform bound
   $|L^p(1, \delta) - \Lambda_V^p(\delta)| \le C \delta^{\theta + \varepsilon} V^{-1/2}$
   for every admissible quadratic critical-line exponent $\theta$.

## Main declarations

- `Papers.arxiv_2309_04186.zagierLSeries_one_im_eq_zero`,
  `Papers.arxiv_2309_04186.zagierLSeriesRemoved_one_im_eq_zero`.
- `Papers.arxiv_2309_04186.psiGamma_eq_sum_zagierLSeries_complex`,
  `Papers.arxiv_2309_04186.psiGamma_eq_sum_zagierLSeries`.
- `Papers.arxiv_2309_04186.psiGammaStar`, `Papers.arxiv_2309_04186.psiGammaStar_def`,
  `Papers.arxiv_2309_04186.psiGammaStar_sub_eq`.
- `Papers.arxiv_2309_04186.smoothedZagierSum`, `Papers.arxiv_2309_04186.smoothedZagierSum_def`,
  `Papers.arxiv_2309_04186.summable_smoothedZagierSum`,
  `Papers.arxiv_2309_04186.smoothedZagierSum_eq_zagierLSeriesRemoved_add_verticalIntegral`,
  `Papers.arxiv_2309_04186.abs_zagierLSeriesRemoved_one_sub_smoothedZagierSum_le`.

## Source correspondence

- arXiv:2309.04186v1: Eq. (2.2) (line 206), Eq. (2.4) (line 245),
  and the Cahen--Mellin smoothed approximation in Proposition 2.2 (lines 256--278).
-/

public section

namespace Papers.arxiv_2309_04186

open Complex Filter MeasureTheory Set Topology
open TauCeti.Multiquadratic
open scoped Real

/-! ### Section 1: Reality of `zagierLSeries 1 δ` and `zagierLSeriesRemoved p 1 δ` -/

private lemma LFunction_fundamentalDiscriminantChar_one_im_eq_zero {D : ℤ} (hD1 : 1 < D)
    (hD : Int.IsFundamentalDiscr D) :
    (@DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs
      ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) 1).im = 0 := by
  have : NeZero D.natAbs := hD.neZero_natAbs
  have hDpos : 0 < D := by omega
  have hDns : ¬ IsSquare D := fun ⟨r, hr⟩ ↦
    hD.not_isSquare_rat hD1.ne' ⟨(r : ℚ), by exact_mod_cast hr⟩
  have hcnf := TauCeti.QuadraticOrder.narrowClassNumber_mul_log_fundamentalPellUnit_eq
    (d := D) (D := D) (f := 1) hDpos hDns hD (by decide) (by ring)
  simp only [Nat.primeFactors_one, Finset.prod_empty, mul_one] at hcnf
  have him := congrArg Complex.im hcnf
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hDpos)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_im,
    Complex.im_ofReal_mul] at him
  exact (mul_eq_zero.mp him.symm).resolve_left hsqrt_pos.ne'

private lemma discr_decomp_spec {δ : ℤ} (hpos : 0 < δ) (hmod : δ % 4 = 0 ∨ δ % 4 = 1)
    (hnsq : ¬ IsSquare δ) :
    1 < fundDiscr δ ∧ Int.IsFundamentalDiscr (fundDiscr δ) ∧ 1 ≤ conductor δ ∧
      δ = fundDiscr δ * (conductor δ : ℤ) ^ 2 :=
  ⟨one_lt_fundDiscr hpos hmod hnsq, isFundamentalDiscr_fundDiscr hpos hmod hnsq,
    one_le_conductor hpos hmod hnsq, fundDiscr_mul_conductor_sq hpos hmod hnsq⟩

/-- For every positive nonsquare discriminant `δ ≡ 0, 1 (mod 4)`, `zagierLSeries 1 δ` is real
(its imaginary part vanishes). -/
theorem zagierLSeries_one_im_eq_zero {δ : ℤ} (hpos : 0 < δ) (hmod : δ % 4 = 0 ∨ δ % 4 = 1)
    (hnsq : ¬ IsSquare δ) : (zagierLSeries 1 δ).im = 0 := by
  set D := fundDiscr δ
  set l := conductor δ
  obtain ⟨hD1, hD, hl, hδ⟩ := discr_decomp_spec hpos hmod hnsq
  rw [zagierLSeries_one_eq_sum hD1 hD hl hδ, Complex.im_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hL_im := LFunction_fundamentalDiscriminantChar_one_im_eq_zero hD1 hD
  have hprod_real :
      (∏ q ∈ (l / u).primeFactors,
          (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) q) /
            (q : ℂ))) =
        ((∏ q ∈ (l / u).primeFactors,
          (1 - (fundamentalDiscriminantChar D hD q : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    simp [MulChar.ringHomComp_apply]
  have hu_inv : (u : ℂ)⁻¹ = (((u : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hprod_real, hu_inv, Complex.im_ofReal_mul, Complex.im_mul_ofReal, hL_im, zero_mul, mul_zero]

/-- For every prime `p` and positive nonsquare discriminant `δ ≡ 0, 1 (mod 4)`,
`zagierLSeriesRemoved p 1 δ` is real (its imaginary part vanishes). -/
theorem zagierLSeriesRemoved_one_im_eq_zero {p : ℕ} (hp : p.Prime) {δ : ℤ} (hpos : 0 < δ)
    (hmod : δ % 4 = 0 ∨ δ % 4 = 1) (hnsq : ¬ IsSquare δ) :
    (zagierLSeriesRemoved p 1 δ).im = 0 := by
  set D := fundDiscr δ
  set l := conductor δ
  obtain ⟨hD1, hD, hl, hδ⟩ := discr_decomp_spec hpos hmod hnsq
  have hrel := zagierLSeries_one_eq_mul_zagierLSeriesRemoved hp hD1 hD hl hδ
  let c : ℝ :=
    (∑ j ∈ Finset.range (l.factorization p), ((p : ℝ) ^ j)⁻¹) +
      ((p : ℝ) ^ (l.factorization p))⁻¹ *
        (1 - (fundamentalDiscriminantChar D hD p : ℝ) / (p : ℝ))⁻¹
  have hc_cast :
      (c : ℂ) =
        (∑ j ∈ Finset.range (l.factorization p), ((p : ℂ) ^ j)⁻¹) +
          ((p : ℂ) ^ (l.factorization p))⁻¹ *
            (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) p) /
              (p : ℂ))⁻¹ := by
    dsimp only [c]
    push_cast
    simp [MulChar.ringHomComp_apply]
  have hc_pos : 0 < c := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (l.factorization p), ((p : ℝ) ^ j)⁻¹ :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    have hpow_pos : 0 < ((p : ℝ) ^ (l.factorization p))⁻¹ := by
      have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      positivity
    have hfac_pos : 0 < 1 - (fundamentalDiscriminantChar D hD p : ℝ) / (p : ℝ) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hχ_le : (fundamentalDiscriminantChar D hD p : ℝ) ≤ 1 := by
        rcases fundamentalDiscriminantChar_isQuadratic hD p with h | h | h <;> rw [h] <;> norm_num
      have hdiv_lt : (fundamentalDiscriminantChar D hD p : ℝ) / (p : ℝ) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      linarith
    dsimp only [c]
    linarith [mul_pos hpow_pos (inv_pos.mpr hfac_pos)]
  rw [← hc_cast] at hrel
  have him := congrArg Complex.im hrel
  rw [zagierLSeries_one_im_eq_zero hpos hmod hnsq, Complex.im_ofReal_mul] at him
  exact (mul_eq_zero.mp him.symm).resolve_left hc_pos.ne'

/-! ### Section 2: Zagier $L$-Series Expansion of `psiGamma` -/

private lemma inner_sum_pellDiscriminants_eq_zagierLSeries {t : ℕ} (ht : 3 ≤ t) :
    (∑ d ∈ (pellDiscriminants t).attach,
      have : NeZero d.1.natAbs :=
        ⟨Int.natAbs_ne_zero.mpr (pos_of_mem_pellDiscriminants d.2).ne'⟩
      (Real.sqrt (d.1 : ℝ) : ℂ) *
        DirichletCharacter.LFunction
          (TauCeti.kroneckerChar ℂ d.1
            (by simpa [Int.ModEq] using mod_four_of_mem_pellDiscriminants d.2)
            (pos_of_mem_pellDiscriminants d.2).ne') 1) =
      (Real.sqrt ((t : ℝ) ^ 2 - 4) : ℂ) * zagierLSeries 1 ((t : ℤ) ^ 2 - 4) := by
  set δ : ℤ := (t : ℤ) ^ 2 - 4
  have hpos : 0 < δ := sq_sub_four_pos ht
  have hmod : δ % 4 = 0 ∨ δ % 4 = 1 := sq_sub_four_emod_four t
  have hnsq : ¬ IsSquare δ := not_isSquare_sq_sub_four ht
  set D := fundDiscr δ
  set l := conductor δ
  have hD1 : 1 < D := one_lt_fundDiscr hpos hmod hnsq
  have hD : Int.IsFundamentalDiscr D := isFundamentalDiscr_fundDiscr hpos hmod hnsq
  have hl : 1 ≤ l := one_le_conductor hpos hmod hnsq
  have hδ : δ = D * (l : ℤ) ^ 2 := fundDiscr_mul_conductor_sq hpos hmod hnsq
  have : NeZero D.natAbs := hD.neZero_natAbs
  rw [zagierLSeries_one_eq_sum hD1 hD hl hδ, Finset.mul_sum]
  symm
  have hmem : ∀ u ∈ l.divisors, D * ((l / u : ℕ) : ℤ) ^ 2 ∈ pellDiscriminants t := by
    intro u hu
    have hu_dvd := (Nat.mem_divisors.mp hu).1
    have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu
    have hlu_pos : 0 < l / u := Nat.div_pos (Nat.le_of_dvd (by omega) hu_dvd) hu_pos
    have hdu_eq : (D * ((l / u : ℕ) : ℤ) ^ 2) * (u : ℤ) ^ 2 = δ := by
      have hlu_mul : ((l / u : ℕ) : ℤ) * (u : ℤ) = (l : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hu_dvd
      calc (D * ((l / u : ℕ) : ℤ) ^ 2) * (u : ℤ) ^ 2
          = D * (((l / u : ℕ) : ℤ) * (u : ℤ)) ^ 2 := by ring
        _ = D * (l : ℤ) ^ 2 := by rw [hlu_mul]
        _ = δ := hδ.symm
    have hd_mod : (D * ((l / u : ℕ) : ℤ) ^ 2) % 4 = 0 ∨ (D * ((l / u : ℕ) : ℤ) ^ 2) % 4 = 1 := by
      rw [mul_comm]
      exact hD.isQuadraticDiscr.sq_mul (l / u)
    exact mem_pellDiscriminants.mpr
      ⟨mul_pos (by omega) (pow_pos (Int.natCast_pos.mpr hlu_pos) 2), hd_mod, u, hu_pos,
        by linarith [hdu_eq]⟩
  refine Finset.sum_bij (fun u hu ↦ ⟨D * ((l / u : ℕ) : ℤ) ^ 2, hmem u hu⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
  · intro u₁ hu₁ u₂ hu₂ heq
    have hval : D * ((l / u₁ : ℕ) : ℤ) ^ 2 = D * ((l / u₂ : ℕ) : ℤ) ^ 2 :=
      congrArg Subtype.val heq
    have hsq : ((l / u₁ : ℕ) : ℤ) ^ 2 = ((l / u₂ : ℕ) : ℤ) ^ 2 :=
      mul_left_cancel₀ (by omega : D ≠ 0) hval
    have hq_eq : l / u₁ = l / u₂ :=
      Nat.pow_left_injective (by decide : 2 ≠ 0) (by exact_mod_cast hsq)
    have hlu_pos : 0 < l / u₁ :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hu₁).1)
        (Nat.pos_of_mem_divisors hu₁)
    have h1 := Nat.div_mul_cancel (Nat.mem_divisors.mp hu₁).1
    have h2 := Nat.div_mul_cancel (Nat.mem_divisors.mp hu₂).1
    rw [hq_eq] at h1
    exact Nat.eq_of_mul_eq_mul_left (hq_eq ▸ hlu_pos) (h1.trans h2.symm)
  · intro d _
    obtain ⟨hd_pos, hd_mod, u, hu_pos, hsol⟩ := mem_pellDiscriminants.mp d.2
    have hd_nsq : ¬ IsSquare d.1 := not_isSquare_of_mem_pellDiscriminants d.2
    set D' := fundDiscr d.1
    set f := conductor d.1
    have hD'1 := one_lt_fundDiscr hd_pos hd_mod hd_nsq
    have hD' := isFundamentalDiscr_fundDiscr hd_pos hd_mod hd_nsq
    have hf := one_le_conductor hd_pos hd_mod hd_nsq
    have hd_eq : d.1 = D' * (f : ℤ) ^ 2 := fundDiscr_mul_conductor_sq hd_pos hd_mod hd_nsq
    have hδ_eq : δ = D' * ((f * u : ℕ) : ℤ) ^ 2 := by
      have hdu : d.1 * (u : ℤ) ^ 2 = δ := by dsimp only [δ]; linarith
      rw [← hdu, hd_eq]
      push_cast
      ring
    have hD_eq : D = D' := fundDiscr_eq_of_eq_mul_sq hD'1 hD' (Nat.mul_pos hf hu_pos) hδ_eq
    have hl_eq : l = f * u := conductor_eq_of_eq_mul_sq hD'1 hD' (Nat.mul_pos hf hu_pos) hδ_eq
    have hu_mem : u ∈ l.divisors := Nat.mem_divisors.mpr ⟨⟨f, by rw [hl_eq, mul_comm]⟩, by omega⟩
    refine ⟨u, hu_mem, Subtype.ext ?_⟩
    change D * ((l / u : ℕ) : ℤ) ^ 2 = d.1
    rw [hD_eq, hl_eq, Nat.mul_div_cancel f hu_pos, ← hd_eq]
  · intro u hu
    have hu_dvd := (Nat.mem_divisors.mp hu).1
    have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu
    have hlu_pos : 0 < l / u := Nat.div_pos (Nat.le_of_dvd (by omega) hu_dvd) hu_pos
    set d : ℤ := D * ((l / u : ℕ) : ℤ) ^ 2
    have hd_mem : d ∈ pellDiscriminants t := hmem u hu
    have hd_pos : 0 < d := pos_of_mem_pellDiscriminants hd_mem
    have hd_mod : d % 4 = 0 ∨ d % 4 = 1 := mod_four_of_mem_pellDiscriminants hd_mem
    have hd_nsq : ¬ IsSquare d := not_isSquare_of_mem_pellDiscriminants hd_mem
    have : NeZero d.natAbs := ⟨Int.natAbs_ne_zero.mpr hd_pos.ne'⟩
    have hdu_r : (t : ℝ) ^ 2 - 4 = (d : ℝ) * (u : ℝ) ^ 2 := by
      have hlu_mul : ((l / u : ℕ) : ℤ) * (u : ℤ) = (l : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hu_dvd
      have hdu_z : (t : ℤ) ^ 2 - 4 = d * (u : ℤ) ^ 2 := by
        calc (t : ℤ) ^ 2 - 4 = D * (l : ℤ) ^ 2 := hδ
          _ = D * (((l / u : ℕ) : ℤ) * (u : ℤ)) ^ 2 := by rw [hlu_mul]
          _ = d * (u : ℤ) ^ 2 := by dsimp only [d]; ring
      exact_mod_cast hdu_z
    have hsqrt_eq : Real.sqrt ((t : ℝ) ^ 2 - 4) * (u : ℝ)⁻¹ = Real.sqrt (d : ℝ) := by
      have huR : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
      rw [hdu_r, Real.sqrt_mul (by exact_mod_cast hd_pos.le),
        Real.sqrt_sq (Nat.cast_nonneg u), mul_inv_cancel_right₀ huR]
    have hL_eq := TauCeti.QuadraticOrder.LFunction_kroneckerChar_one_eq_mul_prod
      (d := d) (D := D) (f := l / u) hd_pos hd_mod hd_nsq hD hlu_pos (by dsimp only [d]; ring)
    have hsqrt_c : (Real.sqrt ((t : ℝ) ^ 2 - 4) : ℂ) * (u : ℂ)⁻¹ = (Real.sqrt (d : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using
        congrArg Complex.ofReal hsqrt_eq
    have hprod_eq :
        (∏ q ∈ (l / u).primeFactors,
            (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) q) /
              (q : ℂ))) =
          ∏ q ∈ (l / u).primeFactors,
            (1 - ((fundamentalDiscriminantChar D hD q : ℤ) : ℂ) / (q : ℂ)) :=
      Finset.prod_congr rfl fun q _ ↦ by simp [MulChar.ringHomComp_apply]
    change _ = (Real.sqrt (d : ℝ) : ℂ) *
      DirichletCharacter.LFunction (TauCeti.kroneckerChar ℂ d
        (by simpa [Int.ModEq] using hd_mod) hd_pos.ne') 1
    rw [hL_eq, hprod_eq, ← mul_assoc, hsqrt_c]

/-- Complex Zagier $L$-series expansion of `psiGamma x p a`:
for every `x ≥ 1`, `p : ℕ`, and `a : ℤ`, with `X = √x + 1 / √x`,
`(psiGamma x p a : ℂ) = 2 ∑_{3 ≤ t ≤ ⌊X⌋₊, t ≡ a (mod p)} √(t² - 4) L(1, t² - 4)`. -/
theorem psiGamma_eq_sum_zagierLSeries_complex {x : ℝ} (hx : 1 ≤ x) (p : ℕ) (a : ℤ) :
    let X := Real.sqrt x + 1 / Real.sqrt x
    (psiGamma x p a : ℂ) =
      2 * ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ a [ZMOD (p : ℤ)]),
        (Real.sqrt ((t : ℝ) ^ 2 - 4) : ℂ) * zagierLSeries 1 ((t : ℤ) ^ 2 - 4) := by
  intro X
  rw [psiGamma_eq_sum_LFunction_one hx p a]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  exact inner_sum_pellDiscriminants_eq_zagierLSeries
    (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1

/-- Real Zagier $L$-series expansion of `psiGamma x p a`:
for every `x ≥ 1`, `p : ℕ`, and `a : ℤ`, with `X = √x + 1 / √x`,
`psiGamma x p a = 2 ∑_{3 ≤ t ≤ ⌊X⌋₊, t ≡ a (mod p)} √(t² - 4) (L(1, t² - 4)).re`. -/
theorem psiGamma_eq_sum_zagierLSeries {x : ℝ} (hx : 1 ≤ x) (p : ℕ) (a : ℤ) :
    let X := Real.sqrt x + 1 / Real.sqrt x
    psiGamma x p a =
      2 * ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ a [ZMOD (p : ℤ)]),
        Real.sqrt ((t : ℝ) ^ 2 - 4) * (zagierLSeries 1 ((t : ℤ) ^ 2 - 4)).re := by
  intro X
  have hc := congrArg Complex.re (psiGamma_eq_sum_zagierLSeries_complex hx p a)
  rw [Complex.ofReal_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
    Complex.re_sum] at hc
  refine hc.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Complex.re_ofReal_mul]

/-! ### Section 3: The $p$-Removed Geodesic Sum `psiGammaStar` -/

/-- The $p$-removed Chebyshev geodesic sum
`Ψ_Γ^⋆(x; p^n, r) = 2 ∑_{3 ≤ t ≤ ⌊√x + 1/√x⌋₊, t ≡ r (mod p^n)} √(t² - 4) (L^p(1, t² - 4)).re`. -/
@[expose] noncomputable def psiGammaStar (x : ℝ) (p n : ℕ) (r : ℤ) : ℝ :=
  let X := Real.sqrt x + 1 / Real.sqrt x
  2 * ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
    Real.sqrt ((t : ℝ) ^ 2 - 4) * (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re

/-- Definitional unfolding of `psiGammaStar`. -/
lemma psiGammaStar_def (x : ℝ) (p n : ℕ) (r : ℤ) :
    psiGammaStar x p n r =
      let X := Real.sqrt x + 1 / Real.sqrt x
      2 * ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
        Real.sqrt ((t : ℝ) ^ 2 - 4) * (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re :=
  rfl

/-- Short-interval difference identity for `psiGammaStar`: for `1 ≤ x` and `0 ≤ u`, with
`X = √x + 1 / √x` and `X' = √(x + u) + 1 / √(x + u)`,
`psiGammaStar (x + u) p n r - psiGammaStar x p n r` is the sum over `⌊X⌋₊ < t ≤ ⌊X'⌋₊`. -/
theorem psiGammaStar_sub_eq {x u : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) (p n : ℕ) (r : ℤ) :
    let X := Real.sqrt x + 1 / Real.sqrt x
    let X' := Real.sqrt (x + u) + 1 / Real.sqrt (x + u)
    psiGammaStar (x + u) p n r - psiGammaStar x p n r =
      2 * ∑ t ∈ (Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
        Real.sqrt ((t : ℝ) ^ 2 - 4) * (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re := by
  intro X X'
  have hsx1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hsx0 : 0 < Real.sqrt x := lt_of_lt_of_le zero_lt_one hsx1
  have hsxu1 : 1 ≤ Real.sqrt (x + u) := Real.one_le_sqrt.mpr (by linarith)
  have hsxu0 : 0 < Real.sqrt (x + u) := lt_of_lt_of_le zero_lt_one hsxu1
  have hsq_le : Real.sqrt x ≤ Real.sqrt (x + u) := Real.sqrt_le_sqrt (by linarith)
  have h2X : (2 : ℝ) ≤ X := by
    dsimp only [X]
    have hsq_nn : 0 ≤ (Real.sqrt x - 1) ^ 2 := sq_nonneg _
    have hmul : 2 * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x + 1 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul hsx0.le
    rw [mul_div_cancel_right₀ _ hsx0.ne', add_div, mul_div_cancel_right₀ _ hsx0.ne'] at hdiv
    exact hdiv
  have hXX' : X ≤ X' := by
    dsimp only [X, X']
    have hdiff : (Real.sqrt (x + u) + 1 / Real.sqrt (x + u)) - (Real.sqrt x + 1 / Real.sqrt x) =
        (Real.sqrt (x + u) - Real.sqrt x) * (1 - 1 / (Real.sqrt (x + u) * Real.sqrt x)) := by
      field_simp [hsx0.ne', hsxu0.ne']
      ring
    have hprod1 : 1 ≤ Real.sqrt (x + u) * Real.sqrt x := by nlinarith
    have hfac_nn : 0 ≤ 1 - 1 / (Real.sqrt (x + u) * Real.sqrt x) := by
      rw [sub_nonneg, div_le_one (lt_of_lt_of_le zero_lt_one hprod1)]
      exact hprod1
    linarith [mul_nonneg (sub_nonneg.mpr hsq_le) hfac_nn]
  have h2_le_fl : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast h2X)
  have hfl_le : ⌊X⌋₊ ≤ ⌊X'⌋₊ := Nat.floor_mono hXX'
  have hunion : Finset.Icc 3 ⌊X'⌋₊ = Finset.Icc 3 ⌊X⌋₊ ∪ Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊ := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 3 ⌊X⌋₊) (Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊) :=
    Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at ht1 ht2
      omega
  rw [psiGammaStar_def, psiGammaStar_def]
  change 2 * ∑ t ∈ (Finset.Icc 3 ⌊X'⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
      Real.sqrt ((t : ℝ) ^ 2 - 4) * (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re -
    2 * ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
      Real.sqrt ((t : ℝ) ^ 2 - 4) * (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re = _
  rw [hunion, Finset.filter_union,
    Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  ring

/-! ### Section 4: Smoothed Sum `smoothedZagierSum` and Cahen--Mellin Contour Shift -/

/-- The exponentially smoothed Zagier sum
`Λ_V^p(δ) = ∑_{q ≥ 1, (q, p) = 1} (λ_q(δ) / q) exp(-q / V)`. -/
@[expose] noncomputable def smoothedZagierSum (p : ℕ) (V : ℝ) (δ : ℤ) : ℝ :=
  ∑' q : ℕ, if 1 ≤ q ∧ q.Coprime p then
    zagierCoeff q δ / (q : ℝ) * Real.exp (-(q : ℝ) / V)
  else 0

/-- Definitional unfolding of `smoothedZagierSum`. -/
lemma smoothedZagierSum_def (p : ℕ) (V : ℝ) (δ : ℤ) :
    smoothedZagierSum p V δ =
      ∑' q : ℕ, if 1 ≤ q ∧ q.Coprime p then
        zagierCoeff q δ / (q : ℝ) * Real.exp (-(q : ℝ) / V)
      else 0 :=
  rfl

/-- Absolute summability of the series defining `smoothedZagierSum p V δ` for `V > 0` and any
positive nonsquare discriminant `δ ≡ 0, 1 (mod 4)`. -/
theorem summable_smoothedZagierSum (p : ℕ) {V : ℝ} (hV : 0 < V) {δ : ℤ} (hpos : 0 < δ)
    (hmod : δ % 4 = 0 ∨ δ % 4 = 1) (hnsq : ¬ IsSquare δ) :
    Summable (fun q : ℕ ↦ if 1 ≤ q ∧ q.Coprime p then
      zagierCoeff q δ / (q : ℝ) * Real.exp (-(q : ℝ) / V) else 0) := by
  set l := conductor δ
  set M : ℝ := (l : ℝ) * (l.divisors.card : ℝ)
  obtain ⟨hD1, hD, hl, hδ⟩ := discr_decomp_spec hpos hmod hnsq
  have hM_nn : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hr_lt : Real.exp (-1 / V) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hV)
  have hgeom : Summable (fun q : ℕ ↦ M * (Real.exp (-1 / V)) ^ q) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left M
  refine Summable.of_norm_bounded hgeom fun q ↦ ?_
  split_ifs with hq
  · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
    have hcoeff : |zagierCoeff q δ| ≤ M := abs_zagierCoeff_le hD1 hD hl hδ
    have hexp : Real.exp (-(q : ℝ) / V) = (Real.exp (-1 / V)) ^ q := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hq1),
      abs_of_pos (Real.exp_pos _), hexp]
    have hdiv_le : |zagierCoeff q δ| / (q : ℝ) ≤ M :=
      (div_le_self (abs_nonneg _) hq1).trans hcoeff
    exact mul_le_mul_of_nonneg_right hdiv_le (by positivity)
  · rw [norm_zero]
    exact mul_nonneg hM_nn (pow_nonneg (Real.exp_pos _).le q)

private lemma inv_ofReal_cpow_neg {V : ℝ} (hV : 0 < V) (s : ℂ) :
    ((V⁻¹ : ℝ) : ℂ) ^ (-s) = (V : ℂ) ^ s := by
  have hV_ne : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  have hVinv_ne : ((V⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr hV).ne'
  rw [Complex.cpow_def_of_ne_zero hVinv_ne, Complex.cpow_def_of_ne_zero hV_ne,
    ← Complex.ofReal_log (inv_pos.mpr hV).le, Real.log_inv, Complex.ofReal_neg,
    Complex.ofReal_log hV.le, neg_mul_neg]

private lemma smoothedZagierSum_eq_verticalIntegral_one {p : ℕ} (hp : p.Prime) {V : ℝ} (hV : 0 < V)
    {δ : ℤ} (hpos : 0 < δ) (hmod : δ % 4 = 0 ∨ δ % 4 = 1) (hnsq : ¬ IsSquare δ) :
    (smoothedZagierSum p V δ : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (V : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) *
          Complex.Gamma ((1 : ℂ) + (t : ℂ) * I) *
          zagierLSeriesRemoved p (1 + ((1 : ℂ) + (t : ℂ) * I)) δ := by
  set l := conductor δ
  set M : ℝ := (l : ℝ) * (l.divisors.card : ℝ)
  obtain ⟨hD1, hD, hl, hδ⟩ := discr_decomp_spec hpos hmod hnsq
  have hM_nn : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let a : ℕ → ℂ := fun q ↦
    if 1 ≤ q ∧ q.Coprime p then (zagierCoeff q δ : ℂ) / (q : ℂ) else 0
  have ha_pos : ∀ q : ℕ, a q = 0 ∨ 0 < (q : ℝ) := fun q ↦ by
    rcases eq_or_ne q 0 with rfl | hq0
    · left; simp [a]
    · right; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
  have ha_sum : Summable (fun q : ℕ ↦ ‖a q‖ / (q : ℝ) ^ (1 : ℝ)) := by
    have hdom : Summable (fun q : ℕ ↦ M * (1 / (q : ℝ) ^ (2 : ℕ))) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left M
    refine Summable.of_nonneg_of_le (fun q ↦ div_nonneg (norm_nonneg _) (by positivity))
      (fun q ↦ ?_) hdom
    dsimp only [a]
    split_ifs with hq
    · have hcoeff : |zagierCoeff q δ| ≤ M := abs_zagierCoeff_le hD1 hD hl hδ
      rw [Real.rpow_one, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
        div_div, ← sq, mul_one_div]
      exact div_le_div_of_nonneg_right hcoeff (sq_nonneg _)
    · simp only [norm_zero, zero_div]
      exact mul_nonneg hM_nn (one_div_nonneg.mpr (sq_nonneg _))
  have hmel := TauCeti.hasSum_mellinInv_Gamma_mul ha_pos zero_lt_one ha_sum (inv_pos.mpr hV)
  have hcast :
      (smoothedZagierSum p V δ : ℂ) = ∑' q : ℕ, a q * (Real.exp (-(q : ℝ) * V⁻¹) : ℂ) := by
    rw [smoothedZagierSum_def, Complex.ofReal_tsum]
    refine tsum_congr fun q ↦ ?_
    dsimp only [a]
    split_ifs
    · rw [div_eq_mul_inv (-(q : ℝ)) V]
      push_cast
      rfl
    · simp
  rw [hcast, hmel.tsum_eq, mellinInv, Complex.real_smul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  set s : ℂ := (1 : ℂ) + (t : ℂ) * I
  have hs_cast : ((1 : ℝ) : ℂ) + (t : ℂ) * I = s := by simp [s]
  have hs_re : 1 < (1 + s).re := by simp [s]
  have htsum : ∑' q : ℕ, a q / ((q : ℝ) : ℂ) ^ s = zagierLSeriesRemoved p (1 + s) δ := by
    have hL := hasSum_zagierLSeriesRemoved_of_one_lt_re hp hs_re hpos hmod hnsq
    rw [← hL.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    dsimp only [a]
    split_ifs with hq
    · have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq_pow : (q : ℂ) * (q : ℂ) ^ s = (q : ℂ) ^ (1 + s) := by
        rw [Complex.cpow_add 1 s hqC, Complex.cpow_one]
      rw [Complex.ofReal_natCast, div_div, hq_pow]
    · simp
  rw [hs_cast, smul_eq_mul, inv_ofReal_cpow_neg hV s, htsum, mul_assoc]

/-- **Cahen--Mellin vertical contour-shift identity** for `smoothedZagierSum`:
for every prime `p`, positive nonsquare discriminant `δ ≡ 0, 1 (mod 4)`, and `V ≥ 1`, shifting the
vertical line from `Re s = 1` to `Re s = -1 / 2` across the simple pole of `Γ(s)` at `s = 0` gives
`Λ_V^p(δ) = L^p(1, δ) + (1 / 2π) ∫ V^{-1/2 + it} Γ(-1/2 + it) L^p(1/2 + it, δ) dt`. -/
theorem smoothedZagierSum_eq_zagierLSeriesRemoved_add_verticalIntegral {p : ℕ} (hp : p.Prime)
    {V : ℝ} (hV : 1 ≤ V) {δ : ℤ} (hpos : 0 < δ) (hmod : δ % 4 = 0 ∨ δ % 4 = 1)
    (hnsq : ¬ IsSquare δ) :
    Integrable (fun t : ℝ ↦
      (V : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        Complex.Gamma (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        zagierLSeriesRemoved p (1 + (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) δ) ∧
    (smoothedZagierSum p V δ : ℂ) =
      zagierLSeriesRemoved p 1 δ +
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, (V : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
            Complex.Gamma (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
            zagierLSeriesRemoved p (1 + (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) δ := by
  have hV0 : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have hV_ne : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV0.ne'
  set Φ : ℂ → ℂ := fun s ↦ (V : ℂ) ^ s * Complex.Gamma s * zagierLSeriesRemoved p (1 + s) δ
  set H : ℂ → ℂ := fun s ↦ (V : ℂ) ^ s * Complex.Gamma (s + 1) * zagierLSeriesRemoved p (1 + s) δ
  set R : ℂ := zagierLSeriesRemoved p 1 δ
  set U : Set ℂ := {s : ℂ | -(1 : ℝ) < s.re}
  set Ψ : ℂ → ℂ := fun s ↦ dslope H 0 s + R * (s + 2)⁻¹
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_nhds : U ∈ 𝓝 (0 : ℂ) := hU_open.mem_nhds (by simp [U])
  have hH_diff : DifferentiableOn ℂ H U := by
    intro s hs
    have hV_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (V : ℂ) ^ z) s :=
      Differentiable.const_cpow differentiable_id (Or.inl hV_ne) s
    have hG_diff : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + 1)) s := by
      refine (Complex.differentiableAt_Gamma (s + 1) fun k hk ↦ ?_).comp s
        (differentiableAt_id.add (differentiableAt_const 1))
      have hre := congrArg Complex.re hk
      simp only [add_re, one_re, neg_re, natCast_re] at hre
      have hs_gt : -(1 : ℝ) < s.re := hs
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hL_diff : DifferentiableAt ℂ (fun z : ℂ ↦ zagierLSeriesRemoved p (1 + z) δ) s :=
      ((differentiable_zagierLSeriesRemoved p δ).comp (differentiable_id.const_add 1)) s
    exact ((hV_diff.mul hG_diff).mul hL_diff).differentiableWithinAt
  have hΨ_diff_U : DifferentiableOn ℂ Ψ U := by
    have hd1 : DifferentiableOn ℂ (dslope H 0) U :=
      (Complex.differentiableOn_dslope hU_nhds).mpr hH_diff
    have hd2 : DifferentiableOn ℂ (fun s : ℂ ↦ R * (s + 2)⁻¹) U :=
      (differentiableOn_const R).mul
        ((differentiableOn_id.add (differentiableOn_const 2)).inv fun s hs h0 ↦ by
          have hre := congrArg Complex.re h0
          have hs_gt : -(1 : ℝ) < s.re := hs
          simp at hre
          linarith)
    exact hd1.add hd2
  have hstrip_sub : Complex.re ⁻¹' Icc (-1 / 2 : ℝ) 1 ⊆ U := fun s hs ↦ by
    change -(1 : ℝ) < s.re
    linarith [hs.1]
  have hH0 : H 0 = R := by simp [H, R]
  have hΨ_eq : ∀ s : ℂ, (-1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → s ≠ 0 →
      Ψ s = Φ s - R * ((s - 0)⁻¹ - (s + 2)⁻¹) := by
    intro s _ _ hs0
    have hHs : H s = s * Φ s := by
      dsimp only [H, Φ]
      rw [Complex.Gamma_add_one s hs0]
      ring
    dsimp only [Ψ]
    rw [dslope_of_ne _ hs0, slope_def_field, sub_zero, hHs, hH0]
    field_simp [hs0]
    ring
  have hdecay : ∃ B T₀ : ℝ, 0 < B ∧ |(0 : ℂ).im| + 1 ≤ T₀ ∧
      ∀ σ t : ℝ, σ ∈ Icc (-1 / 2 : ℝ) 1 → T₀ ≤ |t| →
        ‖Φ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B / (1 + t ^ 2) := by
    obtain ⟨C_s, A_s, B_s, hCs, _, hBs, hstrip⟩ :=
      exists_norm_zagierLSeriesRemoved_le_on_strip (1 / 2) 2 le_rfl
    set D := fundDiscr δ
    set l := conductor δ
    obtain ⟨hD1, hD, hl, hδ⟩ := discr_decomp_spec hpos hmod hnsq
    set m : ℕ := ⌈B_s⌉₊
    set K₀ : ℝ := V * (C_s * (l.divisors.card : ℝ) ^ 2 * (D.natAbs : ℝ) ^ A_s) *
      (2 * 6 ^ m * ((m + 3).factorial : ℝ))
    have hK₀_nn : 0 ≤ K₀ := by
      have h1 : 0 ≤ C_s * (l.divisors.card : ℝ) ^ 2 * (D.natAbs : ℝ) ^ A_s :=
        mul_nonneg (mul_nonneg hCs.le (sq_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have h2 : 0 ≤ (2 : ℝ) * 6 ^ m * ((m + 3).factorial : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) m)) (Nat.cast_nonneg _)
      exact mul_nonneg (mul_nonneg hV0.le h1) h2
    refine ⟨K₀ + 1, 1, by linarith, by simp, fun σ t hσ ht ↦ ?_⟩
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hVs : ‖(V : ℂ) ^ s‖ ≤ V := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hV0, show s.re = σ by simp [s]]
      calc V ^ σ ≤ V ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV hσ.2
        _ = V := Real.rpow_one V
    have hL_bd := hstrip p hp δ D l hD1 hD hl hδ (1 + s)
      (by simp [s]; linarith [hσ.1]) (by simp [s]; linarith [hσ.2])
    have h1s_im : |(1 + s).im| = |t| := by simp [s]
    rw [h1s_im] at hL_bd
    have hpow_le : (|t| + 4) ^ B_s ≤ (|t| + 5) ^ m := by
      calc (|t| + 4) ^ B_s
          ≤ (|t| + 5) ^ B_s := Real.rpow_le_rpow (by positivity) (by linarith) hBs
        _ ≤ (|t| + 5) ^ (m : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (Nat.le_ceil B_s)
        _ = (|t| + 5) ^ m := Real.rpow_natCast _ m
    have hG_bd := TauCeti.LFunctions.norm_Gamma_mul_pow_le_of_one_le_abs
      hσ.1 (by linarith [hσ.2]) ht m
    have hΦ_le : ‖Φ s‖ ≤ K₀ * (1 + t ^ 2)⁻¹ := by
      have hCD_nn : 0 ≤ C_s * (l.divisors.card : ℝ) ^ 2 * (D.natAbs : ℝ) ^ A_s :=
        mul_nonneg (mul_nonneg hCs.le (sq_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      dsimp only [Φ, K₀]
      rw [norm_mul, norm_mul]
      calc ‖(V : ℂ) ^ s‖ * ‖Complex.Gamma s‖ * ‖zagierLSeriesRemoved p (1 + s) δ‖
          ≤ V * ‖Complex.Gamma s‖ *
              (C_s * (l.divisors.card : ℝ) ^ 2 * (D.natAbs : ℝ) ^ A_s * (|t| + 4) ^ B_s) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hVs (norm_nonneg _)) hL_bd (norm_nonneg _)
              (mul_nonneg hV0.le (norm_nonneg _))
        _ ≤ V * ‖Complex.Gamma s‖ *
              (C_s * (l.divisors.card : ℝ) ^ 2 * (D.natAbs : ℝ) ^ A_s * (|t| + 5) ^ m) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hCD_nn)
              (mul_nonneg hV0.le (norm_nonneg _))
        _ = V * (C_s * (l.divisors.card : ℝ) ^ 2 * (D.natAbs : ℝ) ^ A_s) *
              (‖Complex.Gamma s‖ * (|t| + 5) ^ m) := by ring
        _ ≤ V * (C_s * (l.divisors.card : ℝ) ^ 2 * (D.natAbs : ℝ) ^ A_s) *
              (2 * 6 ^ m * ((m + 3).factorial : ℝ) * (1 + t ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hG_bd (mul_nonneg hV0.le hCD_nn)
        _ = (V * (C_s * (l.divisors.card : ℝ) ^ 2 * (D.natAbs : ℝ) ^ A_s) *
              (2 * 6 ^ m * ((m + 3).factorial : ℝ))) * (1 + t ^ 2)⁻¹ := by ring
    rw [div_eq_mul_inv]
    exact hΦ_le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hshift := TauCeti.LFunctions.vertical_contour_shift_simple_pole
    (Φ := Φ) (Ψ := Ψ) (a := (-1 / 2 : ℝ)) (b := 1) (s₀ := 0) (R := R)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hΨ_diff_U.mono hstrip_sub) hΨ_eq hdecay
  refine ⟨hshift.2.1, ?_⟩
  rw [smoothedZagierSum_eq_verticalIntegral_one hp hV0 hpos hmod hnsq]
  simpa only [Φ, Complex.ofReal_one] using hshift.2.2

/-- **Cahen--Mellin smoothed approximation bound** for `zagierLSeriesRemoved p 1 δ`:
given any admissible critical-line conductor exponent `θ` for real quadratic Dirichlet $L$-functions
and any `ε > 0`, there is a uniform constant `C > 0` (independent of `p`, `δ`, `V`) such that for
every prime `p`, positive nonsquare discriminant `δ ≡ 0, 1 (mod 4)`, and `V ≥ 1`,
`|(L^p(1, δ)).re - Λ_V^p(δ)| ≤ C * δ^(θ + ε) * V^(-1/2)`. -/
theorem abs_zagierLSeriesRemoved_one_sub_smoothedZagierSum_le {θ : ℝ}
    (hθ : DirichletCharacter.IsQuadraticCriticalLineExponent θ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ), p.Prime → ∀ (δ : ℤ), 0 < δ → (δ % 4 = 0 ∨ δ % 4 = 1) → ¬ IsSquare δ →
        ∀ (V : ℝ), 1 ≤ V →
          |(zagierLSeriesRemoved p 1 δ).re - smoothedZagierSum p V δ| ≤
            C * (δ : ℝ) ^ (θ + ε) * V ^ (-(1 / 2 : ℝ)) := by
  intro ε hε
  have hθ0 : 0 ≤ θ := hθ.1
  obtain ⟨A, hA, hε_bound⟩ := hθ.2
  obtain ⟨C₁, hC₁, hL_bound⟩ := hε_bound (ε / 2) (half_pos hε)
  obtain ⟨C₂, hC₂, hdiv_bound⟩ := TauCeti.exists_pos_card_divisors_le_rpow (half_pos hε)
  set m : ℕ := ⌈A⌉₊
  obtain ⟨hΓ_int, hΓ_bd⟩ := TauCeti.LFunctions.integrable_and_integral_norm_Gamma_mul_pow_le
    (σ := (-1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) m
  let C : ℝ :=
    (1 / (2 * Real.pi)) * (2 * C₁ * C₂ ^ 2) * (32 * 6 ^ m * ((m + 3).factorial : ℝ))
  have hC : 0 < C := by
    have hfac : (0 : ℝ) < ((m + 3).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    dsimp only [C]
    positivity
  refine ⟨C, hC, fun p hp δ hpos hmod hnsq V hV ↦ ?_⟩
  have hV0 : 0 < V := lt_of_lt_of_le zero_lt_one hV
  set D := fundDiscr δ
  set l := conductor δ
  obtain ⟨hD1, hD, hl, hδ⟩ := discr_decomp_spec hpos hmod hnsq
  obtain ⟨hΦ_int, hshift⟩ :=
    smoothedZagierSum_eq_zagierLSeriesRemoved_add_verticalIntegral hp hV hpos hmod hnsq
  set Φhalf : ℝ → ℂ := fun t ↦
    (V : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
      Complex.Gamma (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
      zagierLSeriesRemoved p (1 + (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) δ
  have hsub_eq :
      (smoothedZagierSum p V δ : ℂ) - zagierLSeriesRemoved p 1 δ =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, Φhalf t :=
    sub_eq_of_eq_add' hshift
  have hD_mul_l : (D : ℝ) ^ (θ + ε / 2) * (l.divisors.card : ℝ) ^ 2 ≤
      C₂ ^ 2 * (δ : ℝ) ^ (θ + ε) := by
    have hl_div : (l.divisors.card : ℝ) ^ 2 ≤ C₂ ^ 2 * ((l : ℝ) ^ 2) ^ (ε / 2) := by
      have h1 := hdiv_bound l
      have hsq : (l.divisors.card : ℝ) ^ 2 ≤ (C₂ * (l : ℝ) ^ (ε / 2)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      have hl_pow : ((l : ℝ) ^ (ε / 2)) ^ 2 = ((l : ℝ) ^ 2) ^ (ε / 2) := by
        rw [← Real.rpow_natCast ((l : ℝ) ^ (ε / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg l),
          ← Real.rpow_natCast (l : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg l), mul_comm]
      rw [mul_pow, hl_pow] at hsq
      exact hsq
    have hl2_ge1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      nlinarith
    have hD_nn : (0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ D)
    have hδ_r : (δ : ℝ) = (D : ℝ) * (l : ℝ) ^ 2 := by exact_mod_cast hδ
    have hδ_ge1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ δ)
    calc (D : ℝ) ^ (θ + ε / 2) * (l.divisors.card : ℝ) ^ 2
        ≤ (D : ℝ) ^ (θ + ε / 2) * (C₂ ^ 2 * ((l : ℝ) ^ 2) ^ (ε / 2)) := by gcongr
      _ ≤ (D : ℝ) ^ (θ + ε / 2) * (C₂ ^ 2 * ((l : ℝ) ^ 2) ^ (θ + ε / 2)) := by
          gcongr; linarith
      _ = C₂ ^ 2 * ((D : ℝ) ^ (θ + ε / 2) * ((l : ℝ) ^ 2) ^ (θ + ε / 2)) := by ring
      _ = C₂ ^ 2 * (δ : ℝ) ^ (θ + ε / 2) := by
          rw [← Real.mul_rpow hD_nn (sq_nonneg _), ← hδ_r]
      _ ≤ C₂ ^ 2 * (δ : ℝ) ^ (θ + ε) := by
          gcongr; linarith
  have hpointwise : ∀ t : ℝ, ‖Φhalf t‖ ≤
      (2 * C₁ * C₂ ^ 2 * (δ : ℝ) ^ (θ + ε) * V ^ (-(1 / 2 : ℝ))) *
        (‖Complex.Gamma (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ m) := by
    intro t
    have h1s : (1 : ℂ) + (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) + (t : ℂ) * I := by
      push_cast; ring
    have hV_norm :
        ‖(V : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ = V ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hV0]
      simp [neg_div]
    have hL_crit := norm_zagierLSeriesRemoved_critical_line_le hp t hD1 hD hl hδ
    have hL_D := hL_bound D hD1 hD t
    have ht_pow : (1 + |t|) ^ A ≤ (|t| + 5) ^ m := by
      calc (1 + |t|) ^ A
          ≤ (|t| + 5) ^ A := Real.rpow_le_rpow (by positivity) (by linarith) hA
        _ ≤ (|t| + 5) ^ (m : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (Nat.le_ceil A)
        _ = (|t| + 5) ^ m := Real.rpow_natCast _ m
    have hL_full : ‖zagierLSeriesRemoved p ((1 / 2 : ℂ) + (t : ℂ) * I) δ‖ ≤
        2 * C₁ * C₂ ^ 2 * (δ : ℝ) ^ (θ + ε) * (|t| + 5) ^ m := by
      have h2div_nn : 0 ≤ (2 : ℝ) * (l.divisors.card : ℝ) ^ 2 :=
        mul_nonneg zero_le_two (sq_nonneg _)
      calc ‖zagierLSeriesRemoved p ((1 / 2 : ℂ) + (t : ℂ) * I) δ‖
          ≤ 2 * (l.divisors.card : ℝ) ^ 2 *
              (C₁ * (D : ℝ) ^ (θ + ε / 2) * (1 + |t|) ^ A) :=
            hL_crit.trans (mul_le_mul_of_nonneg_left hL_D h2div_nn)
        _ = 2 * C₁ * ((D : ℝ) ^ (θ + ε / 2) * (l.divisors.card : ℝ) ^ 2) * (1 + |t|) ^ A := by
            ring
        _ ≤ 2 * C₁ * (C₂ ^ 2 * (δ : ℝ) ^ (θ + ε)) * (|t| + 5) ^ m := by
            gcongr
        _ = 2 * C₁ * C₂ ^ 2 * (δ : ℝ) ^ (θ + ε) * (|t| + 5) ^ m := by ring
    dsimp only [Φhalf]
    rw [norm_mul, norm_mul, hV_norm, h1s]
    calc V ^ (-(1 / 2 : ℝ)) * ‖Complex.Gamma (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ *
          ‖zagierLSeriesRemoved p ((1 / 2 : ℂ) + (t : ℂ) * I) δ‖
        ≤ V ^ (-(1 / 2 : ℝ)) * ‖Complex.Gamma (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ *
            (2 * C₁ * C₂ ^ 2 * (δ : ℝ) ^ (θ + ε) * (|t| + 5) ^ m) := by gcongr
      _ = (2 * C₁ * C₂ ^ 2 * (δ : ℝ) ^ (θ + ε) * V ^ (-(1 / 2 : ℝ))) *
            (‖Complex.Gamma (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ m) := by ring
  have hint_le :
      ∫ t : ℝ, ‖Φhalf t‖ ≤
        (2 * C₁ * C₂ ^ 2 * (δ : ℝ) ^ (θ + ε) * V ^ (-(1 / 2 : ℝ))) *
          (32 * 6 ^ m * ((m + 3).factorial : ℝ)) := by
    have hmono := integral_mono hΦ_int.norm
      (hΓ_int.const_mul (2 * C₁ * C₂ ^ 2 * (δ : ℝ) ^ (θ + ε) * V ^ (-(1 / 2 : ℝ)))) hpointwise
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hΓ_bd (by positivity))
  have hre_le :
      |(zagierLSeriesRemoved p 1 δ).re - smoothedZagierSum p V δ| ≤
        ‖(smoothedZagierSum p V δ : ℂ) - zagierLSeriesRemoved p 1 δ‖ := by
    rw [norm_sub_rev]
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      Complex.abs_re_le_norm (zagierLSeriesRemoved p 1 δ - (smoothedZagierSum p V δ : ℂ))
  calc |(zagierLSeriesRemoved p 1 δ).re - smoothedZagierSum p V δ|
      ≤ ‖(smoothedZagierSum p V δ : ℂ) - zagierLSeriesRemoved p 1 δ‖ := hre_le
    _ = (1 / (2 * Real.pi)) * ‖∫ t : ℝ, Φhalf t‖ := by
        rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    _ ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖Φhalf t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) *
          ((2 * C₁ * C₂ ^ 2 * (δ : ℝ) ^ (θ + ε) * V ^ (-(1 / 2 : ℝ))) *
            (32 * 6 ^ m * ((m + 3).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = C * (δ : ℝ) ^ (θ + ε) * V ^ (-(1 / 2 : ℝ)) := by dsimp only [C]; ring

end Papers.arxiv_2309_04186
