module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Bouteggui, Fatiha Merazka, Gunes
   Karabulut Kurt, "Effective Capacity Analysis of H-ARQ Assisted Cooperative Communication
   Systems", arXiv:2304.13503 (v1), https://arxiv.org/abs/2304.13503. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2304.13503/README.md.
-/

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2304_13503.ShiftedExponentialProduct

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Cdf

/-!
# Generalized Upper Incomplete Fox's $H$-Function and Strategy II HARQ-IR Outage

Formalizes the generalized upper incomplete Fox's $H$-function representation for products of
shifted exponential random variables (Corollary 4 `\label{Lemma2}` and Appendix B `\label{App3}`)
and the Strategy II cooperative HARQ-IR outage probabilities over Rayleigh fading channels
(`Qsdk11`, `Qsdk22`, `Qsrdk11k22`, `Qsdsrsrd1`, `Qsdsrsrd2`, Section IV-C) of Bouteggui,
Merazka, and Karabulut Kurt (`arXiv:2304.13503v1`), proved under standard Lean axioms.

## Formalization notes

* In Corollary 4, eqs. `Product_cdf` and `cdf_Prod_shift_Diff` write
  $\Psi_l = (0, 1, \alpha_i \mu_i)$ (and $\Phi_l = (0, 1, \alpha_2 \mu_2)$), which places $h$
  rather than $1 + h$ in the first argument of the upper incomplete Gamma factors; Appendix B
  eq. `Equation2` and Strategy II HARQ-IR use the repaired parameters $(1, 1, \alpha_i \mu_i)$
  (`erratum_product_cdf_shift_param`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2304_13503

/-! ### 3. Generalized upper incomplete Fox's $H$-function & Corollary 4 (`Lemma2`) -/

/-- Parameter triple `(coeff, mult, shift)` in the generalized upper incomplete Fox's
$H$-function. -/
structure IncompleteFoxHParam where
  /-- Constant term $a_j$ or $b_j$ in the gamma/incomplete-gamma argument. -/
  coeff : ℝ
  /-- Contour-variable multiplier $A_j$ or $B_j$. -/
  mult : ℝ
  /-- Lower integration limit $\alpha_j$ or $\beta_j$ in the upper incomplete gamma factor. -/
  shift : ℝ
  deriving DecidableEq

/-- Mellin-Barnes integrand kernel of the generalized upper incomplete Fox's $H$-function. -/
def incompleteFoxHIntegrand (m n p q : ℕ)
    (upper : Fin p → IncompleteFoxHParam) (lower : Fin q → IncompleteFoxHParam)
    (s : ℂ) : ℂ := ((∏ j : {j : Fin q // j.1 < m},
      complexUpperGamma ((lower j.1).coeff + (lower j.1).mult * s) (lower j.1).shift) *
    (∏ j : {j : Fin p // j.1 < n},
      complexUpperGamma (1 - (upper j.1).coeff - (upper j.1).mult * s) (upper j.1).shift)) /
  ((∏ j : {j : Fin q // m ≤ j.1}, Complex.Gamma (1 - (lower j.1).coeff - (lower j.1).mult * s)) *
    (∏ j : {j : Fin p // n ≤ j.1}, Complex.Gamma ((upper j.1).coeff + (upper j.1).mult * s)))

/-- Generalized upper incomplete Fox's $H$-function evaluated along `Re(s) = γ` via `mellinInv`. -/
def incompleteFoxH (m n p q : ℕ)
    (upper : Fin p → IncompleteFoxHParam) (lower : Fin q → IncompleteFoxHParam)
    (γ x : ℝ) : ℝ := (mellinInv γ (incompleteFoxHIntegrand m n p q upper lower) x).re

private lemma mellinInv_cpow_neg_mul {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (γ : ℝ)
    (θ : ℂ → ℂ) :
    mellinInv γ (fun s : ℂ ↦ (c : ℂ) ^ (-s) * θ s) x = mellinInv γ θ (c * x) := by
  simp only [mellinInv]; congr 2 with y
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hx.le (-(γ + y * I)),
    smul_eq_mul, smul_eq_mul]; ring

private lemma mellinInv_const_mul (c : ℂ) (γ x : ℝ) (θ : ℂ → ℂ) :
    c * mellinInv γ θ x = mellinInv γ (fun s : ℂ ↦ c * θ s) x := by
  simp only [mellinInv, mul_smul_comm, ← integral_const_mul, smul_eq_mul]; congr 2 with y; ring

private lemma prod_fin0_lt (f : {j : Fin 0 // j.1 < 0} → ℂ) : (∏ j, f j) = 1 :=
  Finset.prod_eq_one fun j _ ↦ Fin.elim0 j.1

private lemma prod_fin_not_le {N : ℕ} (f : {j : Fin N // N ≤ j.1} → ℂ) : (∏ j, f j) = 1 :=
  Finset.prod_eq_one fun j _ ↦ False.elim (Nat.not_le_of_gt j.1.2 j.2)

private lemma prod_fin1_lt (f : {j : Fin 1 // j.1 < 1} → ℂ) :
    (∏ j, f j) = f ⟨0, Nat.zero_lt_one⟩ := by
  let u : Unique {j : Fin 1 // j.1 < 1} := ⟨⟨0, Nat.zero_lt_one⟩, fun _ ↦ Subsingleton.elim _ _⟩
  exact Finset.prod_eq_single u.default (fun j _ hj ↦ False.elim (hj (u.uniq j)))
    (fun h ↦ False.elim (h (Finset.mem_univ _)))

private lemma prod_fin_succ_ge {N : ℕ} (f : {j : Fin (N + 1) // N ≤ j.1} → ℂ) :
    (∏ j, f j) = f ⟨Fin.last N, le_rfl⟩ := by
  let u : Unique {j : Fin (N + 1) // N ≤ j.1} :=
    ⟨⟨Fin.last N, le_rfl⟩, fun j ↦ by ext; exact le_antisymm (Nat.lt_succ_iff.mp j.1.2) j.2⟩
  exact Finset.prod_eq_single u.default (fun j _ hj ↦ False.elim (hj (u.uniq j)))
    (fun h ↦ False.elim (h (Finset.mem_univ _)))

/-- Kernel evaluation for
$H^{k, 0}_{0, k}(\cdot \mid -; (0, 1, \beta)_1, \dots, (0, 1, \beta)_k)$. -/
theorem incompleteFoxHIntegrand_singlePDF (k : ℕ) (β : ℝ) (s : ℂ) :
    incompleteFoxHIntegrand k 0 0 k Fin.elim0 (fun _ ↦ ⟨0, 1, β⟩) s =
      complexUpperGamma s β ^ k := by
  simp only [incompleteFoxHIntegrand, prod_fin0_lt, prod_fin_not_le, mul_one, div_one]
  let e : {j : Fin k // j.1 < k} ≃ Fin k :=
    ⟨Subtype.val, fun j ↦ ⟨j, j.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin]
  congr 2; push_cast; ring

/-- Kernel evaluation for
$H^{k, 1}_{1, k+1}(\cdot \mid (1, 1, 0); (1, 1, \beta)_1, \dots, (1, 1, \beta)_k, (0, 1, 0))$. -/
theorem incompleteFoxHIntegrand_singleCDF (k : ℕ) (β : ℝ) (h : ℂ) :
    incompleteFoxHIntegrand k 1 1 (k + 1)
      (fun _ ↦ ⟨1, 1, 0⟩) (Fin.snoc (fun _ ↦ ⟨1, 1, β⟩) ⟨0, 1, 0⟩) h =
      complexUpperGamma (1 + h) β ^ k * complexUpperGamma (-h) 0 / Complex.Gamma (1 - h) := by
  let low : Fin (k + 1) → IncompleteFoxHParam :=
    Fin.snoc (fun _ : Fin k ↦ (⟨1, 1, β⟩ : IncompleteFoxHParam)) ⟨0, 1, 0⟩
  change incompleteFoxHIntegrand k 1 1 (k + 1) (fun _ ↦ ⟨1, 1, 0⟩) low h = _
  simp only [incompleteFoxHIntegrand, prod_fin1_lt, prod_fin_succ_ge, prod_fin_not_le, mul_one]
  let e : Fin k ≃ {j : Fin (k + 1) // j.1 < k} :=
    ⟨fun i ↦ ⟨i.castSucc, i.2⟩, fun j ↦ ⟨j.1.1, j.2⟩, fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  have hlow1 : (∏ j : {j : Fin (k + 1) // j.1 < k},
      complexUpperGamma ((low j.1).coeff + (low j.1).mult * h) (low j.1).shift) =
      complexUpperGamma (1 + h) β ^ k := by
    rw [← Equiv.prod_comp e]
    have ht : ∀ i : Fin k, complexUpperGamma ((low (e i).1).coeff + (low (e i).1).mult * h)
        (low (e i).1).shift = complexUpperGamma (1 + h) β := fun i ↦ by
      simp only [e, Equiv.coe_fn_mk, low, Fin.snoc_castSucc]; congr 1; push_cast; ring
    simp_rw [ht, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlast : low (Fin.last k) = ⟨0, 1, 0⟩ := Fin.snoc_last _ _
  rw [hlow1, hlast]; congr 1
  · congr 1; congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Single-group product PDF expression via the generalized upper incomplete Fox's $H$-function. -/
def singleProductPDF (k : ℕ) (μ α γ z : ℝ) : ℝ := μ ^ k * Real.exp ((k : ℝ) * α * μ) *
    incompleteFoxH k 0 0 k Fin.elim0 (fun _ ↦ ⟨0, 1, α * μ⟩) γ (μ ^ k * z)

/-- Unfolding lemma for `singleProductPDF`. -/
theorem singleProductPDF_def (k : ℕ) (μ α γ z : ℝ) :
    singleProductPDF k μ α γ z = μ ^ k * Real.exp ((k : ℝ) * α * μ) *
        incompleteFoxH k 0 0 k Fin.elim0 (fun _ ↦ ⟨0, 1, α * μ⟩) γ (μ ^ k * z) := by
  unfold singleProductPDF; rfl

/-- Integrand identity: `singleProductPDF` equals the real part of the inverse Mellin transform
of `mellin (mellinPowPDF k (fun t ↦ (shiftedExpPDF μ α t : ℂ)))`. -/
theorem singleProductPDF_eq_re_mellinInv {k : ℕ} (hk : 1 ≤ k) {μ α z : ℝ} (hμ : 0 < μ)
    (hα : 0 < α) (hz : 0 < z) (γ : ℝ) :
    singleProductPDF k μ α γ z = (mellinInv γ
        (mellin (mellinPowPDF k (fun t : ℝ ↦ (shiftedExpPDF μ α t : ℂ)))) z).re := by
  have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  rw [singleProductPDF_def, incompleteFoxH, ← mellinInv_cpow_neg_mul (pow_pos hμ k) hz γ
      (incompleteFoxHIntegrand k 0 0 k Fin.elim0 (fun _ ↦ ⟨0, 1, α * μ⟩)),
    ← Complex.re_ofReal_mul, mellinInv_const_mul]
  congr 2 with s
  rw [mellin_mellinPowPDF_shiftedExp hk hμ hα s, incompleteFoxHIntegrand_singlePDF,
    Complex.ofReal_mul, Complex.ofReal_exp]
  have hp : (μ : ℂ) ^ (((1 : ℂ) - s) * (k : ℂ)) =
      (μ : ℂ) ^ (k : ℂ) * ((μ ^ k : ℝ) : ℂ) ^ (-s) := by
    rw [ofReal_pow_cpow hμ k (-s), ← Complex.cpow_add _ _ hμ_ne]; congr 1; ring
  rw [hp, Complex.ofReal_pow, Complex.cpow_natCast]; ring

/-- Unconditional single-group product PDF inversion for `2 ≤ k`, `0 < μ`, `0 < α`, `0 < z`. -/
theorem corollary4_singleProduct_pdf {k : ℕ} (hk : 2 ≤ k) {μ α z : ℝ} (hμ : 0 < μ)
    (hα : 0 < α) (hz : 0 < z) (γ : ℝ) :
    (mellinPowPDF k (fun t : ℝ ↦ (shiftedExpPDF μ α t : ℂ)) z).re =
      singleProductPDF k μ α γ z := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk
  rw [singleProductPDF_eq_re_mellinInv hk1 hμ hα hz γ,
    mellinInv_mellin_eq γ _ hz (mellinConvergent_mellinPowPDF_shiftedExp hk1 hμ hα _)
      (verticalIntegrable_mellin_mellinPowPDF_shiftedExp hk hμ hα γ)
      ((continuousOn_mellinPowPDF_shiftedExp hk hμ hα).continuousAt (isOpen_Ioi.mem_nhds hz))]

/-- Inner integral identity:
$(c : \mathbb{C}) \int_0^z (c t)^{-s}\,dt = \frac{(c z)^{-(s - 1)}}{1 - s}$
for `0 < c`, `0 < z`, and `s.re < 1`. -/
theorem equation1_inner_integral {c z : ℝ} (hc : 0 < c) (hz : 0 < z) {s : ℂ} (hs : s.re < 1) :
    (c : ℂ) * (∫ t : ℝ in (0 : ℝ)..z, ((c * t : ℝ) : ℂ) ^ (-s)) =
      ((c * z : ℝ) : ℂ) ^ (-(s - 1)) / (1 - s) := by
  have hre : -1 < (-s).re := by simp only [neg_re]; linarith
  have hcongr : ∫ t : ℝ in (0 : ℝ)..z, ((c * t : ℝ) : ℂ) ^ (-s) =
      (c : ℂ) ^ (-s) * ∫ t : ℝ in (0 : ℝ)..z, (t : ℂ) ^ (-s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hz.le] at ht
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le ht.1 (-s)]
  rw [hcongr, integral_cpow (Or.inl hre), Complex.ofReal_zero,
    Complex.zero_cpow (fun h ↦ by have h1 := congrArg Complex.re h; simp at h1; linarith), sub_zero]
  have hcz : ((c * z : ℝ) : ℂ) ^ (-(s - 1)) = (c : ℂ) ^ (1 - s) * (z : ℂ) ^ (1 - s) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hz.le (-(s - 1)),
      show -(s - 1) = 1 - s by ring]
  have hc1 : (c : ℂ) * (c : ℂ) ^ (-s) = (c : ℂ) ^ (1 - s) := by
    rw [show (1 : ℂ) - s = 1 + (-s) by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hc.ne'), Complex.cpow_one]
  rw [hcz, ← hc1, show -s + 1 = 1 - s by ring]; ring

/-- Change-of-variable integrand identity setting $h = s - 1$ for $\mathrm{Re}(s) < 1$. -/
theorem equation2_integrand_eq (k : ℕ) (β : ℝ) (x : ℝ) {s : ℂ} (hs : s.re < 1) :
    complexUpperGamma s β ^ k / (1 - s) * (x : ℂ) ^ (-(s - 1)) =
      incompleteFoxHIntegrand k 1 1 (k + 1)
        (fun _ ↦ ⟨1, 1, 0⟩) (Fin.snoc (fun _ ↦ ⟨1, 1, β⟩) ⟨0, 1, 0⟩) (s - 1) *
        (x : ℂ) ^ (-(s - 1)) := by
  have hnegh_re : 0 < (-(s - 1)).re := by simp only [neg_re, sub_re, one_re]; linarith
  have hnegh_ne : -(s - 1) ≠ 0 := fun h ↦ by rw [h, zero_re] at hnegh_re; exact lt_irrefl 0 hnegh_re
  have hG_ne : Complex.Gamma (-(s - 1)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hnegh_re
  rw [incompleteFoxHIntegrand_singleCDF, add_sub_cancel, complexUpperGamma_zero hnegh_re,
    show (1 : ℂ) - (s - 1) = (-(s - 1)) + 1 by ring,
    Complex.Gamma_add_one _ hnegh_ne, mul_div_mul_right _ _ hG_ne]
  congr 2; ring

private lemma contour_cdf_shift (γ : ℝ) (hγ : γ < 1) (A B : ℂ → ℂ) :
    (mellinInv (γ - 1) (fun h : ℂ ↦
        A (1 + h) * complexUpperGamma (-h) 0 / Complex.Gamma (1 - h) * B h) 1).re =
      (mellinInv γ (fun s : ℂ ↦ A s / (1 - s) * B (s - 1)) 1).re := by
  simp only [mellinInv, smul_eq_mul, Complex.ofReal_one, Complex.one_cpow, one_mul]
  congr 2; refine integral_congr_ae (Eventually.of_forall fun y : ℝ ↦ ?_); dsimp only
  set s : ℂ := γ + (y : ℂ) * I
  have hnegh_re : 0 < (-(s - 1)).re := by
    simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, sub_re, one_re, neg_re]; linarith
  have hnegh_ne : -(s - 1) ≠ 0 := fun h ↦ by rw [h, zero_re] at hnegh_re; exact lt_irrefl 0 hnegh_re
  have hG_ne : Complex.Gamma (-(s - 1)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hnegh_re
  have hsub : ((γ - 1 : ℝ) : ℂ) + (y : ℂ) * I = s - 1 := by simp only [s]; push_cast; ring
  rw [hsub, add_sub_cancel, complexUpperGamma_zero hnegh_re,
    show (1 : ℂ) - (s - 1) = (-(s - 1)) + 1 by ring,
    Complex.Gamma_add_one _ hnegh_ne, mul_div_mul_right _ _ hG_ne, show -(s - 1) = 1 - s by ring]

/-- Repaired single-group product CDF expression using `(1, 1, α * μ)`. -/
def singleProductCDF (k : ℕ) (μ α γ z : ℝ) : ℝ := Real.exp ((k : ℝ) * α * μ) *
    incompleteFoxH k 1 1 (k + 1)
      (fun _ ↦ ⟨1, 1, 0⟩) (Fin.snoc (fun _ ↦ ⟨1, 1, α * μ⟩) ⟨0, 1, 0⟩) (γ - 1) (μ ^ k * z)

/-- Unfolding lemma for `singleProductCDF`. -/
theorem singleProductCDF_def (k : ℕ) (μ α γ z : ℝ) :
    singleProductCDF k μ α γ z = Real.exp ((k : ℝ) * α * μ) * incompleteFoxH k 1 1 (k + 1)
          (fun _ ↦ ⟨1, 1, 0⟩) (Fin.snoc (fun _ ↦ ⟨1, 1, α * μ⟩) ⟨0, 1, 0⟩)
          (γ - 1) (μ ^ k * z) := by
  unfold singleProductCDF; rfl

/-- Repaired single-group CDF contour identity for `0 < μ`, `0 < z`, and `γ < 1`. -/
theorem corollary4_singleProduct_cdf (k : ℕ) {μ : ℝ} (hμ : 0 < μ) (α : ℝ) {z : ℝ} (hz : 0 < z)
    {γ : ℝ} (hγ : γ < 1) :
    singleProductCDF k μ α γ z = (Real.exp ((k : ℝ) * α * μ) : ℂ).re * (mellinInv γ (fun s : ℂ ↦
          complexUpperGamma s (α * μ) ^ k / (1 - s) * ((μ ^ k * z : ℝ) : ℂ) ^ (-(s - 1))) 1).re :=
          by
  have hmul1 : μ ^ k * z = (μ ^ k * z) * 1 := (mul_one _).symm
  have hker : incompleteFoxHIntegrand k 1 1 (k + 1)
      (fun _ ↦ ⟨1, 1, 0⟩) (Fin.snoc (fun _ ↦ ⟨1, 1, α * μ⟩) ⟨0, 1, 0⟩) =
      fun h ↦ complexUpperGamma (1 + h) (α * μ) ^ k *
        complexUpperGamma (-h) 0 / Complex.Gamma (1 - h) :=
    funext (incompleteFoxHIntegrand_singleCDF k (α * μ))
  rw [singleProductCDF_def, incompleteFoxH, Complex.ofReal_re, hker, hmul1,
    ← mellinInv_cpow_neg_mul (mul_pos (pow_pos hμ k) hz) zero_lt_one (γ - 1)
      (fun h ↦ complexUpperGamma (1 + h) (α * μ) ^ k *
        complexUpperGamma (-h) 0 / Complex.Gamma (1 - h))]
  have hcomm : (fun h : ℂ ↦ ((μ ^ k * z : ℝ) : ℂ) ^ (-h) *
      (complexUpperGamma (1 + h) (α * μ) ^ k * complexUpperGamma (-h) 0 / Complex.Gamma (1 - h))) =
      fun h : ℂ ↦ complexUpperGamma (1 + h) (α * μ) ^ k *
        complexUpperGamma (-h) 0 / Complex.Gamma (1 - h) * ((μ ^ k * z : ℝ) : ℂ) ^ (-h) :=
    funext fun h ↦ mul_comm _ _
  rw [hcomm, contour_cdf_shift γ hγ (fun s ↦ complexUpperGamma s (α * μ) ^ k)
    (fun h ↦ ((μ ^ k * z : ℝ) : ℂ) ^ (-h))]; simp only [mul_one]

/-- Lower parameter tuple for two-group product PDF. -/
def lowerTwoPDF (k₁ k₂ : ℕ) (β₁ β₂ : ℝ) : Fin (k₁ + k₂) → IncompleteFoxHParam :=
  Fin.append (fun _ : Fin k₁ ↦ ⟨0, 1, β₁⟩) (fun _ : Fin k₂ ↦ ⟨0, 1, β₂⟩)

/-- Repaired lower parameter tuple for two-group product CDF. -/
def lowerTwoCDF (k₁ k₂ : ℕ) (β₁ β₂ : ℝ) : Fin (k₁ + k₂ + 1) → IncompleteFoxHParam :=
  Fin.snoc (Fin.append (fun _ : Fin k₁ ↦ ⟨1, 1, β₁⟩) (fun _ : Fin k₂ ↦ ⟨1, 1, β₂⟩)) ⟨0, 1, 0⟩

/-- Exact kernel evaluation for the two-group product PDF. -/
theorem incompleteFoxHIntegrand_twoPDF (k₁ k₂ : ℕ) (β₁ β₂ : ℝ) (s : ℂ) :
    incompleteFoxHIntegrand (k₁ + k₂) 0 0 (k₁ + k₂) Fin.elim0 (lowerTwoPDF k₁ k₂ β₁ β₂) s =
      complexUpperGamma s β₁ ^ k₁ * complexUpperGamma s β₂ ^ k₂ := by
  simp only [incompleteFoxHIntegrand, prod_fin0_lt, prod_fin_not_le, mul_one, div_one]
  let e : Fin k₁ ⊕ Fin k₂ ≃ {j : Fin (k₁ + k₂) // j.1 < k₁ + k₂} :=
    finSumFinEquiv.trans ⟨fun j ↦ ⟨j, j.2⟩, fun j ↦ j.1, fun _ ↦ rfl, fun _ ↦ by ext; rfl⟩
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]; congr 1
  · have ht₁ : ∀ i : Fin k₁, complexUpperGamma ((lowerTwoPDF k₁ k₂ β₁ β₂ (e (Sum.inl i)).1).coeff +
          (lowerTwoPDF k₁ k₂ β₁ β₂ (e (Sum.inl i)).1).mult * s)
          (lowerTwoPDF k₁ k₂ β₁ β₂ (e (Sum.inl i)).1).shift = complexUpperGamma s β₁ := fun i ↦ by
      simp only [e, Equiv.trans_apply, Equiv.coe_fn_mk, finSumFinEquiv_apply_left,
        lowerTwoPDF, Fin.append_left]; congr 1; push_cast; ring
    simp_rw [ht₁, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have ht₂ : ∀ i : Fin k₂, complexUpperGamma ((lowerTwoPDF k₁ k₂ β₁ β₂ (e (Sum.inr i)).1).coeff +
          (lowerTwoPDF k₁ k₂ β₁ β₂ (e (Sum.inr i)).1).mult * s)
          (lowerTwoPDF k₁ k₂ β₁ β₂ (e (Sum.inr i)).1).shift = complexUpperGamma s β₂ := fun i ↦ by
      simp only [e, Equiv.trans_apply, Equiv.coe_fn_mk, finSumFinEquiv_apply_right,
        lowerTwoPDF, Fin.append_right]; congr 1; push_cast; ring
    simp_rw [ht₂, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact kernel evaluation for the repaired two-group product CDF. -/
theorem incompleteFoxHIntegrand_twoCDF (k₁ k₂ : ℕ) (β₁ β₂ : ℝ) (h : ℂ) :
    incompleteFoxHIntegrand (k₁ + k₂) 1 1 (k₁ + k₂ + 1)
      (fun _ ↦ ⟨1, 1, 0⟩) (lowerTwoCDF k₁ k₂ β₁ β₂) h =
      complexUpperGamma (1 + h) β₁ ^ k₁ * complexUpperGamma (1 + h) β₂ ^ k₂ *
        complexUpperGamma (-h) 0 / Complex.Gamma (1 - h) := by
  simp only [incompleteFoxHIntegrand, prod_fin1_lt, prod_fin_succ_ge, prod_fin_not_le, mul_one]
  let e : Fin k₁ ⊕ Fin k₂ ≃ {j : Fin (k₁ + k₂ + 1) // j.1 < k₁ + k₂} := finSumFinEquiv.trans
      ⟨fun j ↦ ⟨j.castSucc, j.2⟩, fun j ↦ ⟨j.1.1, j.2⟩, fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  have hlow1 : (∏ j : {j : Fin (k₁ + k₂ + 1) // j.1 < k₁ + k₂},
      complexUpperGamma ((lowerTwoCDF k₁ k₂ β₁ β₂ j.1).coeff +
        (lowerTwoCDF k₁ k₂ β₁ β₂ j.1).mult * h) (lowerTwoCDF k₁ k₂ β₁ β₂ j.1).shift) =
      complexUpperGamma (1 + h) β₁ ^ k₁ * complexUpperGamma (1 + h) β₂ ^ k₂ := by
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]; congr 1
    · have ht₁ : ∀ i : Fin k₁,
          complexUpperGamma ((lowerTwoCDF k₁ k₂ β₁ β₂ (e (Sum.inl i)).1).coeff +
            (lowerTwoCDF k₁ k₂ β₁ β₂ (e (Sum.inl i)).1).mult * h)
            (lowerTwoCDF k₁ k₂ β₁ β₂ (e (Sum.inl i)).1).shift =
            complexUpperGamma (1 + h) β₁ := fun i ↦ by
        simp only [e, Equiv.trans_apply, Equiv.coe_fn_mk, lowerTwoCDF, Fin.snoc_castSucc,
          finSumFinEquiv_apply_left, Fin.append_left]; congr 1; push_cast; ring
      simp_rw [ht₁, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · have ht₂ : ∀ i : Fin k₂,
          complexUpperGamma ((lowerTwoCDF k₁ k₂ β₁ β₂ (e (Sum.inr i)).1).coeff +
            (lowerTwoCDF k₁ k₂ β₁ β₂ (e (Sum.inr i)).1).mult * h)
            (lowerTwoCDF k₁ k₂ β₁ β₂ (e (Sum.inr i)).1).shift =
            complexUpperGamma (1 + h) β₂ := fun i ↦ by
        simp only [e, Equiv.trans_apply, Equiv.coe_fn_mk, lowerTwoCDF, Fin.snoc_castSucc,
          finSumFinEquiv_apply_right, Fin.append_right]; congr 1; push_cast; ring
      simp_rw [ht₂, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlast : lowerTwoCDF k₁ k₂ β₁ β₂ (Fin.last (k₁ + k₂)) = ⟨0, 1, 0⟩ := Fin.snoc_last _ _
  rw [hlow1, hlast]; congr 1
  · congr 1; congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Two-group product PDF expression via the generalized upper incomplete Fox's $H$-function. -/
def twoProductPDF (k₁ k₂ : ℕ) (μ₁ α₁ μ₂ α₂ γ z : ℝ) : ℝ :=
  μ₁ ^ k₁ * μ₂ ^ k₂ * Real.exp ((k₁ : ℝ) * α₁ * μ₁ + (k₂ : ℝ) * α₂ * μ₂) *
    incompleteFoxH (k₁ + k₂) 0 0 (k₁ + k₂) Fin.elim0
      (lowerTwoPDF k₁ k₂ (α₁ * μ₁) (α₂ * μ₂)) γ (μ₁ ^ k₁ * μ₂ ^ k₂ * z)

/-- Unfolding lemma for `twoProductPDF`. -/
theorem twoProductPDF_def (k₁ k₂ : ℕ) (μ₁ α₁ μ₂ α₂ γ z : ℝ) :
    twoProductPDF k₁ k₂ μ₁ α₁ μ₂ α₂ γ z =
      μ₁ ^ k₁ * μ₂ ^ k₂ * Real.exp ((k₁ : ℝ) * α₁ * μ₁ + (k₂ : ℝ) * α₂ * μ₂) *
        incompleteFoxH (k₁ + k₂) 0 0 (k₁ + k₂) Fin.elim0
          (lowerTwoPDF k₁ k₂ (α₁ * μ₁) (α₂ * μ₂)) γ (μ₁ ^ k₁ * μ₂ ^ k₂ * z) := by
  unfold twoProductPDF; rfl

/-- Repaired two-group product CDF expression using `(1, 1, α₁ * μ₁)` and `(1, 1, α₂ * μ₂)`. -/
def twoProductCDF (k₁ k₂ : ℕ) (μ₁ α₁ μ₂ α₂ γ z : ℝ) : ℝ :=
  Real.exp ((k₁ : ℝ) * α₁ * μ₁ + (k₂ : ℝ) * α₂ * μ₂) * incompleteFoxH (k₁ + k₂) 1 1 (k₁ + k₂ + 1)
      (fun _ ↦ ⟨1, 1, 0⟩)
      (lowerTwoCDF k₁ k₂ (α₁ * μ₁) (α₂ * μ₂)) (γ - 1) (μ₁ ^ k₁ * μ₂ ^ k₂ * z)

/-- Unfolding lemma for `twoProductCDF`. -/
theorem twoProductCDF_def (k₁ k₂ : ℕ) (μ₁ α₁ μ₂ α₂ γ z : ℝ) :
    twoProductCDF k₁ k₂ μ₁ α₁ μ₂ α₂ γ z = Real.exp ((k₁ : ℝ) * α₁ * μ₁ + (k₂ : ℝ) * α₂ * μ₂) *
        incompleteFoxH (k₁ + k₂) 1 1 (k₁ + k₂ + 1)
          (fun _ ↦ ⟨1, 1, 0⟩)
          (lowerTwoCDF k₁ k₂ (α₁ * μ₁) (α₂ * μ₂)) (γ - 1) (μ₁ ^ k₁ * μ₂ ^ k₂ * z) := by
  unfold twoProductCDF; rfl

/-- Integrand identity for the two-group product PDF. -/
theorem twoProductPDF_eq_re_mellinInv
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ α₁ μ₂ α₂ z : ℝ} (hμ₁ : 0 < μ₁) (hα₁ : 0 < α₁) (hμ₂ : 0 < μ₂) (hα₂ : 0 < α₂)
    (hz : 0 < z) (γ : ℝ) :
    twoProductPDF k₁ k₂ μ₁ α₁ μ₂ α₂ γ z = (mellinInv γ (mellin (mellinMulConv
        (mellinPowPDF k₁ (fun t : ℝ ↦ (shiftedExpPDF μ₁ α₁ t : ℂ)))
        (mellinPowPDF k₂ (fun t : ℝ ↦ (shiftedExpPDF μ₂ α₂ t : ℂ))))) z).re := by
  have hc : 0 < μ₁ ^ k₁ * μ₂ ^ k₂ := mul_pos (pow_pos hμ₁ k₁) (pow_pos hμ₂ k₂)
  rw [twoProductPDF_def, incompleteFoxH, ← mellinInv_cpow_neg_mul hc hz γ
      (incompleteFoxHIntegrand (k₁ + k₂) 0 0 (k₁ + k₂) Fin.elim0
        (lowerTwoPDF k₁ k₂ (α₁ * μ₁) (α₂ * μ₂))), ← Complex.re_ofReal_mul, mellinInv_const_mul]
  congr 2 with s
  rw [mellin_twoGroupProduct_shiftedExp hk₁ hk₂ hμ₁ hα₁ hμ₂ hα₂ s,
    incompleteFoxHIntegrand_twoPDF, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_exp,
    Complex.cpow_natCast, Complex.cpow_natCast]; ring

/-- Unconditional two-group product PDF inversion for `1 ≤ k₁`, `1 ≤ k₂`, `0 < z`. -/
theorem corollary4_twoProduct_pdf
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ α₁ μ₂ α₂ z : ℝ} (hμ₁ : 0 < μ₁) (hα₁ : 0 < α₁) (hμ₂ : 0 < μ₂) (hα₂ : 0 < α₂)
    (hz : 0 < z) (γ : ℝ) :
    (mellinMulConv
      (mellinPowPDF k₁ (fun t : ℝ ↦ (shiftedExpPDF μ₁ α₁ t : ℂ)))
      (mellinPowPDF k₂ (fun t : ℝ ↦ (shiftedExpPDF μ₂ α₂ t : ℂ))) z).re =
      twoProductPDF k₁ k₂ μ₁ α₁ μ₂ α₂ γ z := by
  rw [twoProductPDF_eq_re_mellinInv hk₁ hk₂ hμ₁ hα₁ hμ₂ hα₂ hz γ, mellinInv_mellin_eq γ _ hz
      ((mellinConvergent_mellinPowPDF_shiftedExp hk₁ hμ₁ hα₁ _).mellinMulConv
        (mellinConvergent_mellinPowPDF_shiftedExp hk₂ hμ₂ hα₂ _))
      (verticalIntegrable_mellin_twoGroupProduct_shiftedExp hk₁ hk₂ hμ₁ hα₁ hμ₂ hα₂ γ)
      ((continuousOn_twoGroupProduct_shiftedExp hk₁ hk₂ hμ₁ hα₁ hμ₂ hα₂).continuousAt
        (isOpen_Ioi.mem_nhds hz))]

/-- Repaired two-group CDF contour identity for `0 < μ₁`, `0 < μ₂`, `0 < z`, and `γ < 1`. -/
theorem corollary4_twoProduct_cdf (k₁ k₂ : ℕ) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (α₁ α₂ : ℝ) {z : ℝ} (hz : 0 < z) {γ : ℝ} (hγ : γ < 1) :
    twoProductCDF k₁ k₂ μ₁ α₁ μ₂ α₂ γ z =
      (Real.exp ((k₁ : ℝ) * α₁ * μ₁ + (k₂ : ℝ) * α₂ * μ₂) : ℂ).re * (mellinInv γ (fun s : ℂ ↦
          complexUpperGamma s (α₁ * μ₁) ^ k₁ * complexUpperGamma s (α₂ * μ₂) ^ k₂ / (1 - s) *
            ((μ₁ ^ k₁ * μ₂ ^ k₂ * z : ℝ) : ℂ) ^ (-(s - 1))) 1).re := by
  have hc : 0 < μ₁ ^ k₁ * μ₂ ^ k₂ := mul_pos (pow_pos hμ₁ k₁) (pow_pos hμ₂ k₂)
  have hmul1 : μ₁ ^ k₁ * μ₂ ^ k₂ * z = (μ₁ ^ k₁ * μ₂ ^ k₂ * z) * 1 := (mul_one _).symm
  have hker : incompleteFoxHIntegrand (k₁ + k₂) 1 1 (k₁ + k₂ + 1)
      (fun _ ↦ ⟨1, 1, 0⟩) (lowerTwoCDF k₁ k₂ (α₁ * μ₁) (α₂ * μ₂)) =
      fun h ↦ complexUpperGamma (1 + h) (α₁ * μ₁) ^ k₁ * complexUpperGamma (1 + h) (α₂ * μ₂) ^ k₂ *
        complexUpperGamma (-h) 0 / Complex.Gamma (1 - h) :=
    funext (incompleteFoxHIntegrand_twoCDF k₁ k₂ (α₁ * μ₁) (α₂ * μ₂))
  rw [twoProductCDF_def, incompleteFoxH, Complex.ofReal_re, hker, hmul1,
    ← mellinInv_cpow_neg_mul (mul_pos hc hz) zero_lt_one (γ - 1)
      (fun h ↦ complexUpperGamma (1 + h) (α₁ * μ₁) ^ k₁ *
        complexUpperGamma (1 + h) (α₂ * μ₂) ^ k₂ * complexUpperGamma (-h) 0 / Complex.Gamma (1 -
        h))]
  have hcomm : (fun h : ℂ ↦ ((μ₁ ^ k₁ * μ₂ ^ k₂ * z : ℝ) : ℂ) ^ (-h) *
      (complexUpperGamma (1 + h) (α₁ * μ₁) ^ k₁ * complexUpperGamma (1 + h) (α₂ * μ₂) ^ k₂ *
        complexUpperGamma (-h) 0 / Complex.Gamma (1 - h))) =
      fun h : ℂ ↦ complexUpperGamma (1 + h) (α₁ * μ₁) ^ k₁ *
        complexUpperGamma (1 + h) (α₂ * μ₂) ^ k₂ * complexUpperGamma (-h) 0 / Complex.Gamma (1 - h)
        * ((μ₁ ^ k₁ * μ₂ ^ k₂ * z : ℝ) : ℂ) ^ (-h) := funext fun h ↦ mul_comm _ _
  rw [hcomm, contour_cdf_shift γ hγ
    (fun s ↦ complexUpperGamma s (α₁ * μ₁) ^ k₁ * complexUpperGamma s (α₂ * μ₂) ^ k₂)
    (fun h ↦ ((μ₁ ^ k₁ * μ₂ ^ k₂ * z : ℝ) : ℂ) ^ (-h))]; simp only [mul_one]

private lemma prob_le_eq_cdf_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {g : ℝ → ℝ}
    (hp : IsProbabilityMeasure (volume.withDensity (fun t ↦ ENNReal.ofReal (g t))))
    (hX : HasLaw X (volume.withDensity (fun t ↦ ENNReal.ofReal (g t))) P) (z : ℝ) :
    P.real {ω : Ω | X ω ≤ z} = cdf (volume.withDensity (fun t ↦ ENNReal.ofReal (g t))) z := by
  rw [cdf_eq_real, measureReal_def, measureReal_def]; congr 1
  rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic]; rfl

private lemma cdf_withDensity_eq_re_mellinInv
    {f : ℝ → ℂ} {a₀ C γ z : ℝ} {k : ℕ} (ha₀ : 0 < a₀) (hC : 0 ≤ C) (hk : 1 ≤ k)
    (hγ : γ < 1) (hz : 0 < z)
    (hf_meas : Measurable f)
    (hf_real : ∀ t : ℝ, f t = ((f t).re : ℂ))
    (hf_nonneg : ∀ t : ℝ, 0 ≤ (f t).re)
    (hf_supp : ∀ t : ℝ, t < a₀ → f t = 0)
    (hprob : IsProbabilityMeasure (volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (f t).re)))
    (hM_cont : Continuous (fun y : ℝ ↦ mellin f ((γ : ℂ) + (y : ℂ) * I)))
    (hM_decay : ∀ y : ℝ, 1 ≤ |y| → ‖mellin f ((γ : ℂ) + (y : ℂ) * I)‖ ≤ C / |y| ^ k) :
    cdf (volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (f t).re)) z =
      (mellinInv γ (fun s : ℂ ↦ mellin f s / (1 - s) * (z : ℂ) ^ (1 - s)) 1).re := by
  let ν := volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (f t).re)
  let F : ℝ → ℝ := cdf ν
  have hmeas_dens : Measurable (fun t : ℝ ↦ ENNReal.ofReal (f t).re) :=
    ENNReal.measurable_ofReal.comp (Complex.measurable_re.comp hf_meas)
  have : NullSingletonClass ν := ⟨fun x ↦ by
    rw [withDensity_apply _ (measurableSet_singleton x),
      ← lintegral_indicator (measurableSet_singleton x)]
    refine (lintegral_eq_zero_iff (hmeas_dens.indicator (measurableSet_singleton x))).mpr ?_
    filter_upwards [(volume : Measure ℝ).ae_ne x] with t ht; simp [ht]⟩
  have hF_cont : Continuous F := Measure.continuous_cdf_of_noAtoms ν
  have hf_int : Integrable (fun t : ℝ ↦ (f t).re) volume := by
    refine ⟨(Complex.measurable_re.comp hf_meas).aestronglyMeasurable, ?_⟩
    simp_rw [HasFiniteIntegral, Real.eNorm_of_nonneg (hf_nonneg _)]
    have h1 : ν univ = 1 := measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [h1]; exact ENNReal.one_lt_top
  have hF_supp : ∀ x : ℝ, x < a₀ → F x = 0 := by
    intro x hx; dsimp only [F]
    rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic,
      ← lintegral_indicator measurableSet_Iic,
      (lintegral_eq_zero_iff (hmeas_dens.indicator measurableSet_Iic)).mpr
        (Filter.Eventually.of_forall fun t ↦ by
          by_cases ht : t ≤ x
          · simp [ht, hf_supp t (lt_of_le_of_lt ht hx)]
          · simp [ht]), ENNReal.toReal_zero]
  have hF_eq_int : ∀ x : ℝ, 0 < x → (F x : ℂ) = ∫ t : ℝ in Ioc 0 x, f t := by
    intro x hx; dsimp only [F]
    rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
        (Filter.Eventually.of_forall hf_nonneg),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦ hf_nonneg t)]
    have hsplit : ∫ t : ℝ in Iic x, (f t).re = ∫ t : ℝ in Ioc 0 x, (f t).re := by
      rw [← Iic_union_Ioc_eq_Iic hx.le,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hf_int.integrableOn hf_int.integrableOn,
        setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t ≤ 0) ↦ by
          rw [hf_supp t (lt_of_le_of_lt ht ha₀), Complex.zero_re], zero_add]
    have hre_int : ((∫ t : ℝ in Ioc 0 x, (f t).re : ℝ) : ℂ) =
        ∫ t : ℝ in Ioc 0 x, ((f t).re : ℂ) := (integral_ofReal (𝕜 := ℂ)).symm
    rw [hsplit, hre_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ (hf_real t).symm
  have hM_F_conv : ∀ h : ℂ, h.re < 0 → MellinConvergent (fun x : ℝ ↦ (F x : ℂ)) h := by
    intro h hh
    rw [MellinConvergent, ← Ioc_union_Ioi_eq_Ioi (half_pos ha₀).le, integrableOn_union]
    refine ⟨integrableOn_zero.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc, ?_⟩
    · rw [hF_supp x (lt_of_le_of_lt hx.2 (half_lt_self ha₀)), Complex.ofReal_zero, smul_zero]
    · refine ((integrableOn_Ioi_rpow_of_lt (by linarith : h.re - 1 < -1)
          (half_pos ha₀)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : a₀ / 2 < x)
      have hx0 : 0 < x := lt_trans (half_pos ha₀) hx
      rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, sub_re, one_re,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg ν x)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hx0.le _) (cdf_le_one ν x)
  have hM_F_eq : ∀ h : ℂ, h.re < 0 →
      mellin (fun x : ℝ ↦ (F x : ℂ)) h = mellin f (1 + h) / (-h) := by
    intro h hh; rw [mellin]
    let Φ : ℝ × ℝ → ℂ := fun p ↦ (Ioi p.2).indicator (fun _ : ℝ ↦ (p.1 : ℂ) ^ (h - 1) * f p.2) p.1
    have hΦ_eq : Φ = {p : ℝ × ℝ | p.2 < p.1}.indicator
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (h - 1) * f p.2) := by
      ext ⟨x, t⟩; by_cases htx : t < x <;> simp [Φ, htx]
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hΦ_meas : AEStronglyMeasurable Φ
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      rw [hΦ_eq]
      exact (((Complex.measurable_ofReal.comp measurable_fst).pow_const _).mul
        (hf_meas.comp measurable_snd)).indicator hset |>.aestronglyMeasurable
    have hΦ_enorm_meas : Measurable (fun p : ℝ × ℝ ↦ ‖Φ p‖ₑ) := by
      rw [hΦ_eq]
      have hsub : (fun p : ℝ × ℝ ↦
          ‖{p : ℝ × ℝ | p.2 < p.1}.indicator (fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (h - 1) * f q.2) p‖ₑ) =
          {p : ℝ × ℝ | p.2 < p.1}.indicator (fun q : ℝ × ℝ ↦ ‖(q.1 : ℂ) ^ (h - 1) * f q.2‖ₑ) := by
        ext ⟨x, t⟩; by_cases htx : t < x <;> simp [htx]
      rw [hsub]
      exact ((((Complex.measurable_ofReal.comp measurable_fst).pow_const _).mul
        (hf_meas.comp measurable_snd)).eNorm).indicator hset
    have hlint_lt : ∫⁻ p : ℝ × ℝ, ‖Φ p‖ₑ
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) < ∞ := by
      rw [lintegral_prod _ hΦ_enorm_meas.aemeasurable,
        lintegral_lintegral_swap hΦ_enorm_meas.aemeasurable]
      have hbound_t : ∀ t ∈ Ioi (0 : ℝ), (∫⁻ x : ℝ in Ioi 0, ‖Φ (x, t)‖ₑ) ≤
          ENNReal.ofReal (a₀ ^ h.re / (-h.re)) * ENNReal.ofReal (f t).re := by
        intro t (ht : 0 < t)
        by_cases hta : t < a₀
        · rw [hf_supp t hta, Complex.zero_re, ENNReal.ofReal_zero, mul_zero]; simp [Φ, hf_supp t
        hta]
        · have hmeas_rpow : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (h.re - 1))) :=
            ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
          have hinner : (∫⁻ x : ℝ in Ioi 0, ‖Φ (x, t)‖ₑ) =
              ENNReal.ofReal (f t).re * ∫⁻ x : ℝ in Ioi t, ENNReal.ofReal (x ^ (h.re - 1)) := by
            rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
              ← lintegral_const_mul _ (hmeas_rpow.indicator measurableSet_Ioi)]
            congr 1 with x
            by_cases htx : t < x
            · have hx0 : 0 < x := ht.trans htx
              have htx' : x ∈ Ioi t := htx
              have hx0' : x ∈ Ioi (0 : ℝ) := hx0
              rw [indicator_of_mem hx0']
              dsimp only [Φ]
              rw [indicator_of_mem htx', indicator_of_mem htx', ← ofReal_norm, norm_mul,
                Complex.norm_cpow_eq_rpow_re_of_pos hx0, sub_re, one_re, hf_real t,
                Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
                abs_of_nonneg (hf_nonneg t), ENNReal.ofReal_mul (Real.rpow_nonneg hx0.le _),
                mul_comm]
            · simp [Φ, htx]
          rw [hinner, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ bot_le
          have hint_x : IntegrableOn (fun x : ℝ ↦ x ^ (h.re - 1)) (Ioi t) :=
            integrableOn_Ioi_rpow_of_lt (by linarith : h.re - 1 < -1) ht
          rw [← ofReal_integral_eq_lintegral_ofReal hint_x
            ((ae_restrict_iff' measurableSet_Ioi).mpr
              (Filter.Eventually.of_forall fun x hx ↦ Real.rpow_nonneg (ht.trans hx).le _))]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_Ioi_rpow_of_lt (by linarith : h.re - 1 < -1) ht,
            sub_add_cancel, neg_div, ← div_neg]
          exact div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos ha₀ (not_lt.1 hta) hh.le) (by linarith)
      calc
        _ ≤ ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (a₀ ^ h.re / (-h.re)) * ENNReal.ofReal (f t).re :=
          setLIntegral_mono' measurableSet_Ioi hbound_t
        _ = ENNReal.ofReal (a₀ ^ h.re / (-h.re)) * ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (f t).re :=
          lintegral_const_mul _ hmeas_dens
        _ ≤ ENNReal.ofReal (a₀ ^ h.re / (-h.re)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          have h1 : ν univ = 1 := measure_univ
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
          rw [← h1]; exact setLIntegral_le_lintegral _ _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top
    have hcongr : ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (h - 1) • (F x : ℂ) =
        ∫ x : ℝ in Ioi 0, ∫ t : ℝ in Ioi 0, Φ (x, t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [smul_eq_mul, hF_eq_int x hx, integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
        ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
      congr 1 with t
      by_cases ht0 : 0 < t <;> by_cases htx : t < x <;> simp [Φ, ht0, htx]
    rw [hcongr, integral_integral_swap ⟨hΦ_meas, by rw [HasFiniteIntegral]; exact hlint_lt⟩]
    have hswap_inner : ∀ t ∈ Ioi (0 : ℝ),
        (∫ x : ℝ in Ioi 0, Φ (x, t)) = (t : ℂ) ^ (1 + h - 1) * f t / (-h) := by
      intro t (ht : 0 < t); rw [← integral_indicator measurableSet_Ioi]
      have heq_ind : (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Φ (x, t)) =
          (Ioi t).indicator (fun x : ℝ ↦ (x : ℂ) ^ (h - 1) * f t) := by
        ext x; by_cases htx : t < x
        · simp [Φ, htx, ht.trans htx]
        · simp [Φ, htx]
      rw [heq_ind, integral_indicator measurableSet_Ioi, integral_mul_const,
        integral_Ioi_cpow_of_lt (by simp only [sub_re, one_re]; linarith : (h - 1).re < -1) ht,
        sub_add_cancel, add_sub_cancel_left]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hswap_inner, integral_div, mellin]
    simp only [smul_eq_mul]
  have hF_vert : Complex.VerticalIntegrable (mellin (fun x : ℝ ↦ (F x : ℂ))) (γ - 1) := by
    rw [Complex.VerticalIntegrable]
    have hrew : ∀ y : ℝ, mellin (fun x : ℝ ↦ (F x : ℂ)) (((γ - 1 : ℝ) : ℂ) + (y : ℂ) * I) =
          mellin f ((γ : ℂ) + (y : ℂ) * I) / (1 - ((γ : ℂ) + (y : ℂ) * I)) := by
      intro y; rw [hM_F_eq _ (by simp [hγ])]; congr 1 <;> (push_cast; ring_nf)
    simp_rw [hrew]
    have hden_ne : ∀ y : ℝ, 1 - ((γ : ℂ) + (y : ℂ) * I) ≠ 0 := by
      intro y h0; have hre := congrArg Complex.re h0; simp at hre; linarith
    refine integrable_of_continuous_of_norm_le_inv_sq (C := C)
      (hM_cont.div (by fun_prop) hden_ne) fun y hy ↦ ?_
    have hy_pos : 0 < |y| := zero_lt_one.trans_le hy
    have hden_ge : |y| ≤ ‖1 - ((γ : ℂ) + (y : ℂ) * I)‖ := by
      have him : (1 - ((γ : ℂ) + (y : ℂ) * I)).im = -y := by
        simp only [sub_im, one_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]; ring
      simpa [him, abs_neg] using Complex.abs_im_le_norm (1 - ((γ : ℂ) + (y : ℂ) * I))
    have hnum_le : ‖mellin f ((γ : ℂ) + (y : ℂ) * I)‖ ≤ C / |y| := by
      calc
        ‖mellin f ((γ : ℂ) + (y : ℂ) * I)‖ ≤ C / |y| ^ k := hM_decay y hy
        _ ≤ C / |y| := by
          have hy1 : |y| ^ 1 ≤ |y| ^ k := pow_le_pow_right₀ hy hk
          rw [pow_one] at hy1; exact div_le_div_of_nonneg_left hC hy_pos hy1
    rw [norm_div]
    calc
      _ ≤ (C / |y|) / |y| := div_le_div₀ (div_nonneg hC hy_pos.le) hnum_le hy_pos hden_ge
      _ = C / y ^ 2 := by rw [div_div, ← sq, sq_abs]
  have hinv := mellinInv_mellin_eq (γ - 1) (fun x : ℝ ↦ (F x : ℂ)) hz
    (hM_F_conv _ (by simp [hγ])) hF_vert (Complex.continuous_ofReal.comp hF_cont).continuousAt
  have hFz : F z = (mellinInv (γ - 1) (mellin (fun x : ℝ ↦ (F x : ℂ))) z).re := by
    rw [hinv, Complex.ofReal_re]
  change F z = _; rw [hFz]; congr 1
  simp only [mellinInv, smul_eq_mul, Complex.ofReal_one, Complex.one_cpow, one_mul]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun y : ℝ ↦ ?_); dsimp only
  rw [hM_F_eq _ (by simp [hγ])]
  have h1 : 1 + (((γ - 1 : ℝ) : ℂ) + (y : ℂ) * I) = (γ : ℂ) + (y : ℂ) * I := by push_cast; ring
  have h2 : -(((γ - 1 : ℝ) : ℂ) + (y : ℂ) * I) = 1 - ((γ : ℂ) + (y : ℂ) * I) := by push_cast; ring
  rw [h1, h2]; ring

/-- Unconditional probability-space CDF formula for the product of $k \ge 1$ independent
$\mathrm{ShE}(\mu, \alpha)$ variables. -/
theorem corollary4_singleProduct_cdf_eq_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (hk : 1 ≤ k) {μ α : ℝ} (hμ : 0 < μ) (hα : 0 < α)
    {H : Fin k → Ω → ℝ} (hIndep : iIndepFun H P)
    (hLaw : ∀ j : Fin k, HasLaw (H j) (shiftedExpMeasure μ α) P)
    {γ z : ℝ} (hγ : γ < 1) (hz : 0 < z) :
    P.real {ω : Ω | (∏ j : Fin k, H j ω) ≤ z} = singleProductCDF k μ α γ z := by
  have hprod := hasLaw_prod_shiftedExp P hk hμ hα hIndep hLaw
  have hp : IsProbabilityMeasure
      (volume.withDensity (fun t : ℝ ↦
        ENNReal.ofReal (mellinPowPDF k (fun z : ℝ ↦ (shiftedExpPDF μ α z : ℂ)) t).re)) :=
    hprod.isProbabilityMeasure_iff.mp hIndep.isProbabilityMeasure
  obtain ⟨hm, _, hs, _, _, _⟩ := mellinPowPDF_shiftedExp_props hk hμ hα
  obtain ⟨C, hC, hdec⟩ := norm_mellin_mellinPowPDF_vertical_le hk hμ hα γ
  rw [prob_le_eq_cdf_withDensity hp hprod z,
    cdf_withDensity_eq_re_mellinInv (pow_pos hα k) hC hk hγ hz hm
      (fun t ↦ (mellinPowPDF_shiftedExp_real_nonneg hk hμ.le α t).1)
      (fun t ↦ (mellinPowPDF_shiftedExp_real_nonneg hk hμ.le α t).2)
      hs hp (continuous_mellin_mellinPowPDF_vertical hk hμ hα γ) hdec,
    corollary4_singleProduct_cdf k hμ α hz hγ, Complex.ofReal_re, ← Complex.re_ofReal_mul,
    mellinInv_const_mul]
  congr 2 with s
  rw [mellin_mellinPowPDF_shiftedExp hk hμ hα s, Complex.ofReal_exp]
  have hp1 : (μ : ℂ) ^ (((1 : ℂ) - s) * (k : ℂ)) = ((μ ^ k : ℝ) : ℂ) ^ (-(s - 1)) := by
    rw [ofReal_pow_cpow hμ k (-(s - 1))]; congr 1; ring
  have hz1 : ((μ ^ k * z : ℝ) : ℂ) ^ (-(s - 1)) =
      ((μ ^ k : ℝ) : ℂ) ^ (-(s - 1)) * (z : ℂ) ^ (1 - s) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (pow_nonneg hμ.le k) hz.le (-(s - 1)),
      show -(s - 1) = 1 - s by ring]
  rw [hp1, hz1]; ring

/-- Unconditional probability-space CDF formula for the two-group product
$(\prod_{i=1}^{k_1} H_{1,i})(\prod_{j=1}^{k_2} H_{2,j})$. -/
theorem corollary4_twoProduct_cdf_eq_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ α₁ μ₂ α₂ : ℝ} (hμ₁ : 0 < μ₁) (hα₁ : 0 < α₁) (hμ₂ : 0 < μ₂) (hα₂ : 0 < α₂)
    {H₁ : Fin k₁ → Ω → ℝ} {H₂ : Fin k₂ → Ω → ℝ}
    (hIndep : iIndepFun (Sum.elim H₁ H₂) P)
    (hLaw₁ : ∀ i : Fin k₁, HasLaw (H₁ i) (shiftedExpMeasure μ₁ α₁) P)
    (hLaw₂ : ∀ j : Fin k₂, HasLaw (H₂ j) (shiftedExpMeasure μ₂ α₂) P)
    {γ z : ℝ} (hγ : γ < 1) (hz : 0 < z) :
    P.real {ω : Ω | (∏ i : Fin k₁, H₁ i ω) * (∏ j : Fin k₂, H₂ j ω) ≤ z} =
      twoProductCDF k₁ k₂ μ₁ α₁ μ₂ α₂ γ z := by
  let f := mellinMulConv (mellinPowPDF k₁ (fun z : ℝ ↦ (shiftedExpPDF μ₁ α₁ z : ℂ)))
    (mellinPowPDF k₂ (fun z : ℝ ↦ (shiftedExpPDF μ₂ α₂ z : ℂ)))
  have hprod : HasLaw (fun ω : Ω ↦ (∏ i : Fin k₁, H₁ i ω) * (∏ j : Fin k₂, H₂ j ω))
      (volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (f t).re)) P :=
    hasLaw_twoGroupProd_shiftedExp P hk₁ hk₂ hμ₁ hα₁ hμ₂ hα₂ hIndep hLaw₁ hLaw₂
  have hp : IsProbabilityMeasure (volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (f t).re)) :=
    hprod.isProbabilityMeasure_iff.mp hIndep.isProbabilityMeasure
  obtain ⟨hm₁, ⟨C₁, hC₁, hb₁⟩, hs₁, hc₁, _, _⟩ := mellinPowPDF_shiftedExp_props hk₁ hμ₁ hα₁
  obtain ⟨hm₂, ⟨C₂, hC₂, hb₂⟩, hs₂, _, hint₂, _⟩ := mellinPowPDF_shiftedExp_props hk₂ hμ₂ hα₂
  have hstep := mellinMulConv_step_props (pow_pos hα₁ k₁) (pow_pos hα₂ k₂) hC₁ (Ch := C₂)
    hm₁ hm₂ hb₁ hb₂ hs₁ hs₂ hc₁ hint₂
  obtain ⟨D, hD, hf_dec⟩ := norm_mellin_twoGroup_vertical_le hk₁ hk₂ hμ₁ hα₁ hμ₂ hα₂ γ
  have hf_rn : ∀ t : ℝ, f t = ((f t).re : ℂ) ∧ 0 ≤ (f t).re := fun t ↦ mellinMulConv_real_nonneg
      (mellinPowPDF_shiftedExp_real_nonneg hk₁ hμ₁.le α₁)
      (mellinPowPDF_shiftedExp_real_nonneg hk₂ hμ₂.le α₂) t
  rw [prob_le_eq_cdf_withDensity hp hprod z, cdf_withDensity_eq_re_mellinInv
    (mul_pos (pow_pos hα₁ k₁) (pow_pos hα₂ k₂)) hD (by omega) hγ hz
    hstep.1 (fun t ↦ (hf_rn t).1) (fun t ↦ (hf_rn t).2) hstep.2.2.1 hp
    (continuous_mellin_twoGroup_vertical hk₁ hk₂ hμ₁ hα₁ hμ₂ hα₂ γ) hf_dec,
    corollary4_twoProduct_cdf k₁ k₂ hμ₁ hμ₂ α₁ α₂ hz hγ, Complex.ofReal_re, ← Complex.re_ofReal_mul,
    mellinInv_const_mul]
  congr 2 with s
  rw [mellin_twoGroupProduct_shiftedExp hk₁ hk₂ hμ₁ hα₁ hμ₂ hα₂ s,
    Complex.ofReal_exp, Complex.cpow_natCast, Complex.cpow_natCast]
  have hz_split : ((μ₁ ^ k₁ * μ₂ ^ k₂ * z : ℝ) : ℂ) ^ (-(s - 1)) =
      ((μ₁ ^ k₁ * μ₂ ^ k₂ : ℝ) : ℂ) ^ (-s) *
        ((μ₁ : ℂ) ^ k₁ * (μ₂ : ℂ) ^ k₂) * (z : ℂ) ^ (1 - s) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
        (mul_nonneg (pow_nonneg hμ₁.le k₁) (pow_nonneg hμ₂.le k₂)) hz.le (-(s - 1)),
      show -(s - 1) = (-s) + 1 by ring, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
        (mul_pos (pow_pos hμ₁ k₁) (pow_pos hμ₂ k₂)).ne'),
      Complex.cpow_one, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
      show 1 - s = -s + 1 by ring]
  rw [hz_split]; ring

/-- Merging two identical shifted-exponential parameter blocks in `twoProductCDF`. -/
theorem twoProductCDF_same_params (k₁ k₂ : ℕ) (μ α γ z : ℝ) :
    twoProductCDF k₁ k₂ μ α μ α γ z = singleProductCDF (k₁ + k₂) μ α γ z := by
  have hlow : lowerTwoCDF k₁ k₂ (α * μ) (α * μ) =
      Fin.snoc (fun _ : Fin (k₁ + k₂) ↦ (⟨1, 1, α * μ⟩ : IncompleteFoxHParam)) ⟨0, 1, 0⟩ := by
    rw [lowerTwoCDF]; congr 1; ext i; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  rw [twoProductCDF_def, singleProductCDF_def, hlow, ← pow_add]; congr 2; push_cast; ring

/-- Erratum verification for the CDF shift parameter:
`complexUpperGamma 0 1 ≠ complexUpperGamma 1 1`. -/
theorem erratum_product_cdf_shift_param :
    Real.upperIncompleteGamma 0 1 ≠ Real.upperIncompleteGamma 1 1 ∧
      complexUpperGamma 0 1 ≠ complexUpperGamma 1 1 := by
  have hlt : Real.upperIncompleteGamma 0 1 < Real.upperIncompleteGamma 1 1 := by
    rw [← sub_pos, Real.upperIncompleteGamma_eq_integral zero_le_one,
      Real.upperIncompleteGamma_eq_integral zero_le_one,
      ← integral_sub (Real.integrableOn_rpow_mul_exp_neg_Ioi zero_lt_one)
        (Real.integrableOn_rpow_mul_exp_neg_Ioi zero_lt_one)]
    have hdiff_pos : ∀ t ∈ Ioi (1 : ℝ),
        0 < t ^ ((1 : ℝ) - 1) * Real.exp (-t) - t ^ ((0 : ℝ) - 1) * Real.exp (-t) := by
      intro t (ht : 1 < t); rw [zero_sub, Real.rpow_neg_one, sub_self, Real.rpow_zero, ← sub_mul]
      exact mul_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ ht)) (Real.exp_pos _)
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hdiff_pos t ht).le)
      ((Real.integrableOn_rpow_mul_exp_neg_Ioi zero_lt_one).sub
        (Real.integrableOn_rpow_mul_exp_neg_Ioi zero_lt_one))).2 ?_
    have hsup : Function.support
        (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * Real.exp (-t) - t ^ ((0 : ℝ) - 1) * Real.exp (-t)) ∩
        Ioi 1 = Ioi 1 := Set.ext fun t ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hdiff_pos t h).ne', h⟩⟩
    rw [hsup, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  refine ⟨ne_of_lt hlt, fun h ↦ ne_of_lt hlt ?_⟩
  have h0 : complexUpperGamma 0 1 = (Real.upperIncompleteGamma 0 1 : ℂ) := by
    simpa using complexUpperGamma_ofReal 0 1
  have h1 : complexUpperGamma 1 1 = (Real.upperIncompleteGamma 1 1 : ℂ) := by
    simpa using complexUpperGamma_ofReal 1 1
  rw [h0, h1] at h; exact Complex.ofReal_injective h

/-! ### 4. Strategy II HARQ-IR outage probabilities (`Qsdk11`–`Qsdsrsrd2`) -/

/-- Log-sum to product event equivalence for single-link HARQ-IR. -/
theorem harqIR_single_event_iff {k : ℕ} {g : Fin k → ℝ} {Γ R : ℝ}
    (hΓ : 0 < Γ) (hg : ∀ i : Fin k, 0 ≤ g i) :
    (∑ i : Fin k, Real.logb 2 (1 + Γ * g i)) ≤ R ↔ (∏ i : Fin k, (1 + Γ * g i)) ≤ (2 : ℝ) ^ R := by
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin k)), 1 + Γ * g i ≠ 0 := fun i _ ↦ by
    linarith [mul_nonneg hΓ.le (hg i)]
  have hprod_pos : 0 < ∏ i : Fin k, (1 + Γ * g i) :=
    Finset.prod_pos fun i _ ↦ by linarith [mul_nonneg hΓ.le (hg i)]
  rw [← Real.logb_prod (Finset.univ : Finset (Fin k)) (fun i ↦ 1 + Γ * g i) hpos,
    Real.logb, div_le_iff₀ (Real.log_pos one_lt_two),
    Real.rpow_def_of_pos zero_lt_two, Real.log_le_iff_le_exp hprod_pos]; ring_nf

/-- Log-sum to product event equivalence for two-link cooperative HARQ-IR. -/
theorem harqIR_two_event_iff {k₁ k₂ : ℕ} {g₁ : Fin k₁ → ℝ} {g₂ : Fin k₂ → ℝ}
    {Γ₁ Γ₂ R : ℝ} (hΓ₁ : 0 < Γ₁) (hΓ₂ : 0 < Γ₂)
    (hg₁ : ∀ i : Fin k₁, 0 ≤ g₁ i) (hg₂ : ∀ j : Fin k₂, 0 ≤ g₂ j) :
    (∑ i : Fin k₁, Real.logb 2 (1 + Γ₁ * g₁ i)) + (∑ j : Fin k₂, Real.logb 2 (1 + Γ₂ * g₂ j)) ≤ R ↔
      (∏ i : Fin k₁, (1 + Γ₁ * g₁ i)) * (∏ j : Fin k₂, (1 + Γ₂ * g₂ j)) ≤ (2 : ℝ) ^ R := by
  have hpos₁ : ∀ i ∈ (Finset.univ : Finset (Fin k₁)), 1 + Γ₁ * g₁ i ≠ 0 := fun i _ ↦ by
    linarith [mul_nonneg hΓ₁.le (hg₁ i)]
  have hpos₂ : ∀ j ∈ (Finset.univ : Finset (Fin k₂)), 1 + Γ₂ * g₂ j ≠ 0 := fun j _ ↦ by
    linarith [mul_nonneg hΓ₂.le (hg₂ j)]
  have hp₁ : 0 < ∏ i : Fin k₁, (1 + Γ₁ * g₁ i) :=
    Finset.prod_pos fun i _ ↦ by linarith [mul_nonneg hΓ₁.le (hg₁ i)]
  have hp₂ : 0 < ∏ j : Fin k₂, (1 + Γ₂ * g₂ j) :=
    Finset.prod_pos fun j _ ↦ by linarith [mul_nonneg hΓ₂.le (hg₂ j)]
  rw [← Real.logb_prod (Finset.univ : Finset (Fin k₁)) (fun i ↦ 1 + Γ₁ * g₁ i) hpos₁,
    ← Real.logb_prod (Finset.univ : Finset (Fin k₂)) (fun j ↦ 1 + Γ₂ * g₂ j) hpos₂,
    ← Real.logb_mul hp₁.ne' hp₂.ne', Real.logb, div_le_iff₀ (Real.log_pos one_lt_two),
    Real.rpow_def_of_pos zero_lt_two, Real.log_le_iff_le_exp (mul_pos hp₁ hp₂)]; ring_nf

/-- Probability identity for single-link HARQ-IR outage event. -/
theorem harqIR_single_outage_prob_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} {g : Fin k → Ω → ℝ} {Γ R : ℝ} (hΓ : 0 < Γ)
    (hg : ∀ i : Fin k, ∀ ω : Ω, 0 ≤ g i ω) :
    P.real {ω : Ω | (∑ i : Fin k, Real.logb 2 (1 + Γ * g i ω)) ≤ R} =
      P.real {ω : Ω | (∏ i : Fin k, (1 + Γ * g i ω)) ≤ (2 : ℝ) ^ R} := by
  congr 1 with ω; exact harqIR_single_event_iff hΓ (fun i ↦ hg i ω)

/-- Probability identity for two-link cooperative HARQ-IR outage event. -/
theorem harqIR_two_outage_prob_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k₁ k₂ : ℕ} {g₁ : Fin k₁ → Ω → ℝ} {g₂ : Fin k₂ → Ω → ℝ} {Γ₁ Γ₂ R : ℝ}
    (hΓ₁ : 0 < Γ₁) (hΓ₂ : 0 < Γ₂)
    (hg₁ : ∀ i : Fin k₁, ∀ ω : Ω, 0 ≤ g₁ i ω) (hg₂ : ∀ j : Fin k₂, ∀ ω : Ω, 0 ≤ g₂ j ω) :
    P.real {ω : Ω | (∑ i : Fin k₁, Real.logb 2 (1 + Γ₁ * g₁ i ω)) +
        (∑ j : Fin k₂, Real.logb 2 (1 + Γ₂ * g₂ j ω)) ≤ R} =
      P.real {ω : Ω | (∏ i : Fin k₁, (1 + Γ₁ * g₁ i ω)) *
        (∏ j : Fin k₂, (1 + Γ₂ * g₂ j ω)) ≤ (2 : ℝ) ^ R} := by
  congr 1 with ω; exact harqIR_two_event_iff hΓ₁ hΓ₂ (fun i ↦ hg₁ i ω) (fun j ↦ hg₂ j ω)

private lemma ae_nonneg_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hX : HasLaw X (expMeasure r) P) :
    ∀ᵐ ω : Ω ∂P, 0 ≤ X ω := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [ae_iff]
  refine measure_mono_null (fun _ h ↦ mem_preimage.mpr (mem_Iic.mpr (le_of_not_ge h))) ?_
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic, hX.map_eq]
  have h0 : cdf (expMeasure r) 0 = 0 := by rw [cdf_expMeasure_eq hr 0]; simp
  rw [cdf_eq_real, measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
  exact h0.resolve_right (measure_ne_top _ _)

private lemma hasLaw_one_add_mul_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {Γ δSq : ℝ} (hΓ : 0 < Γ) (hδ : 0 < δSq)
    (hX : HasLaw X (expMeasure (1 / δSq)) P) :
    HasLaw (fun ω : Ω ↦ 1 + Γ * X ω) (shiftedExpMeasure (1 / (Γ * δSq)) 1) P := by
  have hmap : HasLaw (fun ω : Ω ↦ 1 + Γ * X ω)
      ((expMeasure (1 / δSq)).map (fun x : ℝ ↦ 1 + Γ * x)) P :=
    (hasLaw_map (by fun_prop : AEMeasurable (fun x : ℝ ↦ 1 + Γ * x) (expMeasure (1 / δSq)))).comp hX
  rw [expMeasure_map_one_add_mul (one_div_pos.mpr hδ) hΓ] at hmap
  have hrate : (1 / δSq) / Γ = 1 / (Γ * δSq) := by field_simp [hΓ.ne', hδ.ne']
  rwa [hrate] at hmap

/-- Closed-form single-link HARQ-IR outage probability $Q_{uv, k_1}$. -/
def harqIRSingleLinkOutage (k : ℕ) (Γ δSq R γ : ℝ) : ℝ :=
  singleProductCDF k (1 / (Γ * δSq)) 1 γ ((2 : ℝ) ^ R)

/-- Unfolding lemma for `harqIRSingleLinkOutage`. -/
theorem harqIRSingleLinkOutage_def (k : ℕ) (Γ δSq R γ : ℝ) :
    harqIRSingleLinkOutage k Γ δSq R γ = singleProductCDF k (1 / (Γ * δSq)) 1 γ ((2 : ℝ) ^ R) := by
  unfold harqIRSingleLinkOutage; rfl

/-- Explicit Fox's $H$ expansion of `harqIRSingleLinkOutage`. -/
theorem harqIRSingleLinkOutage_eq (k : ℕ) (Γ δSq R γ : ℝ) :
    harqIRSingleLinkOutage k Γ δSq R γ = Real.exp ((k : ℝ) / (Γ * δSq)) *
        incompleteFoxH k 1 1 (k + 1)
          (fun _ ↦ ⟨1, 1, 0⟩)
          (Fin.snoc (fun _ ↦ ⟨1, 1, 1 / (Γ * δSq)⟩) ⟨0, 1, 0⟩)
          (γ - 1) ((1 / (Γ * δSq)) ^ k * (2 : ℝ) ^ R) := by
  rw [harqIRSingleLinkOutage_def, singleProductCDF_def]; simp only [mul_one, mul_div_assoc']

/-- Unconditional single-link HARQ-IR outage probability over i.i.d. Rayleigh fading gains. -/
theorem harqIRSingleLinkOutage_eq_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (hk : 1 ≤ k) {Γ δSq R γ : ℝ} (hΓ : 0 < Γ) (hδ : 0 < δSq) (hγ : γ < 1)
    {g : Fin k → Ω → ℝ} (hIndep : iIndepFun g P)
    (hLaw : ∀ i : Fin k, HasLaw (g i) (expMeasure (1 / δSq)) P) :
    P.real {ω : Ω | (∑ i : Fin k, Real.logb 2 (1 + Γ * g i ω)) ≤ R} =
      harqIRSingleLinkOutage k Γ δSq R γ := by
  have hae : ∀ᵐ ω : Ω ∂P, ∀ i : Fin k, 0 ≤ g i ω :=
    ae_all_iff.mpr fun i ↦ ae_nonneg_of_hasLaw_expMeasure (one_div_pos.mpr hδ) (hLaw i)
  have hev_eq : {ω : Ω | (∑ i : Fin k, Real.logb 2 (1 + Γ * g i ω)) ≤ R} =ᵐ[P]
      {ω : Ω | (∏ i : Fin k, (1 + Γ * g i ω)) ≤ (2 : ℝ) ^ R} := by
    filter_upwards [hae] with ω hω; exact harqIR_single_event_iff hΓ hω
  rw [measureReal_congr hev_eq, harqIRSingleLinkOutage_def]
  exact corollary4_singleProduct_cdf_eq_prob P hk (one_div_pos.mpr (mul_pos hΓ hδ)) zero_lt_one
    (hIndep.comp (fun _ x ↦ 1 + Γ * x) (fun _ ↦ by fun_prop))
    (fun i ↦ hasLaw_one_add_mul_expMeasure hΓ hδ (hLaw i)) hγ (Real.rpow_pos_of_pos zero_lt_two R)

/-- Closed-form two-link cooperative HARQ-IR outage probability $Q_{srd, k_1; k_2}$. -/
def harqIRTwoLinkOutage (k₁ k₂ : ℕ) (Γsd δsdSq Γrd δrdSq R γ : ℝ) : ℝ :=
  twoProductCDF k₁ k₂ (1 / (Γsd * δsdSq)) 1 (1 / (Γrd * δrdSq)) 1 γ ((2 : ℝ) ^ R)

/-- Unfolding lemma for `harqIRTwoLinkOutage`. -/
theorem harqIRTwoLinkOutage_def (k₁ k₂ : ℕ) (Γsd δsdSq Γrd δrdSq R γ : ℝ) :
    harqIRTwoLinkOutage k₁ k₂ Γsd δsdSq Γrd δrdSq R γ =
      twoProductCDF k₁ k₂ (1 / (Γsd * δsdSq)) 1 (1 / (Γrd * δrdSq)) 1 γ ((2 : ℝ) ^ R) := by
  unfold harqIRTwoLinkOutage; rfl

/-- Explicit Fox's $H$ expansion of `harqIRTwoLinkOutage`. -/
theorem harqIRTwoLinkOutage_eq (k₁ k₂ : ℕ) (Γsd δsdSq Γrd δrdSq R γ : ℝ) :
    harqIRTwoLinkOutage k₁ k₂ Γsd δsdSq Γrd δrdSq R γ =
      Real.exp ((k₁ : ℝ) / (Γsd * δsdSq) + (k₂ : ℝ) / (Γrd * δrdSq)) *
        incompleteFoxH (k₁ + k₂) 1 1 (k₁ + k₂ + 1)
          (fun _ ↦ ⟨1, 1, 0⟩)
          (lowerTwoCDF k₁ k₂ (1 / (Γsd * δsdSq)) (1 / (Γrd * δrdSq)))
          (γ - 1) ((1 / (Γsd * δsdSq)) ^ k₁ * (1 / (Γrd * δrdSq)) ^ k₂ * (2 : ℝ) ^ R) := by
  rw [harqIRTwoLinkOutage_def, twoProductCDF_def]; simp only [mul_one, mul_div_assoc']

/-- Unconditional two-link cooperative HARQ-IR outage probability over independent Rayleigh
fading channels. -/
theorem harqIRTwoLinkOutage_eq_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {Γsd δsdSq Γrd δrdSq R γ : ℝ}
    (hΓsd : 0 < Γsd) (hδsd : 0 < δsdSq) (hΓrd : 0 < Γrd) (hδrd : 0 < δrdSq) (hγ : γ < 1)
    {gsd : Fin k₁ → Ω → ℝ} {grd : Fin k₂ → Ω → ℝ}
    (hIndep : iIndepFun (Sum.elim gsd grd) P)
    (hLawSd : ∀ i : Fin k₁, HasLaw (gsd i) (expMeasure (1 / δsdSq)) P)
    (hLawRd : ∀ j : Fin k₂, HasLaw (grd j) (expMeasure (1 / δrdSq)) P) :
    P.real {ω : Ω | (∑ i : Fin k₁, Real.logb 2 (1 + Γsd * gsd i ω)) +
        (∑ j : Fin k₂, Real.logb 2 (1 + Γrd * grd j ω)) ≤ R} =
      harqIRTwoLinkOutage k₁ k₂ Γsd δsdSq Γrd δrdSq R γ := by
  have hae1 : ∀ᵐ ω : Ω ∂P, ∀ i : Fin k₁, 0 ≤ gsd i ω :=
    ae_all_iff.mpr fun i ↦ ae_nonneg_of_hasLaw_expMeasure (one_div_pos.mpr hδsd) (hLawSd i)
  have hae2 : ∀ᵐ ω : Ω ∂P, ∀ j : Fin k₂, 0 ≤ grd j ω :=
    ae_all_iff.mpr fun j ↦ ae_nonneg_of_hasLaw_expMeasure (one_div_pos.mpr hδrd) (hLawRd j)
  have hev_eq : {ω : Ω | (∑ i : Fin k₁, Real.logb 2 (1 + Γsd * gsd i ω)) +
      (∑ j : Fin k₂, Real.logb 2 (1 + Γrd * grd j ω)) ≤ R} =ᵐ[P]
      {ω : Ω | (∏ i : Fin k₁, (1 + Γsd * gsd i ω)) *
        (∏ j : Fin k₂, (1 + Γrd * grd j ω)) ≤ (2 : ℝ) ^ R} := by
    filter_upwards [hae1, hae2] with ω hω1 hω2
    exact harqIR_two_event_iff hΓsd hΓrd hω1 hω2
  rw [measureReal_congr hev_eq, harqIRTwoLinkOutage_def]
  let φ : Fin k₁ ⊕ Fin k₂ → ℝ → ℝ := Sum.elim (fun _ x ↦ 1 + Γsd * x) (fun _ x ↦ 1 + Γrd * x)
  have hφ : ∀ idx : Fin k₁ ⊕ Fin k₂, Measurable (φ idx) := fun idx ↦ by
    cases idx <;> simp only [φ, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hIndepH : iIndepFun (Sum.elim (fun i ω ↦ 1 + Γsd * gsd i ω)
      (fun j ω ↦ 1 + Γrd * grd j ω)) P := by
    have hcomp := hIndep.comp φ hφ
    simp only [Function.comp_def] at hcomp
    have heq : (fun idx ω ↦ φ idx (Sum.elim gsd grd idx ω)) =
        Sum.elim (fun i ω ↦ 1 + Γsd * gsd i ω) (fun j ω ↦ 1 + Γrd * grd j ω) := by
      ext idx ω; cases idx <;> rfl
    rwa [heq] at hcomp
  exact corollary4_twoProduct_cdf_eq_prob P hk₁ hk₂
    (one_div_pos.mpr (mul_pos hΓsd hδsd)) zero_lt_one
    (one_div_pos.mpr (mul_pos hΓrd hδrd)) zero_lt_one hIndepH
    (fun i ↦ hasLaw_one_add_mul_expMeasure hΓsd hδsd (hLawSd i))
    (fun j ↦ hasLaw_one_add_mul_expMeasure hΓrd hδrd (hLawRd j))
    hγ (Real.rpow_pos_of_pos zero_lt_two R)

/-- Symmetric single-link HARQ-IR outage formula with transmit power `P`, noise variance `N ≠ 0`,
and channel variance `δSq`. -/
theorem harqIRSingleLinkOutage_symmetric (k₁ : ℕ) (P : ℝ) {N : ℝ} (hN : N ≠ 0) (δSq R γ : ℝ) :
    harqIRSingleLinkOutage k₁ (P / N) δSq R γ = Real.exp ((k₁ : ℝ) * N / (P * δSq)) *
        incompleteFoxH k₁ 1 1 (k₁ + 1)
          (fun _ ↦ ⟨1, 1, 0⟩)
          (Fin.snoc (fun _ ↦ ⟨1, 1, N / (P * δSq)⟩) ⟨0, 1, 0⟩)
          (γ - 1) ((N / (P * δSq)) ^ k₁ * (2 : ℝ) ^ R) := by
  have hrate : 1 / ((P / N) * δSq) = N / (P * δSq) := by field_simp [hN]
  rw [harqIRSingleLinkOutage_eq, hrate]; congr 2; field_simp [hN]

/-- Unconditional symmetric single-link HARQ-IR outage probability. -/
theorem harqIRSingleLinkOutage_symmetric_eq_prob {Ω : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    {k₁ : ℕ} (hk₁ : 1 ≤ k₁) {P N δSq R γ : ℝ} (hP : 0 < P) (hN : 0 < N) (hδ : 0 < δSq)
    (hγ : γ < 1) {g : Fin k₁ → Ω → ℝ} (hIndep : iIndepFun g μP)
    (hLaw : ∀ i : Fin k₁, HasLaw (g i) (expMeasure (1 / δSq)) μP) :
    μP.real {ω : Ω | (∑ i : Fin k₁, Real.logb 2 (1 + (P / N) * g i ω)) ≤ R} =
      Real.exp ((k₁ : ℝ) * N / (P * δSq)) * incompleteFoxH k₁ 1 1 (k₁ + 1)
          (fun _ ↦ ⟨1, 1, 0⟩)
          (Fin.snoc (fun _ ↦ ⟨1, 1, N / (P * δSq)⟩) ⟨0, 1, 0⟩)
          (γ - 1) ((N / (P * δSq)) ^ k₁ * (2 : ℝ) ^ R) := by
  rw [harqIRSingleLinkOutage_eq_prob μP hk₁ (div_pos hP hN) hδ hγ hIndep hLaw,
    harqIRSingleLinkOutage_symmetric k₁ P hN.ne' δSq R γ]

/-- Symmetric two-link HARQ-IR outage formula with transmit power `P`, noise variance `N ≠ 0`,
and channel variance `δSq`. -/
theorem harqIRTwoLinkOutage_symmetric (k₁ k₂ : ℕ) (P : ℝ) {N : ℝ} (hN : N ≠ 0) (δSq R γ : ℝ) :
    harqIRTwoLinkOutage k₁ k₂ (P / N) δSq (P / N) δSq R γ =
      Real.exp (N * ((k₁ : ℝ) + (k₂ : ℝ)) / (P * δSq)) * incompleteFoxH (k₁ + k₂) 1 1 (k₁ + k₂ + 1)
          (fun _ ↦ ⟨1, 1, 0⟩)
          (Fin.snoc (fun _ ↦ ⟨1, 1, N / (P * δSq)⟩) ⟨0, 1, 0⟩)
          (γ - 1) ((N / (P * δSq)) ^ (k₁ + k₂) * (2 : ℝ) ^ R) := by
  have hrate : 1 / ((P / N) * δSq) = N / (P * δSq) := by field_simp [hN]
  rw [harqIRTwoLinkOutage_def, twoProductCDF_same_params, singleProductCDF_def, hrate]
  simp only [one_mul]; congr 2; push_cast; ring

/-- Unconditional symmetric two-link cooperative HARQ-IR outage probability. -/
theorem harqIRTwoLinkOutage_symmetric_eq_prob {Ω : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {P N δSq R γ : ℝ}
    (hP : 0 < P) (hN : 0 < N) (hδ : 0 < δSq) (hγ : γ < 1)
    {gsd : Fin k₁ → Ω → ℝ} {grd : Fin k₂ → Ω → ℝ}
    (hIndep : iIndepFun (Sum.elim gsd grd) μP)
    (hLawSd : ∀ i : Fin k₁, HasLaw (gsd i) (expMeasure (1 / δSq)) μP)
    (hLawRd : ∀ j : Fin k₂, HasLaw (grd j) (expMeasure (1 / δSq)) μP) :
    μP.real {ω : Ω | (∑ i : Fin k₁, Real.logb 2 (1 + (P / N) * gsd i ω)) +
        (∑ j : Fin k₂, Real.logb 2 (1 + (P / N) * grd j ω)) ≤ R} =
      Real.exp (N * ((k₁ : ℝ) + (k₂ : ℝ)) / (P * δSq)) * incompleteFoxH (k₁ + k₂) 1 1 (k₁ + k₂ + 1)
          (fun _ ↦ ⟨1, 1, 0⟩)
          (Fin.snoc (fun _ ↦ ⟨1, 1, N / (P * δSq)⟩) ⟨0, 1, 0⟩)
          (γ - 1) ((N / (P * δSq)) ^ (k₁ + k₂) * (2 : ℝ) ^ R) := by
  rw [harqIRTwoLinkOutage_eq_prob μP hk₁ hk₂ (div_pos hP hN) hδ (div_pos hP hN) hδ hγ
      hIndep hLawSd hLawRd, harqIRTwoLinkOutage_symmetric k₁ k₂ P hN.ne' δSq R γ]

end Papers.arxiv_2304_13503

end
