module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham Roy, "Generalized Mahler measures of
   Laurent polynomials", arXiv:2308.04601, https://arxiv.org/abs/2308.04601, DOI:
   https://doi.org/10.1007/s11139-023-00814-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2308_04601.Defs
public import Papers.arxiv_2308_04601.EtaAndJensen

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Auxiliary Lemmas for the Generalized Mahler Measure of $Q_4$

This module formalizes the definitions, Boyd change of variables, Jensen reduction, differential
form identities (Lemmas 6.1–6.3), and arc characterization from Section 6 of the paper for
$Q_4(x, y) = x + x^{-1} + y + y^{-1} + 4$.

## Source correspondence

* `Main_Article_Subham_Roy.tex`:
  - Section 6 (`\label{eq:CoV}`, `\label{evalmaincd}`–`\label{cdpart2.1}`,
    L786–819): `Q4`, `R4`, `A_cd`, `zRoot`, `evalLaurent_Q4_changeOfVars`,
    `generalizedMahlerMeasure2_Q4_eq`, `generalizedMahlerMeasure2_R4_eq`.
  - Lemma 6.1 (`\label{lemma1.3}`, L820–822, L841–845): `lemma_eta_zRoot`.
  - Lemma 6.2 (`\label{lemma1.4}`, L824–826): `lemma_dArg_cayley`.
  - Lemma 6.3 (`\label{lemma1.5}`, L834–836, L848–855): `lemma_integral_dArg_cayley`.
  - Equation (32) (`\label{condition}`, L860–865): `norm_zRoot_gt_iff`,
    `circleMap_zero_eq_mul_exp`.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_04601

open MeasureTheory AddCircle Real UnitAddTorus
open scoped ComplexConjugate

/-! ### Core Definitions -/

/-- The Laurent polynomial $Q_4(x, y) = x + x^{-1} + y + y^{-1} + 4$. -/
def Q4 : LaurentPoly 2 :=
  varX + laurentVarPow 0 (-1) + varY + laurentVarPow 1 (-1) + laurentC 4

/-- The bilinear factor $R(w, z) = 1 + i w + i z + w z$. -/
def R4 : LaurentPoly 2 :=
  laurentC 1 + Complex.I • varX + Complex.I • varY + varX * varY

/-- The threshold parameter $\mathcal{A}_{c, d} = \frac{1 - d^2}{1 + d^2}\cdot\frac{1 + c^2}{2c}$.
-/
def A_cd (c d : ℝ) : ℝ :=
  ((1 - d ^ 2) / (1 + d ^ 2)) * ((1 + c ^ 2) / (2 * c))

/-- The unique $z$-root $z(w) = -\frac{1 + i w}{i + w}$ of $R(w, z) = 1 + i w + i z + w z$. -/
def zRoot (w : ℂ) : ℂ :=
  -(1 + Complex.I * w) / (Complex.I + w)

theorem Q4_def :
    Q4 = varX + laurentVarPow 0 (-1) + varY + laurentVarPow 1 (-1) + laurentC 4 := by rfl

theorem R4_def :
    R4 = laurentC 1 + Complex.I • varX + Complex.I • varY + varX * varY := by rfl

theorem A_cd_def (c d : ℝ) :
    A_cd c d = ((1 - d ^ 2) / (1 + d ^ 2)) * ((1 + c ^ 2) / (2 * c)) := by rfl

theorem zRoot_def (w : ℂ) :
    zRoot w = -(1 + Complex.I * w) / (Complex.I + w) := by rfl

@[simp] theorem evalLaurent_laurentVarPow_fin2_0 (e : ℤ) (x y : ℂ) :
    evalLaurent (laurentVarPow (n := 2) 0 e) (pairPoint x y) = x ^ e := by
  rw [laurentVarPow_def, evalLaurent_single, one_mul, Fin.prod_univ_two]
  simp [pairPoint_zero, pairPoint_one]

@[simp] theorem evalLaurent_laurentVarPow_fin2_1 (e : ℤ) (x y : ℂ) :
    evalLaurent (laurentVarPow (n := 2) 1 e) (pairPoint x y) = y ^ e := by
  rw [laurentVarPow_def, evalLaurent_single, one_mul, Fin.prod_univ_two]
  simp [pairPoint_zero, pairPoint_one]

@[simp] theorem evalLaurent_Q4 (x y : ℂ) :
    evalLaurent Q4 (pairPoint x y) = x + x⁻¹ + y + y⁻¹ + 4 := by
  rw [Q4_def, varX_def, varY_def]
  simp

@[simp] theorem evalLaurent_R4 (w z : ℂ) :
    evalLaurent R4 (pairPoint w z) = 1 + Complex.I * w + Complex.I * z + w * z := by
  rw [R4_def, varX_def, varY_def]
  have hprod : evalLaurent (laurentVarPow (n := 2) 0 1 * laurentVarPow (n := 2) 1 1)
      (pairPoint w z) = w * z := by
    rw [laurentVarPow_def, laurentVarPow_def, AddMonoidAlgebra.single_mul_single,
      evalLaurent_single, one_mul, one_mul, Fin.prod_univ_two]
    simp [pairPoint_zero, pairPoint_one]
  simp [hprod]

theorem Q4_ne_zero : Q4 ≠ 0 := by
  intro h
  have hv := congrArg (fun P ↦ evalLaurent P (pairPoint 1 1)) h
  simp at hv
  norm_num at hv

theorem R4_ne_zero : R4 ≠ 0 := by
  intro h
  have hv := congrArg (fun P ↦ evalLaurent P (pairPoint 0 0)) h
  simp at hv

/-! ### Change of Variables and Reduction to $R(w, z)$ -/

/-- **Equation `\label{eq:CoV}` (L791)**: Boyd's factorization of $Q_4(w/z, w z)$. -/
theorem evalLaurent_Q4_changeOfVars {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0) :
    evalLaurent Q4 (pairPoint (w / z) (w * z)) =
      (w * z)⁻¹ * (1 + Complex.I * w + Complex.I * z + w * z) *
        (1 - Complex.I * w - Complex.I * z + w * z) := by
  rw [evalLaurent_Q4]
  have hwz : w * z ≠ 0 := mul_ne_zero hw hz
  field_simp [hw, hz, hwz]
  ring_nf
  simp only [Complex.I_sq]
  ring

private def boydEndo : UnitAddTorus (Fin 2) →+ UnitAddTorus (Fin 2) where
  toFun θ := ![θ 0 - θ 1, θ 0 + θ 1]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' θ η := by
    ext i; fin_cases i
    · change (θ 0 + η 0) - (θ 1 + η 1) = (θ 0 - θ 1) + (η 0 - η 1); abel
    · change (θ 0 + η 0) + (θ 1 + η 1) = (θ 0 + θ 1) + (η 0 + η 1); abel

private lemma continuous_boydEndo : Continuous boydEndo := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact (continuous_apply 0).sub (continuous_apply 1)
  · exact (continuous_apply 0).add (continuous_apply 1)

private lemma surjective_boydEndo : Function.Surjective boydEndo := by
  intro ψ
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (ψ 0)
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (ψ 1)
  refine ⟨![((u + v) / 2 : ℝ), ((v - u) / 2 : ℝ)], ?_⟩
  ext i
  fin_cases i
  · change (((u + v) / 2 : ℝ) : UnitAddCircle) - (((v - u) / 2 : ℝ) : UnitAddCircle) = ψ 0
    rw [← QuotientAddGroup.mk_sub, show (u + v) / 2 - (v - u) / 2 = u by ring, hu]
  · change (((u + v) / 2 : ℝ) : UnitAddCircle) + (((v - u) / 2 : ℝ) : UnitAddCircle) = ψ 1
    rw [← QuotientAddGroup.mk_add, show (u + v) / 2 + (v - u) / 2 = v by ring, hv]

private lemma measurePreserving_boydEndo :
    MeasurePreserving boydEndo (volume : Measure (UnitAddTorus (Fin 2))) volume :=
  boydEndo.measurePreserving continuous_boydEndo surjective_boydEndo rfl

private lemma fourier_one_add (x y : UnitAddCircle) :
    (fourier 1 (x + y) : ℂ) = fourier 1 x * fourier 1 y := by
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    induction y using QuotientAddGroup.induction_on with
    | H t =>
      rw [← QuotientAddGroup.mk_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
        ← Complex.exp_add]
      congr 1; push_cast; ring

private lemma fourier_one_sub (x y : UnitAddCircle) :
    (fourier 1 (x - y) : ℂ) = fourier 1 x / fourier 1 y := by
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    induction y using QuotientAddGroup.induction_on with
    | H t =>
      rw [← QuotientAddGroup.mk_sub, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
        ← Complex.exp_sub]
      congr 1; push_cast; ring

private lemma fourier_one_half : (fourier 1 (((1 / 2 : ℝ) : UnitAddCircle)) : ℂ) = -1 := by
  rw [fourier_coe_apply]
  have h : 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private lemma pairRadii_pos' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ i : Fin 2, 0 < pairRadii a b i := by
  intro i; fin_cases i
  · simpa only [Fin.zero_eta, pairRadii_zero] using ha
  · simpa only [Fin.mk_one, pairRadii_one] using hb

/-- **Equation `\label{eq:factor4}` (L795)**: reduction of $\mathrm{m}_{a, b}(Q_4)$ to
$\mathrm{m}_{c, d}(R_4)$ with $c = \sqrt{a b}$ and $d = \sqrt{b / a}$. -/
theorem generalizedMahlerMeasure2_Q4_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let c := Real.sqrt (a * b)
    let d := Real.sqrt (b / a)
    generalizedMahlerMeasure2 a b Q4 = -Real.log b + 2 * generalizedMahlerMeasure2 c d R4 := by
  dsimp only
  set c := Real.sqrt (a * b)
  set d := Real.sqrt (b / a)
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hb ha)
  have hcd_mul : c * d = b := by
    rw [← Real.sqrt_mul (mul_pos ha hb).le, show a * b * (b / a) = b ^ 2 by field_simp [ha.ne'],
      Real.sqrt_sq hb.le]
  have hcd_div : c / d = a := by
    rw [← Real.sqrt_div (mul_pos ha hb).le,
      show a * b / (b / a) = a ^ 2 by field_simp [ha.ne', hb.ne'], Real.sqrt_sq ha.le]
  have hparam : ∀ θ : UnitAddTorus (Fin 2),
      torusParam (pairRadii a b) (boydEndo θ) =
        pairPoint (torusParam (pairRadii c d) θ 0 / torusParam (pairRadii c d) θ 1)
          (torusParam (pairRadii c d) θ 0 * torusParam (pairRadii c d) θ 1) := by
    intro θ; ext i; fin_cases i
    · simp only [Fin.zero_eta, torusParam_apply, pairRadii_zero, pairRadii_one, pairPoint_zero]
      change (a : ℂ) * fourier 1 (θ 0 - θ 1) =
        ((c : ℂ) * fourier 1 (θ 0)) / ((d : ℂ) * fourier 1 (θ 1))
      rw [fourier_one_sub, ← hcd_div, Complex.ofReal_div]; ring
    · simp only [Fin.mk_one, torusParam_apply, pairRadii_zero, pairRadii_one, pairPoint_one]
      change (b : ℂ) * fourier 1 (θ 0 + θ 1) =
        ((c : ℂ) * fourier 1 (θ 0)) * ((d : ℂ) * fourier 1 (θ 1))
      rw [fourier_one_add, ← hcd_mul, Complex.ofReal_mul]; ring
  let shift : UnitAddTorus (Fin 2) :=
    ![((1 / 2 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)]
  have hshift_param : ∀ θ : UnitAddTorus (Fin 2),
      torusParam (pairRadii c d) (θ + shift) =
        pairPoint (-torusParam (pairRadii c d) θ 0) (-torusParam (pairRadii c d) θ 1) := by
    intro θ; ext i; fin_cases i
    · simp only [Fin.zero_eta, torusParam_apply, pairRadii_zero, pairPoint_zero]
      change (c : ℂ) * fourier 1 (θ 0 + ((1 / 2 : ℝ) : UnitAddCircle)) =
        -((c : ℂ) * fourier 1 (θ 0))
      rw [fourier_one_add, fourier_one_half]; ring
    · simp only [Fin.mk_one, torusParam_apply, pairRadii_one, pairPoint_one]
      change (d : ℂ) * fourier 1 (θ 1 + ((1 / 2 : ℝ) : UnitAddCircle)) =
        -((d : ℂ) * fourier 1 (θ 1))
      rw [fourier_one_add, fourier_one_half]; ring
  have hpair_torus : ∀ θ : UnitAddTorus (Fin 2),
      pairPoint (torusParam (pairRadii c d) θ 0) (torusParam (pairRadii c d) θ 1) =
        torusParam (pairRadii c d) θ := by
    intro θ; ext i; fin_cases i
    · simp [pairPoint_zero]
    · simp [pairPoint_one]
  have hshift_mp : MeasurePreserving (MeasurableEquiv.addRight shift) volume volume :=
    measurePreserving_add_right volume shift
  have hQ_int : Integrable (fun ψ : UnitAddTorus (Fin 2) ↦
      Real.log ‖evalLaurent Q4 (torusParam (pairRadii a b) ψ)‖) volume :=
    integrable_log_norm_evalLaurent (pairRadii_pos' ha hb) Q4_ne_zero
  have hR_int : Integrable (fun θ : UnitAddTorus (Fin 2) ↦
      Real.log ‖evalLaurent R4 (torusParam (pairRadii c d) θ)‖) volume :=
    integrable_log_norm_evalLaurent (pairRadii_pos' hc hd) R4_ne_zero
  have hR_shift_int : Integrable (fun θ : UnitAddTorus (Fin 2) ↦
      Real.log ‖evalLaurent R4 (torusParam (pairRadii c d) (θ + shift))‖) volume :=
    (hshift_mp.integrable_comp_emb
      (MeasurableEquiv.addRight shift).measurableEmbedding).mpr hR_int
  have hR_ae : ∀ᵐ θ : UnitAddTorus (Fin 2), evalLaurent R4 (torusParam (pairRadii c d) θ) ≠ 0 :=
    compl_mem_ae_iff.mpr (volume_evalLaurent_eq_zero (pairRadii_pos' hc hd) R4_ne_zero)
  have hR_shift_ae : ∀ᵐ θ : UnitAddTorus (Fin 2),
      evalLaurent R4 (torusParam (pairRadii c d) (θ + shift)) ≠ 0 :=
    hshift_mp.quasiMeasurePreserving.ae hR_ae
  have hboyd_eq : (∫ ψ : UnitAddTorus (Fin 2),
      Real.log ‖evalLaurent Q4 (torusParam (pairRadii a b) ψ)‖) =
      ∫ θ : UnitAddTorus (Fin 2),
        Real.log ‖evalLaurent Q4 (torusParam (pairRadii a b) (boydEndo θ))‖ := by
    calc ∫ ψ : UnitAddTorus (Fin 2),
          Real.log ‖evalLaurent Q4 (torusParam (pairRadii a b) ψ)‖ ∂volume
        = ∫ ψ : UnitAddTorus (Fin 2),
          Real.log ‖evalLaurent Q4 (torusParam (pairRadii a b) ψ)‖
            ∂(Measure.map boydEndo volume) := by rw [measurePreserving_boydEndo.map_eq]
      _ = ∫ θ : UnitAddTorus (Fin 2),
          Real.log ‖evalLaurent Q4 (torusParam (pairRadii a b) (boydEndo θ))‖ ∂volume :=
        integral_map continuous_boydEndo.measurable.aemeasurable
          (by rw [measurePreserving_boydEndo.map_eq]; exact hQ_int.aestronglyMeasurable)
  rw [generalizedMahlerMeasure2_def, generalizedMahlerMeasure_def, hboyd_eq]
  have hsplit_ae : (fun θ : UnitAddTorus (Fin 2) ↦
      Real.log ‖evalLaurent Q4 (torusParam (pairRadii a b) (boydEndo θ))‖) =ᵐ[volume]
      fun θ ↦ -Real.log b +
        Real.log ‖evalLaurent R4 (torusParam (pairRadii c d) θ)‖ +
        Real.log ‖evalLaurent R4 (torusParam (pairRadii c d) (θ + shift))‖ := by
    filter_upwards [hR_ae, hR_shift_ae] with θ h1 h2
    set w := torusParam (pairRadii c d) θ 0
    set z := torusParam (pairRadii c d) θ 1
    have hw : w ≠ 0 := torusParam_ne_zero (pairRadii_pos' hc hd) θ 0
    have hz : z ≠ 0 := torusParam_ne_zero (pairRadii_pos' hc hd) θ 1
    have hnorm_wz : ‖(w * z)⁻¹‖ = b⁻¹ := by
      rw [norm_inv, norm_mul, norm_torusParam (pairRadii_pos' hc hd) θ 0,
        norm_torusParam (pairRadii_pos' hc hd) θ 1, pairRadii_zero, pairRadii_one, hcd_mul]
    have hR1 : 1 + Complex.I * w + Complex.I * z + w * z =
        evalLaurent R4 (torusParam (pairRadii c d) θ) := by
      rw [← hpair_torus θ, evalLaurent_R4]
    have hR2 : 1 - Complex.I * w - Complex.I * z + w * z =
        evalLaurent R4 (torusParam (pairRadii c d) (θ + shift)) := by
      rw [hshift_param θ, evalLaurent_R4]; ring
    rw [hparam θ, evalLaurent_Q4_changeOfVars hw hz, hR1, hR2, norm_mul, norm_mul,
      Real.log_mul (mul_ne_zero (by rw [hnorm_wz]; exact inv_ne_zero hb.ne')
        (norm_ne_zero_iff.mpr h1)) (norm_ne_zero_iff.mpr h2),
      Real.log_mul (by rw [hnorm_wz]; exact inv_ne_zero hb.ne') (norm_ne_zero_iff.mpr h1),
      hnorm_wz, Real.log_inv]
  rw [integral_congr_ae hsplit_ae,
    integral_add ((integrable_const (-Real.log b)).fun_add hR_int) hR_shift_int,
    integral_add (integrable_const (-Real.log b)) hR_int]
  simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  have hshift_eq : (∫ θ : UnitAddTorus (Fin 2),
      Real.log ‖evalLaurent R4 (torusParam (pairRadii c d) (θ + shift))‖) =
      ∫ θ : UnitAddTorus (Fin 2),
        Real.log ‖evalLaurent R4 (torusParam (pairRadii c d) θ)‖ :=
    hshift_mp.integral_comp' (fun θ ↦ Real.log ‖evalLaurent R4 (torusParam (pairRadii c d) θ)‖)
  rw [hshift_eq, generalizedMahlerMeasure2_def, generalizedMahlerMeasure_def]
  ring

theorem circleMap_zero_eq_mul_exp (c θ : ℝ) :
    circleMap 0 c θ = (c : ℂ) * Complex.exp (θ * Complex.I) := by
  simp [circleMap]

theorem periodic_two_pi_circleMap (c : ℝ) (f : ℂ → ℝ) :
    Function.Periodic (fun θ ↦ f (circleMap 0 c θ)) (2 * Real.pi) := by
  intro θ
  dsimp only
  rw [circleMap_zero_eq_mul_exp, circleMap_zero_eq_mul_exp,
    show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I
      by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- **Equations `\label{evalmaincd}`–`\label{cdpart2.1}` (L801–817)**: Fubini + Jensen reduction
of $\mathrm{m}_{c, d}(R_4)$. -/
theorem generalizedMahlerMeasure2_R4_eq {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    generalizedMahlerMeasure2 c d R4 =
      max (Real.log c) 0 + (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          max (Real.log ‖(1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))) /
              (Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I))‖) (Real.log d) := by
  have hint := integrable_log_norm_evalLaurent (pairRadii_pos' hc hd) R4_ne_zero
  have hmp1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ UnitAddCircle) 1).symm
      ((volume : Measure UnitAddCircle).prod (volume : Measure (UnitAddTorus (Fin 1))))
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ UnitAddCircle) 1).symm
  have hint_prod : Integrable
      (fun p : UnitAddCircle × UnitAddTorus (Fin 1) ↦
        Real.log ‖evalLaurent R4 (torusParam (pairRadii c d)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ UnitAddCircle) 1).symm p))‖)
      ((volume : Measure UnitAddCircle).prod (volume : Measure (UnitAddTorus (Fin 1)))) :=
    (hmp1.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove _ 1).symm.measurableEmbedding).mpr hint
  have hmp2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle)
      (volume : Measure (UnitAddTorus (Fin 1))) (volume : Measure UnitAddCircle) :=
    volume_preserving_funUnique (Fin 1) UnitAddCircle
  have hiter : generalizedMahlerMeasure2 c d R4 =
      ∫ θ₀ : UnitAddCircle,
        circleAverage (fun z ↦ Real.log ‖evalLaurent R4 (pairPoint ((c : ℂ) * fourier 1 θ₀) z)‖)
          0 d := by
    rw [generalizedMahlerMeasure2_def, generalizedMahlerMeasure_def,
      ← hmp1.integral_comp' (fun θ ↦ Real.log ‖evalLaurent R4 (torusParam (pairRadii c d) θ)‖),
      integral_prod_symm _ hint_prod,
      ← hmp2.integral_comp' (fun θ₀ ↦
        circleAverage (fun z ↦ Real.log ‖evalLaurent R4 (pairPoint ((c : ℂ) * fourier 1 θ₀) z)‖)
          0 d)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ' ↦ ?_)
    dsimp only [Function.comp_def]
    rw [← integral_unitAddCircle_eq_circleAverage]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ₁ ↦ ?_)
    have hpt : torusParam (pairRadii c d)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ UnitAddCircle) 1).symm (θ₁, θ')) =
        pairPoint ((c : ℂ) * fourier 1 ((MeasurableEquiv.funUnique (Fin 1) UnitAddCircle) θ'))
          ((d : ℂ) * fourier 1 θ₁) := by
      ext i; fin_cases i
      · have h0 : Fin.insertNth (α := fun _ : Fin 2 ↦ UnitAddCircle) (1 : Fin 2) θ₁ θ' 0 =
            θ' 0 := rfl
        simp [torusParam_apply, pairRadii_zero, pairPoint_zero,
          MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.funUnique_apply, h0]
      · simp [torusParam_apply, pairRadii_one, pairPoint_one,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
    dsimp only; rw [hpt]
  have hint_outer : Integrable (fun θ₀ : UnitAddCircle ↦
      circleAverage (fun z ↦ Real.log ‖evalLaurent R4 (pairPoint ((c : ℂ) * fourier 1 θ₀) z)‖)
        0 d) volume := by
    refine ((hmp2.symm.integrable_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm.measurableEmbedding).mpr
      hint_prod.integral_prod_right).congr (Filter.Eventually.of_forall fun θ₀ ↦ ?_)
    dsimp only [Function.comp_def]
    rw [← integral_unitAddCircle_eq_circleAverage]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ₁ ↦ ?_)
    have hpt : torusParam (pairRadii c d)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ UnitAddCircle) 1).symm
          (θ₁, (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm θ₀)) =
        pairPoint ((c : ℂ) * fourier 1 θ₀) ((d : ℂ) * fourier 1 θ₁) := by
      ext i; fin_cases i
      · have h0 : Fin.insertNth (α := fun _ : Fin 2 ↦ UnitAddCircle) (1 : Fin 2) θ₁
            (uniqueElim θ₀) 0 = θ₀ := rfl
        simp [torusParam_apply, pairRadii_zero, pairPoint_zero,
          MeasurableEquiv.piFinSuccAbove_symm_apply, h0]
      · simp [torusParam_apply, pairRadii_one, pairPoint_one,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
    dsimp only; rw [hpt]
  -- Pointwise inner Jensen formula away from the finite set `w ∈ {-I, I}`
  have hinner : ∀ w : ℂ, Complex.I + w ≠ 0 → 1 + Complex.I * w ≠ 0 →
      circleAverage (fun z ↦ Real.log ‖evalLaurent R4 (pairPoint w z)‖) 0 d =
        Real.log ‖w + Complex.I‖ +
          max (Real.log ‖(1 + Complex.I * w) / (Complex.I + w)‖) (Real.log d) := by
    intro w h1 h2
    have hwI : w + Complex.I ≠ 0 := by rwa [add_comm]
    have hfac : ∀ z : ℂ, evalLaurent R4 (pairPoint w z) = (w + Complex.I) * (z - zRoot w) := by
      intro z
      rw [evalLaurent_R4, zRoot_def]
      field_simp [h1]
      ring
    have hzR : zRoot w ≠ 0 := by
      rw [zRoot_def]
      exact div_ne_zero (neg_ne_zero.mpr h2) h1
    have hcongr : (fun z : ℂ ↦ Real.log ‖evalLaurent R4 (pairPoint w z)‖) =ᶠ[
        Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |d|)]
        fun z : ℂ ↦ Real.log ‖w + Complex.I‖ + Real.log ‖z - zRoot w‖ := by
      have hfin : Set.Finite ({zRoot w} : Set ℂ) := Set.finite_singleton _
      have hdiff : ({zRoot w} : Set ℂ)ᶜ ∈
          Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |d|) := by
        rw [mem_codiscreteWithin]
        intro z _
        rw [Filter.disjoint_principal_right, mem_nhdsWithin_iff_exists_mem_nhds_inter]
        refine ⟨(({zRoot w} : Set ℂ) \ {z})ᶜ,
          hfin.sdiff.isClosed.isOpen_compl.mem_nhds (by simp), ?_⟩
        rintro y ⟨hy, hyz⟩
        simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and,
          not_not] at hy hyz ⊢
        intro _ hroot
        exact hyz (hy hroot)
      filter_upwards [hdiff] with z hz
      have hz' : z - zRoot w ≠ 0 := sub_ne_zero.mpr hz
      rw [hfac z, norm_mul,
        Real.log_mul (norm_ne_zero_iff.mpr hwI) (norm_ne_zero_iff.mpr hz')]
    rw [Real.circleAverage_congr_codiscreteWithin hcongr hd.ne']
    have hint2 : CircleIntegrable (fun z ↦ Real.log ‖z - zRoot w‖) 0 d := by
      have h1' := Polynomial.intervalIntegrable_mahlerMeasure
        (p := (Polynomial.X - Polynomial.C (zRoot w)).comp
          (Polynomial.C (d : ℂ) * Polynomial.X))
      simpa [CircleIntegrable, circleMap_zero, Polynomial.eval_comp] using h1'
    rw [Real.circleAverage_fun_add (circleIntegrable_const _ _ _) hint2,
      Real.circleAverage_const, jensen_circleAverage_sub_radius_of_ne_zero hd hzR,
      zRoot_def, neg_div, norm_neg]
  let Q1 : LaurentPoly 1 := laurentVarPow 0 1 + laurentC Complex.I
  have hQ1 : Q1 ≠ 0 := by
    intro h0
    have hv := congrArg (fun P ↦ evalLaurent P ![0]) h0
    simp [Q1, laurentVarPow_def, evalLaurent_single] at hv
  let Q2 : LaurentPoly 1 := laurentC 1 + Complex.I • laurentVarPow 0 1
  have hQ2 : Q2 ≠ 0 := by
    intro h0
    have hv := congrArg (fun P ↦ evalLaurent P ![0]) h0
    simp [Q2, laurentVarPow_def, evalLaurent_single] at hv
  have hmp1' : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm
      volume (volume : Measure (UnitAddTorus (Fin 1))) :=
    (volume_preserving_funUnique (Fin 1) UnitAddCircle).symm
  have hae_avoid : ∀ᵐ θ₀ : UnitAddCircle,
      Complex.I + (c : ℂ) * fourier 1 θ₀ ≠ 0 ∧
        1 + Complex.I * ((c : ℂ) * fourier 1 θ₀) ≠ 0 := by
    have h01 := hmp1'.quasiMeasurePreserving.ae (compl_mem_ae_iff.mpr
      (volume_evalLaurent_eq_zero (a := ![c]) (fun i ↦ by fin_cases i; exact hc) hQ1))
    have h02 := hmp1'.quasiMeasurePreserving.ae (compl_mem_ae_iff.mpr
      (volume_evalLaurent_eq_zero (a := ![c]) (fun i ↦ by fin_cases i; exact hc) hQ2))
    filter_upwards [h01, h02] with θ₀ h1 h2
    refine ⟨?_, ?_⟩
    · simpa [Q1, laurentVarPow_def, torusParam_apply, evalLaurent_single, add_comm] using h1
    · simpa [Q2, laurentVarPow_def, torusParam_apply, evalLaurent_single] using h2
  have hint_lead : Integrable (fun θ₀ : UnitAddCircle ↦
      Real.log ‖(c : ℂ) * fourier 1 θ₀ + Complex.I‖) volume := by
    refine ((hmp1'.integrable_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm.measurableEmbedding).mpr
      (integrable_log_norm_evalLaurent (a := ![c])
        (fun i ↦ by fin_cases i; exact hc) hQ1)).congr
      (Filter.Eventually.of_forall fun θ₀ ↦ ?_)
    dsimp only [Function.comp_def, Q1]
    simp [laurentVarPow_def, torusParam_apply, evalLaurent_single]
  have hae_eq : (fun θ₀ : UnitAddCircle ↦
      circleAverage (fun z ↦ Real.log ‖evalLaurent R4 (pairPoint ((c : ℂ) * fourier 1 θ₀) z)‖)
        0 d) =ᵐ[volume]
      fun θ₀ ↦ Real.log ‖(c : ℂ) * fourier 1 θ₀ + Complex.I‖ +
        max (Real.log ‖(1 + Complex.I * ((c : ℂ) * fourier 1 θ₀)) /
          (Complex.I + (c : ℂ) * fourier 1 θ₀)‖) (Real.log d) := by
    filter_upwards [hae_avoid] with θ₀ ⟨h1, h2⟩
    exact hinner _ h1 h2
  have hint_max : Integrable (fun θ₀ : UnitAddCircle ↦
      max (Real.log ‖(1 + Complex.I * ((c : ℂ) * fourier 1 θ₀)) /
        (Complex.I + (c : ℂ) * fourier 1 θ₀)‖) (Real.log d)) volume :=
    ((hint_outer.congr hae_eq).sub hint_lead).congr
      (Filter.Eventually.of_forall fun θ₀ ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [hiter, integral_congr_ae hae_eq, integral_add hint_lead hint_max]
  have hfirst : (∫ θ₀ : UnitAddCircle, Real.log ‖(c : ℂ) * fourier 1 θ₀ + Complex.I‖) =
      max (Real.log c) 0 := by
    rw [integral_unitAddCircle_eq_circleAverage (fun w ↦ Real.log ‖w + Complex.I‖),
      jensen_circleAverage_add_radius hc Complex.I, Complex.norm_I]
    by_cases hc1 : 1 ≤ c
    · rw [max_eq_right hc1, max_eq_left (Real.log_nonneg hc1)]
    · push Not at hc1
      rw [max_eq_left hc1.le, Real.log_one, max_eq_right (Real.log_nonpos hc.le hc1.le)]
  have hsecond : (∫ θ₀ : UnitAddCircle,
      max (Real.log ‖(1 + Complex.I * ((c : ℂ) * fourier 1 θ₀)) /
        (Complex.I + (c : ℂ) * fourier 1 θ₀)‖) (Real.log d)) =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        max (Real.log ‖(1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))) /
          (Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I))‖) (Real.log d) := by
    rw [integral_unitAddCircle_eq_circleAverage
      (fun w ↦ max (Real.log ‖(1 + Complex.I * w) / (Complex.I + w)‖) (Real.log d)),
      Real.circleAverage_def, smul_eq_mul]
    congr 1
    have hper := periodic_two_pi_circleMap c
      (fun w ↦ max (Real.log ‖(1 + Complex.I * w) / (Complex.I + w)‖) (Real.log d))
    have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
    simp only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
    rw [hshift]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [circleMap_zero_eq_mul_exp]
  rw [hfirst, hsecond]

/-! ### Lemmas 6.1, 6.2, and 6.3 -/

private lemma etaForm_inv_right {f g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z)
    (hg0 : g z ≠ 0) :
    etaForm f (fun w ↦ (g w)⁻¹) z = -etaForm f g z := by
  ext v
  simp only [etaForm_def, dArgForm_inv hg hg0, norm_inv, Real.log_inv, FunLike.coe_sub,
    FunLike.coe_neg, FunLike.coe_smul, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Lemma 6.1** (`\label{lemma1.3}`, L820–822, L841–845): decomposition of $\eta(w, z(w))$
into Bloch–Wigner differentials. -/
theorem lemma_eta_zRoot {w : ℂ} (hw : w ≠ 0) (h1 : 1 + Complex.I * w ≠ 0)
    (h2 : Complex.I + w ≠ 0) :
    etaForm id zRoot w =
      etaForm (fun u ↦ -Complex.I * u) (fun u ↦ 1 + Complex.I * u) w -
        etaForm (fun u ↦ Complex.I * u) (fun u ↦ 1 - Complex.I * u) w := by
  have hd_id : DifferentiableAt ℂ (id : ℂ → ℂ) w := differentiableAt_id
  have hd1 : DifferentiableAt ℂ (fun u : ℂ ↦ 1 + Complex.I * u) w := by fun_prop
  have hd2 : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.I + u) w := by fun_prop
  have hd2_inv : DifferentiableAt ℂ (fun u : ℂ ↦ (Complex.I + u)⁻¹) w := hd2.fun_inv h2
  have hz_eq : zRoot = fun u ↦ (-1 : ℂ) * ((1 + Complex.I * u) * (Complex.I + u)⁻¹) := by
    ext u; rw [zRoot_def]; ring
  rw [hz_eq,
    etaForm_mul_right hd_id (differentiableAt_const (-1 : ℂ)) (hd1.fun_mul hd2_inv)
      hw (by norm_num) (mul_ne_zero h1 (inv_ne_zero h2)),
    etaForm_unit_const_right id (by simp) w, zero_add,
    etaForm_mul_right hd_id hd1 hd2_inv hw h1 (inv_ne_zero h2),
    etaForm_inv_right hd2 h2]
  have hL1 : etaForm (fun u ↦ -Complex.I * u) (fun u ↦ 1 + Complex.I * u) w =
      etaForm id (fun u ↦ 1 + Complex.I * u) w := by
    change etaForm (fun u ↦ -Complex.I * id u) (fun u ↦ 1 + Complex.I * u) w = _
    rw [etaForm_mul_left (differentiableAt_const (-Complex.I)) hd_id hd1
      (neg_ne_zero.mpr Complex.I_ne_zero) hw h1,
      etaForm_unit_const_left (by simp) _ w, zero_add]
  have h1m : 1 - Complex.I * w ≠ 0 := by
    have hfac : 1 - Complex.I * w = -Complex.I * (Complex.I + w) := by
      ring_nf; simp [Complex.I_sq]; ring
    rw [hfac]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) h2
  have hL2 : etaForm (fun u ↦ Complex.I * u) (fun u ↦ 1 - Complex.I * u) w =
      etaForm id (fun u ↦ Complex.I + u) w := by
    have hd1m : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - Complex.I * u) w := by fun_prop
    change etaForm (fun u ↦ Complex.I * id u) (fun u ↦ 1 - Complex.I * u) w = _
    rw [etaForm_mul_left (differentiableAt_const Complex.I) hd_id hd1m
      Complex.I_ne_zero hw h1m,
      etaForm_unit_const_left (by simp) _ w, zero_add]
    have heq : (fun u : ℂ ↦ 1 - Complex.I * u) = fun u ↦ (-Complex.I) * (Complex.I + u) := by
      ext u; ring_nf; simp [Complex.I_sq]; ring
    rw [heq, etaForm_mul_right hd_id (differentiableAt_const (-Complex.I)) hd2
      hw (neg_ne_zero.mpr Complex.I_ne_zero) h2,
      etaForm_unit_const_right id (by simp) w, zero_add]
  rw [hL1, hL2, sub_eq_add_neg]

theorem hasDerivAt_circle_w (c θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (c : ℂ) * Complex.exp (t * Complex.I))
      (Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
  have h2 := (Complex.hasDerivAt_exp _).comp θ h1
  refine (h2.const_mul (c : ℂ)).congr_deriv ?_
  ring

theorem hasDerivAt_cayley {w : ℂ} (h1m : 1 - Complex.I * w ≠ 0) :
    HasDerivAt (fun u : ℂ ↦ (1 + Complex.I * u) / (1 - Complex.I * u))
      (2 * Complex.I / (1 - Complex.I * w) ^ 2) w := by
  have hd1 : HasDerivAt (fun u : ℂ ↦ 1 + Complex.I * u) Complex.I w := by
    simpa using ((hasDerivAt_id w).const_mul Complex.I).const_add (1 : ℂ)
  have hd2 : HasDerivAt (fun u : ℂ ↦ 1 - Complex.I * u) (-Complex.I) w := by
    simpa using ((hasDerivAt_id w).const_mul Complex.I).const_sub (1 : ℂ)
  refine (hd1.div hd2 h1m).congr_deriv ?_
  field_simp [h1m]
  ring

/-- **Lemma 6.2** (`\label{lemma1.4}`, L824–826): explicit formula for the pullback of
$d\arg\left(\frac{1 + i w}{1 - i w}\right)$ along $w(\theta) = c e^{i \theta}$. -/
theorem lemma_dArg_cayley {c : ℝ} (hc : 0 < c) (θ : ℝ)
    (h1p : 1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)) ≠ 0)
    (h1m : 1 - Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)) ≠ 0) :
    let ψ := θ + Real.pi / 2
    dArgPullback (fun w ↦ (1 + Complex.I * w) / (1 - Complex.I * w))
      (fun t ↦ (c : ℂ) * Complex.exp (t * Complex.I)) θ =
      2 * (c⁻¹ - c) * Real.cos ψ / ((c⁻¹ - c) ^ 2 + 4 * Real.sin ψ ^ 2) := by
  dsimp only
  set w : ℂ := (c : ℂ) * Complex.exp (θ * Complex.I)
  have hw0 : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (Complex.exp_ne_zero _)
  rw [dArgPullback_def, dArgForm_apply, (hasDerivAt_cayley h1m).deriv,
    (hasDerivAt_circle_w c θ).deriv]
  have h1w2 : 1 + w ^ 2 ≠ 0 := by
    have hfac : 1 + w ^ 2 = (1 + Complex.I * w) * (1 - Complex.I * w) := by
      ring_nf; simp [Complex.I_sq]
    rw [hfac]
    exact mul_ne_zero h1p h1m
  have hsum_ne : w⁻¹ + w ≠ 0 := by
    have hfac : w⁻¹ + w = (1 + w ^ 2) / w := by field_simp [hw0]
    rw [hfac]
    exact div_ne_zero h1w2 hw0
  have hquot : 2 * Complex.I / (1 - Complex.I * w) ^ 2 /
      ((1 + Complex.I * w) / (1 - Complex.I * w)) * (Complex.I * w) =
      (-2 : ℂ) / (w⁻¹ + w) := by
    field_simp [h1p, h1m, hsum_ne, hw0]
    ring_nf
    simp [Complex.I_sq]
  rw [hquot]
  have hw_exp : w = (c : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) := by
    simp [w, Complex.exp_mul_I]
  have hwinv_exp : w⁻¹ = (c⁻¹ : ℂ) * (Real.cos θ - Real.sin θ * Complex.I) := by
    rw [show w⁻¹ = (c⁻¹ : ℂ) * Complex.exp (-(θ * Complex.I)) by
        simp [w, Complex.exp_neg]; ring,
      show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  have hre : (w⁻¹ + w).re = (c⁻¹ + c) * Real.cos θ := by
    rw [Complex.add_re, hwinv_exp, hw_exp]
    simp [Complex.cos_ofReal_re]; ring
  have him : (w⁻¹ + w).im = (c - c⁻¹) * Real.sin θ := by
    rw [Complex.add_im, hwinv_exp, hw_exp]
    simp [Complex.sin_ofReal_re]; ring
  have hns : Complex.normSq (w⁻¹ + w) = (c⁻¹ - c) ^ 2 + 4 * Real.cos θ ^ 2 := by
    rw [Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
    have h1 : (c⁻¹ + c) ^ 2 = (c⁻¹ - c) ^ 2 + 4 := by
      have : (c⁻¹ + c) ^ 2 - (c⁻¹ - c) ^ 2 = 4 * (c * c⁻¹) := by ring
      rw [hcc] at this; linarith
    calc (c⁻¹ + c) * Real.cos θ * ((c⁻¹ + c) * Real.cos θ) +
          (c - c⁻¹) * Real.sin θ * ((c - c⁻¹) * Real.sin θ)
        = (c⁻¹ + c) ^ 2 * Real.cos θ ^ 2 + (c⁻¹ - c) ^ 2 * Real.sin θ ^ 2 := by ring
      _ = ((c⁻¹ - c) ^ 2 + 4) * Real.cos θ ^ 2 + (c⁻¹ - c) ^ 2 * Real.sin θ ^ 2 := by rw [h1]
      _ = (c⁻¹ - c) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + 4 * Real.cos θ ^ 2 := by ring
      _ = (c⁻¹ - c) ^ 2 + 4 * Real.cos θ ^ 2 := by rw [hsc, mul_one]
  rw [show ((-2 : ℂ) / (w⁻¹ + w)).im =
      -((-2 : ℂ).re * (w⁻¹ + w).im) / Complex.normSq (w⁻¹ + w) by
    rw [Complex.div_im]; simp; ring]
  rw [show (-2 : ℂ).re = -2 by simp, him, hns, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

theorem hasDerivAt_neg_arctan_cayley {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.arctan (2 * Real.cos t / (c - c⁻¹)))
      (2 * (c⁻¹ - c) * Real.cos (θ + Real.pi / 2) /
        ((c⁻¹ - c) ^ 2 + 4 * Real.sin (θ + Real.pi / 2) ^ 2)) θ := by
  have hcc : c - c⁻¹ ≠ 0 := by
    intro h0
    have hsq : c ^ 2 = 1 := by
      have h1 : c = c⁻¹ := sub_eq_zero.mp h0
      have h2 := congrArg (fun x ↦ c * x) h1
      simpa [sq, mul_inv_cancel₀ hc.ne'] using h2
    have hcs : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hsq
    rcases hcs with rfl | hneg
    · exact hc1 rfl
    · linarith
  have hd_inner : HasDerivAt (fun t : ℝ ↦ 2 * Real.cos t / (c - c⁻¹))
      (-(2 * Real.sin θ) / (c - c⁻¹)) θ := by
    have h1 := ((Real.hasDerivAt_cos θ).const_mul 2).div_const (c - c⁻¹)
    refine h1.congr_deriv ?_; ring
  have hd_arc := ((Real.hasDerivAt_arctan _).comp θ hd_inner).neg
  refine hd_arc.congr_deriv ?_
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have hden : (c⁻¹ - c) ^ 2 + 4 * Real.cos θ ^ 2 ≠ 0 := by
    have hpos : 0 < (c⁻¹ - c) ^ 2 := sq_pos_of_ne_zero (by intro h; exact hcc (by linarith))
    have hnn : 0 ≤ 4 * Real.cos θ ^ 2 := by positivity
    linarith
  have h1 : 1 + (2 * Real.cos θ / (c - c⁻¹)) ^ 2 =
      ((c⁻¹ - c) ^ 2 + 4 * Real.cos θ ^ 2) / (c - c⁻¹) ^ 2 := by
    rw [div_pow, one_add_div (pow_ne_zero 2 hcc)]
    ring
  rw [h1]
  calc -(1 / (((c⁻¹ - c) ^ 2 + 4 * Real.cos θ ^ 2) / (c - c⁻¹) ^ 2) *
          (-(2 * Real.sin θ) / (c - c⁻¹)))
      = (c - c⁻¹) ^ 2 / ((c⁻¹ - c) ^ 2 + 4 * Real.cos θ ^ 2) *
          (2 * Real.sin θ / (c - c⁻¹)) := by
          rw [one_div_div]; ring
    _ = 2 * (c⁻¹ - c) * -Real.sin θ / ((c⁻¹ - c) ^ 2 + 4 * Real.cos θ ^ 2) := by
          have hmul : (c - c⁻¹) ^ 2 * (2 * Real.sin θ) /
              (((c⁻¹ - c) ^ 2 + 4 * Real.cos θ ^ 2) * (c - c⁻¹)) =
              2 * (c⁻¹ - c) * -Real.sin θ / ((c⁻¹ - c) ^ 2 + 4 * Real.cos θ ^ 2) := by
            rw [div_eq_div_iff (mul_ne_zero hden hcc) hden]
            ring
          rw [div_mul_div_comm]
          exact hmul

theorem cayley_ne_zero_of_ne_one {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) (θ : ℝ) :
    1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)) ≠ 0 ∧
      1 - Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)) ≠ 0 := by
  have hnorm : ‖Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))‖ = c := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hc.le,
      Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]
  refine ⟨fun h ↦ hc1 ?_, fun h ↦ hc1 ?_⟩
  · have h1 : Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)) = -1 :=
      eq_neg_of_add_eq_zero_right h
    have h2 := congrArg norm h1
    rw [hnorm, norm_neg, norm_one] at h2
    exact h2
  · have h1 : Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)) = 1 :=
      (sub_eq_zero.mp h).symm
    have h2 := congrArg norm h1
    rw [hnorm, norm_one] at h2
    exact h2

/-- **Lemma 6.3** (`\label{lemma1.5}`, L834–836, L848–855): closed-form integral of the Cayley
argument differential form for $c > 0$, $c \neq 1$. -/
theorem lemma_integral_dArg_cayley {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) (α β : ℝ) :
    ∫ θ in α..β,
      dArgPullback (fun w ↦ (1 + Complex.I * w) / (1 - Complex.I * w))
        (fun t ↦ (c : ℂ) * Complex.exp (t * Complex.I)) θ =
      Real.arctan (2 * Real.cos α / (c - c⁻¹)) - Real.arctan (2 * Real.cos β / (c - c⁻¹)) := by
  have hderiv : ∀ θ ∈ Set.uIcc α β,
      HasDerivAt (fun t : ℝ ↦ -Real.arctan (2 * Real.cos t / (c - c⁻¹)))
        (dArgPullback (fun w ↦ (1 + Complex.I * w) / (1 - Complex.I * w))
          (fun t ↦ (c : ℂ) * Complex.exp (t * Complex.I)) θ) θ := by
    intro θ _
    obtain ⟨h1p, h1m⟩ := cayley_ne_zero_of_ne_one hc hc1 θ
    rw [lemma_dArg_cayley hc θ h1p h1m]
    exact hasDerivAt_neg_arctan_cayley hc hc1 θ
  have hcont : Continuous (fun θ : ℝ ↦
      dArgPullback (fun w ↦ (1 + Complex.I * w) / (1 - Complex.I * w))
        (fun t ↦ (c : ℂ) * Complex.exp (t * Complex.I)) θ) := by
    have heq : (fun θ : ℝ ↦
        dArgPullback (fun w ↦ (1 + Complex.I * w) / (1 - Complex.I * w))
          (fun t ↦ (c : ℂ) * Complex.exp (t * Complex.I)) θ) =
        fun θ : ℝ ↦ 2 * (c⁻¹ - c) * Real.cos (θ + Real.pi / 2) /
          ((c⁻¹ - c) ^ 2 + 4 * Real.sin (θ + Real.pi / 2) ^ 2) := by
      ext θ
      obtain ⟨h1p, h1m⟩ := cayley_ne_zero_of_ne_one hc hc1 θ
      exact lemma_dArg_cayley hc θ h1p h1m
    rw [heq]
    refine Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ ?_
    have hcc : c⁻¹ - c ≠ 0 := by
      intro h0
      have hsq : c ^ 2 = 1 := by
        have h1 : c⁻¹ = c := sub_eq_zero.mp h0
        have h2 := congrArg (fun x ↦ c * x) h1
        simpa [sq, mul_inv_cancel₀ hc.ne'] using h2.symm
      rcases sq_eq_one_iff.mp hsq with rfl | hneg
      · exact hc1 rfl
      · linarith
    have hpos : 0 < (c⁻¹ - c) ^ 2 := sq_pos_of_ne_zero hcc
    have hnn : 0 ≤ 4 * Real.sin (θ + Real.pi / 2) ^ 2 := by positivity
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable α β)]
  ring

/-! ### Arc Characterization -/

theorem normSq_one_add_I_mul_circle (c θ : ℝ) :
    Complex.normSq (1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))) =
      1 + c ^ 2 - 2 * c * Real.sin θ := by
  rw [Complex.exp_mul_I, Complex.normSq_apply]
  have hsc := Real.sin_sq_add_cos_sq θ
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  nlinarith [hsc]

theorem normSq_I_add_circle (c θ : ℝ) :
    Complex.normSq (Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I)) =
      1 + c ^ 2 + 2 * c * Real.sin θ := by
  rw [Complex.exp_mul_I, Complex.normSq_apply]
  have hsc := Real.sin_sq_add_cos_sq θ
  simp only [Complex.add_re, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  nlinarith [hsc]

/-- **Equation `\label{condition}` (L860–865)**: characterization of the arc $\gamma_{> d}$ by
$\sin\theta < \mathcal{A}_{c, d}$. -/
theorem norm_zRoot_gt_iff {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (θ : ℝ)
    (hden : Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I) ≠ 0) :
    d < ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖ ↔ Real.sin θ < A_cd c d := by
  set w : ℂ := (c : ℂ) * Complex.exp (θ * Complex.I)
  have hden_pos : 0 < ‖Complex.I + w‖ := norm_pos_iff.mpr hden
  rw [zRoot_def, neg_div, norm_neg, norm_div, lt_div_iff₀ hden_pos]
  have hsq_iff : d * ‖Complex.I + w‖ < ‖1 + Complex.I * w‖ ↔
      (d * ‖Complex.I + w‖) ^ 2 < ‖1 + Complex.I * w‖ ^ 2 := by
    constructor
    · intro h; exact sq_lt_sq' (by nlinarith [norm_nonneg (1 + Complex.I * w)]) h
    · intro h; nlinarith [norm_nonneg (1 + Complex.I * w), norm_nonneg (Complex.I + w)]
  rw [hsq_iff, mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_one_add_I_mul_circle,
    normSq_I_add_circle, A_cd_def]
  have hden1 : 0 < 1 + d ^ 2 := by positivity
  have hden2 : 0 < 2 * c := by positivity
  have heq : ((1 - d ^ 2) / (1 + d ^ 2)) * ((1 + c ^ 2) / (2 * c)) =
      ((1 - d ^ 2) * (1 + c ^ 2)) / (2 * c * (1 + d ^ 2)) := by
    field_simp [hden1.ne', hden2.ne']
  rw [heq, lt_div_iff₀ (mul_pos hden2 hden1)]
  constructor <;> intro h <;> linarith

theorem norm_zRoot_ge_iff {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (θ : ℝ)
    (hden : Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I) ≠ 0) :
    d ≤ ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖ ↔ Real.sin θ ≤ A_cd c d := by
  set w : ℂ := (c : ℂ) * Complex.exp (θ * Complex.I)
  have hden_pos : 0 < ‖Complex.I + w‖ := norm_pos_iff.mpr hden
  rw [zRoot_def, neg_div, norm_neg, norm_div, le_div_iff₀ hden_pos]
  have hsq_iff : d * ‖Complex.I + w‖ ≤ ‖1 + Complex.I * w‖ ↔
      (d * ‖Complex.I + w‖) ^ 2 ≤ ‖1 + Complex.I * w‖ ^ 2 := by
    constructor
    · intro h; exact sq_le_sq' (by nlinarith [norm_nonneg (1 + Complex.I * w)]) h
    · intro h; nlinarith [norm_nonneg (1 + Complex.I * w), norm_nonneg (Complex.I + w)]
  rw [hsq_iff, mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_one_add_I_mul_circle,
    normSq_I_add_circle, A_cd_def]
  have hden1 : 0 < 1 + d ^ 2 := by positivity
  have hden2 : 0 < 2 * c := by positivity
  have heq : ((1 - d ^ 2) / (1 + d ^ 2)) * ((1 + c ^ 2) / (2 * c)) =
      ((1 - d ^ 2) * (1 + c ^ 2)) / (2 * c * (1 + d ^ 2)) := by
    field_simp [hden1.ne', hden2.ne']
  rw [heq, le_div_iff₀ (mul_pos hden2 hden1)]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2308_04601
