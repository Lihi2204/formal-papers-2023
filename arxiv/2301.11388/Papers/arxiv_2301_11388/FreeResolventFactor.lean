module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11388.FreeResolventKernel

import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Birman–Schwinger Factorization and Nuclear-Norm Analyticity

Real-space Hilbert–Schmidt factorization of the half-line Birman–Schwinger operator
`u R_0^D(\zeta^2) v`, Hilbert–Schmidt bounds on `u R_0^D` and `R_0^D v` (including
`O(t^{-3/4})` negative-axis decay), nuclear-norm differentiability, and truncation convergence.
-/

public section

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2301_11388

local notation "μH" => halfLineMeasure
local notation "μH2" => (halfLineMeasure.prod halfLineMeasure)
local notation "rk1" => InnerProductSpace.rankOne ℂ
local notation "Ioi0" => Ioi (0 : ℝ)
local notation "eIz(" ζ ", " t ")" => exp (I * ζ * ((t : ℝ) : ℂ))
local notation "hsOp" => hsIntegralCLM
local notation "uF" => potFactorU
local notation "vF" => potFactorV
local notation "fK" => freeDirichletKernel
private abbrev HL2 : Type := Lp ℂ 2 μH2
private lemma ae_pos_μH : ∀ᵐ x ∂μH, 0 < x := halfLineMeasure_def ▸ ae_restrict_mem measurableSet_Ioi
private lemma ae_pos_μH2 : ∀ᵐ p : ℝ × ℝ ∂μH2, 0 < p.1 ∧ 0 < p.2 :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst |>.inter
    (measurableSet_lt measurable_const measurable_snd))).mpr
    (ae_pos_μH.mono fun _ hx ↦ ae_pos_μH.mono fun _ hy ↦ ⟨hx, hy⟩)
private lemma ζ_ne_zero {ζ : ℂ} (hζ : 0 < ζ.im) : ζ ≠ 0 := by rintro rfl; simp at hζ
private lemma nuclearENorm_rankOne_eq (v u : HalfLineL2) :
    (InnerProductSpace.rankOne ℂ v u).nuclearENorm = ‖v‖ₑ * ‖u‖ₑ := by
  rw [show rk1 v u = (innerSL ℂ u).smulRight v by ext1 x; simp [rankOne_apply, innerSL_apply_apply],
    nuclearENorm_smulRight, ← ofReal_norm, innerSL_apply_norm, ofReal_norm, mul_comm]

/-! ### Section 3: Real-Space Hilbert–Schmidt Factorization of `u R_0^D(\zeta^2) v` -/
private noncomputable def mkLpIf {α : Type*} [MeasurableSpace α] {μ : Measure α} (P : Prop)
    (f : α → ℂ) (hf : P → MemLp f 2 μ) : Lp ℂ 2 μ := by
  classical exact if h : P then (hf h).toLp f else 0
private lemma mkLpIf_true {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : Prop} {f : α → ℂ}
    {hf : P → MemLp f 2 μ} (h : P) : mkLpIf P f hf = (hf h).toLp f := by
  classical rw [mkLpIf, dite_eq_left_of_eq_true (eq_true h)]
private lemma coeFn_mkLpIf {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : Prop} {f : α → ℂ}
    {hf : P → MemLp f 2 μ} (h : P) : (mkLpIf P f hf : α → ℂ) =ᵐ[μ] f := by
  rw [mkLpIf_true h]; exact (hf h).coeFn_toLp
private lemma memLp_swap_sq {f g : ℝ × ℝ → ℂ} (hf : MemLp f 2 μH2) (hg : AEStronglyMeasurable g μH2)
    (hpt : ∀ p : ℝ × ℝ, ‖f p.swap‖ ^ 2 = ‖g p‖ ^ 2) : MemLp g 2 μH2 := by
  rw [memLp_two_iff_integrable_sq_norm hg]
  exact ((Measure.measurePreserving_swap (μ := μH) (ν := μH)
    |>.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)).congr (ae_of_all _ hpt)
private lemma norm_toLp_sq_swap {f g : ℝ × ℝ → ℂ} (hf : MemLp f 2 μH2) (hg : MemLp g 2 μH2)
    (hpt : ∀ p : ℝ × ℝ, ‖g p.swap‖ ^ 2 = ‖f p‖ ^ 2) : ‖hg.toLp g‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
  rw [norm_toLp_sq_eq_int hg, norm_toLp_sq_eq_int hf,
    ← (Measure.measurePreserving_swap (μ := μH) (ν := μH)).integral_comp'
      (f := MeasurableEquiv.prodComm) (g := fun p : ℝ × ℝ ↦ ‖g p‖ ^ 2)]
  exact integral_congr_ae (ae_of_all _ hpt)
private lemma ae_swap_cur {f g : ℝ × ℝ → ℂ} (h : f =ᵐ[μH2] g) :
    ∀ᵐ y ∂μH, ∀ᵐ s ∂μH, f (s, y) = g (s, y) := Measure.ae_ae_of_ae_prod
  ((Measure.measurePreserving_swap (μ := μH) (ν := μH)).quasiMeasurePreserving.ae h)
private lemma int_exp_Ioi_le {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    ∫ s in Ioi0, (Ici x).indicator (fun s : ℝ ↦ Real.exp (-c * (s - x))) s = 1 / c := by
  rw [integral_congr_ae (ae_Ici_eq_Ioi _ x), setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
    max_eq_right hx, setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [show -c * (s - x) = c * x + -c * s by ring, Real.exp_add],
    integral_const_mul, integral_exp_mul_Ioi (a := -c) (by linarith) x, mul_div_assoc', mul_neg,
    ← Real.exp_add, show c * x + -c * x = 0 by ring, Real.exp_zero]; field_simp [hc.ne']
private lemma nuc_hs_sqrt_le {K₁ K₂ : HL2} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (h1 : ‖K₁‖ ^ 2 ≤ a / (2 * c)) (h2 : ‖K₂‖ ^ 2 ≤ b / (2 * c)) :
    (hsOp K₁ ∘L hsOp K₂).nuclearENorm ≤ ENNReal.ofReal (Real.sqrt (a * b) / c) := by
  refine (nuclearENorm_hs_comp_le K₁ K₂).trans (ENNReal.ofReal_le_ofReal ?_)
  have hk1 := (Real.sqrt_sq (norm_nonneg K₁)).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hk2 := (Real.sqrt_sq (norm_nonneg K₂)).symm.trans_le (Real.sqrt_le_sqrt h2)
  calc 2 * (‖K₁‖ * ‖K₂‖) ≤ 2 * (Real.sqrt (a / (2 * c)) * Real.sqrt (b / (2 * c))) := by gcongr
    _ = Real.sqrt (a * b) / c := by rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, ← sq,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]; ring
private lemma nuc_rk1_le {ζ : ℂ} (hζ : 0 < ζ.im) {u v : HalfLineL2} {a b : ℝ} (ha : 0 ≤ a)
    (_hb : 0 ≤ b) (hu : ‖u‖ ^ 2 ≤ a) (hv : ‖v‖ ^ 2 ≤ b) :
    ((2 * I * ζ)⁻¹ • rk1 u v).nuclearENorm ≤ ENNReal.ofReal (Real.sqrt (a * b) / (2 * ζ.im)) := by
  rw [nuclearENorm_smul, nuclearENorm_rankOne_eq, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hinv : ‖(2 * I * ζ)⁻¹‖ ≤ (2 * ζ.im)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact inv_anti₀ (by positivity)
      (by nlinarith [(le_abs_self _).trans (Complex.abs_im_le_norm ζ)])
  have hu' := (Real.sqrt_sq (norm_nonneg u)).symm.trans_le (Real.sqrt_le_sqrt hu)
  have hv' := (Real.sqrt_sq (norm_nonneg v)).symm.trans_le (Real.sqrt_le_sqrt hv)
  exact (mul_le_mul hinv (mul_le_mul hu' hv' (norm_nonneg _) (Real.sqrt_nonneg _))
    (by positivity) (by positivity)).trans_eq (by rw [← Real.sqrt_mul ha]; ring)
private noncomputable def flRaw (V : ℝ → ℝ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  uF V p.1 * (Ici p.1).indicator (fun s ↦ eIz(ζ, s - p.1)) p.2
private noncomputable def frRaw (V : ℝ → ℝ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  (Ici p.2).indicator (fun s ↦ eIz(ζ, s - p.2)) p.1 * vF V p.2
private lemma asm_flRaw {V : ℝ → ℝ} (hV : IsL1Potential V) (ζ : ℂ) :
    AEStronglyMeasurable (flRaw V ζ) μH2 := by
  rw [show flRaw V ζ = {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p ↦ uF V p.1 * eIz(ζ, p.2 - p.1)) from
    funext fun p ↦ by by_cases h : p.1 ≤ p.2 <;> simp [flRaw, Set.indicator, h]]
  exact ((asm_u hV).comp_fst.mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
    eIz(ζ, p.2 - p.1)).aestronglyMeasurable).indicator
    (measurableSet_le measurable_fst measurable_snd)
private lemma norm_sq_flRaw (V : ℝ → ℝ) (ζ : ℂ) (x s : ℝ) : ‖flRaw V ζ (x, s)‖ ^ 2 =
    |V x| * (Ici x).indicator (fun s ↦ Real.exp (-(2 * ζ.im) * (s - x))) s := by
  dsimp only [flRaw]; by_cases h : x ≤ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, norm_mul, mul_pow, norm_potFactorU_sq,
      norm_exp_I_ofReal, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
private lemma memLp_flRaw {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    MemLp (flRaw V ζ) 2 μH2 := by
  have ham := asm_flRaw hV ζ
  have ham_sq : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖flRaw V ζ p‖ ^ 2) μH2 := ham.norm.pow 2
  rw [memLp_two_iff_integrable_sq_norm ham, integrable_prod_iff ham_sq]
  refine ⟨ae_pos_μH.mono fun x hx ↦ ?_, ((int_absV hV).mul_const (1 / (2 * ζ.im))).congr ?_⟩
  · rw [show (fun s ↦ ‖flRaw V ζ (x, s)‖ ^ 2) = fun s ↦ |V x| *
      (Ici x).indicator (fun s ↦ Real.exp (-(2 * ζ.im) * (s - x))) s from
        funext (norm_sq_flRaw V ζ x), halfLineMeasure_def]
    have hind : IntegrableOn ((Ioi x).indicator fun s : ℝ ↦ Real.exp (-(2 * ζ.im) * (s - x)))
        Ioi0 volume := by
      rw [integrableOn_indicator_iff (s := Ioi x) measurableSet_Ioi.nullMeasurableSet,
        Ioi_inter_Ioi, max_eq_left hx.le]
      exact IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (a := -(2 * ζ.im)) (by linarith) x
        ).const_mul (Real.exp (2 * ζ.im * x)))
        (fun s _ ↦ by rw [← Real.exp_add]; congr 1; ring) measurableSet_Ioi
    exact (hind.congr (ae_Ici_eq_Ioi _ x).symm).const_mul _
  · filter_upwards [ae_pos_μH] with x hx
    rw [show (fun s ↦ ‖‖flRaw V ζ (x, s)‖ ^ 2‖) = fun s ↦ |V x| *
        (Ici x).indicator (fun s ↦ Real.exp (-(2 * ζ.im) * (s - x))) s from funext fun s ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_flRaw],
      halfLineMeasure_def, integral_const_mul, int_exp_Ioi_le (by linarith) hx.le]
private lemma fl_fr_norm_swap (V : ℝ → ℝ) (ζ : ℂ) (p : ℝ × ℝ) :
    ‖flRaw V ζ p.swap‖ ^ 2 = ‖frRaw V ζ p‖ ^ 2 := by
  dsimp only [flRaw, frRaw, Prod.swap]
  rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_potFactorU_sq, norm_potFactorV_sq, mul_comm]
private lemma memLp_frRaw {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    MemLp (frRaw V ζ) 2 μH2 := memLp_swap_sq (memLp_flRaw hV hζ) (by
  rw [show frRaw V ζ = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ eIz(ζ, p.1 - p.2) * vF V p.2)
    from funext fun p ↦ by by_cases h : p.2 ≤ p.1 <;> simp [frRaw, Set.indicator, h]]
  exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
    eIz(ζ, p.1 - p.2)).aestronglyMeasurable.mul (asm_v hV).comp_snd).indicator
    (measurableSet_le measurable_snd measurable_fst)) (fl_fr_norm_swap V ζ)
/-- Left real-space Hilbert–Schmidt kernel `(x, s) \mapsto 1_{x \le s} u(x) e^{i\zeta(s-x)}`. -/
noncomputable def freeFactorLeftKernel (V : ℝ → ℝ) (ζ : ℂ) :
    Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure) :=
  mkLpIf (IsL1Potential V ∧ 0 < ζ.im) (flRaw V ζ) fun h ↦ memLp_flRaw h.1 h.2
/-- Right real-space Hilbert–Schmidt kernel `(s, y) \mapsto 1_{y \le s} e^{i\zeta(s-y)} v(y)`. -/
noncomputable def freeFactorRightKernel (V : ℝ → ℝ) (ζ : ℂ) :
    Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure) :=
  mkLpIf (IsL1Potential V ∧ 0 < ζ.im) (frRaw V ζ) fun h ↦ memLp_frRaw h.1 h.2
local notation "flK" => freeFactorLeftKernel
local notation "frK" => freeFactorRightKernel
/-- Exact squared `L^2` norm of `freeFactorLeftKernel V ζ`. -/
theorem norm_freeFactorLeftKernel_sq {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ‖freeFactorLeftKernel V ζ‖ ^ 2 = (∫ x in Ioi (0 : ℝ), |V x|) / (2 * ζ.im) := by
  rw [freeFactorLeftKernel, mkLpIf_true ⟨hV, hζ⟩, norm_toLp_sq_eq_int (memLp_flRaw hV hζ),
    integral_prod _ ((memLp_two_iff_integrable_sq_norm (asm_flRaw hV ζ)).mp (memLp_flRaw hV hζ)),
    halfLineMeasure_def, setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      simp_rw [norm_sq_flRaw]; rw [integral_const_mul, int_exp_Ioi_le (by linarith) hx.le],
    integral_mul_const]; ring
/-- Exact squared `L^2` norm of `freeFactorRightKernel V ζ`. -/
theorem norm_freeFactorRightKernel_sq {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ‖freeFactorRightKernel V ζ‖ ^ 2 = (∫ x in Ioi (0 : ℝ), |V x|) / (2 * ζ.im) := by
  rw [← norm_freeFactorLeftKernel_sq hV hζ, freeFactorRightKernel, freeFactorLeftKernel,
    mkLpIf_true ⟨hV, hζ⟩, mkLpIf_true ⟨hV, hζ⟩]
  exact norm_toLp_sq_swap (memLp_flRaw hV hζ) (memLp_frRaw hV hζ) fun p ↦
    (fl_fr_norm_swap V ζ p.swap).symm
private lemma absV_exp_sq_le {V : ℝ → ℝ} {ζ : ℂ} (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 < x) :
    |V x| * Real.exp (-ζ.im * x) ^ 2 ≤ |V x| := by
  have h1 : Real.exp (-ζ.im * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [Real.exp_pos (-ζ.im * x)])
private lemma memLp_mul_exp {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g μH) (hsq : ∀ x, ‖g x‖ ^ 2 = |V x|) :
    MemLp (fun x : ℝ ↦ g x * eIz(ζ, x)) 2 μH := by
  have ham : AEStronglyMeasurable (fun x : ℝ ↦ g x * eIz(ζ, x)) μH :=
    hg.mul (by fun_prop : Continuous fun x : ℝ ↦ eIz(ζ, x)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm ham]
  exact (int_absV hV).mono' (ham.norm.pow 2) (ae_pos_μH.mono fun x hx ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, hsq, norm_exp_I_ofReal]
    exact absV_exp_sq_le hζ hx)
private lemma norm_toLp_sq_le_absV {V : ℝ → ℝ} (hV : IsL1Potential V) {g : ℝ → ℂ}
    (hg : MemLp g 2 μH) (hb : ∀ᵐ x ∂μH, ‖g x‖ ^ 2 ≤ |V x|) :
    ‖hg.toLp g‖ ^ 2 ≤ ∫ x in Ioi0, |V x| := by
  rw [norm_toLp_sq_eq_int hg, ← halfLineMeasure_def]
  exact integral_mono_ae ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
    (int_absV hV) hb
/-- Half-line `L^2` vector `x \mapsto u(x) e^{i\zeta x}`. -/
noncomputable def uExpLp (V : ℝ → ℝ) (ζ : ℂ) : HalfLineL2 :=
  mkLpIf (IsL1Potential V ∧ 0 < ζ.im) (fun x : ℝ ↦ uF V x * eIz(ζ, x))
    fun h ↦ memLp_mul_exp h.1 h.2 (asm_u h.1) (norm_potFactorU_sq V)
theorem uExpLp_ae_eq {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    (uExpLp V ζ : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x ↦ potFactorU V x * exp (I * ζ * (x : ℂ)) :=
  coeFn_mkLpIf ⟨hV, hζ⟩
/-- Conjugated half-line `L^2` vector `x \mapsto \overline{v(x) e^{i\zeta x}}`. -/
noncomputable def vExpStarLp (V : ℝ → ℝ) (ζ : ℂ) : HalfLineL2 :=
  mkLpIf (IsL1Potential V ∧ 0 < ζ.im) (fun x : ℝ ↦ starRingEnd ℂ (vF V x * eIz(ζ, x)))
    fun h ↦ memLp_conj (memLp_mul_exp h.1 h.2 (asm_v h.1) (norm_potFactorV_sq V))
theorem vExpStarLp_ae_eq {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    (vExpStarLp V ζ : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun x ↦ starRingEnd ℂ (potFactorV V x * exp (I * ζ * (x : ℂ))) := coeFn_mkLpIf ⟨hV, hζ⟩
theorem norm_uExpLp_sq_le {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ‖uExpLp V ζ‖ ^ 2 ≤ ∫ x in Ioi (0 : ℝ), |V x| := by
  rw [uExpLp, mkLpIf_true ⟨hV, hζ⟩]; exact norm_toLp_sq_le_absV hV _ (ae_pos_μH.mono fun x hx ↦ by
    rw [norm_mul, mul_pow, norm_potFactorU_sq, norm_exp_I_ofReal]; exact absV_exp_sq_le hζ hx)
theorem norm_vExpStarLp_sq_le {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ‖vExpStarLp V ζ‖ ^ 2 ≤ ∫ x in Ioi (0 : ℝ), |V x| := by
  rw [vExpStarLp, mkLpIf_true ⟨hV, hζ⟩]
  exact norm_toLp_sq_le_absV hV _ (ae_pos_μH.mono fun x hx ↦ by
    rw [Complex.norm_conj, norm_mul, mul_pow, norm_potFactorV_sq, norm_exp_I_ofReal]
    exact absV_exp_sq_le hζ hx)
/-- Trace-class Birman–Schwinger operator `u R_0^D(\zeta^2) v` on `HalfLineL2`. -/
noncomputable def birmanSchwingerDirichletOp (V : ℝ → ℝ) (ζ : ℂ) :
    HalfLineL2 →L[ℂ] HalfLineL2 := by
  classical
  exact if IsL1Potential V ∧ 0 < ζ.im then
    hsOp (flK V ζ) ∘L hsOp (frK V ζ) + (2 * I * ζ)⁻¹ • rk1 (uExpLp V ζ) (vExpStarLp V ζ) else 0
local notation "bsOp" => birmanSchwingerDirichletOp
/-- Factorization of `birmanSchwingerDirichletOp V ζ` for `IsL1Potential V`, `0 < ζ.im`. -/
theorem birmanSchwingerDirichletOp_of_pos {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ : ℂ} (hζ : 0 < ζ.im) : birmanSchwingerDirichletOp V ζ =
      hsIntegralCLM (freeFactorLeftKernel V ζ) ∘L hsIntegralCLM (freeFactorRightKernel V ζ) +
        (2 * I * ζ)⁻¹ • InnerProductSpace.rankOne ℂ (uExpLp V ζ) (vExpStarLp V ζ) := by
  classical rw [birmanSchwingerDirichletOp]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hV, hζ⟩ h
/-- Integral kernel representation of `birmanSchwingerDirichletOp V ζ`. -/
theorem birmanSchwingerDirichletOp_ae_eq {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ : ℂ} (hζ : 0 < ζ.im) (f : HalfLineL2) :
    (birmanSchwingerDirichletOp V ζ f : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x ↦
      ∫ y in Ioi (0 : ℝ), potFactorU V x * freeDirichletKernel ζ x y * potFactorV V y * f y := by
  rw [birmanSchwingerDirichletOp_of_pos hV hζ]
  set K₁ := flK V ζ; set K₂ := frK V ζ; set uE := uExpLp V ζ; set vE := vExpStarLp V ζ
  have hK₁ : (K₁ : ℝ × ℝ → ℂ) =ᵐ[μH2] flRaw V ζ := coeFn_mkLpIf ⟨hV, hζ⟩
  have hK₂_cur := ae_swap_cur (show (K₂ : ℝ × ℝ → ℂ) =ᵐ[μH2] frRaw V ζ from coeFn_mkLpIf ⟨hV, hζ⟩)
  have huE : (uE : ℝ → ℂ) =ᵐ[μH] fun x ↦ uF V x * eIz(ζ, x) := coeFn_mkLpIf ⟨hV, hζ⟩
  have hvE : (vE : ℝ → ℂ) =ᵐ[μH] fun x ↦ starRingEnd ℂ (vF V x * eIz(ζ, x)) := coeFn_mkLpIf ⟨hV, hζ⟩
  have hsm1 : (((2 * I * ζ)⁻¹ • rk1 uE vE) f : ℝ → ℂ) =ᵐ[μH]
      fun x ↦ ((2 * I * ζ)⁻¹ * ⟪vE, f⟫_ℂ) * uE x := by
    rw [show ((2 * I * ζ)⁻¹ • rk1 uE vE) f = ((2 * I * ζ)⁻¹ * ⟪vE, f⟫_ℂ) • uE by
      simp [rankOne_apply, smul_smul]]
    exact (Lp.coeFn_smul ((2 * I * ζ)⁻¹ * ⟪vE, f⟫_ℂ) uE).mono fun _ h ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul] using h
  filter_upwards [Lp.coeFn_add ((hsOp K₁ ∘L hsOp K₂) f) (((2 * I * ζ)⁻¹ • rk1 uE vE) f),
    hsIntegralCLM_comp_ae_eq K₁ K₂ f, hsm1, huE, Measure.ae_ae_of_ae_prod hK₁,
    ae_memLp_kernel_row K₁, ae_pos_μH] with x hxadd hxhs hxsm hux hK₁x hKx hxpos
  change ((hsOp K₁ ∘L hsOp K₂) f + ((2 * I * ζ)⁻¹ • rk1 uE vE) f) x = _
  have hi1 : Integrable (fun y : ℝ ↦ (∫ s, K₁ (x, s) * K₂ (s, y) ∂μH) * f y) μH :=
    ((hKx.mul_prod (Lp.memLp f)).integrable_mul (Lp.memLp K₂)).integral_prod_right.congr
      (ae_of_all _ fun _ ↦ by
        dsimp only [Pi.mul_apply]; rw [← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
  have hae_v : (fun y : ℝ ↦ (uF V x * eIz(ζ, x) / (2 * I * ζ)) * ⟪vE y, f y⟫_ℂ) =ᵐ[μH]
      fun y ↦ uF V x * (eIz(ζ, x) * eIz(ζ, y) / (2 * I * ζ)) * vF V y * f y :=
    hvE.mono fun _ h ↦ by dsimp only; rw [h, RCLike.inner_apply', starRingEnd_self_apply]; ring
  have hi2 := ((L2.integrable_inner vE f).const_mul (uF V x * eIz(ζ, x) / (2 * I * ζ))).congr hae_v
  have hrk : ((2 * I * ζ)⁻¹ * ⟪vE, f⟫_ℂ) * (uF V x * eIz(ζ, x)) =
      ∫ y : ℝ, uF V x * (eIz(ζ, x) * eIz(ζ, y) / (2 * I * ζ)) * vF V y * f y ∂μH := by
    rw [L2.inner_def, show (2 * I * ζ)⁻¹ * (∫ y, ⟪vE y, f y⟫_ℂ ∂μH) * (uF V x * eIz(ζ, x)) =
      (uF V x * eIz(ζ, x) / (2 * I * ζ)) * ∫ y, ⟪vE y, f y⟫_ℂ ∂μH by ring, ← integral_const_mul]
    exact integral_congr_ae hae_v
  rw [hxadd, Pi.add_apply, hxhs, hxsm, hux, hrk, ← integral_add hi1 hi2, ← halfLineMeasure_def]
  refine integral_congr_ae ?_; filter_upwards [hK₂_cur, ae_pos_μH] with y hK₂y hypos
  have hs_eq : (∫ s, K₁ (x, s) * K₂ (s, y) ∂μH) = uF V x * (∫ s in Ioi0,
      (Ici x).indicator (fun s ↦ eIz(ζ, s - x)) s * (Ici y).indicator (fun s ↦ eIz(ζ, s - y)) s) *
      vF V y := by
    rw [← integral_const_mul, ← integral_mul_const, ← halfLineMeasure_def]
    refine integral_congr_ae ?_; filter_upwards [hK₁x, hK₂y] with s hs1 hs2
    rw [hs1, hs2]; dsimp only [flRaw, frRaw]; ring
  rw [hs_eq, freeDirichletKernel_eq_integral_add hζ hxpos.le hypos.le]; ring
/-- Nuclear-norm bound for `birmanSchwingerDirichletOp V ζ` in terms of `\|V\|_{L^1}`. -/
theorem nuclearENorm_birmanSchwingerDirichletOp_le {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ : ℂ} (hζ : 0 < ζ.im) : (birmanSchwingerDirichletOp V ζ).nuclearENorm ≤
      ENNReal.ofReal (2 * (∫ x in Ioi (0 : ℝ), |V x|) / ζ.im) := by
  rw [birmanSchwingerDirichletOp_of_pos hV hζ]; set I0 := ∫ x in Ioi0, |V x|
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ ↦ abs_nonneg _
  have h1 := nuc_hs_sqrt_le hI0 hI0 hζ (norm_freeFactorLeftKernel_sq hV hζ).le
    (norm_freeFactorRightKernel_sq hV hζ).le
  have h2 := nuc_rk1_le hζ hI0 hI0 (norm_uExpLp_sq_le hV hζ) (norm_vExpStarLp_sq_le hV hζ)
  rw [Real.sqrt_mul_self hI0] at h1 h2
  refine (nuclearENorm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; apply ENNReal.ofReal_le_ofReal
  have : 0 ≤ I0 / ζ.im := by positivity
  linarith [show I0 / (2 * ζ.im) = (I0 / ζ.im) / 2 by ring,
    show 2 * I0 / ζ.im = 2 * (I0 / ζ.im) by ring]
/-- Basis-independent diagonal trace formula for `birmanSchwingerDirichletOp V ζ`. -/
theorem tsum_inner_birmanSchwingerDirichletOp {ι : Type*} (b : HilbertBasis ι ℂ HalfLineL2)
    {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ∑' i : ι, ⟪b i, birmanSchwingerDirichletOp V ζ (b i)⟫_ℂ =
      ∫ x in Ioi (0 : ℝ), (V x : ℂ) * freeDirichletKernel ζ x x := by
  have hne := ζ_ne_zero hζ; rw [birmanSchwingerDirichletOp_of_pos hV hζ]
  set K₁ := flK V ζ; set K₂ := frK V ζ; set uE := uExpLp V ζ; set vE := vExpStarLp V ζ
  simp only [add_apply, inner_add_right]
  rw [(summable_inner_comp_hsIntegralCLM b K₁ K₂).tsum_add (by
      simpa only [smul_apply, inner_smul_right] using (summable_inner_rankOne b uE vE).mul_left _),
    tsum_inner_comp_hsIntegralCLM b K₁ K₂]
  simp only [smul_apply, inner_smul_right, tsum_mul_left, tsum_inner_rankOne b uE vE]
  have hK₁ : (K₁ : ℝ × ℝ → ℂ) =ᵐ[μH2] flRaw V ζ := coeFn_mkLpIf ⟨hV, hζ⟩
  have hK₂ : (K₂ : ℝ × ℝ → ℂ) =ᵐ[μH2] frRaw V ζ := coeFn_mkLpIf ⟨hV, hζ⟩
  have hswap_ae : (fun p : ℝ × ℝ ↦ K₁ p.swap * K₂ p) =ᵐ[μH2] fun p : ℝ × ℝ ↦
      (Ici p.2).indicator (fun s ↦ (V p.2 : ℂ) * exp (2 * I * ζ * ((s - p.2 : ℝ) : ℂ))) p.1 := by
    filter_upwards [(Measure.measurePreserving_swap (μ := μH) (ν := μH)).quasiMeasurePreserving.ae
      hK₁, hK₂] with p hp1 hp2
    change K₁ p.swap = flRaw V ζ p.swap at hp1; rw [hp1, hp2]; dsimp only [Prod.swap, flRaw, frRaw]
    by_cases hle : p.2 ≤ p.1
    · rw [Set.indicator_of_mem hle, Set.indicator_of_mem hle,
        show uF V p.2 * eIz(ζ, p.1 - p.2) * (eIz(ζ, p.1 - p.2) * vF V p.2) =
          (uF V p.2 * vF V p.2) * (eIz(ζ, p.1 - p.2) * eIz(ζ, p.1 - p.2)) by ring,
        potFactorU_mul_potFactorV, ← Complex.exp_add]; congr 2; ring
    · rw [Set.indicator_of_notMem hle, Set.indicator_of_notMem hle]; simp
  have hre : (2 * I * ζ).re < 0 := by simp [Complex.mul_re, Complex.mul_im]; linarith
  have hterm1 : (∫ p : ℝ × ℝ, K₁ p.swap * K₂ p ∂μH2) =
      ∫ x in Ioi0, (V x : ℂ) * (-1 / (2 * I * ζ)) := by
    rw [integral_congr_ae hswap_ae, integral_prod_symm _ ((((Lp.memLp K₁).comp_measurePreserving
      Measure.measurePreserving_swap).integrable_mul (Lp.memLp K₂)).congr hswap_ae),
      halfLineMeasure_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_; dsimp only
    rw [integral_congr_ae (ae_Ici_eq_Ioi _ x), setIntegral_indicator measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_right hx.le, setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        rw [show (V x : ℂ) * exp (2 * I * ζ * ((s - x : ℝ) : ℂ)) =
          ((V x : ℂ) * exp (-(2 * I * ζ * (x : ℂ)))) * exp (2 * I * ζ * (s : ℂ)) by
            rw [mul_assoc (V x : ℂ), ← Complex.exp_add]; congr 2; push_cast; ring],
      integral_const_mul, integral_exp_mul_complex_Ioi hre x, mul_div_assoc', mul_neg, mul_assoc,
      ← Complex.exp_add, show -(2 * I * ζ * (x : ℂ)) + 2 * I * ζ * (x : ℂ) = 0 by ring,
      Complex.exp_zero, mul_one]; ring
  have huE : (uE : ℝ → ℂ) =ᵐ[μH] fun x ↦ uF V x * eIz(ζ, x) := coeFn_mkLpIf ⟨hV, hζ⟩
  have hvE : (vE : ℝ → ℂ) =ᵐ[μH] fun x ↦ starRingEnd ℂ (vF V x * eIz(ζ, x)) := coeFn_mkLpIf ⟨hV, hζ⟩
  have hae2 : (fun x : ℝ ↦ (2 * I * ζ)⁻¹ * ⟪vE x, uE x⟫_ℂ) =ᵐ[μH]
      fun x ↦ (V x : ℂ) * (eIz(ζ, x + x) / (2 * I * ζ)) := by
    filter_upwards [huE, hvE] with x hux hvx
    rw [hux, hvx, RCLike.inner_apply', starRingEnd_self_apply,
      show (2 * I * ζ)⁻¹ * (vF V x * eIz(ζ, x) * (uF V x * eIz(ζ, x))) =
        (uF V x * vF V x) * ((eIz(ζ, x) * eIz(ζ, x)) / (2 * I * ζ)) by ring,
      potFactorU_mul_potFactorV, ← Complex.exp_add]; congr 3; push_cast; ring
  have hterm2 : (2 * I * ζ)⁻¹ * ⟪vE, uE⟫_ℂ =
      ∫ x in Ioi0, (V x : ℂ) * (eIz(ζ, x + x) / (2 * I * ζ)) := by
    rw [L2.inner_def, ← integral_const_mul, ← halfLineMeasure_def]; exact integral_congr_ae hae2
  rw [hterm1, hterm2, ← integral_add ((show IntegrableOn (fun x : ℝ ↦ (V x : ℂ)) Ioi0 volume from
      Complex.ofRealCLM.integrable_comp (isL1Potential_iff.mp hV)).mul_const _)
    (((L2.integrable_inner vE uE).const_mul (2 * I * ζ)⁻¹).congr hae2)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [freeDirichletKernel_eq hne x x, sub_self, abs_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]; ring

/-! ### Section 4: `u R_0^D(\zeta^2)`, `R_0^D(\zeta^2) v`, Derivative, and Truncation -/
private noncomputable def rlRaw (V : ℝ → ℝ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ := uF V p.1 * fK ζ p.1 p.2
private noncomputable def rrRaw (V : ℝ → ℝ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ := fK ζ p.1 p.2 * vF V p.2
private lemma asm_rlRaw {V : ℝ → ℝ} (hV : IsL1Potential V) (ζ : ℂ) :
    AEStronglyMeasurable (rlRaw V ζ) μH2 := (asm_u hV).comp_fst.mul (meas_fK ζ).aestronglyMeasurable
private lemma int_absV_exp {V : ℝ → ℝ} (hV : IsL1Potential V) {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : ℝ × ℝ ↦ |V p.1| * Real.exp (-c * |p.1 - p.2|)) μH2 := by
  have ham : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |V p.1| * Real.exp (-c * |p.1 - p.2|)) μH2 :=
    (int_absV hV).aestronglyMeasurable.comp_fst.mul
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-c * |p.1 - p.2|)).aestronglyMeasurable
  rw [integrable_prod_iff ham]; refine ⟨ae_of_all _ fun x ↦ by
      dsimp only; rw [halfLineMeasure_def]; exact (int_exp_neg_abs hc x).integrableOn.const_mul _,
    ((int_absV hV).mul_const (2 / c)).mono' ham.norm.integral_prod_right' (ae_of_all _ fun x ↦ ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), halfLineMeasure_def]
  change (∫ y in Ioi0, ‖|V x| * Real.exp (-c * |x - y|)‖) ≤ _
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ Real.norm_of_nonneg
    (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le), integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_exp_neg_abs_le hc x) (abs_nonneg _)
private lemma norm_sq_rlRaw_le {V : ℝ → ℝ} {ζ : ℂ} (hζ : 0 < ζ.im) {p : ℝ × ℝ}
    (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) :
    ‖rlRaw V ζ p‖ ^ 2 ≤ |V p.1| * Real.exp (-(2 * ζ.im) * |p.1 - p.2|) / ‖ζ‖ ^ 2 := by
  dsimp only [rlRaw]; rw [norm_mul, mul_pow, norm_potFactorU_sq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_freeDirichletKernel_le hζ hp1 hp2) 2) (abs_nonneg _)).trans_eq ?_
  rw [div_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-ζ.im * |p.1 - p.2|) =
    -(2 * ζ.im) * |p.1 - p.2| by push_cast; ring]; ring
private lemma memLp_rlRaw {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    MemLp (rlRaw V ζ) 2 μH2 := by
  have ham := asm_rlRaw hV ζ; rw [memLp_two_iff_integrable_sq_norm ham]
  exact ((int_absV_exp hV (by linarith : 0 < 2 * ζ.im)).div_const (‖ζ‖ ^ 2)).mono' (ham.norm.pow 2)
    (ae_pos_μH2.mono fun p hp ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sq_rlRaw_le hζ hp.1.le hp.2.le)
private lemma rl_rr_norm_swap (V : ℝ → ℝ) (ζ : ℂ) (p : ℝ × ℝ) :
    ‖rlRaw V ζ p.swap‖ ^ 2 = ‖rrRaw V ζ p‖ ^ 2 := by
  dsimp only [rlRaw, rrRaw, Prod.swap]
  rw [freeDirichletKernel_symm ζ p.2 p.1, norm_mul, norm_mul, mul_pow, mul_pow, norm_potFactorU_sq,
    norm_potFactorV_sq, mul_comm]
private lemma memLp_rrRaw {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    MemLp (rrRaw V ζ) 2 μH2 := memLp_swap_sq (memLp_rlRaw hV hζ)
  ((meas_fK ζ).aestronglyMeasurable.mul (asm_v hV).comp_snd) (rl_rr_norm_swap V ζ)
/-- Hilbert–Schmidt `L^2((0, \infty)^2)` kernel `(x, y) \mapsto u(x) R_0^D(x, y; \zeta^2)`. -/
noncomputable def freeResMulLeftKernel (V : ℝ → ℝ) (ζ : ℂ) :
    Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure) :=
  mkLpIf (IsL1Potential V ∧ 0 < ζ.im) (rlRaw V ζ) fun h ↦ memLp_rlRaw h.1 h.2
theorem freeResMulLeftKernel_ae_eq {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    (freeResMulLeftKernel V ζ : ℝ × ℝ → ℂ) =ᵐ[halfLineMeasure.prod halfLineMeasure]
      fun p ↦ potFactorU V p.1 * freeDirichletKernel ζ p.1 p.2 := coeFn_mkLpIf ⟨hV, hζ⟩
/-- Hilbert–Schmidt `L^2((0, \infty)^2)` kernel `(x, y) \mapsto R_0^D(x, y; \zeta^2) v(y)`. -/
noncomputable def freeResMulRightKernel (V : ℝ → ℝ) (ζ : ℂ) :
    Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure) :=
  mkLpIf (IsL1Potential V ∧ 0 < ζ.im) (rrRaw V ζ) fun h ↦ memLp_rrRaw h.1 h.2
theorem freeResMulRightKernel_ae_eq {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    (freeResMulRightKernel V ζ : ℝ × ℝ → ℂ) =ᵐ[halfLineMeasure.prod halfLineMeasure]
      fun p ↦ freeDirichletKernel ζ p.1 p.2 * potFactorV V p.2 := coeFn_mkLpIf ⟨hV, hζ⟩
/-- Hilbert–Schmidt operator `u R_0^D(\zeta^2)` on `HalfLineL2`. -/
noncomputable def freeResMulLeftOp (V : ℝ → ℝ) (ζ : ℂ) : HalfLineL2 →L[ℂ] HalfLineL2 :=
  hsIntegralCLM (freeResMulLeftKernel V ζ)
theorem freeResMulLeftOp_def (V : ℝ → ℝ) (ζ : ℂ) :
    freeResMulLeftOp V ζ = hsIntegralCLM (freeResMulLeftKernel V ζ) := by rw [freeResMulLeftOp]
/-- Hilbert–Schmidt operator `R_0^D(\zeta^2) v` on `HalfLineL2`. -/
noncomputable def freeResMulRightOp (V : ℝ → ℝ) (ζ : ℂ) : HalfLineL2 →L[ℂ] HalfLineL2 :=
  hsIntegralCLM (freeResMulRightKernel V ζ)
theorem freeResMulRightOp_def (V : ℝ → ℝ) (ζ : ℂ) :
    freeResMulRightOp V ζ = hsIntegralCLM (freeResMulRightKernel V ζ) := by rw [freeResMulRightOp]
local notation "rlK" => freeResMulLeftKernel
local notation "rrK" => freeResMulRightKernel
local notation "LOp" => freeResMulLeftOp
local notation "ROp" => freeResMulRightOp
/-- Finite Hilbert–Schmidt energy of `freeResMulLeftOp V ζ` in any Hilbert basis. -/
theorem hilbertSchmidtEnergy_freeResMulLeftOp_ne_top {ι : Type*}
    (b : HilbertBasis ι ℂ HalfLineL2) (V : ℝ → ℝ) (ζ : ℂ) :
    (freeResMulLeftOp V ζ).hilbertSchmidtEnergy b ≠ ∞ := by
  rw [freeResMulLeftOp_def, hilbertSchmidtEnergy_hsIntegralCLM]
  exact ENNReal.pow_ne_top eNorm_ne_top
/-- Finite Hilbert–Schmidt energy of `freeResMulRightOp V ζ` in any Hilbert basis. -/
theorem hilbertSchmidtEnergy_freeResMulRightOp_ne_top {ι : Type*}
    (b : HilbertBasis ι ℂ HalfLineL2) (V : ℝ → ℝ) (ζ : ℂ) :
    (freeResMulRightOp V ζ).hilbertSchmidtEnergy b ≠ ∞ := by
  rw [freeResMulRightOp_def, hilbertSchmidtEnergy_hsIntegralCLM]
  exact ENNReal.pow_ne_top eNorm_ne_top
private lemma norm_rlKer_sq_le {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ‖rlK V ζ‖ ^ 2 ≤ (∫ x in Ioi0, |V x|) / (ζ.im * ‖ζ‖ ^ 2) := by
  have hne := ζ_ne_zero hζ
  rw [freeResMulLeftKernel, mkLpIf_true ⟨hV, hζ⟩, norm_toLp_sq_eq_int (memLp_rlRaw hV hζ)]
  refine (integral_mono_ae ((memLp_two_iff_integrable_sq_norm (asm_rlRaw hV ζ)).mp
    (memLp_rlRaw hV hζ)) ((int_absV_exp hV (by linarith : 0 < 2 * ζ.im)).div_const (‖ζ‖ ^ 2))
    (ae_pos_μH2.mono fun p hp ↦ norm_sq_rlRaw_le hζ hp.1.le hp.2.le)).trans ?_
  rw [integral_div, integral_prod _ (int_absV_exp hV (by linarith)), halfLineMeasure_def]
  have hmono : (∫ x in Ioi0, ∫ y in Ioi0, |V x| * Real.exp (-(2 * ζ.im) * |x - y|)) ≤
      (∫ x in Ioi0, |V x|) * (2 / (2 * ζ.im)) := by
    rw [← integral_mul_const]
    refine setIntegral_mono_on (int_absV_exp hV (by linarith)).integral_prod_left
      ((isL1Potential_iff.mp hV).norm.mul_const _) measurableSet_Ioi fun x _ ↦ ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_exp_neg_abs_le (by linarith) x) (abs_nonneg _)
  exact (div_le_div_of_nonneg_right hmono (sq_nonneg _)).trans_eq
    (by field_simp [hζ.ne', (norm_pos_iff.mpr hne).ne'])
/-- Hilbert–Schmidt norm bound for `u R_0^D(\zeta^2)`. -/
theorem hilbertSchmidtNorm_freeResMulLeftOp_le {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ : ℂ} (hζ : 0 < ζ.im) : (freeResMulLeftOp V ζ).hilbertSchmidtNorm ≤
      Real.sqrt ((∫ x in Ioi (0 : ℝ), |V x|) / (ζ.im * ‖ζ‖ ^ 2)) := by
  rw [freeResMulLeftOp_def, hilbertSchmidtNorm_hsIntegralCLM, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_rlKer_sq_le hV hζ)
/-- Hilbert–Schmidt norm bound for `R_0^D(\zeta^2) v`. -/
theorem hilbertSchmidtNorm_freeResMulRightOp_le {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ : ℂ} (hζ : 0 < ζ.im) : (freeResMulRightOp V ζ).hilbertSchmidtNorm ≤
      Real.sqrt ((∫ x in Ioi (0 : ℝ), |V x|) / (ζ.im * ‖ζ‖ ^ 2)) := by
  rw [freeResMulRightOp_def, hilbertSchmidtNorm_hsIntegralCLM, ← Real.sqrt_sq (norm_nonneg _),
    freeResMulRightKernel, mkLpIf_true ⟨hV, hζ⟩, norm_toLp_sq_swap (memLp_rlRaw hV hζ)
    (memLp_rrRaw hV hζ) (fun p ↦ (rl_rr_norm_swap V ζ p.swap).symm),
    ← mkLpIf_true (P := IsL1Potential V ∧ 0 < ζ.im) (hf := fun h ↦ memLp_rlRaw h.1 h.2) ⟨hV, hζ⟩]
  exact Real.sqrt_le_sqrt (norm_rlKer_sq_le hV hζ)
private lemma hs_neg_axis_le {V : ℝ → ℝ} {t x : ℝ} (ht : 0 < t)
    (hx : x ≤ Real.sqrt ((∫ y in Ioi0, |V y|) /
      ((I * (Real.sqrt t : ℂ)).im * ‖I * (Real.sqrt t : ℂ)‖ ^ 2))) :
    x ≤ Real.sqrt (∫ y in Ioi0, |V y|) * t ^ (-(3 / 4 : ℝ)) := by
  rw [show (I * (Real.sqrt t : ℂ)).im = Real.sqrt t by simp [Complex.mul_im],
    show ‖I * (Real.sqrt t : ℂ)‖ = Real.sqrt t by
      simp [Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t)]] at hx
  refine hx.trans_eq ?_
  rw [Real.sqrt_div (integral_nonneg fun _ ↦ abs_nonneg _), div_eq_mul_inv]; congr 1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul ht.le, ← Real.rpow_add ht, ← Real.rpow_mul ht.le,
    show (1 / 2 + 1 / 2 * (2 : ℕ)) * (1 / 2 : ℝ) = 3 / 4 by norm_num, Real.rpow_neg ht.le]
/-- High-energy negative-axis Hilbert–Schmidt decay at `\zeta = i \sqrt{t}` (`t > 0`). -/
theorem hilbertSchmidtNorm_freeResMulLeftOp_neg_axis {V : ℝ → ℝ} (hV : IsL1Potential V)
    {t : ℝ} (ht : 0 < t) : (freeResMulLeftOp V (I * (Real.sqrt t : ℂ))).hilbertSchmidtNorm ≤
      Real.sqrt (∫ x in Ioi (0 : ℝ), |V x|) * t ^ (-(3 / 4 : ℝ)) :=
  hs_neg_axis_le ht (hilbertSchmidtNorm_freeResMulLeftOp_le hV (by simp [Real.sqrt_pos.mpr ht]))
/-- High-energy negative-axis Hilbert–Schmidt decay at `\zeta = i \sqrt{t}` (`t > 0`). -/
theorem hilbertSchmidtNorm_freeResMulRightOp_neg_axis {V : ℝ → ℝ} (hV : IsL1Potential V)
    {t : ℝ} (ht : 0 < t) : (freeResMulRightOp V (I * (Real.sqrt t : ℂ))).hilbertSchmidtNorm ≤
      Real.sqrt (∫ x in Ioi (0 : ℝ), |V x|) * t ^ (-(3 / 4 : ℝ)) :=
  hs_neg_axis_le ht (hilbertSchmidtNorm_freeResMulRightOp_le hV (by simp [Real.sqrt_pos.mpr ht]))
/-- Resolvent difference identity for `birmanSchwingerDirichletOp`. -/
theorem birmanSchwingerDirichletOp_sub_eq_comp {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ₁ ζ₂ : ℂ} (hζ₁ : 0 < ζ₁.im) (hζ₂ : 0 < ζ₂.im) :
    birmanSchwingerDirichletOp V ζ₁ - birmanSchwingerDirichletOp V ζ₂ =
      (ζ₁ ^ 2 - ζ₂ ^ 2) • (freeResMulLeftOp V ζ₁ ∘L freeResMulRightOp V ζ₂) := by
  ext1 f; refine Lp.ext ?_; set KL := rlK V ζ₁; set KR := rrK V ζ₂
  have hKL : (KL : ℝ × ℝ → ℂ) =ᵐ[μH2] rlRaw V ζ₁ := coeFn_mkLpIf ⟨hV, hζ₁⟩
  have hKR := ae_swap_cur (show (KR : ℝ × ℝ → ℂ) =ᵐ[μH2] rrRaw V ζ₂ from coeFn_mkLpIf ⟨hV, hζ₂⟩)
  have hrhs_ae : (((ζ₁ ^ 2 - ζ₂ ^ 2) • (LOp V ζ₁ ∘L ROp V ζ₂)) f : ℝ → ℂ) =ᵐ[μH] fun x : ℝ ↦
      (ζ₁ ^ 2 - ζ₂ ^ 2) * ∫ y in Ioi0, (uF V x * (∫ s in Ioi0, fK ζ₁ x s * fK ζ₂ s y) *
        vF V y) * f y := by
    rw [freeResMulLeftOp_def, freeResMulRightOp_def]
    filter_upwards [Lp.coeFn_smul (ζ₁ ^ 2 - ζ₂ ^ 2) ((hsOp KL ∘L hsOp KR) f),
      hsIntegralCLM_comp_ae_eq KL KR f, Measure.ae_ae_of_ae_prod hKL] with x hxsm hxhs hKLx
    simp only [smul_apply, Pi.smul_apply, smul_eq_mul] at hxsm ⊢
    rw [hxsm, hxhs, ← halfLineMeasure_def]; congr 1
    refine integral_congr_ae (hKR.mono fun y hKRy ↦ ?_)
    dsimp only; congr 1; rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae ?_; filter_upwards [hKLx, hKRy] with s hs1 hs2
    rw [hs1, hs2]; dsimp only [rlRaw, rrRaw]; ring
  have hint_fn : ∀ (ζ : ℂ), 0 < ζ.im → ∀ x : ℝ, 0 ≤ x →
      IntegrableOn (fun y : ℝ ↦ uF V x * fK ζ x y * vF V y * f y) Ioi0 volume := fun ζ hζ x hx ↦ by
    change Integrable _ μH
    refine (((memLp_potFactorV hV).integrable_mul (Lp.memLp f)).norm.const_mul
        (‖uF V x‖ / ‖ζ‖)).mono' (((aestronglyMeasurable_const.mul ((meas_fK ζ).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul (asm_v hV)).mul
        (Lp.aestronglyMeasurable f)) (ae_pos_μH.mono fun y hy ↦ ?_)
    have hK_le' : ‖fK ζ x y‖ ≤ 1 / ‖ζ‖ := (norm_freeDirichletKernel_le hζ hx hy.le).trans
      (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (x - y)]))
        (norm_nonneg _))
    dsimp only [Pi.mul_apply]
    rw [show ‖uF V x * fK ζ x y * vF V y * f y‖ = ‖uF V x‖ * ‖fK ζ x y‖ * ‖vF V y * f y‖ by
      simp only [norm_mul]; ring, show ‖uF V x‖ / ‖ζ‖ * ‖vF V y * f y‖ =
      ‖uF V x‖ * (1 / ‖ζ‖) * ‖vF V y * f y‖ by ring]; gcongr
  filter_upwards [Lp.coeFn_sub (bsOp V ζ₁ f) (bsOp V ζ₂ f),
    birmanSchwingerDirichletOp_ae_eq hV hζ₁ f, birmanSchwingerDirichletOp_ae_eq hV hζ₂ f,
    hrhs_ae, ae_pos_μH] with x hxsub hx1 hx2 hxrhs hxpos
  change (bsOp V ζ₁ f - bsOp V ζ₂ f) x = _
  rw [hxsub, Pi.sub_apply, hx1, hx2, hxrhs, ← integral_const_mul,
    ← integral_sub (hint_fn ζ₁ hζ₁ x hxpos.le) (hint_fn ζ₂ hζ₂ x hxpos.le)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  linear_combination uF V x * vF V y * f y *
    freeDirichletKernel_first_resolvent hζ₁ hζ₂ hxpos.le hy.le
/-- Hilbert–Schmidt continuity of `\zeta \mapsto u R_0^D(\zeta^2)` on the upper half-plane. -/
theorem tendsto_hilbertSchmidtNorm_freeResMulLeftOp_sub {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ₀ : ℂ} (hζ₀ : 0 < ζ₀.im) :
    Tendsto (fun ζ₁ ↦ (freeResMulLeftOp V ζ₁ - freeResMulLeftOp V ζ₀).hilbertSchmidtNorm)
      (𝓝 ζ₀) (𝓝 0) := by
  have hnbhd : {ζ₁ : ℂ | ζ₀.im / 2 < ζ₁.im} ∈ 𝓝 ζ₀ :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show ζ₀.im / 2 < ζ₀.im by linarith)
  have hsq : Tendsto (fun ζ₁ ↦ ∫ p : ℝ × ℝ, ‖rlRaw V ζ₁ p - rlRaw V ζ₀ p‖ ^ 2 ∂μH2)
      (𝓝 ζ₀) (𝓝 0) := by
    have hlim : Tendsto (fun ζ₁ : ℂ ↦ ∫ p : ℝ × ℝ, ‖rlRaw V ζ₁ p - rlRaw V ζ₀ p‖ ^ 2 ∂μH2)
        (𝓝 ζ₀) (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ) ∂μH2)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun p : ℝ × ℝ ↦ (16 / ζ₀.im ^ 2) * (|V p.1| * Real.exp (-ζ₀.im * |p.1 - p.2|)))
        (Filter.Eventually.mono hnbhd fun ζ₁ _ ↦
          ((asm_rlRaw hV ζ₁).sub (asm_rlRaw hV ζ₀)).norm.pow 2)
        (by
          filter_upwards [hnbhd] with ζ₁ hζ₁_half; have hζ₁ : 0 < ζ₁.im := by linarith
          filter_upwards [ae_pos_μH2] with p hp
          rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [rlRaw]
          rw [← mul_sub, norm_mul, mul_pow, norm_potFactorU_sq]
          have hK : ∀ {ζ : ℂ}, 0 < ζ.im → ζ₀.im / 2 ≤ ζ.im →
              ‖fK ζ p.1 p.2‖ ≤ Real.exp (-(ζ₀.im / 2) * |p.1 - p.2|) / (ζ₀.im / 2) :=
            fun hζ hle ↦ (norm_freeDirichletKernel_le hζ hp.1.le hp.2.le).trans
              (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
                (by nlinarith [abs_nonneg (p.1 - p.2)])) (by positivity)
                (hle.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))))
          have hdiff : ‖fK ζ₁ p.1 p.2 - fK ζ₀ p.1 p.2‖ ≤
              (4 / ζ₀.im) * Real.exp (-(ζ₀.im / 2) * |p.1 - p.2|) := by
            linarith [norm_sub_le (fK ζ₁ p.1 p.2) (fK ζ₀ p.1 p.2), hK hζ₁ hζ₁_half.le,
              hK hζ₀ (by linarith), show Real.exp (-(ζ₀.im / 2) * |p.1 - p.2|) / (ζ₀.im / 2) +
                Real.exp (-(ζ₀.im / 2) * |p.1 - p.2|) / (ζ₀.im / 2) =
                (4 / ζ₀.im) * Real.exp (-(ζ₀.im / 2) * |p.1 - p.2|) by ring]
          refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)
            (abs_nonneg _)).trans_eq ?_
          rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-(ζ₀.im / 2) * |p.1 - p.2|) =
            -ζ₀.im * |p.1 - p.2| by push_cast; ring]; ring)
        ((int_absV_exp hV hζ₀).const_mul (16 / ζ₀.im ^ 2)) (ae_of_all _ fun p ↦ by
          have hne₀ := ζ_ne_zero hζ₀
          have hcontK : ContinuousAt (fun ζ : ℂ ↦ fK ζ p.1 p.2) ζ₀ :=
            (((Complex.continuous_exp.comp (by fun_prop)).sub
              (Complex.continuous_exp.comp (by fun_prop))).continuousAt.div
              (by fun_prop : Continuous fun ζ : ℂ ↦ (2 * I * ζ : ℂ)).continuousAt
              (by simp [hne₀, I_ne_zero])).congr (Filter.Eventually.mono (isOpen_ne.mem_nhds hne₀)
                fun ζ hζ ↦ (freeDirichletKernel_eq hζ p.1 p.2).symm)
          have hcont : ContinuousAt (fun ζ : ℂ ↦ ‖rlRaw V ζ p - rlRaw V ζ₀ p‖ ^ 2) ζ₀ :=
            ((continuousAt_const.mul hcontK).sub continuousAt_const).norm.pow 2
          simpa only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using hcont.tendsto)
    simpa only [integral_zero] using hlim
  refine (by simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq :
    Tendsto (fun ζ₁ ↦ Real.sqrt (∫ p : ℝ × ℝ, ‖rlRaw V ζ₁ p - rlRaw V ζ₀ p‖ ^ 2 ∂μH2))
      (𝓝 ζ₀) (𝓝 0)).congr' ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hζ₀] with ζ₁ hζ₁
  rw [freeResMulLeftOp_def, freeResMulLeftOp_def, ← hsIntegralCLM_sub,
    hilbertSchmidtNorm_hsIntegralCLM, freeResMulLeftKernel, freeResMulLeftKernel,
    mkLpIf_true ⟨hV, hζ₁⟩, mkLpIf_true ⟨hV, hζ₀⟩,
    ← MemLp.toLp_sub (memLp_rlRaw hV hζ₁) (memLp_rlRaw hV hζ₀), ← Real.sqrt_sq (norm_nonneg _),
    norm_toLp_sq_eq_int ((memLp_rlRaw hV hζ₁).sub (memLp_rlRaw hV hζ₀))]; rfl
/-- Upper-half-plane square root `z \mapsto i \exp(\log(-z)/2)` off `[0, \infty)`. -/
noncomputable def uhpSqrt (z : ℂ) : ℂ := I * exp (Complex.log (-z) / 2)
/-- Definitional unfolding of `uhpSqrt`. -/
theorem uhpSqrt_def (z : ℂ) : uhpSqrt z = I * exp (Complex.log (-z) / 2) := by rw [uhpSqrt]
/-- Squaring property `(uhpSqrt z)^2 = z` for `z \neq 0`. -/
theorem uhpSqrt_sq {z : ℂ} (hz : z ≠ 0) : uhpSqrt z ^ 2 = z := by
  rw [uhpSqrt_def, mul_pow, I_sq, ← Complex.exp_nat_mul,
    show (2 : ℕ) * (Complex.log (-z) / 2) = Complex.log (-z) by push_cast; ring,
    Complex.exp_log (neg_ne_zero.mpr hz)]; ring
private lemma neg_sq_slit {ζ₀ : ℂ} (hζ₀ : 0 < ζ₀.im) : -(ζ₀ ^ 2) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; by_cases hre : ζ₀.re = 0
  · left; rw [Complex.neg_re, sq, Complex.mul_re, hre]; nlinarith [sq_pos_of_pos hζ₀]
  · right; simp only [Complex.neg_im, sq, Complex.mul_im, neg_ne_zero]
    rw [show ζ₀.re * ζ₀.im + ζ₀.im * ζ₀.re = 2 * ζ₀.re * ζ₀.im by ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hre) hζ₀.ne'
/-- Positivity of the imaginary part of `uhpSqrt z` whenever `-z \in \text{slitPlane}`. -/
theorem uhpSqrt_im_pos {z : ℂ} (hz : -z ∈ Complex.slitPlane) : 0 < (uhpSqrt z).im := by
  rw [uhpSqrt_def, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.exp_re, show (Complex.log (-z) / 2).im = Complex.arg (-z) / 2 by simp [Complex.log_im]]
  have harg_lt : Complex.arg (-z) < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi (-z)) fun heq ↦
      have hneg := Complex.arg_eq_pi_iff.mp heq
      (Complex.mem_slitPlane_iff.mp hz).elim (fun h1 ↦ by linarith [hneg.1]) (fun h2 ↦ h2 hneg.2)
  have hcos : 0 < Real.cos (Complex.arg (-z) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Complex.neg_pi_lt_arg (-z)], by linarith⟩
  positivity
/-- Identity `uhpSqrt (\zeta_0^2) = \zeta_0` for `0 < \mathrm{Im}(\zeta_0)`. -/
theorem uhpSqrt_sq_eq {ζ₀ : ℂ} (hζ₀ : 0 < ζ₀.im) : uhpSqrt (ζ₀ ^ 2) = ζ₀ := by
  have hpos := uhpSqrt_im_pos (neg_sq_slit hζ₀)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (uhpSqrt_sq (pow_ne_zero 2 (ζ_ne_zero hζ₀))) with h | h
  · exact h
  · rw [h, Complex.neg_im] at hpos; linarith
/-- Continuity of `uhpSqrt` at `\zeta_0^2` for `0 < \mathrm{Im}(\zeta_0)`. -/
theorem continuousAt_uhpSqrt_sq {ζ₀ : ℂ} (hζ₀ : 0 < ζ₀.im) : ContinuousAt uhpSqrt (ζ₀ ^ 2) := by
  rw [show uhpSqrt = fun z ↦ I * exp (Complex.log (-z) / 2) from funext uhpSqrt_def]
  exact continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
    (((continuousAt_clog (neg_sq_slit hζ₀)).comp continuousAt_neg).div_const 2))
/-- Trace-norm differentiability of `z \mapsto u R_0^D(z) v` at `z_0 = \zeta_0^2`. -/
theorem tendsto_nuclearENorm_birmanSchwingerDirichletOp_deriv {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ₀ : ℂ} (hζ₀ : 0 < ζ₀.im) : Tendsto (fun w : ℂ ↦
      (w⁻¹ • (birmanSchwingerDirichletOp V (uhpSqrt (ζ₀ ^ 2 + w)) -
        birmanSchwingerDirichletOp V ζ₀) -
        freeResMulLeftOp V ζ₀ ∘L freeResMulRightOp V ζ₀).nuclearENorm.toReal) (𝓝[≠] 0) (𝓝 0) := by
  have hadd : Tendsto (fun w : ℂ ↦ ζ₀ ^ 2 + w) (𝓝[≠] 0) (𝓝 (ζ₀ ^ 2)) := by
    have h0 : Tendsto (fun w : ℂ ↦ ζ₀ ^ 2 + w) (𝓝 0) (𝓝 (ζ₀ ^ 2 + 0)) :=
      continuousAt_const.add continuousAt_id
    rw [add_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
  have hζt : Tendsto (fun w : ℂ ↦ uhpSqrt (ζ₀ ^ 2 + w)) (𝓝[≠] 0) (𝓝 ζ₀) := by
    have hc := (continuousAt_uhpSqrt_sq hζ₀).tendsto
    rw [uhpSqrt_sq_eq hζ₀] at hc; exact hc.comp hadd
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    (by simpa only [Function.comp_def, zero_mul, mul_zero] using
      (((tendsto_hilbertSchmidtNorm_freeResMulLeftOp_sub hV hζ₀).comp hζt).mul_const
        (ROp V ζ₀).hilbertSchmidtNorm).const_mul 2)
  filter_upwards [self_mem_nhdsWithin, hadd (isOpen_ne.mem_nhds (pow_ne_zero 2 (ζ_ne_zero hζ₀))),
    hζt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hζ₀)] with w hw hzw him
  rw [birmanSchwingerDirichletOp_sub_eq_comp hV him hζ₀,
    show uhpSqrt (ζ₀ ^ 2 + w) ^ 2 - ζ₀ ^ 2 = w by rw [uhpSqrt_sq hzw]; ring,
    smul_smul, inv_mul_cancel₀ hw, one_smul, ← sub_comp, freeResMulLeftOp_def,
    freeResMulLeftOp_def, freeResMulRightOp_def, ← hsIntegralCLM_sub]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (nuclearENorm_hs_comp_le _ _)).trans_eq ?_
  rw [ENNReal.toReal_ofReal (by positivity), ← hilbertSchmidtNorm_hsIntegralCLM,
    ← hilbertSchmidtNorm_hsIntegralCLM, hsIntegralCLM_sub]

/-! ### `L^1`-Truncation Convergence as `R \to \infty` -/
private lemma isL1_ind {V : ℝ → ℝ} (hV : IsL1Potential V) (R : ℝ) :
    IsL1Potential ((Ioc 0 R).indicator V) :=
  isL1Potential_iff.mpr ((isL1Potential_iff.mp hV).indicator measurableSet_Ioc)
private lemma isL1_sub_ind {V : ℝ → ℝ} (hV : IsL1Potential V) (R : ℝ) :
    IsL1Potential (V - (Ioc 0 R).indicator V) := isL1Potential_iff.mpr
  ((isL1Potential_iff.mp hV).sub ((isL1Potential_iff.mp hV).indicator measurableSet_Ioc))
private lemma potU_ind_sub {V : ℝ → ℝ} (R x : ℝ) :
    uF ((Ioc 0 R).indicator V) x - uF V x = -uF (V - (Ioc 0 R).indicator V) x := by
  have hz : ∀ {W : ℝ → ℝ}, W x = 0 → uF W x = 0 := fun h ↦ by
    rw [potFactorU_of_nonneg h.ge, h, Real.sqrt_zero, Complex.ofReal_zero]
  have hc : ∀ {W₁ W₂ : ℝ → ℝ}, W₁ x = W₂ x → uF W₁ x = uF W₂ x := fun {W₁ _} h ↦ by
    by_cases hv : 0 ≤ W₁ x; · rw [potFactorU_of_nonneg hv, potFactorU_of_nonneg (h ▸ hv), h]
    · push Not at hv; rw [potFactorU_of_neg hv, potFactorU_of_neg (h ▸ hv), h]
  by_cases hx : x ∈ Ioc 0 R
  · rw [hc (Set.indicator_of_mem hx V),
      hz (show (V - (Ioc 0 R).indicator V) x = 0 by simp [Pi.sub_apply, hx])]; ring
  · rw [hz (Set.indicator_of_notMem hx V),
      hc (show (V - (Ioc 0 R).indicator V) x = V x by simp [Pi.sub_apply, hx])]; ring
private lemma potV_ind_sub {V : ℝ → ℝ} (R x : ℝ) :
    vF ((Ioc 0 R).indicator V) x - vF V x = -vF (V - (Ioc 0 R).indicator V) x := by
  simp only [potFactorV_def, Pi.sub_apply]; by_cases hx : x ∈ Ioc 0 R <;> simp [hx]
private lemma tendsto_tail_abs {V : ℝ → ℝ} (hV : IsL1Potential V) :
    Tendsto (fun R : ℝ ↦ ∫ x in Ioi0, |(V - (Ioc 0 R).indicator V) x|) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ ↦ ∫ x in Ioi0, |(V - (Ioc 0 R).indicator V) x|)
      atTop (𝓝 (∫ _ in Ioi0, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun x ↦ |V x|)
      (Filter.Eventually.of_forall fun R ↦
        (isL1Potential_iff.mp (isL1_sub_ind hV R)).norm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _), Pi.sub_apply]
        by_cases hx : x ∈ Ioc 0 R <;> simp [hx]) (isL1Potential_iff.mp hV).norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine tendsto_const_nhds.congr' ?_; filter_upwards [Ici_mem_atTop x] with R hR
    simp [Pi.sub_apply, Set.indicator_of_mem (show x ∈ Ioc 0 R from ⟨hx, hR⟩)]
  simpa only [integral_zero] using hlim
private lemma tendsto_hs_trunc {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (K : (ℝ → ℝ) → ℂ → HL2)
    (hsub : ∀ R, K ((Ioc 0 R).indicator V) ζ - K V ζ = -K (V - (Ioc 0 R).indicator V) ζ)
    (hle : ∀ {W}, IsL1Potential W → (hsOp (K W ζ)).hilbertSchmidtNorm ≤
      Real.sqrt ((∫ x in Ioi0, |W x|) / (ζ.im * ‖ζ‖ ^ 2))) :
    Tendsto (fun R : ℝ ↦ (hsOp (K ((Ioc 0 R).indicator V) ζ) - hsOp (K V ζ)).hilbertSchmidtNorm)
      atTop (𝓝 0) := by
  have h1 := (tendsto_tail_abs hV).div_const (ζ.im * ‖ζ‖ ^ 2); rw [zero_div] at h1
  refine squeeze_zero (fun _ ↦ hilbertSchmidtNorm_nonneg _) (fun R ↦ ?_) (by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1)
  rw [← hsIntegralCLM_sub, hsub R, hilbertSchmidtNorm_hsIntegralCLM, norm_neg,
    ← hilbertSchmidtNorm_hsIntegralCLM]; exact hle (isL1_sub_ind hV R)
private lemma lp_sub_neg {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B C : Lp ℂ 2 μ}
    {a b c : α → ℂ} (hA : (A : α → ℂ) =ᵐ[μ] a) (hB : (B : α → ℂ) =ᵐ[μ] b)
    (hC : (C : α → ℂ) =ᵐ[μ] c) (hpt : ∀ x, a x - b x = -c x) : A - B = -C := Lp.ext (by
  filter_upwards [Lp.coeFn_sub A B, Lp.coeFn_neg C, hA, hB, hC] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, Pi.neg_apply, h3, h4, h5, hpt])
/-- Hilbert–Schmidt `L^1`-truncation convergence for `u R_0^D(\zeta^2)`. -/
theorem tendsto_hilbertSchmidtNorm_freeResMulLeftOp_trunc {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ : ℂ} (hζ : 0 < ζ.im) : Tendsto (fun R : ℝ ↦
      (freeResMulLeftOp ((Ioc 0 R).indicator V) ζ - freeResMulLeftOp V ζ).hilbertSchmidtNorm)
      atTop (𝓝 0) := tendsto_hs_trunc hV freeResMulLeftKernel (fun R ↦ lp_sub_neg
    (coeFn_mkLpIf ⟨isL1_ind hV R, hζ⟩) (coeFn_mkLpIf ⟨hV, hζ⟩)
    (coeFn_mkLpIf ⟨isL1_sub_ind hV R, hζ⟩) fun _ ↦ by
      dsimp only [rlRaw]; rw [← sub_mul, potU_ind_sub, neg_mul])
  (fun hW ↦ hilbertSchmidtNorm_freeResMulLeftOp_le hW hζ)
/-- Hilbert–Schmidt `L^1`-truncation convergence for `R_0^D(\zeta^2) v`. -/
theorem tendsto_hilbertSchmidtNorm_freeResMulRightOp_trunc {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ : ℂ} (hζ : 0 < ζ.im) : Tendsto (fun R : ℝ ↦
      (freeResMulRightOp ((Ioc 0 R).indicator V) ζ - freeResMulRightOp V ζ).hilbertSchmidtNorm)
      atTop (𝓝 0) := tendsto_hs_trunc hV freeResMulRightKernel (fun R ↦ lp_sub_neg
    (coeFn_mkLpIf ⟨isL1_ind hV R, hζ⟩) (coeFn_mkLpIf ⟨hV, hζ⟩)
    (coeFn_mkLpIf ⟨isL1_sub_ind hV R, hζ⟩) fun _ ↦ by
      dsimp only [rrRaw]; rw [← mul_sub, potV_ind_sub, mul_neg])
  (fun hW ↦ hilbertSchmidtNorm_freeResMulRightOp_le hW hζ)
/-- Trace-norm `L^1`-truncation convergence for `u R_0^D(\zeta^2) v`. -/
theorem tendsto_nuclearENorm_birmanSchwingerDirichletOp_trunc {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ : ℂ} (hζ : 0 < ζ.im) : Tendsto (fun R : ℝ ↦
      (birmanSchwingerDirichletOp ((Ioc 0 R).indicator V) ζ -
        birmanSchwingerDirichletOp V ζ).nuclearENorm.toReal) atTop (𝓝 0) := by
  set IV : ℝ := ∫ x in Ioi0, |V x|; have hI0 : 0 ≤ IV := integral_nonneg fun _ ↦ abs_nonneg _
  have h1 := (tendsto_tail_abs hV).mul_const IV; rw [zero_mul] at h1
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun R ↦ ?_)
    (by simpa only [Function.comp_def, Real.sqrt_zero, mul_zero, zero_div] using
      (((Real.continuous_sqrt.tendsto 0).comp h1).const_mul 3).div_const ζ.im)
  set VR := (Ioc 0 R).indicator V; set W := V - VR; set IW : ℝ := ∫ x in Ioi0, |W x|
  have hVR := isL1_ind hV R; have hW := isL1_sub_ind hV R
  have hIW0 : 0 ≤ IW := integral_nonneg fun _ ↦ abs_nonneg _
  have hVR_le : ∫ x in Ioi0, |VR x| ≤ IV := setIntegral_mono_on (isL1Potential_iff.mp hVR).norm
    (isL1Potential_iff.mp hV).norm measurableSet_Ioi fun x _ ↦ by
      by_cases hx : x ∈ Ioc 0 R; · rw [show VR x = V x from Set.indicator_of_mem hx V]
      · rw [show VR x = 0 from Set.indicator_of_notMem hx V, abs_zero]; exact abs_nonneg _
  have hKL : flK VR ζ - flK V ζ = -flK W ζ := lp_sub_neg (coeFn_mkLpIf ⟨hVR, hζ⟩)
    (coeFn_mkLpIf ⟨hV, hζ⟩) (coeFn_mkLpIf ⟨hW, hζ⟩) fun _ ↦ by
      dsimp only [flRaw]; rw [← sub_mul, potU_ind_sub, neg_mul]
  have hKR : frK VR ζ - frK V ζ = -frK W ζ := lp_sub_neg (coeFn_mkLpIf ⟨hVR, hζ⟩)
    (coeFn_mkLpIf ⟨hV, hζ⟩) (coeFn_mkLpIf ⟨hW, hζ⟩) fun _ ↦ by
      dsimp only [frRaw]; rw [← mul_sub, potV_ind_sub, mul_neg]
  set uR := uExpLp VR ζ; set vR := vExpStarLp VR ζ; set u := uExpLp V ζ; set v := vExpStarLp V ζ
  have hu : uR - u = -uExpLp W ζ := lp_sub_neg (coeFn_mkLpIf ⟨hVR, hζ⟩)
    (coeFn_mkLpIf ⟨hV, hζ⟩) (coeFn_mkLpIf ⟨hW, hζ⟩) fun _ ↦ by rw [← sub_mul, potU_ind_sub, neg_mul]
  have hv : vR - v = -vExpStarLp W ζ := lp_sub_neg (coeFn_mkLpIf ⟨hVR, hζ⟩)
    (coeFn_mkLpIf ⟨hV, hζ⟩) (coeFn_mkLpIf ⟨hW, hζ⟩) fun _ ↦ by
      rw [← map_sub, ← sub_mul, potV_ind_sub, neg_mul, map_neg]
  set AR := hsOp (flK VR ζ); set BR := hsOp (frK VR ζ)
  set A := hsOp (flK V ζ); set B := hsOp (frK V ζ)
  have hdiff : bsOp VR ζ - bsOp V ζ = ((AR - A) ∘L BR + A ∘L (BR - B)) +
      ((2 * I * ζ)⁻¹ • rk1 (uR - u) vR + (2 * I * ζ)⁻¹ • rk1 u (vR - v)) := by
    have htel1 : AR ∘L BR - A ∘L B = (AR - A) ∘L BR + A ∘L (BR - B) := by ext1 f; simp [sub_apply]
    have htel2 : rk1 uR vR - rk1 u v = rk1 (uR - u) vR + rk1 u (vR - v) := by
      ext1 f; simp only [sub_apply, add_apply, rankOne_apply, inner_sub_left, smul_sub, sub_smul]
      abel
    rw [birmanSchwingerDirichletOp_of_pos hVR hζ, birmanSchwingerDirichletOp_of_pos hV hζ,
      ← smul_add, ← htel2, ← htel1, smul_sub]; abel
  have hp1 : ((AR - A) ∘L BR).nuclearENorm ≤ ENNReal.ofReal (Real.sqrt (IW * IV) / ζ.im) := by
    rw [show AR - A = hsOp (-flK W ζ) by simp only [AR, A, ← hsIntegralCLM_sub, hKL]]
    exact nuc_hs_sqrt_le hIW0 hI0 hζ (by rw [norm_neg, norm_freeFactorLeftKernel_sq hW hζ])
      ((norm_freeFactorRightKernel_sq hVR hζ).le.trans (div_le_div_of_nonneg_right hVR_le
        (by positivity)))
  have hp2 : (A ∘L (BR - B)).nuclearENorm ≤ ENNReal.ofReal (Real.sqrt (IW * IV) / ζ.im) := by
    rw [show BR - B = hsOp (-frK W ζ) by simp only [BR, B, ← hsIntegralCLM_sub, hKR],
      mul_comm IW IV]
    exact nuc_hs_sqrt_le hI0 hIW0 hζ (norm_freeFactorLeftKernel_sq hV hζ).le
      (by rw [norm_neg, norm_freeFactorRightKernel_sq hW hζ])
  have hp3 : ((2 * I * ζ)⁻¹ • rk1 (uR - u) vR).nuclearENorm ≤
      ENNReal.ofReal (Real.sqrt (IW * IV) / (2 * ζ.im)) :=
    nuc_rk1_le hζ hIW0 hI0 (by rw [hu, norm_neg]; exact norm_uExpLp_sq_le hW hζ)
      ((norm_vExpStarLp_sq_le hVR hζ).trans hVR_le)
  have hp4 : ((2 * I * ζ)⁻¹ • rk1 u (vR - v)).nuclearENorm ≤
      ENNReal.ofReal (Real.sqrt (IW * IV) / (2 * ζ.im)) := by
    rw [mul_comm IW IV]; exact nuc_rk1_le hζ hI0 hIW0 (norm_uExpLp_sq_le hV hζ)
      (by rw [hv, norm_neg]; exact norm_vExpStarLp_sq_le hW hζ)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (by
    rw [hdiff]; refine (nuclearENorm_add_le _ _).trans ((add_le_add (nuclearENorm_add_le _ _)
      (nuclearENorm_add_le _ _)).trans ((add_le_add (add_le_add hp1 hp2) (add_le_add hp3 hp4)
      ).trans_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    : (bsOp VR ζ - bsOp V ζ).nuclearENorm ≤
      ENNReal.ofReal (3 * Real.sqrt (IW * IV) / ζ.im))).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
end Papers.arxiv_2301_11388
