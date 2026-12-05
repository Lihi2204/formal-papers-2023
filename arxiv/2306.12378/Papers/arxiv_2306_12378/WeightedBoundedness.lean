module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trinh Tuan, "Boundedness in $L_p$ spaces
   for the Hartley-Fourier convolutions operator and their applications", arXiv:2306.12378,
   https://arxiv.org/abs/2306.12378, DOI: https://doi.org/10.1007/s10958-023-06422-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12378.Defs
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Weighted $L_p$ Boundedness for Hartley and Hartley–Fourier Convolutions

Subsection 3.3 of Trinh Tuan, *"Boundedness in $L_p$ spaces for the Hartley-Fourier convolutions
operator and their applications"*, `arXiv:2306.12378v2`, formalized under standard Lean axioms:
the positive symmetric kernel `hartleyAbsWeightConv`, repaired Saitoh-type and one-weight $L_p$
inequalities for `hartleyConv` and `hartleyFourierConv`, and counterexamples. -/
public section
namespace Papers.arxiv_2306_12378
open MeasureTheory Filter Set
open scoped Topology Convolution ENNReal
/-! ### 1. Positive Symmetric Weight Kernel `hartleyAbsWeightConv` -/
/-- Positive symmetric four-shift weight convolution kernel on $\mathbb{R}$. -/
noncomputable def hartleyAbsWeightConv (ρ₁ ρ₂ : ℝ → ℝ) (x : ℝ) : ℝ := (1 / (2 * √(2 * Real.pi))) *
  ∫ y : ℝ, ρ₁ y * (ρ₂ (x + y) + ρ₂ (x - y) + ρ₂ (-x + y) + ρ₂ (-x - y))
/-- Unapplied unfolding equation for `hartleyAbsWeightConv`. -/
theorem hartleyAbsWeightConv_def (ρ₁ ρ₂ : ℝ → ℝ) : hartleyAbsWeightConv ρ₁ ρ₂ = fun x ↦ (1 / (2 *
    √(2 * Real.pi))) * ∫ y : ℝ, ρ₁ y * (ρ₂ (x + y) + ρ₂ (x - y) + ρ₂ (-x + y) + ρ₂ (-x - y)) :=
  by rfl
/-- Pointwise evaluation of `hartleyAbsWeightConv`. -/
@[simp, grind =] theorem hartleyAbsWeightConv_apply (ρ₁ ρ₂ : ℝ → ℝ) (x : ℝ) :
    hartleyAbsWeightConv ρ₁ ρ₂ x = (1 / (2 * √(2 * Real.pi))) * ∫ y : ℝ, ρ₁ y *
      (ρ₂ (x + y) + ρ₂ (x - y) + ρ₂ (-x + y) + ρ₂ (-x - y)) := by rfl
private noncomputable abbrev cN : ℝ := 1 / (2 * √(2 * Real.pi))
private def sh : Bool × Bool → ℝ → ℝ → ℝ
  | (true, true), x, y => x + y | (true, false), x, y => x - y
  | (false, true), x, y => -x + y | (false, false), x, y => -x - y
private abbrev k4 (b : ℝ → ℝ) (x y : ℝ) : ℝ := b (x + y) + b (x - y) + b (-x + y) + b (-x - y)
private theorem sum_bool2 {M : Type*} [AddCommMonoid M] (f : Bool × Bool → M) : (∑ i, f i) =
    f (true, true) + f (true, false) + f (false, true) + f (false, false) := by
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, add_assoc]
private theorem integral_bool2 {a b : ℝ → ℝ} {x : ℝ} (h : ∀ i, Integrable (fun y ↦ a y *
    b (sh i x y)) volume) : (∫ y, a y * k4 b x y) = ∑ i, ∫ y, a y * b (sh i x y) := by
  have hi12 := (h (true, true)).add (h (true, false))
  rw [show (fun y ↦ a y * k4 b x y) = fun y ↦ a y * b (sh (true, true) x y) + a y * b
    (sh (true, false) x y) + a y * b (sh (false, true) x y) + a y * b (sh (false, false) x y) by
      ext y; dsimp [k4, sh]; ring,
    integral_add (f := fun y ↦ a y * b (sh (true, true) x y) + a y * b (sh (true, false) x y) +
      a y * b (sh (false, true) x y)) (hi12.add (h _)) (h _),
    integral_add (f := fun y ↦ a y * b (sh (true, true) x y) + a y * b (sh (true, false) x y))
      hi12 (h _), integral_add (h _) (h _), sum_bool2]
private theorem int_pos {g : ℝ → ℝ} (hp : ∀ y, 0 < g y) (hi : Integrable g volume) : 0 < ∫ y : ℝ,
    g y := (integral_pos_iff_support_of_nonneg_ae (.of_forall fun y ↦ (hp y).le) hi).mpr (by
  rw [show Function.support g = Set.univ from Set.eq_univ_iff_forall.mpr fun y ↦ (hp y).ne']
  simp)
/-- Strict positivity of `hartleyAbsWeightConv` for positive weights with integrable slice. -/
theorem hartleyAbsWeightConv_pos {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁_pos : ∀ y, 0 < ρ₁ y)
    (hρ₂_pos : ∀ z, 0 < ρ₂ z) {x : ℝ} (hint : Integrable (fun y ↦ ρ₁ y * (ρ₂ (x + y) +
      ρ₂ (x - y) + ρ₂ (-x + y) + ρ₂ (-x - y))) volume) : 0 < hartleyAbsWeightConv ρ₁ ρ₂ x :=
  mul_pos (by positivity) (int_pos (fun y ↦ mul_pos (hρ₁_pos y)
    (by linarith [hρ₂_pos (x + y), hρ₂_pos (x - y), hρ₂_pos (-x + y), hρ₂_pos (-x - y)])) hint)
private theorem aem_sh {α : Type*} [MeasurableSpace α] {w : ℝ → α} (hw : AEMeasurable w volume)
    (i : Bool × Bool) (x : ℝ) : AEMeasurable (fun y ↦ w (sh i x y)) volume :=
  hw.comp_quasiMeasurePreserving <| match i with
  | (true, true) => (measurePreserving_add_left volume x).quasiMeasurePreserving
  | (true, false) => (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  | (false, true) => (measurePreserving_add_left volume (-x)).quasiMeasurePreserving
  | (false, false) => (Measure.measurePreserving_sub_left volume (-x)).quasiMeasurePreserving
private theorem int_sh {ρ₁ ρ₂ : ℝ → ℝ} (hm₁ : AEMeasurable ρ₁ volume) (hm₂ : AEMeasurable ρ₂
    volume) (h1 : ∀ y, 0 < ρ₁ y) (h2 : ∀ z, 0 < ρ₂ z) {x : ℝ} (hint : Integrable (fun y ↦ ρ₁ y *
    k4 ρ₂ x y) volume) (i : Bool × Bool) : Integrable (fun y ↦ ρ₁ y * ρ₂ (sh i x y)) volume :=
  hint.mono' (hm₁.mul (aem_sh hm₂ i x)).aestronglyMeasurable (.of_forall fun y ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (h1 y).le (h2 _).le)]
    refine mul_le_mul_of_nonneg_left ?_ (h1 y).le; rcases i with ⟨_ | _, _ | _⟩ <;> dsimp [sh] <;>
      linarith [h2 (x + y), h2 (x - y), h2 (-x + y), h2 (-x - y)])
/-- Symmetry of the four-shift weight kernel in $(\rho_1, \rho_2)$. -/
theorem hartleyAbsWeightConv_comm {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁_meas : AEMeasurable ρ₁ volume)
    (hρ₂_meas : AEMeasurable ρ₂ volume) (hρ₁_pos : ∀ y, 0 < ρ₁ y) (hρ₂_pos : ∀ z, 0 < ρ₂ z)
    {x : ℝ} (hint : Integrable (fun y ↦ ρ₁ y * (ρ₂ (x + y) + ρ₂ (x - y) + ρ₂ (-x + y) +
      ρ₂ (-x - y))) volume) : Integrable (fun y ↦ ρ₂ y * (ρ₁ (x + y) + ρ₁ (x - y) + ρ₁ (-x + y) +
      ρ₁ (-x - y))) volume ∧ hartleyAbsWeightConv ρ₂ ρ₁ x = hartleyAbsWeightConv ρ₁ ρ₂ x := by
  have h := int_sh hρ₁_meas hρ₂_meas hρ₁_pos hρ₂_pos hint
  have swA c (hu : Integrable (fun u ↦ ρ₁ u * ρ₂ (c + u)) volume) : Integrable (fun y ↦ ρ₂ y *
      ρ₁ (-c + y)) volume ∧ (∫ y, ρ₂ y * ρ₁ (-c + y)) = ∫ u, ρ₁ u * ρ₂ (c + u) :=
    ⟨(hu.comp_add_left (-c)).congr (.of_forall fun y ↦ by dsimp; rw [show c + (-c + y) = y by
      ring, mul_comm]), (integral_add_left_eq_self (fun y ↦ ρ₂ y * ρ₁ (-c + y)) c).symm.trans
      (integral_congr_ae (.of_forall fun u ↦ by dsimp; rw [show -c + (c + u) = u by ring,
        mul_comm]))⟩
  have swS c (hu : Integrable (fun u ↦ ρ₁ u * ρ₂ (c - u)) volume) : Integrable (fun y ↦ ρ₂ y *
      ρ₁ (c - y)) volume ∧ (∫ y, ρ₂ y * ρ₁ (c - y)) = ∫ u, ρ₁ u * ρ₂ (c - u) :=
    ⟨(hu.comp_sub_left c).congr (.of_forall fun y ↦ by dsimp; rw [show c - (c - y) = y by ring,
      mul_comm]), (integral_sub_left_eq_self (fun y ↦ ρ₂ y * ρ₁ (c - y)) volume c).symm.trans
      (integral_congr_ae (.of_forall fun u ↦ by dsimp; rw [show c - (c - u) = u by ring,
        mul_comm]))⟩
  obtain ⟨g3, e3⟩ := swA x (h (true, true)); obtain ⟨g2, e2⟩ := swS x (h (true, false))
  obtain ⟨g1, e1⟩ := swA (-x) (h (false, true)); obtain ⟨g4, e4⟩ := swS (-x) (h (false, false))
  simp only [neg_neg] at g1 e1; have hg : ∀ i, Integrable (fun y ↦ ρ₂ y * ρ₁ (sh i x y)) volume
    | (true, true) => g1 | (true, false) => g2 | (false, true) => g3 | (false, false) => g4
  refine ⟨(((g1.add g2).add g3).add g4).congr (.of_forall fun y ↦ by dsimp [sh]; ring), ?_⟩
  rw [hartleyAbsWeightConv_apply, hartleyAbsWeightConv_apply, integral_bool2 hg,
    integral_bool2 h, sum_bool2, sum_bool2]; dsimp [sh]; rw [e1, e2, e3, e4]; ring
/-! ### 2. Saitoh-Type Weighted $L_p$ Inequalities (Repaired) -/
private noncomputable def shiftOp (c : Bool × Bool → ℂ) (φ ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  cN * ∫ y : ℝ, φ y * ∑ i, c i * ψ (sh i x y)
private def cH_R : Bool × Bool → ℝ | (_, true) => 1 | (true, false) => 1 | _ => -1
private def cHF : Bool × Bool → ℂ | (true, _) => 1 | (false, true) => -Complex.I | _ => Complex.I
private theorem norm_c_le (b : Bool) : ∀ i, ‖(if b then (fun j ↦ (cH_R j : ℂ)) else cHF) i‖ ≤ 1 :=
  by cases b <;> rintro ⟨_ | _, _ | _⟩ <;> simp [cH_R, cHF]
private theorem hConv_eq (f g : ℝ → ℂ) : hartleyConv f g = shiftOp (fun i ↦ (cH_R i : ℂ)) f g :=
  funext fun x ↦ by
    rw [hartleyConv_apply, show (1 / (2 * √(2 * Real.pi)) : ℂ) = (cN : ℂ) by push_cast; rfl]
    exact congrArg _ (integral_congr_ae (.of_forall fun _ ↦ by
      dsimp [cH_R, sh]; rw [sum_bool2]; push_cast; ring))
private theorem hfConv_eq (f g : ℝ → ℂ) : hartleyFourierConv f g = shiftOp cHF g f := funext
  fun x ↦ by rw [hartleyFourierConv_apply, show (1 / (2 * √(2 * Real.pi)) : ℂ) = (cN : ℂ) by
    push_cast; rfl]; exact congrArg _ (integral_congr_ae (.of_forall fun _ ↦ by
      dsimp [cHF, sh]; rw [sum_bool2]; ring))
private theorem four_div_const : 4 / (2 * √(2 * Real.pi)) = √(2 / Real.pi) := by
  rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two, div_eq_div_iff (by positivity)
    (by positivity), show (4 : ℝ) * √Real.pi = 2 * √Real.pi * (√2 * √2) by
      rw [Real.mul_self_sqrt zero_le_two]; ring]; ring
private theorem aesm_shiftOp (c : Bool × Bool → ℂ) {φ ψ : ℝ → ℂ} (hφ : AEStronglyMeasurable φ
    volume) (hψ : AEStronglyMeasurable ψ volume) : AEStronglyMeasurable (shiftOp c φ ψ)
    volume := by
  have hmp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure ℝ))).quasiMeasurePreserving
  have hsub {w : ℝ → ℂ} (hw : AEStronglyMeasurable w volume) := by
    simpa [ContinuousLinearMap.mul_apply'] using hφ.convolution_integrand (.mul ℂ ℂ) hw
  have hneg := hψ.comp_quasiMeasurePreserving
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hi : ∀ i, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ p.2 * (c i * ψ (sh i p.1 p.2)))
      (volume.prod volume)
    | (true, true) => ((hsub (hneg.const_mul _)).comp_quasiMeasurePreserving hmp).congr
        (.of_forall fun p ↦ congrArg (fun z ↦ φ p.2 * (c (true, true) * ψ z))
          (by dsimp [sh]; ring))
    | (true, false) => hsub (hψ.const_mul _)
    | (false, true) => (hsub (hneg.const_mul _)).congr (.of_forall fun p ↦ congrArg (fun z ↦
        φ p.2 * (c (false, true) * ψ z)) (by dsimp [sh]; ring))
    | (false, false) => (hsub (hψ.const_mul _)).comp_quasiMeasurePreserving hmp
  exact (((((hi _).add (hi _)).add (hi _)).add (hi _)).congr (.of_forall fun p ↦ by dsimp; rw
    [sum_bool2, mul_add, mul_add, mul_add]) : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ p.2 * ∑ i,
    c i * ψ (sh i p.1 p.2)) (volume.prod volume)).integral_prod_right'.const_mul _
private theorem lintegral_sum_bool2 {f : Bool × Bool → ℝ → ℝ≥0∞} (h : ∀ i, AEMeasurable (f i)
    volume) : (∫⁻ x, ∑ i, f i x) = ∑ i, ∫⁻ x, f i x := by
  simp only [sum_bool2]; have h12 := (h (true, true)).add (h (true, false))
  rw [lintegral_add_left' (f := fun x ↦ f (true, true) x + f (true, false) x + f (false, true) x)
    (h12.add (h _)), lintegral_add_left' (f := fun x ↦ f (true, true) x + f (true, false) x) h12,
    lintegral_add_left' (h _)]
private theorem shiftOp_ofReal (c : Bool × Bool → ℝ) (φ ψ : ℝ → ℝ) (x : ℝ) :
    shiftOp (fun i ↦ (c i : ℂ)) (fun y ↦ (φ y : ℂ)) (fun y ↦ (ψ y : ℂ)) x =
      ((cN * ∫ y : ℝ, φ y * ∑ i, c i * ψ (sh i x y) : ℝ) : ℂ) := by
  dsimp [shiftOp]; push_cast; rw [show (fun y ↦ (φ y : ℂ) * ∑ i, (c i : ℂ) * (ψ (sh i x y) : ℂ))
    = fun y ↦ Complex.ofRealLI (φ y * ∑ i, c i * ψ (sh i x y)) by ext y; simp
      [Complex.ofRealLI_apply], Complex.ofRealLI.integral_comp_comm, Complex.ofRealLI_apply]
private theorem aesm_ofReal {f : ℝ → ℝ} (hf : AEMeasurable f volume) :
    AEStronglyMeasurable (fun x ↦ (f x : ℂ)) volume :=
  Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
private theorem saitoh_shiftOp_le {p : ℝ} (hp : 1 < p) {ρ₁ ρ₂ : ℝ → ℝ} (hm₁ : AEMeasurable ρ₁
    volume) (hm₂ : AEMeasurable ρ₂ volume) (h1 : ∀ x, 0 < ρ₁ x) (h2 : ∀ x, 0 < ρ₂ x)
    (hint : ∀ x, Integrable (fun y ↦ ρ₁ y * k4 ρ₂ x y) volume) {F₁ F₂ : ℝ → ℂ} (hF₁ : MemLp F₁
    (ENNReal.ofReal p) (weightedMeasure ρ₁)) (hF₂ : MemLp F₂ (ENNReal.ofReal p) (weightedMeasure
    ρ₂)) (c : Bool × Bool → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    let S x := shiftOp c (fun y ↦ F₁ y * ρ₁ y) (fun y ↦ F₂ y * ρ₂ y) x *
      ((hartleyAbsWeightConv ρ₁ ρ₂ x) ^ (1 / p - 1) : ℝ)
    MemLp S (ENNReal.ofReal p) volume ∧ lpNorm p S ≤ (√(2 / Real.pi)) ^ (1 / p) *
      weightedLpNorm p ρ₁ F₁ * weightedLpNorm p ρ₂ F₂ := by
  have hp0 := zero_lt_one.trans hp; let q := p / (p - 1)
  have hconj : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq0 := zero_lt_one.trans (Real.holderConjugate_iff.mp hconj.symm).1
  have hpq : 1 / p + 1 / q = 1 := by simpa only [one_div] using hconj.inv_add_inv_eq_one
  have hac {w : ℝ → ℝ} (hwm : AEMeasurable w volume) (hwp : ∀ y, 0 < w y) {F : ℝ → ℂ} (hF : MemLp
      F (ENNReal.ofReal p) (weightedMeasure w)) := (weightedMeasure_def w ▸
    hF.aestronglyMeasurable).mono_ac (withDensity_absolutelyContinuous' hwm.ennreal_ofReal
      (.of_forall fun y ↦ (ENNReal.ofReal_pos.mpr (hwp y)).ne'))
  have hF₁m := hac hm₁ h1 hF₁; have hF₂m := hac hm₂ h2 hF₂
  have hWm : AEMeasurable (hartleyAbsWeightConv ρ₁ ρ₂) volume :=
    (Complex.continuous_re.comp_aestronglyMeasurable (aesm_shiftOp (fun _ ↦ 1) (aesm_ofReal hm₁)
      (aesm_ofReal hm₂))).aemeasurable.congr (.of_forall fun x ↦ by
        have h := shiftOp_ofReal (fun _ ↦ 1) ρ₁ ρ₂ x
        simp only [Complex.ofReal_one, one_mul, sum_bool2, sh] at h
        dsimp only; rw [hartleyAbsWeightConv_apply, h, Complex.ofReal_re])
  have hc₀ : 0 < cN := by positivity
  let u y := ‖F₁ y‖ₑ ^ p * ENNReal.ofReal (ρ₁ y); let v z := ‖F₂ z‖ₑ ^ p * ENNReal.ofReal (ρ₂ z)
  have hu := (hF₁m.eNorm.pow_const p).mul hm₁.ennreal_ofReal
  have hv := (hF₂m.eNorm.pow_const p).mul hm₂.ennreal_ofReal
  let H x := shiftOp c (fun y ↦ F₁ y * ρ₁ y) (fun y ↦ F₂ y * ρ₂ y) x *
    ((hartleyAbsWeightConv ρ₁ ρ₂ x) ^ (1 / p - 1) : ℝ)
  have hHm : AEStronglyMeasurable H volume := (aesm_shiftOp c (hF₁m.mul (aesm_ofReal hm₁))
    (hF₂m.mul (aesm_ofReal hm₂))).mul (aesm_ofReal (hWm.pow_const _))
  let vb (b : Bool) (z : ℝ) := if b then v (-z) else v z
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  have hvb : ∀ b : Bool, AEMeasurable (vb b) volume ∧ (∫⁻ z, vb b z) = ∫⁻ z, v z
    | false => ⟨hv, rfl⟩ | true => ⟨hv.comp_quasiMeasurePreserving hmp, lintegral_neg_eq_self v⟩
  have hterm i : AEMeasurable (fun x ↦ ∫⁻ y, u y * v (sh i x y)) volume ∧ (∫⁻ x, ∫⁻ y, u y *
      v (sh i x y)) ≤ (∫⁻ y, u y) * ∫⁻ z, v z := by
    have hm := aemeasurable_lconvolution hu (hvb i.2).1
    have hi := eLpNorm_lconvolution_le (p := 1) (q := 1) (r := 1) le_rfl le_rfl (by simp) hu
      (hvb i.2).1
    simp only [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable, eLpNorm_one_eq_lintegral_eNorm
      (hvb i.2).1.aestronglyMeasurable, eNorm_eq_self, (hvb i.2).2] at hi
    rw [show (fun x ↦ ∫⁻ y, u y * v (sh i x y)) = fun x ↦ (u ⋆ₗ[volume] vb i.2) (if i.1 == i.2
      then -x else x) from funext fun x ↦ lintegral_congr fun y ↦ congrArg (u y * ·) (by
        rcases i with ⟨_ | _, _ | _⟩ <;> dsimp [sh, vb] <;> ring_nf)]
    rcases eq_or_ne i.1 i.2 with h | h <;> simp only [beq_iff_eq, h, ↓reduceIte]
    · exact ⟨hm.comp_quasiMeasurePreserving hmp, (lintegral_neg_eq_self _).trans_le hi⟩
    · exact ⟨hm, hi⟩
  have hweq {F : ℝ → ℂ} {ρ : ℝ → ℝ} (hρm : AEMeasurable ρ volume) (hF : MemLp F (ENNReal.ofReal p)
      (weightedMeasure ρ)) : (∫⁻ y, ‖F y‖ₑ ^ p * ENNReal.ofReal (ρ y)) = eLpNorm F
      (ENNReal.ofReal p) (weightedMeasure ρ) ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hF.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, weightedMeasure_def,
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume hρm.ennreal_ofReal (.of_forall
      fun _ ↦ ENNReal.ofReal_lt_top)]; exact lintegral_congr fun _ ↦ mul_comm _ _
  have hpt x : ‖H x‖ₑ ^ p ≤ ENNReal.ofReal cN * ∑ i, ∫⁻ y, u y * v (sh i x y) := by
    let T := ∫ y : ℝ, ρ₁ y * k4 ρ₂ x y; have hkp y : 0 < ρ₁ y * k4 ρ₂ x y :=
      mul_pos (h1 y) (by linarith [h2 (x + y), h2 (x - y), h2 (-x + y), h2 (-x - y)])
    have hT := int_pos hkp (hint x); have hfac (a : ℂ) {r : ℝ} (hr : 0 < r) : ‖a * (r : ℂ)‖ₑ =
        (‖a‖ₑ ^ p * ENNReal.ofReal r) ^ (1 / p) * ENNReal.ofReal r ^ (1 / q) := by
      rw [eNorm_mul, ← ofReal_norm (r : ℂ), Complex.norm_real, Real.norm_of_nonneg hr.le,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel
        hp0.ne', ENNReal.rpow_one, mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr
        hr).ne' ENNReal.ofReal_ne_top, hpq, ENNReal.rpow_one]
    have hJ : (∑ i : Bool × Bool, ∫⁻ y, ENNReal.ofReal (ρ₁ y * ρ₂ (sh i x y))) = ENNReal.ofReal T
        := by rw [← lintegral_sum_bool2 fun i ↦ (hm₁.fun_mul (aem_sh hm₂ i x)).ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal (hint x) (.of_forall fun y ↦ (hkp y).le)]; exact
      lintegral_congr fun y ↦ by rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (h1 y).le
        (h2 _).le, ← Finset.mul_sum, sum_bool2]; rfl
    have hA : (∑ i, ∫⁻ y, ‖F₁ y * ρ₁ y‖ₑ * ‖F₂ (sh i x y) * ρ₂ (sh i x y)‖ₑ) ≤ (∑ i, ∫⁻ y,
        u y * v (sh i x y)) ^ (1 / p) * ENNReal.ofReal T ^ (1 / q) := by
      have hh := ENNReal.inner_le_Lp_mul_Lq Finset.univ (f := fun i ↦ (∫⁻ y, u y * v (sh i x y)) ^
        (1 / p)) (g := fun i ↦ (∫⁻ y, ENNReal.ofReal (ρ₁ y * ρ₂ (sh i x y))) ^ (1 / q)) hconj
      have hs i := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj ((hu.mul (aem_sh hv i
        x)).pow_const (1 / p)) ((hm₁.mul (aem_sh hm₂ i x)).ennreal_ofReal.pow_const (1 / q))
      simp only [Pi.mul_apply, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hh hs; rw [hJ] at hh
      refine (Finset.sum_le_sum fun i _ ↦ (lintegral_congr fun y ↦ ?_).trans_le (hs i)).trans hh
      change _ = (u y * v (sh i x y)) ^ (1 / p) * ENNReal.ofReal (ρ₁ y * ρ₂ (sh i x y)) ^ (1 / q)
      dsimp [u, v]; rw [hfac (F₁ y) (h1 y), hfac (F₂ _) (h2 _), ENNReal.mul_rpow_of_nonneg
        (‖F₁ y‖ₑ ^ p * ENNReal.ofReal (ρ₁ y)) _ (by positivity), ENNReal.ofReal_mul (h1 y).le,
        ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal (ρ₁ y)) _ (by positivity)]; ring
    have hsh : ‖shiftOp c (fun y ↦ F₁ y * ρ₁ y) (fun y ↦ F₂ y * ρ₂ y) x‖ₑ ≤ ENNReal.ofReal cN *
        ∑ i, ∫⁻ y, ‖F₁ y * ρ₁ y‖ₑ * ‖F₂ (sh i x y) * ρ₂ (sh i x y)‖ₑ := by
      dsimp [shiftOp]; rw [eNorm_mul, show ‖(cN : ℂ)‖ₑ = ENNReal.ofReal cN by rw [← ofReal_norm,
        Complex.norm_real, Real.norm_of_nonneg hc₀.le]]
      gcongr; refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun y ↦
        ?_).trans_eq (lintegral_sum_bool2 fun i ↦ (hF₁m.mul (aesm_ofReal hm₁)).eNorm.mul
          (aem_sh (hF₂m.mul (aesm_ofReal hm₂)).eNorm i x)))
      rw [eNorm_mul]; refine (mul_le_mul_of_nonneg_left ((eNorm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)) zero_le).trans_eq (Finset.mul_sum _ _ _)
      rw [eNorm_mul, ← ofReal_norm (c i)]; exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr
        (hc i))
    have hcan : ENNReal.ofReal cN * ENNReal.ofReal T ^ (1 / q) * ENNReal.ofReal ((cN * T) ^
        (1 / p - 1)) = ENNReal.ofReal (cN ^ (1 / p)) := by
      rw [ENNReal.ofReal_rpow_of_pos hT, ← ENNReal.ofReal_mul hc₀.le, ← ENNReal.ofReal_mul
        (by positivity), Real.mul_rpow hc₀.le hT.le, show cN * T ^ (1 / q) * (cN ^ (1 / p - 1) *
        T ^ (1 / p - 1)) = cN * cN ^ (1 / p - 1) * (T ^ (1 / q) * T ^ (1 / p - 1)) by ring,
        ← Real.rpow_one_add' hc₀.le (by rw [add_sub_cancel]; exact (one_div_pos.mpr hp0).ne'),
        ← Real.rpow_add hT, add_sub_cancel, show 1 / q + (1 / p - 1) = 0 by linarith,
        Real.rpow_zero, mul_one]
    have hHle : ‖H x‖ₑ ≤ ENNReal.ofReal (cN ^ (1 / p)) * (∑ i, ∫⁻ y, u y * v (sh i x y)) ^ (1 / p)
        := by
      dsimp [H]; rw [eNorm_mul, show ‖((hartleyAbsWeightConv ρ₁ ρ₂ x ^ (1 / p - 1) : ℝ) : ℂ)‖ₑ =
        ENNReal.ofReal ((cN * T) ^ (1 / p - 1)) by rw [← ofReal_norm, Complex.norm_real,
          hartleyAbsWeightConv_apply, Real.norm_of_nonneg (by positivity)]]
      exact (mul_le_mul_of_nonneg_right (hsh.trans (mul_le_mul_of_nonneg_left hA zero_le))
        zero_le).trans_eq (by rw [← hcan]; ring)
    refine (ENNReal.rpow_le_rpow hHle hp0.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_pos
      (Real.rpow_pos_of_pos hc₀ _), ← Real.rpow_mul hc₀.le, one_div_mul_cancel hp0.ne',
      Real.rpow_one, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hsh_sum : (∫⁻ x, ∑ i, ∫⁻ y, u y * v (sh i x y)) ≤ 4 * ((∫⁻ y, u y) * ∫⁻ z, v z) := by
    rw [lintegral_sum_bool2 fun i ↦ (hterm i).1]
    exact (Finset.sum_le_sum fun i _ ↦ (hterm i).2).trans_eq (by rw [sum_bool2]; ring)
  have heLp : eLpNorm H (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ((√(2 / Real.pi)) ^ (1 / p)) *
      eLpNorm F₁ (ENNReal.ofReal p) (weightedMeasure ρ₁) *
      eLpNorm F₂ (ENNReal.ofReal p) (weightedMeasure ρ₂) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hHm, ENNReal.toReal_ofReal hp0.le]
    refine (ENNReal.rpow_le_rpow ((lintegral_mono hpt).trans ((lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top).trans_le ((mul_le_mul_of_nonneg_left hsh_sum zero_le).trans_eq (by
      rw [hweq hm₁ hF₁, hweq hm₂ hF₂, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← mul_assoc
        (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), show cN * 4 = 4 / (2 * √(2 *
        Real.pi)) by ring, four_div_const, ← mul_assoc])))) (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _
      (by positivity), ← ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one]
  have hlt := ENNReal.mul_lt_top (ENNReal.mul_lt_top (a := ENNReal.ofReal ((√(2 / Real.pi)) ^
    (1 / p))) ENNReal.ofReal_lt_top hF₁.eLpNorm_lt_top) hF₂.eLpNorm_lt_top
  refine ⟨heLp.trans_lt hlt, ?_⟩; rw [lpNorm_apply, weightedLpNorm_apply, weightedLpNorm_apply]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (√(2 / Real.pi)) ^
    (1 / p))] using ENNReal.toReal_mono hlt.ne heLp
section Saitoh
variable {p : ℝ} (hp : 1 < p) {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁_meas : AEMeasurable ρ₁ volume)
  (hρ₂_meas : AEMeasurable ρ₂ volume) (hρ₁_pos : ∀ x, 0 < ρ₁ x) (hρ₂_pos : ∀ x, 0 < ρ₂ x)
  (hρ_int : ∀ x, Integrable (fun y ↦ ρ₁ y * (ρ₂ (x + y) + ρ₂ (x - y) + ρ₂ (-x + y) +
    ρ₂ (-x - y))) volume) {F₁ F₂ : ℝ → ℂ} (hF₁ : MemLp F₁ (ENNReal.ofReal p) (weightedMeasure ρ₁))
  (hF₂ : MemLp F₂ (ENNReal.ofReal p) (weightedMeasure ρ₂))
include hp hρ₁_meas hρ₂_meas hρ₁_pos hρ₂_pos hρ_int hF₁ hF₂
private noncomputable def hcOp (sw : Bool) (φ ψ : ℝ → ℂ) : ℝ → ℂ :=
  if sw then hartleyFourierConv φ ψ else hartleyConv φ ψ
private theorem saitoh_both (sw : Bool) : MemLp (fun x ↦ hcOp sw (fun y ↦ F₁ y * ρ₁ y)
      (fun y ↦ F₂ y * ρ₂ y) x * ((hartleyAbsWeightConv ρ₁ ρ₂ x) ^ (1 / p - 1) : ℝ))
    (ENNReal.ofReal p) volume ∧ lpNorm p (fun x ↦ hcOp sw (fun y ↦ F₁ y * ρ₁ y)
      (fun y ↦ F₂ y * ρ₂ y) x * ((hartleyAbsWeightConv ρ₁ ρ₂ x) ^ (1 / p - 1) : ℝ)) ≤
    (√(2 / Real.pi)) ^ (1 / p) * weightedLpNorm p ρ₁ F₁ * weightedLpNorm p ρ₂ F₂ := by
  cases sw
  · simpa only [hcOp, Bool.false_eq_true, ↓reduceIte, ← hConv_eq] using saitoh_shiftOp_le hp
      hρ₁_meas hρ₂_meas hρ₁_pos hρ₂_pos hρ_int hF₁ hF₂ (fun i ↦ (cH_R i : ℂ)) (norm_c_le true)
  · have hc := fun x ↦ hartleyAbsWeightConv_comm hρ₁_meas hρ₂_meas hρ₁_pos hρ₂_pos (hρ_int x)
    obtain ⟨hm, hle⟩ := saitoh_shiftOp_le hp hρ₂_meas hρ₁_meas hρ₂_pos hρ₁_pos (fun x ↦ (hc x).1)
      hF₂ hF₁ cHF (norm_c_le false)
    have hae : ∀ᶠ x in ae volume, shiftOp cHF (fun y ↦ F₂ y * ρ₂ y) (fun y ↦ F₁ y * ρ₁ y) x *
        ((hartleyAbsWeightConv ρ₂ ρ₁ x) ^ (1 / p - 1) : ℝ) = hartleyFourierConv (fun y ↦
        F₁ y * ρ₁ y) (fun y ↦ F₂ y * ρ₂ y) x * ((hartleyAbsWeightConv ρ₁ ρ₂ x) ^ (1 / p - 1) : ℝ)
        := .of_forall fun x ↦ by rw [hfConv_eq, (hc x).2]
    simpa only [hcOp, ↓reduceIte] using ⟨hm.ae_eq hae, (lpNorm_congr_ae p hae).symm.trans_le
      (by linarith)⟩
/-- Weighted $L_p$ membership for the Saitoh-type Hartley convolution operator. -/
theorem memLp_saitoh_hartleyConv_absWeight : MemLp (fun x ↦ hartleyConv (fun y ↦ F₁ y * ρ₁ y)
    (fun y ↦ F₂ y * ρ₂ y) x * ((hartleyAbsWeightConv ρ₁ ρ₂ x) ^ (1 / p - 1) : ℝ))
    (ENNReal.ofReal p) volume := by simpa only [hcOp, Bool.false_eq_true, ↓reduceIte] using
  (saitoh_both hp hρ₁_meas hρ₂_meas hρ₁_pos hρ₂_pos hρ_int hF₁ hF₂ false).1
/-- Repaired Saitoh-type weighted $L_p$ inequality for `hartleyConv`. -/
theorem saitoh_hartleyConv_absWeight_le : lpNorm p (fun x ↦ hartleyConv (fun y ↦ F₁ y * ρ₁ y)
    (fun y ↦ F₂ y * ρ₂ y) x * ((hartleyAbsWeightConv ρ₁ ρ₂ x) ^ (1 / p - 1) : ℝ)) ≤
    (√(2 / Real.pi)) ^ (1 / p) * weightedLpNorm p ρ₁ F₁ * weightedLpNorm p ρ₂ F₂ := by
  simpa only [hcOp, Bool.false_eq_true, ↓reduceIte] using
    (saitoh_both hp hρ₁_meas hρ₂_meas hρ₁_pos hρ₂_pos hρ_int hF₁ hF₂ false).2
/-- Weighted $L_p$ membership for the Saitoh-type Hartley–Fourier convolution operator. -/
theorem memLp_saitoh_hartleyFourierConv_absWeight : MemLp (fun x ↦ hartleyFourierConv (fun y ↦
    F₁ y * ρ₁ y) (fun y ↦ F₂ y * ρ₂ y) x * ((hartleyAbsWeightConv ρ₁ ρ₂ x) ^ (1 / p - 1) : ℝ))
    (ENNReal.ofReal p) volume := by simpa only [hcOp, ↓reduceIte] using
  (saitoh_both hp hρ₁_meas hρ₂_meas hρ₁_pos hρ₂_pos hρ_int hF₁ hF₂ true).1
/-- Saitoh-type weighted $L_p$ inequality for `hartleyFourierConv`. -/
theorem saitoh_hartleyFourierConv_absWeight_le : lpNorm p (fun x ↦ hartleyFourierConv (fun y ↦
    F₁ y * ρ₁ y) (fun y ↦ F₂ y * ρ₂ y) x * ((hartleyAbsWeightConv ρ₁ ρ₂ x) ^ (1 / p - 1) : ℝ)) ≤
    (√(2 / Real.pi)) ^ (1 / p) * weightedLpNorm p ρ₁ F₁ * weightedLpNorm p ρ₂ F₂ := by
  simpa only [hcOp, ↓reduceIte] using
    (saitoh_both hp hρ₁_meas hρ₂_meas hρ₁_pos hρ₂_pos hρ_int hF₁ hF₂ true).2
end Saitoh
/-- Explicit $p = 2$ specialization of the Saitoh-type `hartleyConv` inequality. -/
theorem saitoh_hartleyConv_absWeight_l2_le {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁_meas : AEMeasurable ρ₁ volume)
    (hρ₂_meas : AEMeasurable ρ₂ volume) (hρ₁_pos : ∀ x, 0 < ρ₁ x) (hρ₂_pos : ∀ x, 0 < ρ₂ x)
    (hρ_int : ∀ x, Integrable (fun y ↦ ρ₁ y * (ρ₂ (x + y) + ρ₂ (x - y) + ρ₂ (-x + y) +
      ρ₂ (-x - y))) volume) {F₁ F₂ : ℝ → ℂ} (hF₁ : MemLp F₁ (ENNReal.ofReal 2)
      (weightedMeasure ρ₁)) (hF₂ : MemLp F₂ (ENNReal.ofReal 2) (weightedMeasure ρ₂)) :
    lpNorm 2 (fun x ↦ hartleyConv (fun y ↦ F₁ y * ρ₁ y) (fun y ↦ F₂ y * ρ₂ y) x *
      ((hartleyAbsWeightConv ρ₁ ρ₂ x) ^ (-(1 / 2 : ℝ)) : ℝ)) ≤ (√(2 / Real.pi)) ^ ((1 : ℝ) / 2)
    * weightedLpNorm 2 ρ₁ F₁ * weightedLpNorm 2 ρ₂ F₂ := by
  simpa only [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num] using
    saitoh_hartleyConv_absWeight_le one_lt_two hρ₁_meas hρ₂_meas hρ₁_pos hρ₂_pos hρ_int hF₁ hF₂
private theorem lpNorm_mul_const_ofReal (p : ℝ) {c : ℝ} (hc : 0 ≤ c) (H : ℝ → ℂ) : lpNorm p
    (fun x ↦ H x * (c : ℂ)) = c * lpNorm p H := by rw [lpNorm_apply, lpNorm_apply, show (fun x ↦
  H x * (c : ℂ)) = (c : ℂ) • H by ext x; simp [smul_eq_mul, mul_comm], eLpNorm_const_smul,
  ENNReal.toReal_mul, toReal_eNorm, Complex.norm_real, Real.norm_of_nonneg hc]
/-- Positive even-$\rho_2$ specialization of `hartleyConv` on real weights $(\rho_1, \rho_2)$. -/
theorem hartleyConv_even_right_eq_conv_and_pos {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁_meas : AEMeasurable ρ₁ volume)
    (hρ₂_meas : AEMeasurable ρ₂ volume) (hρ₁_pos : ∀ y, 0 < ρ₁ y) (hρ₂_pos : ∀ z, 0 < ρ₂ z)
    (hρ₂_even : ∀ z, ρ₂ (-z) = ρ₂ z) {x : ℝ} (hint : Integrable (fun y ↦ ρ₁ y * (ρ₂ (x + y) +
      ρ₂ (x - y) + ρ₂ (-x + y) + ρ₂ (-x - y))) volume) : hartleyConv (fun y ↦ (ρ₁ y : ℂ))
    (fun y ↦ (ρ₂ y : ℂ)) x = (((1 / √(2 * Real.pi)) * ∫ y : ℝ, ρ₁ y * ρ₂ (x - y) : ℝ) : ℂ) ∧
    0 < (1 / √(2 * Real.pi)) * ∫ y : ℝ, ρ₁ y * ρ₂ (x - y) := by
  refine ⟨?_, mul_pos (by positivity) (int_pos (fun y ↦ mul_pos (hρ₁_pos y) (hρ₂_pos _))
    (int_sh hρ₁_meas hρ₂_meas hρ₁_pos hρ₂_pos hint (true, false)))⟩
  rw [hConv_eq, shiftOp_ofReal]; congr 1
  rw [show (fun y : ℝ ↦ ρ₁ y * ∑ i : Bool × Bool, (cH_R i : ℝ) * ρ₂ (sh i x y)) = fun y ↦ 2 *
      (ρ₁ y * ρ₂ (x - y)) by ext y; rw [sum_bool2]; dsimp [cH_R, sh]; rw [show ρ₂ (-x + y) =
      ρ₂ (x - y) by rw [← hρ₂_even (x - y)]; congr 1; ring, show ρ₂ (-x - y) = ρ₂ (x + y) by
      rw [← hρ₂_even (x + y)]; congr 1; ring]; ring, integral_const_mul]; ring
/-- Even-weights identity relating `hartleyConv` to $\frac{1}{2}$ of `hartleyAbsWeightConv`. -/
theorem hartleyConv_of_even_weights {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁_meas : AEMeasurable ρ₁ volume)
    (hρ₂_meas : AEMeasurable ρ₂ volume) (hρ₁_pos : ∀ y, 0 < ρ₁ y) (hρ₂_pos : ∀ z, 0 < ρ₂ z)
    (hρ₁_even : ∀ y, ρ₁ (-y) = ρ₁ y) (hρ₂_even : ∀ z, ρ₂ (-z) = ρ₂ z) {x : ℝ} (hint : Integrable
      (fun y ↦ ρ₁ y * (ρ₂ (x + y) + ρ₂ (x - y) + ρ₂ (-x + y) + ρ₂ (-x - y))) volume) :
    hartleyConv (fun y ↦ (ρ₁ y : ℂ)) (fun y ↦ (ρ₂ y : ℂ)) x =
      (((1 / 2 : ℝ) * hartleyAbsWeightConv ρ₁ ρ₂ x : ℝ) : ℂ) := by
  rw [(hartleyConv_even_right_eq_conv_and_pos hρ₁_meas hρ₂_meas hρ₁_pos hρ₂_pos hρ₂_even hint).1,
    hartleyAbsWeightConv_apply]; congr 1
  have e1 := (integral_neg_eq_self (fun y ↦ ρ₁ y * ρ₂ (x + y)) volume).symm.trans
    (integral_congr_ae (.of_forall fun y ↦ by change ρ₁ (-y) * ρ₂ (x + -y) = _; rw [hρ₁_even y,
      ← sub_eq_add_neg]))
  have e3 : (∫ y, ρ₁ y * ρ₂ (-x + y)) = ∫ y, ρ₁ y * ρ₂ (x - y) := integral_congr_ae (.of_forall
    fun y ↦ by dsimp; rw [show -x + y = -(x - y) by ring, hρ₂_even])
  have e4 : (∫ y, ρ₁ y * ρ₂ (-x - y)) = ∫ y, ρ₁ y * ρ₂ (x - y) := (integral_congr_ae (.of_forall
    fun y ↦ by rw [show -x - y = -(x + y) by ring, hρ₂_even])).trans e1
  rw [integral_bool2 (int_sh hρ₁_meas hρ₂_meas hρ₁_pos hρ₂_pos hint), sum_bool2]; dsimp [sh]
  rw [e1, e3, e4]; ring
/-- Even-weights specialization of the Saitoh-type $L_p$ inequality for `hartleyConv`. -/
theorem saitoh_hartleyConv_even_weight_le {p : ℝ} (hp : 1 < p) {ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₁_meas : AEMeasurable ρ₁ volume) (hρ₂_meas : AEMeasurable ρ₂ volume)
    (hρ₁_pos : ∀ x, 0 < ρ₁ x) (hρ₂_pos : ∀ x, 0 < ρ₂ x) (hρ₁_even : ∀ x, ρ₁ (-x) = ρ₁ x)
    (hρ₂_even : ∀ x, ρ₂ (-x) = ρ₂ x) (hρ_int : ∀ x, Integrable (fun y ↦ ρ₁ y * (ρ₂ (x + y) +
      ρ₂ (x - y) + ρ₂ (-x + y) + ρ₂ (-x - y))) volume) {F₁ F₂ : ℝ → ℂ} (hF₁ : MemLp F₁
      (ENNReal.ofReal p) (weightedMeasure ρ₁)) (hF₂ : MemLp F₂ (ENNReal.ofReal p) (weightedMeasure
      ρ₂)) : lpNorm p (fun x ↦ hartleyConv (fun y ↦ F₁ y * ρ₁ y) (fun y ↦ F₂ y * ρ₂ y) x *
    (((hartleyConv (fun y ↦ (ρ₁ y : ℂ)) (fun y ↦ (ρ₂ y : ℂ)) x).re) ^ (1 / p - 1) : ℝ)) ≤ 2 ^ (1
    - 1 / p) * (√(2 / Real.pi)) ^ (1 / p) * weightedLpNorm p ρ₁ F₁ * weightedLpNorm p ρ₂ F₂ := by
  rw [show (fun x ↦ hartleyConv (fun y ↦ F₁ y * ρ₁ y) (fun y ↦ F₂ y * ρ₂ y) x *
      (((hartleyConv (fun y ↦ (ρ₁ y : ℂ)) (fun y ↦ (ρ₂ y : ℂ)) x).re) ^ (1 / p - 1) : ℝ)) =
      fun x ↦ (hartleyConv (fun y ↦ F₁ y * ρ₁ y) (fun y ↦ F₂ y * ρ₂ y) x *
        ((hartleyAbsWeightConv ρ₁ ρ₂ x) ^ (1 / p - 1) : ℝ)) * ((2 ^ (1 - 1 / p) : ℝ) : ℂ) by
    ext x; rw [hartleyConv_of_even_weights hρ₁_meas hρ₂_meas hρ₁_pos hρ₂_pos hρ₁_even hρ₂_even
        (hρ_int x), Complex.ofReal_re, Real.mul_rpow (by positivity) (hartleyAbsWeightConv_pos
        hρ₁_pos hρ₂_pos (hρ_int x)).le, show (1 / 2 : ℝ) ^ (1 / p - 1) = 2 ^ (1 - 1 / p) by
          rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; ring]
    push_cast; ring, lpNorm_mul_const_ofReal p (by positivity)]
  exact (mul_le_mul_of_nonneg_left (saitoh_hartleyConv_absWeight_le hp hρ₁_meas hρ₂_meas hρ₁_pos
    hρ₂_pos hρ_int hF₁ hF₂) (by positivity)).trans_eq (by ring)
/-! ### 3. Repaired One-Weight $L_p$ and $L_2$ Corollaries -/
section OneWeight
variable {p : ℝ} (hp : 1 < p) {ρ₁ : ℝ → ℝ} (hρ₁_pos : ∀ x, 0 < ρ₁ x) (hρ₁_int : Integrable ρ₁
  volume) {F₁ F₂ : ℝ → ℂ} (hF₁ : MemLp F₁ (ENNReal.ofReal p) (weightedMeasure ρ₁)) (hF₂ : MemLp F₂
  (ENNReal.ofReal p) volume)
include hp hρ₁_pos hρ₁_int hF₁ hF₂
private theorem weighted_shiftOp_both (sw : Bool) : MemLp (hcOp sw (fun x ↦ F₁ x * ρ₁ x) F₂)
    (ENNReal.ofReal p) volume ∧ lpNorm p (hcOp sw (fun x ↦ F₁ x * ρ₁ x) F₂) ≤ √(2 / Real.pi) *
    (∫ x, ρ₁ x) ^ (1 - 1 / p) * weightedLpNorm p ρ₁ F₁ * lpNorm p F₂ := by
  have hI := int_pos hρ₁_pos hρ₁_int; let d := (√(2 / Real.pi) * ∫ x, ρ₁ x) ^ (1 / p - 1)
  have hW : 0 < √(2 / Real.pi) * ∫ x, ρ₁ x := mul_pos (by positivity) hI
  have hd := Real.rpow_pos_of_pos hW (1 / p - 1)
  have hsl (x : ℝ) : Integrable (fun y ↦ ρ₁ y * ((1 : ℝ) + 1 + 1 + 1)) volume ∧
      hartleyAbsWeightConv ρ₁ (fun _ ↦ 1) x = √(2 / Real.pi) * ∫ y : ℝ, ρ₁ y :=
    ⟨(hρ₁_int.mul_const 4).congr (.of_forall fun _ ↦ by dsimp; ring), by rw
      [hartleyAbsWeightConv_apply, show (fun y ↦ ρ₁ y * ((1 : ℝ) + 1 + 1 + 1)) = fun y ↦ 4 * ρ₁ y
        by ext y; ring, integral_const_mul, ← mul_assoc, one_div_mul_eq_div, four_div_const]⟩
  have hboth : MemLp (fun x ↦ hcOp sw (fun x ↦ F₁ x * ρ₁ x) F₂ x * (d : ℂ)) (ENNReal.ofReal p)
      volume ∧ lpNorm p (fun x ↦ hcOp sw (fun x ↦ F₁ x * ρ₁ x) F₂ x * (d : ℂ)) ≤
      (√(2 / Real.pi)) ^ (1 / p) * weightedLpNorm p ρ₁ F₁ * lpNorm p F₂ := by
    have h := saitoh_both hp hρ₁_int.aemeasurable aemeasurable_const hρ₁_pos (fun _ ↦ zero_lt_one)
      (fun x ↦ (hsl x).1) hF₁ (weightedMeasure_one ▸ hF₂) sw
    simpa only [Complex.ofReal_one, mul_one, fun x ↦ (hsl x).2, weightedLpNorm_one_weight] using h
  refine ⟨(hboth.1.const_mul ((d⁻¹ : ℝ) : ℂ)).ae_eq (.of_forall fun x ↦ by
    rw [mul_left_comm, ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne', Complex.ofReal_one,
      mul_one]), ?_⟩
  have hdiv := mul_le_mul_of_nonneg_left (lpNorm_mul_const_ofReal p hd.le _ ▸ hboth.2)
    (inv_pos.mpr hd).le; rw [inv_mul_cancel_left₀ hd.ne'] at hdiv
  have hc : d⁻¹ * √(2 / Real.pi) ^ (1 / p) = √(2 / Real.pi) * (∫ x, ρ₁ x) ^ (1 - 1 / p) := by
    dsimp [d]; rw [← Real.rpow_neg hW.le, show -(1 / p - 1) = 1 - 1 / p by ring, Real.mul_rpow
      (by positivity) hI.le, mul_right_comm, ← Real.rpow_add (by positivity), show 1 - 1 / p +
      1 / p = 1 by ring, Real.rpow_one]
  exact hdiv.trans_eq (by rw [← mul_assoc, ← mul_assoc, hc])
/-- One-weight $L_p$ membership for `hartleyConv`. -/
theorem memLp_weighted_hartleyConv : MemLp (hartleyConv (fun x ↦ F₁ x * ρ₁ x) F₂)
    (ENNReal.ofReal p) volume := by simpa only [hcOp, Bool.false_eq_true, ↓reduceIte] using
  (weighted_shiftOp_both hp hρ₁_pos hρ₁_int hF₁ hF₂ false).1
/-- Repaired one-weight $L_p$ inequality for `hartleyConv`. -/
theorem weighted_hartleyConv_lp_le : lpNorm p (hartleyConv (fun x ↦ F₁ x * ρ₁ x) F₂) ≤
    √(2 / Real.pi) * (∫ x, ρ₁ x) ^ (1 - 1 / p) * weightedLpNorm p ρ₁ F₁ * lpNorm p F₂ := by
  simpa only [hcOp, Bool.false_eq_true, ↓reduceIte] using
    (weighted_shiftOp_both hp hρ₁_pos hρ₁_int hF₁ hF₂ false).2
/-- One-weight $L_p$ inequality for `hartleyConv` expressed using `lpNorm 1` of $\rho_1$. -/
theorem weighted_hartleyConv_lp_le_lpNorm_one : lpNorm p (hartleyConv (fun x ↦ F₁ x * ρ₁ x) F₂) ≤
    √(2 / Real.pi) * lpNorm 1 (fun x ↦ (ρ₁ x : ℂ)) ^ (1 - 1 / p) * weightedLpNorm p ρ₁ F₁ *
      lpNorm p F₂ := by
  have heq : lpNorm 1 (fun x : ℝ ↦ (ρ₁ x : ℂ)) = ∫ x, ρ₁ x := (lpNorm_one_eq_integral_norm
    (Complex.ofRealCLM.integrable_comp hρ₁_int)).trans (integral_congr_ae (.of_forall fun x ↦ by
      dsimp; rw [Complex.norm_real, Real.norm_of_nonneg (hρ₁_pos x).le]))
  exact (weighted_hartleyConv_lp_le hp hρ₁_pos hρ₁_int hF₁ hF₂).trans_eq (by rw [heq])
/-- One-weight $L_p$ membership for `hartleyFourierConv`. -/
theorem memLp_weighted_hartleyFourierConv : MemLp (hartleyFourierConv (fun x ↦ F₁ x * ρ₁ x) F₂)
    (ENNReal.ofReal p) volume := by simpa only [hcOp, ↓reduceIte] using
  (weighted_shiftOp_both hp hρ₁_pos hρ₁_int hF₁ hF₂ true).1
/-- Repaired one-weight $L_p$ inequality for `hartleyFourierConv`. -/
theorem weighted_hartleyFourierConv_lp_le : lpNorm p (hartleyFourierConv (fun x ↦ F₁ x * ρ₁ x) F₂)
    ≤ √(2 / Real.pi) * (∫ x, ρ₁ x) ^ (1 - 1 / p) * weightedLpNorm p ρ₁ F₁ * lpNorm p F₂ := by
  simpa only [hcOp, ↓reduceIte] using (weighted_shiftOp_both hp hρ₁_pos hρ₁_int hF₁ hF₂ true).2
end OneWeight
/-- Explicit $p = 2$ specialization of the one-weight `hartleyConv` inequality. -/
theorem weighted_hartleyConv_l2_le {ρ₁ : ℝ → ℝ} (hρ₁_pos : ∀ x, 0 < ρ₁ x)
    (hρ₁_int : Integrable ρ₁ volume) {F₁ F₂ : ℝ → ℂ} (hF₁ : MemLp F₁ (ENNReal.ofReal 2)
      (weightedMeasure ρ₁)) (hF₂ : MemLp F₂ (ENNReal.ofReal 2) volume) : lpNorm 2 (hartleyConv
    (fun x ↦ F₁ x * ρ₁ x) F₂) ≤ √(2 / Real.pi) * (∫ x, ρ₁ x) ^ ((1 : ℝ) / 2) * weightedLpNorm 2
    ρ₁ F₁ * lpNorm 2 F₂ := by
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    weighted_hartleyConv_lp_le one_lt_two hρ₁_pos hρ₁_int hF₁ hF₂
/-! ### 4. Counterexamples to Un-Repaired Formulations -/
private theorem lt_of_rpow_lt {a b p : ℝ} (hb : 0 ≤ b) (hp : 0 < p) (h : a ^ p < b ^ p) :
    a < b := not_le.mp fun hab ↦ not_le_of_gt h (Real.rpow_le_rpow hb hab hp.le)
private theorem exp_weight_props {c a p : ℝ} (hc : 0 < c) (ha : 0 < a) (hp : 1 ≤ p) :
    let ρ : ℝ → ℝ := fun x ↦ c * Real.exp (-(a * |x|))
    let F : ℝ → ℂ := fun x ↦ (Real.exp (-(a * |x|)) : ℂ)
    (∀ x, 0 < ρ x) ∧ Integrable ρ volume ∧ (∫ x, ρ x) = 2 * c / a ∧ MemLp (fun _ : ℝ ↦ (1 : ℂ))
      (ENNReal.ofReal p) (weightedMeasure ρ) ∧ weightedLpNorm p ρ (fun _ ↦ 1) ^ p = 2 * c / a ∧
    MemLp F (ENNReal.ofReal p) volume ∧ lpNorm p F ^ p = 2 / (p * a) := by
  have hp0 := zero_lt_one.trans_le hp; let ρ x := c * Real.exp (-(a * |x|))
  let F (x : ℝ) : ℂ := (Real.exp (-(a * |x|)) : ℂ); have hρp x : 0 < ρ x := by positivity
  have hρi : Integrable ρ volume := (TauCeti.integrable_exp_neg_mul_abs ha).const_mul c
  have hρv : (∫ x, ρ x) = 2 * c / a := by
    dsimp [ρ]; rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs ha]; ring
  have h1m : MemLp (fun _ : ℝ ↦ (1 : ℂ)) (ENNReal.ofReal p) (weightedMeasure ρ) := by
    rw [memLp_const_iff (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      weightedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρi (.of_forall fun x ↦ (hρp x).le)]
    exact .inr ENNReal.ofReal_lt_top
  have hFr : (fun x : ℝ ↦ ‖F x‖ ^ p) = fun x ↦ Real.exp (-((p * a) * |x|)) := by
    ext x; dsimp [F]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.exp_mul,
      show -(a * |x|) * p = -((p * a) * |x|) by ring]
  have hFm : MemLp F (ENNReal.ofReal p) volume := (integrable_norm_rpow_iff
    (Continuous.aestronglyMeasurable (by dsimp [F]; fun_prop) : AEStronglyMeasurable F volume)
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp (by
      simpa [ENNReal.toReal_ofReal hp0.le, hFr] using
        TauCeti.integrable_exp_neg_mul_abs (mul_pos hp0 ha))
  refine ⟨hρp, hρi, hρv, h1m, ?_, hFm, ?_⟩
  · rw [weightedLpNorm_rpow_eq_integral hp hρi.aemeasurable (.of_forall fun x ↦ (hρp x).le) h1m]
    simp [hρv]
  · rw [lpNorm_rpow_eq_integral_norm_rpow hp hFm, hFr,
      TauCeti.integral_exp_neg_mul_abs (mul_pos hp0 ha)]
private theorem exp_hartleyConv_eq {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (x : ℝ) :
    let ρ₁ : ℝ → ℝ := fun y ↦ c * Real.exp (-|y|); let ρ₂ : ℝ → ℝ := fun z ↦ Real.exp (-(a * |z|))
    Integrable (fun y ↦ ρ₁ y * ρ₂ (x - y)) volume ∧ hartleyConv (fun y ↦ (ρ₁ y : ℂ)) (fun y ↦
      (ρ₂ y : ℂ)) x = (((1 / √(2 * Real.pi)) * ∫ y : ℝ, ρ₁ y * ρ₂ (x - y) : ℝ) : ℂ) ∧
    0 < (1 / √(2 * Real.pi)) * ∫ y : ℝ, ρ₁ y * ρ₂ (x - y) := by
  let ρ₁ y := c * Real.exp (-|y|); let ρ₂ z := Real.exp (-(a * |z|))
  have h1p y : 0 < ρ₁ y := by positivity
  have h1i : Integrable ρ₁ volume := by
    simpa [one_mul] using (TauCeti.integrable_exp_neg_mul_abs zero_lt_one).const_mul c
  have hsl : Integrable (fun y ↦ ρ₁ y * k4 ρ₂ x y) volume := (h1i.mul_const 4).mono'
    (by dsimp [ρ₁, ρ₂]; fun_prop) (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; refine mul_le_mul_of_nonneg_left ?_ (h1p y).le
      have hb z : ρ₂ z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      linarith [hb (x + y), hb (x - y), hb (-x + y), hb (-x - y)])
  have h2i := (TauCeti.integrable_exp_neg_mul_abs ha).aemeasurable
  exact ⟨int_sh h1i.aemeasurable h2i h1p (fun _ ↦ Real.exp_pos _) hsl (true, false),
    hartleyConv_even_right_eq_conv_and_pos h1i.aemeasurable h2i h1p (fun _ ↦ Real.exp_pos _)
      (fun z ↦ by simp [abs_neg]) hsl⟩
/-- Continuous positive integrable weights $\rho_1, \rho_2$ with negative and zero values. -/
theorem counterexample_saitoh_hartleyConv_sign : ∃ ρ₁ ρ₂ : ℝ → ℝ, Continuous ρ₁ ∧ Continuous ρ₂ ∧
    (∀ x, 0 < ρ₁ x) ∧ (∀ x, 0 < ρ₂ x) ∧ Integrable ρ₁ volume ∧ Integrable ρ₂ volume ∧
    (hartleyConv (fun y ↦ (ρ₁ y : ℂ)) (fun y ↦ (ρ₂ y : ℂ)) 1).re < 0 ∧
    ∃ x₀ : ℝ, hartleyConv (fun y ↦ (ρ₁ y : ℂ)) (fun y ↦ (ρ₂ y : ℂ)) x₀ = 0 := by
  let ρ₁ (y : ℝ) := Real.exp (-(10 * |y - 1|)); let ρ₂ (z : ℝ) := Real.exp (-(10 * |z + 2|))
  have h1p y : 0 < ρ₁ y := Real.exp_pos _; have h2p z : 0 < ρ₂ z := Real.exp_pos _
  have h1i : Integrable ρ₁ volume :=
    (TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 10)).comp_sub_right 1
  have hbd x y : ‖ρ₁ y * (ρ₂ (x + y) + ρ₂ (x - y) + ρ₂ (-x + y) - ρ₂ (-x - y))‖ ≤ ρ₁ y * 4 := by
    have hb z : ρ₂ z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [norm_mul, Real.norm_of_nonneg (h1p y).le]; exact mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [h2p (x + y), h2p (x - y), h2p (-x + y), hb (-x - y)],
       by linarith [hb (x + y), hb (x - y), hb (-x + y), h2p (-x - y)]⟩) (h1p y).le
  have hsi x : Integrable (fun y ↦ ρ₁ y * (ρ₂ (x + y) + ρ₂ (x - y) + ρ₂ (-x + y) - ρ₂ (-x - y)))
      volume := (h1i.mul_const 4).mono' (by dsimp [ρ₁, ρ₂]; fun_prop) (.of_forall (hbd x))
  let g (x : ℝ) := (1 / (2 * √(2 * Real.pi))) * ∫ y : ℝ, ρ₁ y * (ρ₂ (x + y) + ρ₂ (x - y) +
    ρ₂ (-x + y) - ρ₂ (-x - y))
  have hce x : hartleyConv (fun y ↦ (ρ₁ y : ℂ)) (fun y ↦ (ρ₂ y : ℂ)) x = (g x : ℂ) := by
    rw [hConv_eq, shiftOp_ofReal]; exact congrArg (fun r ↦ (((1 / (2 * √(2 * Real.pi))) * r : ℝ)
      : ℂ)) (integral_congr_ae (.of_forall fun _ ↦ by dsimp [cH_R, sh]; rw [sum_bool2]; ring))
  have hg1 : g 1 < 0 := by
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    have hb1 := ((TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 5)).comp_sub_right
      1).const_mul (3 * Real.exp (-10))
    have hb2 := (TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 20)).comp_sub_right 1
    refine (integral_mono (hsi 1) (hb1.sub hb2) fun y ↦ ?_).trans_lt ?_
    · have hm {z : ℝ} (hz : 2 ≤ |y - 1| + |z + 2|) : ρ₁ y * ρ₂ z ≤ Real.exp (-10) *
          Real.exp (-(5 * |y - 1|)) := by
        dsimp [ρ₁, ρ₂]; rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [abs_nonneg (y - 1), abs_nonneg (z + 2)])
      have c4 : ρ₁ y * ρ₂ (-1 - y) = Real.exp (-(20 * |y - 1|)) := by
        dsimp [ρ₁, ρ₂]; rw [← Real.exp_add, show -1 - y + 2 = 1 - y by ring, abs_sub_comm 1 y]
        rw [show -(10 * |y - 1|) + -(10 * |y - 1|) = -(20 * |y - 1|) by ring]
      dsimp only [Pi.sub_apply]
      linarith [hm (z := 1 + y) (by linarith [le_abs_self (1 + y + 2), neg_le_abs (y - 1)]),
        hm (z := 1 - y) (by linarith [le_abs_self (1 - y + 2), le_abs_self (y - 1)]),
        hm (z := -1 + y) (by linarith [le_abs_self (-1 + y + 2), neg_le_abs (y - 1)]), c4]
    · rw [Pi.sub_def, integral_sub hb1 hb2, integral_const_mul, integral_sub_right_eq_self (fun u
        ↦ Real.exp (-(5 * |u|))) 1, integral_sub_right_eq_self (fun u ↦ Real.exp (-(20 * |u|))) 1,
        TauCeti.integral_exp_neg_mul_abs (by norm_num),
        TauCeti.integral_exp_neg_mul_abs (by norm_num)]
      have h5 := Real.add_one_lt_exp (by norm_num : (5 : ℝ) ≠ 0)
      have hexp : Real.exp (-10) < 1 / 36 := by
        rw [show (-10 : ℝ) = -(5 + 5) by norm_num, Real.exp_neg, Real.exp_add, inv_eq_one_div]
        exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
      linarith
  have hg0 : 0 < g 0 := mul_pos (by positivity) (int_pos (fun y ↦ by
    rw [show ρ₂ (0 + y) + ρ₂ (0 - y) + ρ₂ (-0 + y) - ρ₂ (-0 - y) = 2 * ρ₂ y by simp; ring]
    exact mul_pos (h1p y) (by linarith [h2p y])) (hsi 0))
  have hgc : Continuous g := continuous_const.mul (MeasureTheory.continuous_of_dominated (fun x ↦
    (hsi x).aestronglyMeasurable) (fun x ↦ .of_forall (hbd x)) (h1i.mul_const 4) (.of_forall fun _
    ↦ by dsimp [ρ₁, ρ₂]; fun_prop))
  obtain ⟨x₀, -, hx₀⟩ := intermediate_value_Icc' zero_le_one hgc.continuousOn ⟨hg1.le, hg0.le⟩
  exact ⟨ρ₁, ρ₂, by dsimp [ρ₁]; fun_prop, by dsimp [ρ₂]; fun_prop, h1p, h2p, h1i,
    (TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 10)).comp_add_right 2,
    by rw [hce 1, Complex.ofReal_re]; exact hg1, x₀, by rw [hce x₀, hx₀, Complex.ofReal_zero]⟩
/-- At $p = 5$ with $\rho_1 = \rho_2 = e^{-|x|}$ and $F_1 = F_2 = 1$, $\sqrt{2/\pi}$ fails. -/
theorem counterexample_saitoh_unrooted_constant : ∃ (p : ℝ) (ρ₁ ρ₂ : ℝ → ℝ) (F₁ F₂ : ℝ → ℂ),
    1 < p ∧ Continuous ρ₁ ∧ Continuous ρ₂ ∧ (∀ x, 0 < ρ₁ x) ∧ (∀ x, 0 < ρ₂ x) ∧
    (∀ x, ρ₁ (-x) = ρ₁ x) ∧ (∀ x, ρ₂ (-x) = ρ₂ x) ∧ Integrable ρ₁ volume ∧ Integrable ρ₂ volume ∧
    (∀ x, 0 < (hartleyConv (fun y ↦ (ρ₁ y : ℂ)) (fun y ↦ (ρ₂ y : ℂ)) x).re) ∧
    MemLp F₁ (ENNReal.ofReal p) (weightedMeasure ρ₁) ∧ MemLp F₂ (ENNReal.ofReal p)
    (weightedMeasure ρ₂) ∧ √(2 / Real.pi) * weightedLpNorm p ρ₁ F₁ * weightedLpNorm p ρ₂ F₂ <
    lpNorm p (fun x ↦ hartleyConv (fun y ↦ F₁ y * ρ₁ y) (fun y ↦ F₂ y * ρ₂ y) x * (((hartleyConv
      (fun y ↦ (ρ₁ y : ℂ)) (fun y ↦ (ρ₂ y : ℂ)) x).re) ^ (1 / p - 1) : ℝ)) := by
  let ρ (x : ℝ) := Real.exp (-|x|); let ρC (x : ℝ) : ℂ := (ρ x : ℂ); let F : ℝ → ℂ := fun _ ↦ 1
  obtain ⟨hρp, hρi, _, hFm, hFn, _, _⟩ := exp_weight_props (c := 1) (a := 1) (p := 5) zero_lt_one
    zero_lt_one (by norm_num); simp only [one_mul, div_one] at hρp hρi hFm hFn
  let w (x : ℝ) := (hartleyConv ρC ρC x).re
  have hw_eq x : hartleyConv ρC ρC x = (w x : ℂ) ∧ 0 < w x := by
    obtain ⟨_, heq, hpos⟩ := exp_hartleyConv_eq zero_lt_one zero_lt_one x
    simp only [one_mul] at heq hpos; dsimp [w]; rw [heq, Complex.ofReal_re]; exact ⟨rfl, hpos⟩
  have hρCi : Integrable ρC volume := Complex.ofRealCLM.integrable_comp hρi
  have hwi : Integrable w volume :=
    Complex.reCLM.integrable_comp (integrable_hartleyConv hρCi hρCi)
  have hwv : (∫ x, w x) = 2 * √(2 / Real.pi) := by
    have hfac := hartleyTransform_hartleyConv .H1 hρCi hρCi 0
    have hH0 : hartleyTransform .H1 ρC 0 = ((√(2 / Real.pi) : ℝ) : ℂ) := by
      simpa [ρC, ρ] using hartleyTransform_exp_neg_mul_abs .H1 zero_lt_one 0
    have hintw : (fun x : ℝ ↦ hartleyConv ρC ρC x * (cas (HartleyKind.H1.sign * x * 0) : ℂ)) =
        fun x ↦ Complex.ofRealLI (w x) := by
      ext x; rw [mul_zero, cas_zero, Complex.ofReal_one, mul_one, (hw_eq x).1]; rfl
    rw [hH0, hartleyTransform_apply, hintw, Complex.ofRealLI.integral_comp_comm,
      Complex.ofRealLI_apply] at hfac
    have hre : (1 / √(2 * Real.pi)) * (∫ x, w x) = 2 / Real.pi := (Complex.ofReal_injective
      (by push_cast; exact hfac)).trans (Real.mul_self_sqrt (by positivity))
    rw [show ∫ x, w x = √(2 * Real.pi) * ((1 / √(2 * Real.pi)) * ∫ x, w x) by
        field_simp [(by positivity : (√(2 * Real.pi) : ℝ) ≠ 0)], hre, Real.sqrt_mul zero_le_two,
      Real.sqrt_div zero_le_two, show 2 / Real.pi = 2 / (√Real.pi * √Real.pi) by
        rw [Real.mul_self_sqrt Real.pi_pos.le]]; field_simp [(by positivity : (√Real.pi : ℝ) ≠ 0)]
  let G x : ℂ := hartleyConv (fun y ↦ F y * ρ y) (fun y ↦ F y * ρ y) x *
    (w x ^ ((1 : ℝ) / 5 - 1) : ℝ)
  have hGe x : G x = ((w x ^ ((1 : ℝ) / 5) : ℝ) : ℂ) := by
    dsimp [G, F]; simp only [one_mul]; change hartleyConv ρC ρC x * _ = _; rw [(hw_eq x).1,
      ← Complex.ofReal_mul, ← Real.rpow_one_add' (hw_eq x).2.le (by norm_num)]; norm_num
  have hG5 x : ‖G x‖ ^ (5 : ℝ) = w x := by rw [hGe x, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg (hw_eq x).2.le _), ← Real.rpow_mul (hw_eq x).2.le, show (1 : ℝ) / 5 * 5 = 1
      by norm_num, Real.rpow_one]
  have hGm : MemLp G (ENNReal.ofReal 5) volume := (integrable_norm_rpow_iff ((aesm_ofReal
    (hwi.aemeasurable.pow_const ((1 : ℝ) / 5))).congr (.of_forall fun x ↦ (hGe x).symm))
    (by norm_num) ENNReal.ofReal_ne_top).mp (by simpa [hG5] using hwi)
  refine ⟨5, ρ, ρ, F, F, by norm_num, by dsimp [ρ]; fun_prop, by dsimp [ρ]; fun_prop, hρp, hρp,
    fun x ↦ by simp [ρ, abs_neg], fun x ↦ by simp [ρ, abs_neg], hρi, hρi, fun x ↦ (hw_eq x).2,
    hFm, hFm, lt_of_rpow_lt (lpNorm_nonneg _ _) (p := 5) (by norm_num) ?_⟩
  have hwn := weightedLpNorm_nonneg 5 ρ F; change _ < lpNorm 5 G ^ (5 : ℝ)
  rw [lpNorm_rpow_eq_integral_norm_rpow (by norm_num) hGm, integral_congr_ae (.of_forall hG5),
    hwv, Real.mul_rpow (by positivity) hwn, Real.mul_rpow (by positivity) hwn, hFn, mul_one,
    show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, show √(2 / Real.pi) ^ 5 * 2 * 2
      = (8 / Real.pi ^ 2) * (2 * √(2 / Real.pi)) by rw [show (5 : ℕ) = 2 + 2 + 1 from rfl,
        pow_add, pow_add, pow_one, Real.sq_sqrt (by positivity)]; ring]
  exact mul_lt_of_lt_one_left (by positivity) ((div_lt_one (by positivity)).mpr (by nlinarith
    [Real.pi_gt_three]))
private theorem exp_conv_lp_lower {c a p : ℝ} (hc : 0 < c) (ha : 0 < a) (hp : 1 < p) :
    let ρ₁ : ℝ → ℝ := fun x ↦ c * Real.exp (-|x|)
    let F₂ : ℝ → ℂ := fun x ↦ (Real.exp (-(a * |x|)) : ℂ)
    (∀ x, 0 < ρ₁ x) ∧ Integrable ρ₁ volume ∧ (∫ x, ρ₁ x) = 2 * c ∧ MemLp (fun _ : ℝ ↦ (1 : ℂ))
      (ENNReal.ofReal p) (weightedMeasure ρ₁) ∧ weightedLpNorm p ρ₁ (fun _ ↦ 1) ^ p = 2 * c ∧
    MemLp F₂ (ENNReal.ofReal p) volume ∧ lpNorm p F₂ ^ p = 2 / (p * a) ∧ ((1 / √(2 * Real.pi)) *
      c * (2 / (1 + a))) ^ p * (2 / (p * a)) ≤ lpNorm p (hartleyConv (fun x ↦ (1 : ℂ) * ρ₁ x)
        F₂) ^ p ∧ ∀ {X : ℝ}, 0 ≤ X → ((1 / Real.pi) * (√(2 * Real.pi)) ^ (1 / p) * (∫ x, ρ₁ x) ^
      (1 - 1 / p) * X * lpNorm p F₂) ^ p = (1 / Real.pi) ^ p * √(2 * Real.pi) * (2 * c) ^ (p -
      1) * X ^ p * (2 / (p * a)) := by
  have hp0 := zero_lt_one.trans hp; let ρ₁ (x : ℝ) := c * Real.exp (-|x|)
  let F₂ (x : ℝ) : ℂ := (Real.exp (-(a * |x|)) : ℂ)
  obtain ⟨h1p, h1i, h1v, h1m, h1r, _, _⟩ := exp_weight_props hc zero_lt_one hp.le
  simp only [one_mul, div_one] at h1p h1i h1v h1m h1r
  obtain ⟨_, _, _, _, _, h2m, h2l⟩ := exp_weight_props zero_lt_one ha hp.le
  have hcm := memLp_weighted_hartleyConv hp h1p h1i h1m h2m
  refine ⟨h1p, h1i, h1v, h1m, h1r, h2m, h2l, ?_, fun hX ↦ ?_⟩
  · rw [lpNorm_rpow_eq_integral_norm_rpow hp.le hcm, ← h2l, lpNorm_rpow_eq_integral_norm_rpow
      hp.le h2m, ← integral_const_mul]
    have hint_rpow {G : ℝ → ℂ} (hG : MemLp G (ENNReal.ofReal p) volume) :
        Integrable (fun x ↦ ‖G x‖ ^ p) volume := by
      simpa [ENNReal.toReal_ofReal hp0.le] using
        hG.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    refine integral_mono ((hint_rpow h2m).const_mul _) (hint_rpow hcm) fun x ↦ ?_; dsimp only
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
    obtain ⟨h2, hev, hpos⟩ := exp_hartleyConv_eq hc ha x
    rw [show (fun y : ℝ ↦ (1 : ℂ) * (ρ₁ y : ℂ)) = fun y ↦ (ρ₁ y : ℂ) by ext y; simp, hev,
      show ‖F₂ x‖ = Real.exp (-(a * |x|)) by dsimp [F₂]; rw [Complex.norm_real,
        Real.norm_of_nonneg (by positivity)], Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hlb : c * Real.exp (-(a * |x|)) * (2 / (1 + a)) ≤ ∫ y, ρ₁ y * Real.exp (-(a * |x - y|))
        := (le_of_eq (by rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs (by linarith :
          0 < 1 + a)])).trans (integral_mono ((TauCeti.integrable_exp_neg_mul_abs (by linarith : 0
          < 1 + a)).const_mul _) h2 fun y ↦ by
        dsimp [ρ₁]; rw [mul_assoc, ← Real.exp_add, mul_assoc c, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
        have := abs_sub x y; nlinarith [abs_nonneg x, abs_nonneg y])
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hlb (by positivity))
  · have hL : 0 ≤ (1 / Real.pi) * (√(2 * Real.pi)) ^ (1 / p) * (2 * c) ^ (1 - 1 / p) := by
      positivity
    rw [h1v, Real.mul_rpow (mul_nonneg hL hX) (lpNorm_nonneg _ _), Real.mul_rpow hL hX, h2l,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity), show (1 - 1 / p) * p = p - 1 by
        rw [sub_mul, one_mul, one_div_mul_cancel hp0.ne']]
/-- At $p = 2$, the printed one-weight bound with $\|F_1 \rho_1\|_{L_p(\rho_1)}$ fails. -/
theorem counterexample_corollary38_as_printed : ∃ (p : ℝ) (ρ₁ : ℝ → ℝ) (F₁ F₂ : ℝ → ℂ),
    p = 2 ∧ Continuous ρ₁ ∧ (∀ x, 0 < ρ₁ x) ∧ Integrable ρ₁ volume ∧
    MemLp F₁ (ENNReal.ofReal p) (weightedMeasure ρ₁) ∧ MemLp (fun x ↦ F₁ x * ρ₁ x)
    (ENNReal.ofReal p) (weightedMeasure ρ₁) ∧ MemLp F₂ (ENNReal.ofReal p) volume ∧
    (1 / Real.pi) * (√(2 * Real.pi)) ^ (1 / p) * (∫ x, ρ₁ x) ^ (1 - 1 / p) * weightedLpNorm p ρ₁
      (fun x ↦ F₁ x * ρ₁ x) * lpNorm p F₂ < lpNorm p (hartleyConv (fun x ↦ F₁ x * ρ₁ x) F₂) := by
  let ρ₁ (x : ℝ) : ℝ := (1 / 10 : ℝ) * Real.exp (-|x|); let F₁ : ℝ → ℂ := fun _ ↦ 1
  let F₂ (x : ℝ) : ℂ := (Real.exp (-(1 * |x|)) : ℂ)
  obtain ⟨h1p, h1i, _, h1m, _, h2m, _, hlb, hpbr⟩ := exp_conv_lp_lower (c := 1 / 10) (a := 1)
    (p := 2) (by norm_num) zero_lt_one one_lt_two
  have hm' : MemLp (fun x ↦ F₁ x * ρ₁ x) (ENNReal.ofReal 2) (weightedMeasure ρ₁) :=
    h1m.norm.mono' (by dsimp [F₁, ρ₁]; fun_prop) (.of_forall fun x ↦ by
      dsimp [F₁, ρ₁]; rw [one_mul, Complex.norm_real, norm_one, Real.norm_of_nonneg
        (by positivity)]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))])
  have hsq : weightedLpNorm 2 ρ₁ (fun x ↦ F₁ x * ρ₁ x) ^ (2 : ℝ) = 1 / 1500 := by
    rw [weightedLpNorm_rpow_eq_integral one_le_two h1i.aemeasurable (.of_forall fun x ↦
        (h1p x).le) hm', show (fun x : ℝ ↦ ‖F₁ x * (ρ₁ x : ℂ)‖ ^ (2 : ℝ) * ρ₁ x) = fun x ↦
        (1 / 1000 : ℝ) * Real.exp (-(3 * |x|)) by
          ext x; dsimp [F₁, ρ₁]; rw [one_mul, Complex.norm_real, Real.norm_of_nonneg
            (by positivity), Real.rpow_two, show ((1 / 10 : ℝ) * Real.exp (-|x|)) ^ 2 * ((1 / 10)
            * Real.exp (-|x|)) = (1 / 1000 : ℝ) * (Real.exp (-|x|) * (Real.exp (-|x|) * Real.exp
            (-|x|))) by ring, ← Real.exp_add, ← Real.exp_add]; congr 2; ring,
        integral_const_mul, TauCeti.integral_exp_neg_mul_abs (by norm_num)]; norm_num
  have hlt3 : √(2 * Real.pi) < 3 := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)) ▸
    Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_four])
  refine ⟨2, ρ₁, F₁, F₂, rfl, by dsimp [ρ₁]; fun_prop, h1p, h1i, h1m, hm', h2m,
    lt_of_rpow_lt (lpNorm_nonneg _ _) zero_lt_two ?_⟩
  rw [hpbr (weightedLpNorm_nonneg _ _ _), hsq, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    Real.rpow_two, div_pow, one_pow]
  have hrhs : (1 / 900 : ℝ) ≤ lpNorm 2 (hartleyConv (fun x ↦ F₁ x * ρ₁ x) F₂) ^ (2 : ℝ) := by
    refine le_trans ?_ hlb; rw [Real.rpow_two]
    have h1 := one_div_le_one_div_of_le (by positivity : 0 < √(2 * Real.pi)) hlt3.le
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 30)
      (by linarith : (1 / 30 : ℝ) ≤ (1 / √(2 * Real.pi)) * (1 / 10) * (2 / (1 + 1))) 2]
  have hi9 : 1 / Real.pi ^ 2 < 1 / 9 := one_div_lt_one_div_of_lt (by norm_num) (by
    nlinarith [Real.pi_gt_three])
  nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
/-- Even with $\|F_1\|_{L_p(\rho_1)}$, the printed prefactor $\pi^{-1} (2\pi)^{1/(2p)}$ fails. -/
theorem counterexample_corollary38_prefactor : ∃ (p : ℝ) (ρ₁ : ℝ → ℝ) (F₁ F₂ : ℝ → ℂ),
    1 < p ∧ Continuous ρ₁ ∧ (∀ x, 0 < ρ₁ x) ∧ Integrable ρ₁ volume ∧ MemLp F₁ (ENNReal.ofReal p)
    (weightedMeasure ρ₁) ∧ MemLp F₂ (ENNReal.ofReal p) volume ∧ (1 / Real.pi) * (√(2 * Real.pi)) ^
    (1 / p) * (∫ x, ρ₁ x) ^ (1 - 1 / p) * weightedLpNorm p ρ₁ F₁ * lpNorm p F₂ < lpNorm p
    (hartleyConv (fun x ↦ F₁ x * ρ₁ x) F₂) := by
  let ρ₁ (x : ℝ) : ℝ := 1 * Real.exp (-|x|); let F₁ : ℝ → ℂ := fun _ ↦ 1
  let F₂ (x : ℝ) : ℂ := (Real.exp (-((1 / 20 : ℝ) * |x|)) : ℂ)
  obtain ⟨h1p, h1i, _, h1m, h1r, h2m, _, hlb, hpbr⟩ := exp_conv_lp_lower (c := 1)
    (a := 1 / 20) (p := 20) zero_lt_one (by norm_num) (by norm_num)
  have hsub : √(2 * Real.pi) < 13 / 5 := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 5)) ▸
    Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_d2])
  have hrhs : 2 * (5 / 7 : ℝ) ^ 20 ≤ lpNorm 20 (hartleyConv (fun x ↦ F₁ x * ρ₁ x) F₂) ^ (20 : ℝ)
      := by
    refine le_trans ?_ hlb; rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : (5 / 13 : ℝ) ≤ 1 / √(2 * Real.pi) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 7)
      (by linarith : (5 / 7 : ℝ) ≤ (1 / √(2 * Real.pi)) * 1 * (2 / (1 + 1 / 20))) 20]
  refine ⟨20, ρ₁, F₁, F₂, by norm_num, by dsimp [ρ₁]; fun_prop, h1p, h1i, h1m, h2m,
    lt_of_rpow_lt (lpNorm_nonneg _ _) (p := 20) (by norm_num) ?_⟩
  rw [hpbr (weightedLpNorm_nonneg _ _ _), h1r, show (20 : ℝ) - 1 = ((19 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, show (1 / Real.pi) ^ (20 : ℝ) = (1 / Real.pi) ^ 20 by norm_cast]
  have hpi : (1 / Real.pi) ^ 20 ≤ (50 / 157 : ℝ) ^ 20 := pow_le_pow_left₀ (by positivity)
    (by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]) 20
  refine (lt_of_le_of_lt ?_ (by norm_num : (50 / 157 : ℝ) ^ 20 * (13 / 5) * (2 * 1) ^ 19 * (2 *
    1) * (2 / (20 * (1 / 20))) < 2 * (5 / 7 : ℝ) ^ 20)).trans_le hrhs; gcongr
end Papers.arxiv_2306_12378
