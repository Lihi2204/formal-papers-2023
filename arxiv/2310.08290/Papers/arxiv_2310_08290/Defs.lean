module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wafa Ahmedi, Akram Ben Aissa,
   "Stabilization of a locally transmission problems of two strongly-weakly coupled wave
   systems", arXiv:2310.08290, https://arxiv.org/abs/2310.08290. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.LinearAlgebra.LinearPMap
public import Papers.arxiv_2310_08290.SobolevInterval
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Antilipschitz
import TauCeti.MeasureTheory.Function.Lp.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Transmission Coefficients, Energy Hilbert Space, and System Generator

Geometric and physical parameters, piecewise-constant localized damping and coupling coefficients,
coupled transmission energy Hilbert space `\mathcal{H}`, and unbounded generator `\mathcal{A}` for
the 1D strongly-weakly coupled wave transmission problem in `arXiv:2310.08290v1` under standard
Lean axioms. In `arXiv:2310.08290v1` (lines 176--181 and 219), `u, y ∈ H¹_L(0, L₀)` carry weight
`a₁` on `‖u_x‖²`, so positive-definiteness of `‖U‖²_{\mathcal{H}}` uses the sharp one-sided bound
`|c₁| < √a₁ / poincareConstLeft L₀`; see `Papers/arxiv_2310_08290/README.md`
(`## Formalization Notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_08290

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Real Topology

/-- Geometric partition and physical coefficients for the locally damped strongly-weakly coupled
wave transmission system on `(0, L₀) ∪ (L₀, L)`. -/
@[ext] structure TransmissionCoefficients where
  /-- Wave propagation speed `a₁ > 0` of `u` on `(0, L₀)`. -/
  a₁ : ℝ
  /-- Wave propagation speed `a₂ > 0` of `φ` on `(L₀, L)`. -/
  a₂ : ℝ
  /-- Damping amplitude `d₁ > 0` on `(α₂, α₄)`. -/
  d₁ : ℝ
  /-- Damping amplitude `d₂ > 0` on `(β₂, β₄)`. -/
  d₂ : ℝ
  /-- Weak coupling constant `c₁ ∈ ℝ \ {0}` on `(α₁, α₃)`. -/
  c₁ : ℝ
  /-- Velocity coupling constant `c₂ ∈ ℝ \ {0}` on `(β₁, β₃)`. -/
  c₂ : ℝ
  /-- Left endpoint `α₁` of the `c₁` coupling region `(α₁, α₃)`. -/
  α₁ : ℝ
  /-- Left endpoint `α₂` of the `d₁` region `(α₂, α₄)`. -/
  α₂ : ℝ
  /-- Right endpoint `α₃` of the `c₁` coupling region `(α₁, α₃)`. -/
  α₃ : ℝ
  /-- Right endpoint `α₄` of the `d₁` region `(α₂, α₄)`. -/
  α₄ : ℝ
  /-- Transmission interface point `L₀ ∈ (0, L)`. -/
  L₀ : ℝ
  /-- Left endpoint `β₁` of the `c₂` coupling region `(β₁, β₃)`. -/
  β₁ : ℝ
  /-- Left endpoint `β₂` of the `d₂` damping region `(β₂, β₄)`. -/
  β₂ : ℝ
  /-- Right endpoint `β₃` of the `c₂` coupling region `(β₁, β₃)`. -/
  β₃ : ℝ
  /-- Right endpoint `β₄` of the `d₂` damping region `(β₂, β₄)`. -/
  β₄ : ℝ
  /-- Right boundary point `L` of `(0, L)`. -/
  L : ℝ
  (a₁_pos : 0 < a₁) (a₂_pos : 0 < a₂) (d₁_pos : 0 < d₁) (d₂_pos : 0 < d₂)
  (c₁_ne_zero : c₁ ≠ 0) (c₂_ne_zero : c₂ ≠ 0)
  (c₁_lt : |c₁| < Real.sqrt a₁ / poincareConstLeft L₀)
  (α₁_pos : 0 < α₁) (α₁_lt_α₂ : α₁ < α₂) (α₂_lt_α₃ : α₂ < α₃)
  (α₃_lt_α₄ : α₃ < α₄) (α₄_lt_L₀ : α₄ < L₀)
  (L₀_lt_β₁ : L₀ < β₁) (β₁_lt_β₂ : β₁ < β₂) (β₂_lt_β₃ : β₂ < β₃)
  (β₃_lt_β₄ : β₃ < β₄) (β₄_lt_L : β₄ < L)

namespace TransmissionCoefficients
variable (P : TransmissionCoefficients)

theorem L₀_pos : 0 < P.L₀ :=
  (((P.α₁_pos.trans P.α₁_lt_α₂).trans P.α₂_lt_α₃).trans P.α₃_lt_α₄).trans P.α₄_lt_L₀
theorem L₀_lt_L : P.L₀ < P.L :=
  (((P.L₀_lt_β₁.trans P.β₁_lt_β₂).trans P.β₂_lt_β₃).trans P.β₃_lt_β₄).trans P.β₄_lt_L
theorem zero_lt_L : 0 < P.L := P.L₀_pos.trans P.L₀_lt_L
theorem poincareConstZero_pos : 0 < poincareConstZero P.L₀ := by
  rw [poincareConstZero_def]; exact div_pos (sq_pos_of_pos P.L₀_pos) (sq_pos_of_pos Real.pi_pos)
theorem poincareConstLeft_pos : 0 < poincareConstLeft P.L₀ := by
  rw [poincareConstLeft_def]
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos P.L₀_pos)) (sq_pos_of_pos Real.pi_pos)

/-- Dimensionless subcritical coupling ratio `θ = |c₁| C_L(L₀) / √a₁ ∈ (0, 1)`. -/
def couplingRatio : ℝ := |P.c₁| * poincareConstLeft P.L₀ / Real.sqrt P.a₁
theorem couplingRatio_def : P.couplingRatio = |P.c₁| * poincareConstLeft P.L₀ / Real.sqrt P.a₁ := by
  rfl
theorem couplingRatio_pos : 0 < P.couplingRatio :=
  div_pos (mul_pos (abs_pos.mpr P.c₁_ne_zero) P.poincareConstLeft_pos) (Real.sqrt_pos.mpr P.a₁_pos)
theorem couplingRatio_lt_one : P.couplingRatio < 1 := by
  rw [couplingRatio_def, div_lt_one (Real.sqrt_pos.mpr P.a₁_pos)]
  exact (lt_div_iff₀ P.poincareConstLeft_pos).mp P.c₁_lt
theorem one_sub_couplingRatio_pos : 0 < 1 - P.couplingRatio := sub_pos.mpr P.couplingRatio_lt_one

/-- Piecewise-constant damping profile `d₁(x) = d₁ 1_{(α₂, α₄)}(x)`. -/
def d₁Fun : ℝ → ℝ := Set.indicator (Ioo P.α₂ P.α₄) (fun _ ↦ P.d₁)
/-- Piecewise-constant weak coupling profile `c₁(x) = c₁ 1_{(α₁, α₃)}(x)`. -/
def c₁Fun : ℝ → ℝ := Set.indicator (Ioo P.α₁ P.α₃) (fun _ ↦ P.c₁)
/-- Piecewise-constant damping profile `d₂(x) = d₂ 1_{(β₂, β₄)}(x)`. -/
def d₂Fun : ℝ → ℝ := Set.indicator (Ioo P.β₂ P.β₄) (fun _ ↦ P.d₂)
/-- Piecewise-constant velocity coupling profile `c₂(x) = c₂ 1_{(β₁, β₃)}(x)`. -/
def c₂Fun : ℝ → ℝ := Set.indicator (Ioo P.β₁ P.β₃) (fun _ ↦ P.c₂)

theorem d₁Fun_def : P.d₁Fun = Set.indicator (Ioo P.α₂ P.α₄) (fun _ ↦ P.d₁) := by rfl
theorem c₁Fun_def : P.c₁Fun = Set.indicator (Ioo P.α₁ P.α₃) (fun _ ↦ P.c₁) := by rfl
theorem d₂Fun_def : P.d₂Fun = Set.indicator (Ioo P.β₂ P.β₄) (fun _ ↦ P.d₂) := by rfl
theorem c₂Fun_def : P.c₂Fun = Set.indicator (Ioo P.β₁ P.β₃) (fun _ ↦ P.c₂) := by rfl

@[simp] theorem d₁Fun_of_mem {x : ℝ} (hx : x ∈ Ioo P.α₂ P.α₄) : P.d₁Fun x = P.d₁ :=
  Set.indicator_of_mem hx _
@[simp] theorem d₁Fun_of_notMem {x : ℝ} (hx : x ∉ Ioo P.α₂ P.α₄) : P.d₁Fun x = 0 :=
  Set.indicator_of_notMem hx _
@[simp] theorem c₁Fun_of_mem {x : ℝ} (hx : x ∈ Ioo P.α₁ P.α₃) : P.c₁Fun x = P.c₁ :=
  Set.indicator_of_mem hx _
@[simp] theorem c₁Fun_of_notMem {x : ℝ} (hx : x ∉ Ioo P.α₁ P.α₃) : P.c₁Fun x = 0 :=
  Set.indicator_of_notMem hx _
@[simp] theorem d₂Fun_of_mem {x : ℝ} (hx : x ∈ Ioo P.β₂ P.β₄) : P.d₂Fun x = P.d₂ :=
  Set.indicator_of_mem hx _
@[simp] theorem d₂Fun_of_notMem {x : ℝ} (hx : x ∉ Ioo P.β₂ P.β₄) : P.d₂Fun x = 0 :=
  Set.indicator_of_notMem hx _
@[simp] theorem c₂Fun_of_mem {x : ℝ} (hx : x ∈ Ioo P.β₁ P.β₃) : P.c₂Fun x = P.c₂ :=
  Set.indicator_of_mem hx _
@[simp] theorem c₂Fun_of_notMem {x : ℝ} (hx : x ∉ Ioo P.β₁ P.β₃) : P.c₂Fun x = 0 :=
  Set.indicator_of_notMem hx _

theorem measurable_d₁Fun : Measurable P.d₁Fun := measurable_const.indicator measurableSet_Ioo
theorem measurable_c₁Fun : Measurable P.c₁Fun := measurable_const.indicator measurableSet_Ioo
theorem measurable_d₂Fun : Measurable P.d₂Fun := measurable_const.indicator measurableSet_Ioo
theorem measurable_c₂Fun : Measurable P.c₂Fun := measurable_const.indicator measurableSet_Ioo
theorem d₁Fun_nonneg (x : ℝ) : 0 ≤ P.d₁Fun x := Set.indicator_nonneg (fun _ _ ↦ P.d₁_pos.le) x
theorem d₂Fun_nonneg (x : ℝ) : 0 ≤ P.d₂Fun x := Set.indicator_nonneg (fun _ _ ↦ P.d₂_pos.le) x
theorem abs_d₁Fun_le (x : ℝ) : |P.d₁Fun x| ≤ P.d₁ := by
  by_cases hx : x ∈ Ioo P.α₂ P.α₄ <;> simp [hx, abs_of_pos P.d₁_pos, P.d₁_pos.le]
theorem abs_c₁Fun_le (x : ℝ) : |P.c₁Fun x| ≤ |P.c₁| := by
  by_cases hx : x ∈ Ioo P.α₁ P.α₃ <;> simp [hx]
theorem abs_d₂Fun_le (x : ℝ) : |P.d₂Fun x| ≤ P.d₂ := by
  by_cases hx : x ∈ Ioo P.β₂ P.β₄ <;> simp [hx, abs_of_pos P.d₂_pos, P.d₂_pos.le]
theorem abs_c₂Fun_le (x : ℝ) : |P.c₂Fun x| ≤ |P.c₂| := by
  by_cases hx : x ∈ Ioo P.β₁ P.β₃ <;> simp [hx]

end TransmissionCoefficients

/-- Bounded measurable real multiplier lifted to a continuous `ℂ`-linear operator on `L²(a, b)`. -/
def mulRealL2 {a b : ℝ} {m : ℝ → ℝ} (hm : Measurable m) {C : ℝ}
    (hC : ∀ x, |m x| ≤ C) : L2Interval a b →L[ℂ] L2Interval a b :=
  have hmem : MemLp (fun x ↦ (m x : ℂ)) ∞ (volume.restrict (Ioo a b)) :=
    memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ by simpa [Complex.norm_real] using hC x)
  Lp.multiplicationOperator (hmem.toLp (fun x ↦ (m x : ℂ)))

theorem mulRealL2_ae {a b : ℝ} {m : ℝ → ℝ} (hm : Measurable m) {C : ℝ} (hC : ∀ x, |m x| ≤ C)
    (f : L2Interval a b) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), mulRealL2 hm hC f x = (m x : ℂ) * f x := by
  let hmem : MemLp (fun x ↦ (m x : ℂ)) ∞ (volume.restrict (Ioo a b)) :=
    memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ by simpa [Complex.norm_real] using hC x)
  filter_upwards [Lp.multiplicationOperator_ae (hmem.toLp _) f, hmem.coeFn_toLp] with x hmop hcoe
  change Lp.multiplicationOperator (hmem.toLp _) f x = _; rw [hmop, hcoe, smul_eq_mul]

/-- Pointwise multiplication operator by `c₁(x)` on `L²(0, L₀)`. -/
def c₁MulL (P : TransmissionCoefficients) : L2Interval 0 P.L₀ →L[ℂ] L2Interval 0 P.L₀ :=
  mulRealL2 P.measurable_c₁Fun P.abs_c₁Fun_le
/-- Pointwise multiplication operator by `d₁(x)` on `L²(0, L₀)`. -/
def d₁MulL (P : TransmissionCoefficients) : L2Interval 0 P.L₀ →L[ℂ] L2Interval 0 P.L₀ :=
  mulRealL2 P.measurable_d₁Fun P.abs_d₁Fun_le
/-- Pointwise multiplication operator by `c₂(x)` on `L²(L₀, L)`. -/
def c₂MulL (P : TransmissionCoefficients) : L2Interval P.L₀ P.L →L[ℂ] L2Interval P.L₀ P.L :=
  mulRealL2 P.measurable_c₂Fun P.abs_c₂Fun_le
/-- Pointwise multiplication operator by `d₂(x)` on `L²(L₀, L)`. -/
def d₂MulL (P : TransmissionCoefficients) : L2Interval P.L₀ P.L →L[ℂ] L2Interval P.L₀ P.L :=
  mulRealL2 P.measurable_d₂Fun P.abs_d₂Fun_le

theorem c₁MulL_ae (P : TransmissionCoefficients) (f : L2Interval 0 P.L₀) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 P.L₀), c₁MulL P f x = (P.c₁Fun x : ℂ) * f x :=
  mulRealL2_ae P.measurable_c₁Fun P.abs_c₁Fun_le f
theorem d₁MulL_ae (P : TransmissionCoefficients) (f : L2Interval 0 P.L₀) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 P.L₀), d₁MulL P f x = (P.d₁Fun x : ℂ) * f x :=
  mulRealL2_ae P.measurable_d₁Fun P.abs_d₁Fun_le f
theorem c₂MulL_ae (P : TransmissionCoefficients) (f : L2Interval P.L₀ P.L) :
    ∀ᵐ x ∂volume.restrict (Ioo P.L₀ P.L), c₂MulL P f x = (P.c₂Fun x : ℂ) * f x :=
  mulRealL2_ae P.measurable_c₂Fun P.abs_c₂Fun_le f
theorem d₂MulL_ae (P : TransmissionCoefficients) (f : L2Interval P.L₀ P.L) :
    ∀ᵐ x ∂volume.restrict (Ioo P.L₀ P.L), d₂MulL P f x = (P.d₂Fun x : ℂ) * f x :=
  mulRealL2_ae P.measurable_d₂Fun P.abs_d₂Fun_le f

/-- State space `\mathcal{H}` of 8-tuples `(u, v, y, z, φ, η, ψ, ξ)` satisfying `u(0) = y(0) =
φ(L) = ψ(L) = 0`, `u(L₀) = φ(L₀)`, and `y(L₀) = ψ(L₀)`. -/
@[ext] structure EnergySpace (P : TransmissionCoefficients) where
  /-- First displacement `u ∈ H¹_L(0, L₀)` on `(0, L₀)`. -/
  u : ↥(h1LeftSubmodule P.L₀_pos)
  /-- First velocity `v ∈ L²(0, L₀)` on `(0, L₀)`. -/
  v : L2Interval 0 P.L₀
  /-- Second displacement `y ∈ H¹_L(0, L₀)` on `(0, L₀)`. -/
  y : ↥(h1LeftSubmodule P.L₀_pos)
  /-- Second velocity `z ∈ L²(0, L₀)` on `(0, L₀)`. -/
  z : L2Interval 0 P.L₀
  /-- Transmitted first displacement `φ ∈ H¹_R(L₀, L)` on `(L₀, L)`. -/
  φ : ↥(h1RightSubmodule P.L₀_lt_L)
  /-- Transmitted first velocity `η ∈ L²(L₀, L)` on `(L₀, L)`. -/
  η : L2Interval P.L₀ P.L
  /-- Transmitted second displacement `ψ ∈ H¹_R(L₀, L)` on `(L₀, L)`. -/
  ψ : ↥(h1RightSubmodule P.L₀_lt_L)
  /-- Transmitted second velocity `ξ ∈ L²(L₀, L)` on `(L₀, L)`. -/
  ξ : L2Interval P.L₀ P.L
  u_trans : evalRightL P.L₀_pos u.1 = evalLeftL P.L₀_lt_L φ.1
  y_trans : evalRightL P.L₀_pos y.1 = evalLeftL P.L₀_lt_L ψ.1

/-- Ambient 8-component Hilbert product containing `EnergySpace P` as a closed subspace. -/
abbrev AmbientProd (P : TransmissionCoefficients) : Type :=
  (↥(h1LeftSubmodule P.L₀_pos) × L2Interval 0 P.L₀ × ↥(h1LeftSubmodule P.L₀_pos) ×
    L2Interval 0 P.L₀) ×
  (↥(h1RightSubmodule P.L₀_lt_L) × L2Interval P.L₀ P.L × ↥(h1RightSubmodule P.L₀_lt_L) ×
    L2Interval P.L₀ P.L)

/-- Forgetful tuple map from `EnergySpace P` into `AmbientProd P`. -/
def toAmbientFun {P : TransmissionCoefficients} (U : EnergySpace P) : AmbientProd P :=
  ((U.u, U.v, U.y, U.z), (U.φ, U.η, U.ψ, U.ξ))

theorem toAmbientFun_injective (P : TransmissionCoefficients) :
    Function.Injective (toAmbientFun (P := P)) := fun U V h ↦ by
  simp only [toAmbientFun, Prod.mk.injEq] at h
  ext1 <;> simp [h]

instance instZeroEnergySpace (P : TransmissionCoefficients) : Zero (EnergySpace P) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, by simp, by simp⟩⟩
instance instAddEnergySpace (P : TransmissionCoefficients) : Add (EnergySpace P) :=
  ⟨fun U V ↦ ⟨U.u + V.u, U.v + V.v, U.y + V.y, U.z + V.z, U.φ + V.φ, U.η + V.η, U.ψ + V.ψ,
    U.ξ + V.ξ, by simp [map_add, U.u_trans, V.u_trans], by simp [map_add, U.y_trans, V.y_trans]⟩⟩
instance instNegEnergySpace (P : TransmissionCoefficients) : Neg (EnergySpace P) :=
  ⟨fun U ↦ ⟨-U.u, -U.v, -U.y, -U.z, -U.φ, -U.η, -U.ψ, -U.ξ,
    by simp [map_neg, U.u_trans], by simp [map_neg, U.y_trans]⟩⟩
instance instSubEnergySpace (P : TransmissionCoefficients) : Sub (EnergySpace P) :=
  ⟨fun U V ↦ ⟨U.u - V.u, U.v - V.v, U.y - V.y, U.z - V.z, U.φ - V.φ, U.η - V.η, U.ψ - V.ψ,
    U.ξ - V.ξ, by simp [map_sub, U.u_trans, V.u_trans], by simp [map_sub, U.y_trans, V.y_trans]⟩⟩
instance instSMulNatEnergySpace (P : TransmissionCoefficients) : SMul ℕ (EnergySpace P) :=
  ⟨fun n U ↦ ⟨n • U.u, n • U.v, n • U.y, n • U.z, n • U.φ, n • U.η, n • U.ψ, n • U.ξ,
    by simp [U.u_trans], by simp [U.y_trans]⟩⟩
instance instSMulIntEnergySpace (P : TransmissionCoefficients) : SMul ℤ (EnergySpace P) :=
  ⟨fun n U ↦ ⟨n • U.u, n • U.v, n • U.y, n • U.z, n • U.φ, n • U.η, n • U.ψ, n • U.ξ,
    by simp [U.u_trans], by simp [U.y_trans]⟩⟩
instance instSMulComplexEnergySpace (P : TransmissionCoefficients) : SMul ℂ (EnergySpace P) :=
  ⟨fun c U ↦ ⟨c • U.u, c • U.v, c • U.y, c • U.z, c • U.φ, c • U.η, c • U.ψ, c • U.ξ,
    by simp [map_smul, U.u_trans], by simp [map_smul, U.y_trans]⟩⟩

namespace EnergySpace
variable {P : TransmissionCoefficients}
@[simp] theorem zero_u : (0 : EnergySpace P).u = 0 := by rfl
@[simp] theorem zero_v : (0 : EnergySpace P).v = 0 := by rfl
@[simp] theorem zero_y : (0 : EnergySpace P).y = 0 := by rfl
@[simp] theorem zero_z : (0 : EnergySpace P).z = 0 := by rfl
@[simp] theorem zero_φ : (0 : EnergySpace P).φ = 0 := by rfl
@[simp] theorem zero_η : (0 : EnergySpace P).η = 0 := by rfl
@[simp] theorem zero_ψ : (0 : EnergySpace P).ψ = 0 := by rfl
@[simp] theorem zero_ξ : (0 : EnergySpace P).ξ = 0 := by rfl
@[simp] theorem add_u (U V : EnergySpace P) : (U + V).u = U.u + V.u := by rfl
@[simp] theorem add_v (U V : EnergySpace P) : (U + V).v = U.v + V.v := by rfl
@[simp] theorem add_y (U V : EnergySpace P) : (U + V).y = U.y + V.y := by rfl
@[simp] theorem add_z (U V : EnergySpace P) : (U + V).z = U.z + V.z := by rfl
@[simp] theorem add_φ (U V : EnergySpace P) : (U + V).φ = U.φ + V.φ := by rfl
@[simp] theorem add_η (U V : EnergySpace P) : (U + V).η = U.η + V.η := by rfl
@[simp] theorem add_ψ (U V : EnergySpace P) : (U + V).ψ = U.ψ + V.ψ := by rfl
@[simp] theorem add_ξ (U V : EnergySpace P) : (U + V).ξ = U.ξ + V.ξ := by rfl
@[simp] theorem sub_u (U V : EnergySpace P) : (U - V).u = U.u - V.u := by rfl
@[simp] theorem sub_v (U V : EnergySpace P) : (U - V).v = U.v - V.v := by rfl
@[simp] theorem sub_y (U V : EnergySpace P) : (U - V).y = U.y - V.y := by rfl
@[simp] theorem sub_z (U V : EnergySpace P) : (U - V).z = U.z - V.z := by rfl
@[simp] theorem sub_φ (U V : EnergySpace P) : (U - V).φ = U.φ - V.φ := by rfl
@[simp] theorem sub_η (U V : EnergySpace P) : (U - V).η = U.η - V.η := by rfl
@[simp] theorem sub_ψ (U V : EnergySpace P) : (U - V).ψ = U.ψ - V.ψ := by rfl
@[simp] theorem sub_ξ (U V : EnergySpace P) : (U - V).ξ = U.ξ - V.ξ := by rfl
@[simp] theorem neg_u (U : EnergySpace P) : (-U).u = -U.u := by rfl
@[simp] theorem neg_v (U : EnergySpace P) : (-U).v = -U.v := by rfl
@[simp] theorem neg_y (U : EnergySpace P) : (-U).y = -U.y := by rfl
@[simp] theorem neg_z (U : EnergySpace P) : (-U).z = -U.z := by rfl
@[simp] theorem neg_φ (U : EnergySpace P) : (-U).φ = -U.φ := by rfl
@[simp] theorem neg_η (U : EnergySpace P) : (-U).η = -U.η := by rfl
@[simp] theorem neg_ψ (U : EnergySpace P) : (-U).ψ = -U.ψ := by rfl
@[simp] theorem neg_ξ (U : EnergySpace P) : (-U).ξ = -U.ξ := by rfl
@[simp] theorem smul_u (c : ℂ) (U : EnergySpace P) : (c • U).u = c • U.u := by rfl
@[simp] theorem smul_v (c : ℂ) (U : EnergySpace P) : (c • U).v = c • U.v := by rfl
@[simp] theorem smul_y (c : ℂ) (U : EnergySpace P) : (c • U).y = c • U.y := by rfl
@[simp] theorem smul_z (c : ℂ) (U : EnergySpace P) : (c • U).z = c • U.z := by rfl
@[simp] theorem smul_φ (c : ℂ) (U : EnergySpace P) : (c • U).φ = c • U.φ := by rfl
@[simp] theorem smul_η (c : ℂ) (U : EnergySpace P) : (c • U).η = c • U.η := by rfl
@[simp] theorem smul_ψ (c : ℂ) (U : EnergySpace P) : (c • U).ψ = c • U.ψ := by rfl
@[simp] theorem smul_ξ (c : ℂ) (U : EnergySpace P) : (c • U).ξ = c • U.ξ := by rfl
end EnergySpace

instance instAddCommGroupEnergySpace (P : TransmissionCoefficients) :
    AddCommGroup (EnergySpace P) :=
  (toAmbientFun_injective P).addCommGroup toAmbientFun (by rfl) (fun _ _ ↦ by rfl)
    (fun _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

instance instModuleComplexEnergySpace (P : TransmissionCoefficients) :
    Module ℂ (EnergySpace P) :=
  (toAmbientFun_injective P).module ℂ ⟨⟨toAmbientFun, by rfl⟩, fun _ _ ↦ by rfl⟩
    (fun _ _ ↦ by rfl)

/-- Uncoupled kinetic + potential squared norm on `EnergySpace P`. -/
def rawNormSq (P : TransmissionCoefficients) (U : EnergySpace P) : ℝ :=
  P.a₁ * ‖derivIntervalL 0 P.L₀ U.u.1‖ ^ 2 + ‖U.v‖ ^ 2 + ‖derivIntervalL 0 P.L₀ U.y.1‖ ^ 2 +
    ‖U.z‖ ^ 2 + P.a₂ * ‖derivIntervalL P.L₀ P.L U.φ.1‖ ^ 2 + ‖U.η‖ ^ 2 +
    ‖derivIntervalL P.L₀ P.L U.ψ.1‖ ^ 2 + ‖U.ξ‖ ^ 2

theorem rawNormSq_def (P : TransmissionCoefficients) (U : EnergySpace P) :
    rawNormSq P U =
      P.a₁ * ‖derivIntervalL 0 P.L₀ U.u.1‖ ^ 2 + ‖U.v‖ ^ 2 + ‖derivIntervalL 0 P.L₀ U.y.1‖ ^ 2 +
        ‖U.z‖ ^ 2 + P.a₂ * ‖derivIntervalL P.L₀ P.L U.φ.1‖ ^ 2 + ‖U.η‖ ^ 2 +
        ‖derivIntervalL P.L₀ P.L U.ψ.1‖ ^ 2 + ‖U.ξ‖ ^ 2 := by rfl

theorem rawNormSq_nonneg (P : TransmissionCoefficients) (U : EnergySpace P) :
    0 ≤ rawNormSq P U := by
  unfold rawNormSq; have := P.a₁_pos.le; have := P.a₂_pos.le; positivity

private lemma c₁MulL_self_adj {P : TransmissionCoefficients} (f g : L2Interval 0 P.L₀) :
    ⟪c₁MulL P f, g⟫_ℂ = ⟪f, c₁MulL P g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [c₁MulL_ae P f, c₁MulL_ae P g] with x hf hg
  change ⟪c₁MulL P f x, g x⟫_ℂ = ⟪f x, c₁MulL P g x⟫_ℂ
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

private lemma inner_c₁MulL_eq_integral (P : TransmissionCoefficients) (f g : L2Interval 0 P.L₀) :
    ⟪c₁MulL P g, f⟫_ℂ =
      ∫ x in Ioo 0 P.L₀, (P.c₁Fun x : ℂ) * (f x * starRingEnd ℂ (g x)) := by
  rw [L2.inner_def]; refine integral_congr_ae ((c₁MulL_ae P g).mono fun x hx ↦ ?_)
  change ⟪c₁MulL P g x, f x⟫_ℂ = _
  rw [hx, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

private lemma coupling_inner_eq_integral (P : TransmissionCoefficients) (U : EnergySpace P) :
    (⟪c₁MulL P (valueIntervalL 0 P.L₀ U.u.1), valueIntervalL 0 P.L₀ U.y.1⟫_ℂ +
      ⟪c₁MulL P (valueIntervalL 0 P.L₀ U.y.1), valueIntervalL 0 P.L₀ U.u.1⟫_ℂ).re =
      2 * (∫ x in Ioo 0 P.L₀, (P.c₁Fun x : ℂ) *
        (valueIntervalL 0 P.L₀ U.u.1 x * starRingEnd ℂ (valueIntervalL 0 P.L₀ U.y.1 x))).re := by
  have h1 : ⟪c₁MulL P (valueIntervalL 0 P.L₀ U.u.1), valueIntervalL 0 P.L₀ U.y.1⟫_ℂ =
      starRingEnd ℂ ⟪c₁MulL P (valueIntervalL 0 P.L₀ U.y.1), valueIntervalL 0 P.L₀ U.u.1⟫_ℂ := by
    rw [c₁MulL_self_adj, inner_conj_symm]
  rw [h1, inner_c₁MulL_eq_integral, Complex.add_re, Complex.conj_re]; ring

private lemma abs_coupling_le (P : TransmissionCoefficients) (U : EnergySpace P) :
    |2 * (∫ x in Ioo 0 P.L₀, (P.c₁Fun x : ℂ) *
        (valueIntervalL 0 P.L₀ U.u.1 x * starRingEnd ℂ (valueIntervalL 0 P.L₀ U.y.1 x))).re| ≤
      P.couplingRatio * (P.a₁ * ‖derivIntervalL 0 P.L₀ U.u.1‖ ^ 2 +
        ‖derivIntervalL 0 P.L₀ U.y.1‖ ^ 2) := by
  rw [← inner_c₁MulL_eq_integral, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnorm : ‖c₁MulL P (valueIntervalL 0 P.L₀ U.y.1)‖ ≤
      |P.c₁| * ‖valueIntervalL 0 P.L₀ U.y.1‖ := by
    have hsq : ‖c₁MulL P (valueIntervalL 0 P.L₀ U.y.1)‖ ^ 2 ≤
        (|P.c₁| * ‖valueIntervalL 0 P.L₀ U.y.1‖) ^ 2 := by
      rw [mul_pow, ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
        ← MeasureTheory.integral_const_mul]
      refine integral_mono_ae (Lp.memLp _).norm.integrable_sq
        ((Lp.memLp _).norm.integrable_sq.const_mul _) ?_
      filter_upwards [c₁MulL_ae P (valueIntervalL 0 P.L₀ U.y.1)] with x hx
      change ‖c₁MulL P (valueIntervalL 0 P.L₀ U.y.1) x‖ ^ 2 ≤ _
      rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (P.abs_c₁Fun_le x) 2) (sq_nonneg _)
    nlinarith [norm_nonneg (c₁MulL P (valueIntervalL 0 P.L₀ U.y.1)),
      mul_nonneg (abs_nonneg P.c₁) (norm_nonneg (valueIntervalL 0 P.L₀ U.y.1))]
  have hcs : |(⟪c₁MulL P (valueIntervalL 0 P.L₀ U.y.1), valueIntervalL 0 P.L₀ U.u.1⟫_ℂ).re| ≤
      |P.c₁| * ‖valueIntervalL 0 P.L₀ U.y.1‖ * ‖valueIntervalL 0 P.L₀ U.u.1‖ :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))
  have hp (w : ↥(h1LeftSubmodule P.L₀_pos)) : ‖valueIntervalL 0 P.L₀ w.1‖ ≤
      Real.sqrt (poincareConstLeft P.L₀) * ‖derivIntervalL 0 P.L₀ w.1‖ := by
    have h := poincare_h1Left P.L₀_pos w; rw [sub_zero, ← poincareConstLeft_def] at h
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (derivIntervalL 0 P.L₀ w.1)),
      ← Real.sqrt_mul P.poincareConstLeft_pos.le]; exact Real.sqrt_le_sqrt h
  have hmul := mul_le_mul (hp U.y) (hp U.u) (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hprod : 2 * (|P.c₁| * ‖valueIntervalL 0 P.L₀ U.y.1‖ * ‖valueIntervalL 0 P.L₀ U.u.1‖) ≤
      2 * |P.c₁| * poincareConstLeft P.L₀ *
        (‖derivIntervalL 0 P.L₀ U.u.1‖ * ‖derivIntervalL 0 P.L₀ U.y.1‖) := by
    calc 2 * (|P.c₁| * ‖valueIntervalL 0 P.L₀ U.y.1‖ * ‖valueIntervalL 0 P.L₀ U.u.1‖)
        = (2 * |P.c₁|) * (‖valueIntervalL 0 P.L₀ U.y.1‖ * ‖valueIntervalL 0 P.L₀ U.u.1‖) := by ring
      _ ≤ (2 * |P.c₁|) * ((Real.sqrt (poincareConstLeft P.L₀) * ‖derivIntervalL 0 P.L₀ U.y.1‖) *
            (Real.sqrt (poincareConstLeft P.L₀) * ‖derivIntervalL 0 P.L₀ U.u.1‖)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 2 * |P.c₁| * (Real.sqrt (poincareConstLeft P.L₀) * Real.sqrt (poincareConstLeft P.L₀)) *
            (‖derivIntervalL 0 P.L₀ U.u.1‖ * ‖derivIntervalL 0 P.L₀ U.y.1‖) := by ring
      _ = 2 * |P.c₁| * poincareConstLeft P.L₀ *
            (‖derivIntervalL 0 P.L₀ U.u.1‖ * ‖derivIntervalL 0 P.L₀ U.y.1‖) := by
          rw [Real.mul_self_sqrt P.poincareConstLeft_pos.le]
  have hyoung : 2 * (Real.sqrt P.a₁ * ‖derivIntervalL 0 P.L₀ U.u.1‖) *
      ‖derivIntervalL 0 P.L₀ U.y.1‖ ≤
      P.a₁ * ‖derivIntervalL 0 P.L₀ U.u.1‖ ^ 2 + ‖derivIntervalL 0 P.L₀ U.y.1‖ ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt P.a₁ * ‖derivIntervalL 0 P.L₀ U.u.1‖ -
      ‖derivIntervalL 0 P.L₀ U.y.1‖), Real.sq_sqrt P.a₁_pos.le]
  have hsa : Real.sqrt P.a₁ ≠ 0 := (Real.sqrt_pos.mpr P.a₁_pos).ne'
  calc 2 * |(⟪c₁MulL P (valueIntervalL 0 P.L₀ U.y.1), valueIntervalL 0 P.L₀ U.u.1⟫_ℂ).re|
      ≤ 2 * (|P.c₁| * ‖valueIntervalL 0 P.L₀ U.y.1‖ * ‖valueIntervalL 0 P.L₀ U.u.1‖) := by linarith
    _ ≤ 2 * |P.c₁| * poincareConstLeft P.L₀ *
          (‖derivIntervalL 0 P.L₀ U.u.1‖ * ‖derivIntervalL 0 P.L₀ U.y.1‖) := hprod
    _ = P.couplingRatio * (2 * (Real.sqrt P.a₁ * ‖derivIntervalL 0 P.L₀ U.u.1‖) *
          ‖derivIntervalL 0 P.L₀ U.y.1‖) := by rw [P.couplingRatio_def]; field_simp
    _ ≤ P.couplingRatio * (P.a₁ * ‖derivIntervalL 0 P.L₀ U.u.1‖ ^ 2 +
          ‖derivIntervalL 0 P.L₀ U.y.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hyoung P.couplingRatio_pos.le

private lemma inner_self_re_eq_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (w : H) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
  have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w)
  norm_cast at h

/-- Sesquilinear energy inner product on `EnergySpace P`. -/
def energyInnerForm (P : TransmissionCoefficients) (U V : EnergySpace P) : ℂ :=
  (P.a₁ : ℂ) * ⟪derivIntervalL 0 P.L₀ U.u.1, derivIntervalL 0 P.L₀ V.u.1⟫_ℂ + ⟪U.v, V.v⟫_ℂ +
    ⟪derivIntervalL 0 P.L₀ U.y.1, derivIntervalL 0 P.L₀ V.y.1⟫_ℂ + ⟪U.z, V.z⟫_ℂ +
    ⟪c₁MulL P (valueIntervalL 0 P.L₀ U.u.1), valueIntervalL 0 P.L₀ V.y.1⟫_ℂ +
    ⟪c₁MulL P (valueIntervalL 0 P.L₀ U.y.1), valueIntervalL 0 P.L₀ V.u.1⟫_ℂ +
    (P.a₂ : ℂ) * ⟪derivIntervalL P.L₀ P.L U.φ.1, derivIntervalL P.L₀ P.L V.φ.1⟫_ℂ +
    ⟪U.η, V.η⟫_ℂ + ⟪derivIntervalL P.L₀ P.L U.ψ.1, derivIntervalL P.L₀ P.L V.ψ.1⟫_ℂ +
    ⟪U.ξ, V.ξ⟫_ℂ

private lemma energyInnerForm_re_self_eq (P : TransmissionCoefficients) (U : EnergySpace P) :
    (energyInnerForm P U U).re = rawNormSq P U +
      2 * (∫ x in Ioo 0 P.L₀, (P.c₁Fun x : ℂ) *
        (valueIntervalL 0 P.L₀ U.u.1 x * starRingEnd ℂ (valueIntervalL 0 P.L₀ U.y.1 x))).re := by
  have hc := coupling_inner_eq_integral P U
  unfold energyInnerForm rawNormSq
  simp only [Complex.add_re, Complex.re_ofReal_mul, inner_self_re_eq_norm_sq] at hc ⊢
  linarith

private lemma energyInnerForm_bounds (P : TransmissionCoefficients) (U : EnergySpace P) :
    (1 - P.couplingRatio) * rawNormSq P U ≤ (energyInnerForm P U U).re ∧
      (energyInnerForm P U U).re ≤ (1 + P.couplingRatio) * rawNormSq P U := by
  have heq := energyInnerForm_re_self_eq P U
  have habs := abs_le.mp (abs_coupling_le P U)
  have hsub : P.a₁ * ‖derivIntervalL 0 P.L₀ U.u.1‖ ^ 2 + ‖derivIntervalL 0 P.L₀ U.y.1‖ ^ 2 ≤
      rawNormSq P U := by
    unfold rawNormSq
    have t5 : 0 ≤ P.a₂ * ‖derivIntervalL P.L₀ P.L U.φ.1‖ ^ 2 :=
      mul_nonneg P.a₂_pos.le (sq_nonneg _)
    linarith [sq_nonneg ‖U.v‖, sq_nonneg ‖U.z‖, sq_nonneg ‖U.η‖,
      sq_nonneg ‖derivIntervalL P.L₀ P.L U.ψ.1‖, sq_nonneg ‖U.ξ‖]
  have hθ := mul_le_mul_of_nonneg_left hsub P.couplingRatio_pos.le
  exact ⟨by linarith, by linarith⟩

private lemma h1Left_eq_zero_of_deriv_sq_zero {a b : ℝ} (hab : a < b)
    (u : ↥(h1LeftSubmodule hab)) (h : ‖derivIntervalL a b u.1‖ ^ 2 = 0) : u = 0 := by
  have hv := poincare_h1Left hab u; rw [h, mul_zero] at hv
  exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by rw [norm_h1Interval_sq_eq]; linarith [sq_nonneg ‖valueIntervalL a b u.1‖])))

private lemma h1Right_eq_zero_of_deriv_sq_zero {a b : ℝ} (hab : a < b)
    (φ : ↥(h1RightSubmodule hab)) (h : ‖derivIntervalL a b φ.1‖ ^ 2 = 0) : φ = 0 := by
  have hv := poincare_h1Right hab φ; rw [h, mul_zero] at hv
  exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by rw [norm_h1Interval_sq_eq]; linarith [sq_nonneg ‖valueIntervalL a b φ.1‖])))

private lemma nonneg_sum8_eq_zero {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : ℝ}
    (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃) (h₄ : 0 ≤ x₄)
    (h₅ : 0 ≤ x₅) (h₆ : 0 ≤ x₆) (h₇ : 0 ≤ x₇) (h₈ : 0 ≤ x₈)
    (hsum : x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈ = 0) :
    x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 ∧ x₅ = 0 ∧ x₆ = 0 ∧ x₇ = 0 ∧ x₈ = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith,
   by linarith, by linarith, by linarith, by linarith⟩

theorem energyInnerForm_definite (P : TransmissionCoefficients) (U : EnergySpace P)
    (h0 : energyInnerForm P U U = 0) : U = 0 := by
  have hraw : rawNormSq P U = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right ((energyInnerForm_bounds P U).1.trans (by rw [h0]; simp))
      P.one_sub_couplingRatio_pos) (rawNormSq_nonneg P U)
  have hz := nonneg_sum8_eq_zero (mul_nonneg P.a₁_pos.le (sq_nonneg _)) (sq_nonneg _)
    (sq_nonneg _) (sq_nonneg _) (mul_nonneg P.a₂_pos.le (sq_nonneg _)) (sq_nonneg _)
    (sq_nonneg _) (sq_nonneg _) hraw
  have hu0 := h1Left_eq_zero_of_deriv_sq_zero P.L₀_pos U.u
    ((mul_eq_zero.mp hz.1).resolve_left P.a₁_pos.ne')
  have hv0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz.2.1)
  have hy0 := h1Left_eq_zero_of_deriv_sq_zero P.L₀_pos U.y hz.2.2.1
  have hz0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz.2.2.2.1)
  have hφ0 := h1Right_eq_zero_of_deriv_sq_zero P.L₀_lt_L U.φ
    ((mul_eq_zero.mp hz.2.2.2.2.1).resolve_left P.a₂_pos.ne')
  have hη0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz.2.2.2.2.2.1)
  have hψ0 := h1Right_eq_zero_of_deriv_sq_zero P.L₀_lt_L U.ψ hz.2.2.2.2.2.2.1
  have hξ0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz.2.2.2.2.2.2.2)
  exact toAmbientFun_injective P (by simp [toAmbientFun, hu0, hv0, hy0, hz0, hφ0, hη0, hψ0, hξ0])

theorem energyInnerForm_conj_symm (P : TransmissionCoefficients) (U V : EnergySpace P) :
    starRingEnd ℂ (energyInnerForm P V U) = energyInnerForm P U V := by
  unfold energyInnerForm
  simp only [map_add, map_mul, Complex.conj_ofReal, inner_conj_symm]
  rw [← c₁MulL_self_adj (valueIntervalL 0 P.L₀ U.u.1) (valueIntervalL 0 P.L₀ V.y.1),
    ← c₁MulL_self_adj (valueIntervalL 0 P.L₀ U.y.1) (valueIntervalL 0 P.L₀ V.u.1)]; ring

theorem energyInnerForm_re_nonneg (P : TransmissionCoefficients) (U : EnergySpace P) :
    0 ≤ (energyInnerForm P U U).re :=
  (mul_nonneg P.one_sub_couplingRatio_pos.le (rawNormSq_nonneg P U)).trans
    (energyInnerForm_bounds P U).1

theorem energyInnerForm_add_left (P : TransmissionCoefficients) (U V W : EnergySpace P) :
    energyInnerForm P (U + V) W = energyInnerForm P U W + energyInnerForm P V W := by
  unfold energyInnerForm
  simp only [EnergySpace.add_u, EnergySpace.add_v, EnergySpace.add_y, EnergySpace.add_z,
    EnergySpace.add_φ, EnergySpace.add_η, EnergySpace.add_ψ, EnergySpace.add_ξ,
    Submodule.coe_add, map_add, inner_add_left]; ring

theorem energyInnerForm_smul_left (P : TransmissionCoefficients) (U V : EnergySpace P) (r : ℂ) :
    energyInnerForm P (r • U) V = starRingEnd ℂ r * energyInnerForm P U V := by
  unfold energyInnerForm
  simp only [EnergySpace.smul_u, EnergySpace.smul_v, EnergySpace.smul_y, EnergySpace.smul_z,
    EnergySpace.smul_φ, EnergySpace.smul_η, EnergySpace.smul_ψ, EnergySpace.smul_ξ,
    Submodule.coe_smul_of_tower, map_smul, inner_smul_left]; ring

/-- Pre-Hilbert `InnerProductSpace.Core` structure on `EnergySpace P`. -/
@[instance_reducible] def energyCore (P : TransmissionCoefficients) :
    InnerProductSpace.Core ℂ (EnergySpace P) where
  inner := energyInnerForm P
  conj_inner_symm := energyInnerForm_conj_symm P
  re_inner_nonneg := energyInnerForm_re_nonneg P
  definite := energyInnerForm_definite P
  add_left := energyInnerForm_add_left P
  smul_left := energyInnerForm_smul_left P

instance instNormedAddCommGroupEnergySpace (P : TransmissionCoefficients) :
    NormedAddCommGroup (EnergySpace P) :=
  (energyCore P).toNormedAddCommGroup

instance instInnerProductSpaceComplexEnergySpace (P : TransmissionCoefficients) :
    InnerProductSpace ℂ (EnergySpace P) :=
  InnerProductSpace.ofCore (energyCore P).toCore

instance instInnerProductSpaceRealEnergySpace (P : TransmissionCoefficients) :
    InnerProductSpace ℝ (EnergySpace P) := InnerProductSpace.complexToReal

theorem energyInner_eq (P : TransmissionCoefficients) (U V : EnergySpace P) :
    ⟪U, V⟫_ℂ =
      (P.a₁ : ℂ) * ⟪derivIntervalL 0 P.L₀ U.u.1, derivIntervalL 0 P.L₀ V.u.1⟫_ℂ + ⟪U.v, V.v⟫_ℂ +
        ⟪derivIntervalL 0 P.L₀ U.y.1, derivIntervalL 0 P.L₀ V.y.1⟫_ℂ + ⟪U.z, V.z⟫_ℂ +
        ⟪c₁MulL P (valueIntervalL 0 P.L₀ U.u.1), valueIntervalL 0 P.L₀ V.y.1⟫_ℂ +
        ⟪c₁MulL P (valueIntervalL 0 P.L₀ U.y.1), valueIntervalL 0 P.L₀ V.u.1⟫_ℂ +
        (P.a₂ : ℂ) * ⟪derivIntervalL P.L₀ P.L U.φ.1, derivIntervalL P.L₀ P.L V.φ.1⟫_ℂ +
        ⟪U.η, V.η⟫_ℂ + ⟪derivIntervalL P.L₀ P.L U.ψ.1, derivIntervalL P.L₀ P.L V.ψ.1⟫_ℂ +
        ⟪U.ξ, V.ξ⟫_ℂ := by rfl

/-- Squared energy norm formula on `\mathcal{H}` matching the source paper's definition. -/
theorem energyNorm_sq_eq (P : TransmissionCoefficients) (U : EnergySpace P) :
    ‖U‖ ^ 2 = P.a₁ * ‖derivIntervalL 0 P.L₀ U.u.1‖ ^ 2 + ‖U.v‖ ^ 2 +
      ‖derivIntervalL 0 P.L₀ U.y.1‖ ^ 2 + ‖U.z‖ ^ 2 +
      2 * (∫ x in Ioo 0 P.L₀, (P.c₁Fun x : ℂ) *
        (valueIntervalL 0 P.L₀ U.u.1 x * starRingEnd ℂ (valueIntervalL 0 P.L₀ U.y.1 x))).re +
      P.a₂ * ‖derivIntervalL P.L₀ P.L U.φ.1‖ ^ 2 + ‖U.η‖ ^ 2 +
      ‖derivIntervalL P.L₀ P.L U.ψ.1‖ ^ 2 + ‖U.ξ‖ ^ 2 := by
  rw [← inner_self_re_eq_norm_sq U]
  change (energyInnerForm P U U).re = _
  rw [energyInnerForm_re_self_eq, rawNormSq]; ring

/-- Two-sided equivalence between `‖U‖²` and the uncoupled squared norm `rawNormSq P U`. -/
theorem rawNormSq_equiv_energyNorm_sq (P : TransmissionCoefficients) (U : EnergySpace P) :
    (1 - P.couplingRatio) * rawNormSq P U ≤ ‖U‖ ^ 2 ∧
      ‖U‖ ^ 2 ≤ (1 + P.couplingRatio) * rawNormSq P U := by
  rw [← inner_self_re_eq_norm_sq U]
  exact energyInnerForm_bounds P U

/-- Total mechanical energy `E(U) = (1 / 2) ‖U‖²_{\mathcal{H}}`. -/
def systemEnergy (P : TransmissionCoefficients) (U : EnergySpace P) : ℝ := (1 / 2) * ‖U‖ ^ 2
theorem systemEnergy_def (P : TransmissionCoefficients) (U : EnergySpace P) :
    systemEnergy P U = (1 / 2) * ‖U‖ ^ 2 := by rfl

private lemma h1Left_norm_sq_le {a b : ℝ} (hab : a < b) (u : ↥(h1LeftSubmodule hab)) :
    ‖u‖ ^ 2 ≤ (1 + 4 * (b - a) ^ 2 / Real.pi ^ 2) * ‖derivIntervalL a b u.1‖ ^ 2 := by
  change ‖u.1‖ ^ 2 ≤ _; rw [norm_h1Interval_sq_eq]; linarith [poincare_h1Left hab u]

private lemma h1Right_norm_sq_le {a b : ℝ} (hab : a < b) (φ : ↥(h1RightSubmodule hab)) :
    ‖φ‖ ^ 2 ≤ (1 + 4 * (b - a) ^ 2 / Real.pi ^ 2) * ‖derivIntervalL a b φ.1‖ ^ 2 := by
  change ‖φ.1‖ ^ 2 ≤ _; rw [norm_h1Interval_sq_eq]; linarith [poincare_h1Right hab φ]

private lemma rawNormSq_terms_le (P : TransmissionCoefficients) (U : EnergySpace P) :
    P.a₁ * ‖derivIntervalL 0 P.L₀ U.u.1‖ ^ 2 ≤ rawNormSq P U ∧
    ‖U.v‖ ^ 2 ≤ rawNormSq P U ∧ ‖derivIntervalL 0 P.L₀ U.y.1‖ ^ 2 ≤ rawNormSq P U ∧
    ‖U.z‖ ^ 2 ≤ rawNormSq P U ∧ P.a₂ * ‖derivIntervalL P.L₀ P.L U.φ.1‖ ^ 2 ≤ rawNormSq P U ∧
    ‖U.η‖ ^ 2 ≤ rawNormSq P U ∧ ‖derivIntervalL P.L₀ P.L U.ψ.1‖ ^ 2 ≤ rawNormSq P U ∧
    ‖U.ξ‖ ^ 2 ≤ rawNormSq P U := by
  unfold rawNormSq
  have t1 := mul_nonneg P.a₁_pos.le (sq_nonneg ‖derivIntervalL 0 P.L₀ U.u.1‖)
  have s2 := sq_nonneg ‖U.v‖; have s3 := sq_nonneg ‖derivIntervalL 0 P.L₀ U.y.1‖
  have s4 := sq_nonneg ‖U.z‖
  have t5 := mul_nonneg P.a₂_pos.le (sq_nonneg ‖derivIntervalL P.L₀ P.L U.φ.1‖)
  have s6 := sq_nonneg ‖U.η‖; have s7 := sq_nonneg ‖derivIntervalL P.L₀ P.L U.ψ.1‖
  have s8 := sq_nonneg ‖U.ξ‖
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private lemma coord_norm_le {X : Type*} [SeminormedAddCommGroup X]
    {P : TransmissionCoefficients} (f : EnergySpace P → X) {K : ℝ} (hK : 0 ≤ K)
    (hsq : ∀ U, ‖f U‖ ^ 2 ≤ K * rawNormSq P U) (U : EnergySpace P) :
    ‖f U‖ ≤ Real.sqrt (K / (1 - P.couplingRatio)) * ‖U‖ := by
  have hpos := P.one_sub_couplingRatio_pos
  have h1 : ‖f U‖ ^ 2 ≤ (K / (1 - P.couplingRatio)) * ‖U‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (rawNormSq_equiv_energyNorm_sq P U).1
      (div_nonneg hK hpos.le)
    have heq : (K / (1 - P.couplingRatio)) * ((1 - P.couplingRatio) * rawNormSq P U) =
        K * rawNormSq P U := by field_simp
    rw [heq] at hmul; exact (hsq U).trans hmul
  rw [← Real.sqrt_sq (norm_nonneg (f U)), ← Real.sqrt_sq (norm_nonneg U),
    ← Real.sqrt_mul (div_nonneg hK hpos.le)]; exact Real.sqrt_le_sqrt h1

/-- Continuous `ℂ`-linear projection `U ↦ U.u` from `EnergySpace P` to `H¹_L(0, L₀)`. -/
def uProjL (P : TransmissionCoefficients) : EnergySpace P →L[ℂ] ↥(h1LeftSubmodule P.L₀_pos) :=
  LinearMap.mkContinuous
    { toFun := EnergySpace.u, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
    (Real.sqrt (((1 + 4 * (P.L₀ - 0) ^ 2 / Real.pi ^ 2) / P.a₁) / (1 - P.couplingRatio)))
    (coord_norm_le EnergySpace.u (div_nonneg (by positivity) P.a₁_pos.le) fun U ↦ by
      have h3 := mul_le_mul_of_nonneg_left (rawNormSq_terms_le P U).1
        (div_nonneg (by positivity : 0 ≤ 1 + 4 * (P.L₀ - 0) ^ 2 / Real.pi ^ 2) P.a₁_pos.le)
      have heq : ((1 + 4 * (P.L₀ - 0) ^ 2 / Real.pi ^ 2) / P.a₁) *
          (P.a₁ * ‖derivIntervalL 0 P.L₀ U.u.1‖ ^ 2) =
          (1 + 4 * (P.L₀ - 0) ^ 2 / Real.pi ^ 2) * ‖derivIntervalL 0 P.L₀ U.u.1‖ ^ 2 := by
        have := P.a₁_pos.ne'; field_simp
      rw [heq] at h3; exact (h1Left_norm_sq_le P.L₀_pos U.u).trans h3)

/-- Continuous `ℂ`-linear projection `U ↦ U.v` from `EnergySpace P` to `L²(0, L₀)`. -/
def vProjL (P : TransmissionCoefficients) : EnergySpace P →L[ℂ] L2Interval 0 P.L₀ :=
  LinearMap.mkContinuous
    { toFun := EnergySpace.v, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
    (Real.sqrt (1 / (1 - P.couplingRatio)))
    (coord_norm_le EnergySpace.v zero_le_one fun U ↦ by
      simpa using (rawNormSq_terms_le P U).2.1)

/-- Continuous `ℂ`-linear projection `U ↦ U.y` from `EnergySpace P` to `H¹_L(0, L₀)`. -/
def yProjL (P : TransmissionCoefficients) : EnergySpace P →L[ℂ] ↥(h1LeftSubmodule P.L₀_pos) :=
  LinearMap.mkContinuous
    { toFun := EnergySpace.y, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
    (Real.sqrt ((1 + 4 * (P.L₀ - 0) ^ 2 / Real.pi ^ 2) / (1 - P.couplingRatio)))
    (coord_norm_le EnergySpace.y (by positivity) fun U ↦
      (h1Left_norm_sq_le P.L₀_pos U.y).trans
        (mul_le_mul_of_nonneg_left (rawNormSq_terms_le P U).2.2.1 (by positivity)))

/-- Continuous `ℂ`-linear projection `U ↦ U.z` from `EnergySpace P` to `L²(0, L₀)`. -/
def zProjL (P : TransmissionCoefficients) : EnergySpace P →L[ℂ] L2Interval 0 P.L₀ :=
  LinearMap.mkContinuous
    { toFun := EnergySpace.z, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
    (Real.sqrt (1 / (1 - P.couplingRatio)))
    (coord_norm_le EnergySpace.z zero_le_one fun U ↦ by
      simpa using (rawNormSq_terms_le P U).2.2.2.1)

/-- Continuous `ℂ`-linear projection `U ↦ U.φ` from `EnergySpace P` to `H¹_R(L₀, L)`. -/
def φProjL (P : TransmissionCoefficients) : EnergySpace P →L[ℂ] ↥(h1RightSubmodule P.L₀_lt_L) :=
  LinearMap.mkContinuous
    { toFun := EnergySpace.φ, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
    (Real.sqrt (((1 + 4 * (P.L - P.L₀) ^ 2 / Real.pi ^ 2) / P.a₂) / (1 - P.couplingRatio)))
    (coord_norm_le EnergySpace.φ (div_nonneg (by positivity) P.a₂_pos.le) fun U ↦ by
      have h3 := mul_le_mul_of_nonneg_left (rawNormSq_terms_le P U).2.2.2.2.1
        (div_nonneg (by positivity : 0 ≤ 1 + 4 * (P.L - P.L₀) ^ 2 / Real.pi ^ 2) P.a₂_pos.le)
      have heq : ((1 + 4 * (P.L - P.L₀) ^ 2 / Real.pi ^ 2) / P.a₂) *
          (P.a₂ * ‖derivIntervalL P.L₀ P.L U.φ.1‖ ^ 2) =
          (1 + 4 * (P.L - P.L₀) ^ 2 / Real.pi ^ 2) * ‖derivIntervalL P.L₀ P.L U.φ.1‖ ^ 2 := by
        have := P.a₂_pos.ne'; field_simp
      rw [heq] at h3; exact (h1Right_norm_sq_le P.L₀_lt_L U.φ).trans h3)

/-- Continuous `ℂ`-linear projection `U ↦ U.η` from `EnergySpace P` to `L²(L₀, L)`. -/
def ηProjL (P : TransmissionCoefficients) : EnergySpace P →L[ℂ] L2Interval P.L₀ P.L :=
  LinearMap.mkContinuous
    { toFun := EnergySpace.η, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
    (Real.sqrt (1 / (1 - P.couplingRatio)))
    (coord_norm_le EnergySpace.η zero_le_one fun U ↦ by
      simpa using (rawNormSq_terms_le P U).2.2.2.2.2.1)

/-- Continuous `ℂ`-linear projection `U ↦ U.ψ` from `EnergySpace P` to `H¹_R(L₀, L)`. -/
def ψProjL (P : TransmissionCoefficients) : EnergySpace P →L[ℂ] ↥(h1RightSubmodule P.L₀_lt_L) :=
  LinearMap.mkContinuous
    { toFun := EnergySpace.ψ, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
    (Real.sqrt ((1 + 4 * (P.L - P.L₀) ^ 2 / Real.pi ^ 2) / (1 - P.couplingRatio)))
    (coord_norm_le EnergySpace.ψ (by positivity) fun U ↦
      (h1Right_norm_sq_le P.L₀_lt_L U.ψ).trans
        (mul_le_mul_of_nonneg_left (rawNormSq_terms_le P U).2.2.2.2.2.2.1 (by positivity)))

/-- Continuous `ℂ`-linear projection `U ↦ U.ξ` from `EnergySpace P` to `L²(L₀, L)`. -/
def ξProjL (P : TransmissionCoefficients) : EnergySpace P →L[ℂ] L2Interval P.L₀ P.L :=
  LinearMap.mkContinuous
    { toFun := EnergySpace.ξ, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
    (Real.sqrt (1 / (1 - P.couplingRatio)))
    (coord_norm_le EnergySpace.ξ zero_le_one fun U ↦ by
      simpa using (rawNormSq_terms_le P U).2.2.2.2.2.2.2)

@[simp] theorem uProjL_apply (P : TransmissionCoefficients) (U : EnergySpace P) :
    uProjL P U = U.u := by rfl
@[simp] theorem vProjL_apply (P : TransmissionCoefficients) (U : EnergySpace P) :
    vProjL P U = U.v := by rfl
@[simp] theorem yProjL_apply (P : TransmissionCoefficients) (U : EnergySpace P) :
    yProjL P U = U.y := by rfl
@[simp] theorem zProjL_apply (P : TransmissionCoefficients) (U : EnergySpace P) :
    zProjL P U = U.z := by rfl
@[simp] theorem φProjL_apply (P : TransmissionCoefficients) (U : EnergySpace P) :
    φProjL P U = U.φ := by rfl
@[simp] theorem ηProjL_apply (P : TransmissionCoefficients) (U : EnergySpace P) :
    ηProjL P U = U.η := by rfl
@[simp] theorem ψProjL_apply (P : TransmissionCoefficients) (U : EnergySpace P) :
    ψProjL P U = U.ψ := by rfl
@[simp] theorem ξProjL_apply (P : TransmissionCoefficients) (U : EnergySpace P) :
    ξProjL P U = U.ξ := by rfl

private lemma tendsto_norm_sq_sub_zero {X : Type*} [SeminormedAddCommGroup X] {f : ℕ → X} {x : X}
    (hf : Tendsto f atTop (𝓝 x)) : Tendsto (fun n ↦ ‖f n - x‖ ^ 2) atTop (𝓝 0) := by
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hf).pow 2

instance instCompleteSpaceEnergySpace (P : TransmissionCoefficients) :
    CompleteSpace (EnergySpace P) :=
  Metric.complete_of_cauchySeq_tendsto fun s hs ↦ by
    obtain ⟨u₀, hu₀⟩ :=
      cauchySeq_tendsto_of_complete ((uProjL P).uniformContinuous.comp_cauchySeq hs)
    obtain ⟨v₀, hv₀⟩ :=
      cauchySeq_tendsto_of_complete ((vProjL P).uniformContinuous.comp_cauchySeq hs)
    obtain ⟨y₀, hy₀⟩ :=
      cauchySeq_tendsto_of_complete ((yProjL P).uniformContinuous.comp_cauchySeq hs)
    obtain ⟨z₀, hz₀⟩ :=
      cauchySeq_tendsto_of_complete ((zProjL P).uniformContinuous.comp_cauchySeq hs)
    obtain ⟨φ₀, hφ₀⟩ :=
      cauchySeq_tendsto_of_complete ((φProjL P).uniformContinuous.comp_cauchySeq hs)
    obtain ⟨η₀, hη₀⟩ :=
      cauchySeq_tendsto_of_complete ((ηProjL P).uniformContinuous.comp_cauchySeq hs)
    obtain ⟨ψ₀, hψ₀⟩ :=
      cauchySeq_tendsto_of_complete ((ψProjL P).uniformContinuous.comp_cauchySeq hs)
    obtain ⟨ξ₀, hξ₀⟩ :=
      cauchySeq_tendsto_of_complete ((ξProjL P).uniformContinuous.comp_cauchySeq hs)
    have hu_tr : evalRightL P.L₀_pos u₀.1 = evalLeftL P.L₀_lt_L φ₀.1 :=
      tendsto_nhds_unique
        ((((evalRightL P.L₀_pos).continuous.comp continuous_subtype_val).tendsto u₀).comp hu₀)
        (((((evalLeftL P.L₀_lt_L).continuous.comp continuous_subtype_val).tendsto φ₀).comp
          hφ₀).congr fun n ↦ ((s n).u_trans).symm)
    have hy_tr : evalRightL P.L₀_pos y₀.1 = evalLeftL P.L₀_lt_L ψ₀.1 :=
      tendsto_nhds_unique
        ((((evalRightL P.L₀_pos).continuous.comp continuous_subtype_val).tendsto y₀).comp hy₀)
        (((((evalLeftL P.L₀_lt_L).continuous.comp continuous_subtype_val).tendsto ψ₀).comp
          hψ₀).congr fun n ↦ ((s n).y_trans).symm)
    let U₀ : EnergySpace P := ⟨u₀, v₀, y₀, z₀, φ₀, η₀, ψ₀, ξ₀, hu_tr, hy_tr⟩
    refine ⟨U₀, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have t1 : Tendsto (fun n ↦ P.a₁ * ‖derivIntervalL 0 P.L₀ (s n - U₀).u.1‖ ^ 2) atTop (𝓝 0) := by
      simpa [U₀, map_sub] using (tendsto_norm_sq_sub_zero
        ((((derivIntervalL 0 P.L₀).continuous.comp continuous_subtype_val).tendsto u₀).comp
          hu₀)).const_mul P.a₁
    have t2 : Tendsto (fun n ↦ ‖(s n - U₀).v‖ ^ 2) atTop (𝓝 0) :=
      tendsto_norm_sq_sub_zero hv₀
    have t3 : Tendsto (fun n ↦ ‖derivIntervalL 0 P.L₀ (s n - U₀).y.1‖ ^ 2) atTop (𝓝 0) := by
      simpa [U₀, map_sub] using tendsto_norm_sq_sub_zero
        ((((derivIntervalL 0 P.L₀).continuous.comp continuous_subtype_val).tendsto y₀).comp hy₀)
    have t4 : Tendsto (fun n ↦ ‖(s n - U₀).z‖ ^ 2) atTop (𝓝 0) :=
      tendsto_norm_sq_sub_zero hz₀
    have t5 : Tendsto (fun n ↦ P.a₂ * ‖derivIntervalL P.L₀ P.L (s n - U₀).φ.1‖ ^ 2)
        atTop (𝓝 0) := by
      simpa [U₀, map_sub] using (tendsto_norm_sq_sub_zero
        ((((derivIntervalL P.L₀ P.L).continuous.comp continuous_subtype_val).tendsto φ₀).comp
          hφ₀)).const_mul P.a₂
    have t6 : Tendsto (fun n ↦ ‖(s n - U₀).η‖ ^ 2) atTop (𝓝 0) :=
      tendsto_norm_sq_sub_zero hη₀
    have t7 : Tendsto (fun n ↦ ‖derivIntervalL P.L₀ P.L (s n - U₀).ψ.1‖ ^ 2) atTop (𝓝 0) := by
      simpa [U₀, map_sub] using tendsto_norm_sq_sub_zero
        ((((derivIntervalL P.L₀ P.L).continuous.comp continuous_subtype_val).tendsto ψ₀).comp hψ₀)
    have t8 : Tendsto (fun n ↦ ‖(s n - U₀).ξ‖ ^ 2) atTop (𝓝 0) :=
      tendsto_norm_sq_sub_zero hξ₀
    have traw : Tendsto (fun n ↦ rawNormSq P (s n - U₀)) atTop (𝓝 0) := by
      simpa [rawNormSq] using ((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add t8
    have tbound : Tendsto
        (fun n ↦ Real.sqrt ((1 + P.couplingRatio) * rawNormSq P (s n - U₀))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
        (by simpa using traw.const_mul (1 + P.couplingRatio))
    exact squeeze_zero (fun n ↦ norm_nonneg _)
      (fun n ↦ Real.le_sqrt_of_sq_le (rawNormSq_equiv_energyNorm_sq P (s n - U₀)).2) tbound

/-- Domain membership predicate `U ∈ D(\mathcal{A})` with `H²`/`H¹` regularity and transmission. -/
def InOperatorDomain (P : TransmissionCoefficients) (U : EnergySpace P) : Prop :=
  ∃ (hu : IsInH2 0 P.L₀ U.u.1) (hy : IsInH2 0 P.L₀ U.y.1)
    (hφ : IsInH2 P.L₀ P.L U.φ.1) (hψ : IsInH2 P.L₀ P.L U.ψ.1)
    (vH1 : ↥(h1LeftSubmodule P.L₀_pos)) (zH1 : ↥(h1LeftSubmodule P.L₀_pos))
    (ηH1 : ↥(h1RightSubmodule P.L₀_lt_L)) (ξH1 : ↥(h1RightSubmodule P.L₀_lt_L)),
    valueIntervalL 0 P.L₀ vH1.1 = U.v ∧ valueIntervalL 0 P.L₀ zH1.1 = U.z ∧
    valueIntervalL P.L₀ P.L ηH1.1 = U.η ∧ valueIntervalL P.L₀ P.L ξH1.1 = U.ξ ∧
    evalRightL P.L₀_pos vH1.1 = evalLeftL P.L₀_lt_L ηH1.1 ∧
    evalRightL P.L₀_pos zH1.1 = evalLeftL P.L₀_lt_L ξH1.1 ∧
    (P.a₁ : ℂ) * evalRightL P.L₀_pos (deriv1H2 hu) =
      (P.a₂ : ℂ) * evalLeftL P.L₀_lt_L (deriv1H2 hφ) ∧
    evalRightL P.L₀_pos (deriv1H2 hy) = evalLeftL P.L₀_lt_L (deriv1H2 hψ)

theorem inOperatorDomain_def (P : TransmissionCoefficients) (U : EnergySpace P) :
    InOperatorDomain P U =
      ∃ (hu : IsInH2 0 P.L₀ U.u.1) (hy : IsInH2 0 P.L₀ U.y.1)
        (hφ : IsInH2 P.L₀ P.L U.φ.1) (hψ : IsInH2 P.L₀ P.L U.ψ.1)
        (vH1 : ↥(h1LeftSubmodule P.L₀_pos)) (zH1 : ↥(h1LeftSubmodule P.L₀_pos))
        (ηH1 : ↥(h1RightSubmodule P.L₀_lt_L)) (ξH1 : ↥(h1RightSubmodule P.L₀_lt_L)),
        valueIntervalL 0 P.L₀ vH1.1 = U.v ∧ valueIntervalL 0 P.L₀ zH1.1 = U.z ∧
        valueIntervalL P.L₀ P.L ηH1.1 = U.η ∧ valueIntervalL P.L₀ P.L ξH1.1 = U.ξ ∧
        evalRightL P.L₀_pos vH1.1 = evalLeftL P.L₀_lt_L ηH1.1 ∧
        evalRightL P.L₀_pos zH1.1 = evalLeftL P.L₀_lt_L ξH1.1 ∧
        (P.a₁ : ℂ) * evalRightL P.L₀_pos (deriv1H2 hu) =
          (P.a₂ : ℂ) * evalLeftL P.L₀_lt_L (deriv1H2 hφ) ∧
        evalRightL P.L₀_pos (deriv1H2 hy) = evalLeftL P.L₀_lt_L (deriv1H2 hψ) := by rfl

private lemma inOperatorDomain_zero (P : TransmissionCoefficients) :
    InOperatorDomain P 0 :=
  ⟨IsInH2.zero _ _, IsInH2.zero _ _, IsInH2.zero _ _, IsInH2.zero _ _, 0, 0, 0, 0,
    by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

private lemma inOperatorDomain_add {P : TransmissionCoefficients} {U₁ U₂ : EnergySpace P}
    (h₁ : InOperatorDomain P U₁) (h₂ : InOperatorDomain P U₂) :
    InOperatorDomain P (U₁ + U₂) := by
  rcases h₁ with ⟨hu₁, hy₁, hφ₁, hψ₁, v₁, z₁, η₁, ξ₁, hv₁, hz₁, hη₁, hξ₁, hvt₁, hzt₁, huf₁, hyf₁⟩
  rcases h₂ with ⟨hu₂, hy₂, hφ₂, hψ₂, v₂, z₂, η₂, ξ₂, hv₂, hz₂, hη₂, hξ₂, hvt₂, hzt₂, huf₂, hyf₂⟩
  have hu' : IsInH2 0 P.L₀ (U₁ + U₂).u.1 := hu₁.add hu₂
  have hy' : IsInH2 0 P.L₀ (U₁ + U₂).y.1 := hy₁.add hy₂
  have hφ' : IsInH2 P.L₀ P.L (U₁ + U₂).φ.1 := hφ₁.add hφ₂
  have hψ' : IsInH2 P.L₀ P.L (U₁ + U₂).ψ.1 := hψ₁.add hψ₂
  refine ⟨hu', hy', hφ', hψ', v₁ + v₂, z₁ + z₂, η₁ + η₂, ξ₁ + ξ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Submodule.coe_add, map_add, hv₁, hv₂]; rfl
  · rw [Submodule.coe_add, map_add, hz₁, hz₂]; rfl
  · rw [Submodule.coe_add, map_add, hη₁, hη₂]; rfl
  · rw [Submodule.coe_add, map_add, hξ₁, hξ₂]; rfl
  · rw [Submodule.coe_add, Submodule.coe_add, map_add, map_add, hvt₁, hvt₂]
  · rw [Submodule.coe_add, Submodule.coe_add, map_add, map_add, hzt₁, hzt₂]
  · rw [deriv1H2_add hu₁ hu₂ hu', deriv1H2_add hφ₁ hφ₂ hφ', map_add, map_add, mul_add, mul_add,
      huf₁, huf₂]
  · rw [deriv1H2_add hy₁ hy₂ hy', deriv1H2_add hψ₁ hψ₂ hψ', map_add, map_add, hyf₁, hyf₂]

private lemma inOperatorDomain_smul {P : TransmissionCoefficients} (c : ℂ) {U : EnergySpace P}
    (h : InOperatorDomain P U) : InOperatorDomain P (c • U) := by
  rcases h with ⟨hu, hy, hφ, hψ, v, z, η, ξ, hv, hz, hη, hξ, hvt, hzt, huf, hyf⟩
  have hu' : IsInH2 0 P.L₀ (c • U).u.1 := hu.smul c
  have hy' : IsInH2 0 P.L₀ (c • U).y.1 := hy.smul c
  have hφ' : IsInH2 P.L₀ P.L (c • U).φ.1 := hφ.smul c
  have hψ' : IsInH2 P.L₀ P.L (c • U).ψ.1 := hψ.smul c
  refine ⟨hu', hy', hφ', hψ', c • v, c • z, c • η, c • ξ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Submodule.coe_smul, map_smul, hv]; rfl
  · rw [Submodule.coe_smul, map_smul, hz]; rfl
  · rw [Submodule.coe_smul, map_smul, hη]; rfl
  · rw [Submodule.coe_smul, map_smul, hξ]; rfl
  · rw [Submodule.coe_smul, Submodule.coe_smul, map_smul, map_smul, hvt]
  · rw [Submodule.coe_smul, Submodule.coe_smul, map_smul, map_smul, hzt]
  · rw [deriv1H2_smul c hu hu', deriv1H2_smul c hφ hφ', map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]; linear_combination c * huf
  · rw [deriv1H2_smul c hy hy', deriv1H2_smul c hψ hψ', map_smul, map_smul, hyf]

/-- Domain `D(\mathcal{A})` as a `ℂ`-linear submodule of `EnergySpace P`. -/
def operatorDomain (P : TransmissionCoefficients) : Submodule ℂ (EnergySpace P) where
  carrier := {U | InOperatorDomain P U}
  zero_mem' := inOperatorDomain_zero P
  add_mem' := inOperatorDomain_add
  smul_mem' := inOperatorDomain_smul

@[simp] theorem mem_operatorDomain_iff (P : TransmissionCoefficients) (U : EnergySpace P) :
    U ∈ operatorDomain P ↔ InOperatorDomain P U := by exact Iff.rfl

private lemma inDomUH2 {P : TransmissionCoefficients} {U : EnergySpace P}
    (hU : InOperatorDomain P U) : IsInH2 0 P.L₀ U.u.1 := hU.choose
private lemma inDomYH2 {P : TransmissionCoefficients} {U : EnergySpace P}
    (hU : InOperatorDomain P U) : IsInH2 0 P.L₀ U.y.1 := hU.choose_spec.choose
private lemma inDomPhiH2 {P : TransmissionCoefficients} {U : EnergySpace P}
    (hU : InOperatorDomain P U) : IsInH2 P.L₀ P.L U.φ.1 := hU.choose_spec.choose_spec.choose
private lemma inDomPsiH2 {P : TransmissionCoefficients} {U : EnergySpace P}
    (hU : InOperatorDomain P U) : IsInH2 P.L₀ P.L U.ψ.1 :=
  hU.choose_spec.choose_spec.choose_spec.choose
private def inDomVH1 {P : TransmissionCoefficients} {U : EnergySpace P}
    (hU : InOperatorDomain P U) : ↥(h1LeftSubmodule P.L₀_pos) :=
  hU.choose_spec.choose_spec.choose_spec.choose_spec.choose
private def inDomZH1 {P : TransmissionCoefficients} {U : EnergySpace P}
    (hU : InOperatorDomain P U) : ↥(h1LeftSubmodule P.L₀_pos) :=
  hU.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
private def inDomEtaH1 {P : TransmissionCoefficients} {U : EnergySpace P}
    (hU : InOperatorDomain P U) : ↥(h1RightSubmodule P.L₀_lt_L) :=
  hU.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
private def inDomXiH1 {P : TransmissionCoefficients} {U : EnergySpace P}
    (hU : InOperatorDomain P U) : ↥(h1RightSubmodule P.L₀_lt_L) :=
  hU.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

private lemma inDom_spec {P : TransmissionCoefficients} {U : EnergySpace P}
    (hU : InOperatorDomain P U) :
    valueIntervalL 0 P.L₀ (inDomVH1 hU).1 = U.v ∧ valueIntervalL 0 P.L₀ (inDomZH1 hU).1 = U.z ∧
    valueIntervalL P.L₀ P.L (inDomEtaH1 hU).1 = U.η ∧
    valueIntervalL P.L₀ P.L (inDomXiH1 hU).1 = U.ξ ∧
    evalRightL P.L₀_pos (inDomVH1 hU).1 = evalLeftL P.L₀_lt_L (inDomEtaH1 hU).1 ∧
    evalRightL P.L₀_pos (inDomZH1 hU).1 = evalLeftL P.L₀_lt_L (inDomXiH1 hU).1 ∧
    (P.a₁ : ℂ) * evalRightL P.L₀_pos (deriv1H2 (inDomUH2 hU)) =
      (P.a₂ : ℂ) * evalLeftL P.L₀_lt_L (deriv1H2 (inDomPhiH2 hU)) ∧
    evalRightL P.L₀_pos (deriv1H2 (inDomYH2 hU)) =
      evalLeftL P.L₀_lt_L (deriv1H2 (inDomPsiH2 hU)) :=
  (hU.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    ).choose_spec

private lemma inDomVH1_eq_of_value {P : TransmissionCoefficients} {U : EnergySpace P}
    (hU : InOperatorDomain P U) {w : ↥(h1LeftSubmodule P.L₀_pos)}
    (hw : valueIntervalL 0 P.L₀ w.1 = U.v) : inDomVH1 hU = w :=
  Subtype.ext (valueIntervalL_injective 0 P.L₀ ((inDom_spec hU).1.trans hw.symm))
private lemma inDomZH1_eq_of_value {P : TransmissionCoefficients} {U : EnergySpace P}
    (hU : InOperatorDomain P U) {w : ↥(h1LeftSubmodule P.L₀_pos)}
    (hw : valueIntervalL 0 P.L₀ w.1 = U.z) : inDomZH1 hU = w :=
  Subtype.ext (valueIntervalL_injective 0 P.L₀ ((inDom_spec hU).2.1.trans hw.symm))
private lemma inDomEtaH1_eq_of_value {P : TransmissionCoefficients} {U : EnergySpace P}
    (hU : InOperatorDomain P U) {w : ↥(h1RightSubmodule P.L₀_lt_L)}
    (hw : valueIntervalL P.L₀ P.L w.1 = U.η) : inDomEtaH1 hU = w :=
  Subtype.ext (valueIntervalL_injective P.L₀ P.L ((inDom_spec hU).2.2.1.trans hw.symm))
private lemma inDomXiH1_eq_of_value {P : TransmissionCoefficients} {U : EnergySpace P}
    (hU : InOperatorDomain P U) {w : ↥(h1RightSubmodule P.L₀_lt_L)}
    (hw : valueIntervalL P.L₀ P.L w.1 = U.ξ) : inDomXiH1 hU = w :=
  Subtype.ext (valueIntervalL_injective P.L₀ P.L ((inDom_spec hU).2.2.2.1.trans hw.symm))

private def systemOperatorFun {P : TransmissionCoefficients}
    (U : ↥(operatorDomain P)) : EnergySpace P :=
  let hU : InOperatorDomain P U.1 := (mem_operatorDomain_iff P U.1).mp U.2
  { u := inDomVH1 hU
    v := (P.a₁ : ℂ) • deriv2H2 (inDomUH2 hU) - c₁MulL P (valueIntervalL 0 P.L₀ U.1.y.1)
    y := inDomZH1 hU
    z := deriv2H2 (inDomYH2 hU) - c₁MulL P (valueIntervalL 0 P.L₀ U.1.u.1)
    φ := inDomEtaH1 hU
    η := (P.a₂ : ℂ) • deriv2H2 (inDomPhiH2 hU) - c₂MulL P U.1.ξ - d₂MulL P U.1.η
    ψ := inDomXiH1 hU
    ξ := deriv2H2 (inDomPsiH2 hU) + c₂MulL P U.1.η
    u_trans := (inDom_spec hU).2.2.2.2.1
    y_trans := (inDom_spec hU).2.2.2.2.2.1 }

/-- Unbounded linear evolution generator `\mathcal{A} : D(\mathcal{A}) ⊆ \mathcal{H} → \mathcal{H}`
for the strongly-weakly coupled wave transmission problem (Case 1, `d₁ = 0` on `(0, L₀)`). -/
def systemOperator (P : TransmissionCoefficients) : EnergySpace P →ₗ.[ℂ] EnergySpace P where
  domain := operatorDomain P
  toFun :=
    { toFun := systemOperatorFun
      map_add' := fun U V ↦ toAmbientFun_injective P <| by
        let hU := (mem_operatorDomain_iff P U.1).mp U.2
        let hV := (mem_operatorDomain_iff P V.1).mp V.2
        let hUV := (mem_operatorDomain_iff P (U + V).1).mp (U + V).2
        simp only [toAmbientFun, systemOperatorFun, EnergySpace.add_u, EnergySpace.add_v,
          EnergySpace.add_y, EnergySpace.add_z, EnergySpace.add_φ, EnergySpace.add_η,
          EnergySpace.add_ψ, EnergySpace.add_ξ, Prod.mk.injEq]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
        · exact inDomVH1_eq_of_value hUV (by simp [(inDom_spec hU).1, (inDom_spec hV).1])
        · simp only [Submodule.coe_add, EnergySpace.add_y, map_add]
          rw [deriv2H2_add (inDomUH2 hU) (inDomUH2 hV) hUV.choose, smul_add]; abel
        · exact inDomZH1_eq_of_value hUV (by simp [(inDom_spec hU).2.1, (inDom_spec hV).2.1])
        · simp only [Submodule.coe_add, EnergySpace.add_u, map_add]
          rw [deriv2H2_add (inDomYH2 hU) (inDomYH2 hV) (inDomYH2 hUV)]; abel
        · exact inDomEtaH1_eq_of_value hUV (by simp [(inDom_spec hU).2.2.1, (inDom_spec hV).2.2.1])
        · simp only [Submodule.coe_add, EnergySpace.add_η, EnergySpace.add_ξ, map_add]
          rw [deriv2H2_add (inDomPhiH2 hU) (inDomPhiH2 hV) (inDomPhiH2 hUV), smul_add]; abel
        · exact inDomXiH1_eq_of_value hUV
            (by simp [(inDom_spec hU).2.2.2.1, (inDom_spec hV).2.2.2.1])
        · simp only [Submodule.coe_add, EnergySpace.add_η, map_add]
          rw [deriv2H2_add (inDomPsiH2 hU) (inDomPsiH2 hV) (inDomPsiH2 hUV)]; abel
      map_smul' := fun c U ↦ toAmbientFun_injective P <| by
        let hU := (mem_operatorDomain_iff P U.1).mp U.2
        let hcU := (mem_operatorDomain_iff P (c • U).1).mp (c • U).2
        simp only [RingHom.id_apply, toAmbientFun, systemOperatorFun, EnergySpace.smul_u,
          EnergySpace.smul_v, EnergySpace.smul_y, EnergySpace.smul_z, EnergySpace.smul_φ,
          EnergySpace.smul_η, EnergySpace.smul_ψ, EnergySpace.smul_ξ, Prod.mk.injEq]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
        · exact inDomVH1_eq_of_value hcU (by simp [(inDom_spec hU).1])
        · simp only [Submodule.coe_smul_of_tower, EnergySpace.smul_y, map_smul, smul_sub]
          rw [deriv2H2_smul c (inDomUH2 hU) (inDomUH2 hcU), smul_smul, mul_comm, smul_smul]
        · exact inDomZH1_eq_of_value hcU (by simp [(inDom_spec hU).2.1])
        · simp only [Submodule.coe_smul_of_tower, EnergySpace.smul_u, map_smul, smul_sub]
          rw [deriv2H2_smul c (inDomYH2 hU) (inDomYH2 hcU)]
        · exact inDomEtaH1_eq_of_value hcU (by simp [(inDom_spec hU).2.2.1])
        · simp only [Submodule.coe_smul_of_tower, EnergySpace.smul_η, EnergySpace.smul_ξ, map_smul,
            smul_sub]
          rw [deriv2H2_smul c (inDomPhiH2 hU) (inDomPhiH2 hcU), smul_smul, mul_comm, smul_smul]
        · exact inDomXiH1_eq_of_value hcU (by simp [(inDom_spec hU).2.2.2.1])
        · simp only [Submodule.coe_smul_of_tower, EnergySpace.smul_η, map_smul, smul_add]
          rw [deriv2H2_smul c (inDomPsiH2 hU) (inDomPsiH2 hcU)] }

theorem systemOperator_domain (P : TransmissionCoefficients) :
    (systemOperator P).domain = operatorDomain P := by rfl

@[simp] theorem mem_systemOperator_domain_iff (P : TransmissionCoefficients) (U : EnergySpace P) :
    U ∈ (systemOperator P).domain ↔ InOperatorDomain P U := by exact Iff.rfl

/-- Canonical `H²` regularity of `u` for `U ∈ D(\mathcal{A})`. -/
theorem domUH2 {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    IsInH2 0 P.L₀ U.1.u.1 := inDomUH2 ((mem_systemOperator_domain_iff P U.1).mp U.2)
/-- Canonical `H²` regularity of `y` for `U ∈ D(\mathcal{A})`. -/
theorem domYH2 {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    IsInH2 0 P.L₀ U.1.y.1 := inDomYH2 ((mem_systemOperator_domain_iff P U.1).mp U.2)
/-- Canonical `H²` regularity of `φ` for `U ∈ D(\mathcal{A})`. -/
theorem domPhiH2 {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    IsInH2 P.L₀ P.L U.1.φ.1 := inDomPhiH2 ((mem_systemOperator_domain_iff P U.1).mp U.2)
/-- Canonical `H²` regularity of `ψ` for `U ∈ D(\mathcal{A})`. -/
theorem domPsiH2 {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    IsInH2 P.L₀ P.L U.1.ψ.1 := inDomPsiH2 ((mem_systemOperator_domain_iff P U.1).mp U.2)
/-- Canonical `H¹_L(0, L₀)` representative of `v` for `U ∈ D(\mathcal{A})`. -/
def domVH1 {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    ↥(h1LeftSubmodule P.L₀_pos) := inDomVH1 ((mem_systemOperator_domain_iff P U.1).mp U.2)
/-- Canonical `H¹_L(0, L₀)` representative of `z` for `U ∈ D(\mathcal{A})`. -/
def domZH1 {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    ↥(h1LeftSubmodule P.L₀_pos) := inDomZH1 ((mem_systemOperator_domain_iff P U.1).mp U.2)
/-- Canonical `H¹_R(L₀, L)` representative of `η` for `U ∈ D(\mathcal{A})`. -/
def domEtaH1 {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    ↥(h1RightSubmodule P.L₀_lt_L) := inDomEtaH1 ((mem_systemOperator_domain_iff P U.1).mp U.2)
/-- Canonical `H¹_R(L₀, L)` representative of `ξ` for `U ∈ D(\mathcal{A})`. -/
def domXiH1 {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    ↥(h1RightSubmodule P.L₀_lt_L) := inDomXiH1 ((mem_systemOperator_domain_iff P U.1).mp U.2)

@[simp] theorem value_domVH1 {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    valueIntervalL 0 P.L₀ (domVH1 U).1 = U.1.v :=
  (inDom_spec ((mem_systemOperator_domain_iff P U.1).mp U.2)).1
@[simp] theorem value_domZH1 {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    valueIntervalL 0 P.L₀ (domZH1 U).1 = U.1.z :=
  (inDom_spec ((mem_systemOperator_domain_iff P U.1).mp U.2)).2.1
@[simp] theorem value_domEtaH1 {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    valueIntervalL P.L₀ P.L (domEtaH1 U).1 = U.1.η :=
  (inDom_spec ((mem_systemOperator_domain_iff P U.1).mp U.2)).2.2.1
@[simp] theorem value_domXiH1 {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    valueIntervalL P.L₀ P.L (domXiH1 U).1 = U.1.ξ :=
  (inDom_spec ((mem_systemOperator_domain_iff P U.1).mp U.2)).2.2.2.1
theorem dom_v_trans {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    evalRightL P.L₀_pos (domVH1 U).1 = evalLeftL P.L₀_lt_L (domEtaH1 U).1 :=
  (inDom_spec ((mem_systemOperator_domain_iff P U.1).mp U.2)).2.2.2.2.1
theorem dom_z_trans {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    evalRightL P.L₀_pos (domZH1 U).1 = evalLeftL P.L₀_lt_L (domXiH1 U).1 :=
  (inDom_spec ((mem_systemOperator_domain_iff P U.1).mp U.2)).2.2.2.2.2.1
theorem dom_u_flux {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    (P.a₁ : ℂ) * evalRightL P.L₀_pos (deriv1H2 (domUH2 U)) =
      (P.a₂ : ℂ) * evalLeftL P.L₀_lt_L (deriv1H2 (domPhiH2 U)) :=
  (inDom_spec ((mem_systemOperator_domain_iff P U.1).mp U.2)).2.2.2.2.2.2.1
theorem dom_y_flux {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    evalRightL P.L₀_pos (deriv1H2 (domYH2 U)) = evalLeftL P.L₀_lt_L (deriv1H2 (domPsiH2 U)) :=
  (inDom_spec ((mem_systemOperator_domain_iff P U.1).mp U.2)).2.2.2.2.2.2.2

theorem domVH1_eq_of_value {P : TransmissionCoefficients} (U : (systemOperator P).domain)
    {w : ↥(h1LeftSubmodule P.L₀_pos)} (hw : valueIntervalL 0 P.L₀ w.1 = U.1.v) : domVH1 U = w :=
  inDomVH1_eq_of_value ((mem_systemOperator_domain_iff P U.1).mp U.2) hw
theorem domZH1_eq_of_value {P : TransmissionCoefficients} (U : (systemOperator P).domain)
    {w : ↥(h1LeftSubmodule P.L₀_pos)} (hw : valueIntervalL 0 P.L₀ w.1 = U.1.z) : domZH1 U = w :=
  inDomZH1_eq_of_value ((mem_systemOperator_domain_iff P U.1).mp U.2) hw
theorem domEtaH1_eq_of_value {P : TransmissionCoefficients} (U : (systemOperator P).domain)
    {w : ↥(h1RightSubmodule P.L₀_lt_L)} (hw : valueIntervalL P.L₀ P.L w.1 = U.1.η) :
    domEtaH1 U = w := inDomEtaH1_eq_of_value ((mem_systemOperator_domain_iff P U.1).mp U.2) hw
theorem domXiH1_eq_of_value {P : TransmissionCoefficients} (U : (systemOperator P).domain)
    {w : ↥(h1RightSubmodule P.L₀_lt_L)} (hw : valueIntervalL P.L₀ P.L w.1 = U.1.ξ) :
    domXiH1 U = w := inDomXiH1_eq_of_value ((mem_systemOperator_domain_iff P U.1).mp U.2) hw

@[simp] theorem systemOperator_u {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    (systemOperator P U).u = domVH1 U := by rfl
@[simp] theorem systemOperator_v {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    (systemOperator P U).v =
      (P.a₁ : ℂ) • deriv2H2 (domUH2 U) - c₁MulL P (valueIntervalL 0 P.L₀ U.1.y.1) := by rfl
@[simp] theorem systemOperator_y {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    (systemOperator P U).y = domZH1 U := by rfl
@[simp] theorem systemOperator_z {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    (systemOperator P U).z =
      deriv2H2 (domYH2 U) - c₁MulL P (valueIntervalL 0 P.L₀ U.1.u.1) := by rfl
@[simp] theorem systemOperator_φ {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    (systemOperator P U).φ = domEtaH1 U := by rfl
@[simp] theorem systemOperator_η {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    (systemOperator P U).η =
      (P.a₂ : ℂ) • deriv2H2 (domPhiH2 U) - c₂MulL P U.1.ξ - d₂MulL P U.1.η := by rfl
@[simp] theorem systemOperator_ψ {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    (systemOperator P U).ψ = domXiH1 U := by rfl
@[simp] theorem systemOperator_ξ {P : TransmissionCoefficients} (U : (systemOperator P).domain) :
    (systemOperator P U).ξ = deriv2H2 (domPsiH2 U) + c₂MulL P U.1.η := by rfl

/-- Squared graph norm `‖U‖²_{\mathcal{H}} + ‖\mathcal{A} U‖²_{\mathcal{H}}` on `D(\mathcal{A})`. -/
def graphNormSq (P : TransmissionCoefficients) (U : (systemOperator P).domain) : ℝ :=
  ‖(U : EnergySpace P)‖ ^ 2 + ‖systemOperator P U‖ ^ 2
theorem graphNormSq_def (P : TransmissionCoefficients) (U : (systemOperator P).domain) :
    graphNormSq P U = ‖(U : EnergySpace P)‖ ^ 2 + ‖systemOperator P U‖ ^ 2 := by rfl

/-- Wave integration by parts on `(0, b)` for `u ∈ H²(0, b)` and `v ∈ H¹_L(0, b)`. -/
theorem ibp_wave_left {b : ℝ} (hb : 0 < b) {u : H1Interval 0 b} (hu : IsInH2 0 b u)
    (v : ↥(h1LeftSubmodule hb)) :
    ⟪derivIntervalL 0 b u, derivIntervalL 0 b v.1⟫_ℂ + ⟪deriv2H2 hu, valueIntervalL 0 b v.1⟫_ℂ =
      evalRightL hb v.1 * starRingEnd ℂ (evalRightL hb (deriv1H2 hu)) := by
  have hv0 : repFun hb v.1 0 = 0 := by simpa using (mem_h1LeftSubmodule_iff hb v.1).mp v.2
  have hibp := integral_derivIntervalL_conj_ibp hb v.1 (deriv1H2 hu) hb.le
    (left_mem_Icc.2 hb.le) (right_mem_Icc.2 hb.le)
  rw [← valueIntervalL_deriv1H2 hu, deriv2H2_def,
    inner_valueIntervalL_left_eq_intervalIntegral hb (deriv1H2 hu) (derivIntervalL 0 b v.1),
    inner_valueIntervalL_right_eq_intervalIntegral hb (derivIntervalL 0 b (deriv1H2 hu)) v.1,
    hibp, hv0, zero_mul, sub_zero, evalRightL_apply, evalRightL_apply]

/-- Wave integration by parts on `(a, b)` for `φ ∈ H²(a, b)` and `η ∈ H¹_R(a, b)`. -/
theorem ibp_wave_right {a b : ℝ} (hab : a < b) {φ : H1Interval a b} (hφ : IsInH2 a b φ)
    (η : ↥(h1RightSubmodule hab)) :
    ⟪derivIntervalL a b φ, derivIntervalL a b η.1⟫_ℂ + ⟪deriv2H2 hφ, valueIntervalL a b η.1⟫_ℂ =
      -(evalLeftL hab η.1 * starRingEnd ℂ (evalLeftL hab (deriv1H2 hφ))) := by
  have hη0 : repFun hab η.1 b = 0 := by simpa using (mem_h1RightSubmodule_iff hab η.1).mp η.2
  have hibp := integral_derivIntervalL_conj_ibp hab η.1 (deriv1H2 hφ) hab.le
    (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
  rw [← valueIntervalL_deriv1H2 hφ, deriv2H2_def,
    inner_valueIntervalL_left_eq_intervalIntegral hab (deriv1H2 hφ) (derivIntervalL a b η.1),
    inner_valueIntervalL_right_eq_intervalIntegral hab (derivIntervalL a b (deriv1H2 hφ)) η.1,
    hibp, hη0, zero_mul, zero_sub, evalLeftL_apply, evalLeftL_apply]

private lemma c₂MulL_self_adj {P : TransmissionCoefficients} (f g : L2Interval P.L₀ P.L) :
    ⟪c₂MulL P f, g⟫_ℂ = ⟪f, c₂MulL P g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [c₂MulL_ae P f, c₂MulL_ae P g] with x hf hg
  change ⟪c₂MulL P f x, g x⟫_ℂ = ⟪f x, c₂MulL P g x⟫_ℂ
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private lemma inner_d₂MulL_self_re {P : TransmissionCoefficients} (f : L2Interval P.L₀ P.L) :
    (⟪d₂MulL P f, f⟫_ℂ).re = ∫ x in Ioo P.L₀ P.L, P.d₂Fun x * ‖f x‖ ^ 2 := by
  rw [L2.inner_def]
  refine (Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)).symm.trans
    (integral_congr_ae ((d₂MulL_ae P f).mono fun x hx ↦ ?_))
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [hx, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← mul_assoc, mul_comm (f x),
    mul_assoc, Complex.re_ofReal_mul, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- **Dissipativity identity (2.6)**: `Re ⟪\mathcal{A} U, U⟫ = -∫_{L₀}^L d₂(x) ‖η(x)‖² dx`. -/
theorem re_inner_systemOperator_self (P : TransmissionCoefficients)
    (U : (systemOperator P).domain) :
    (⟪systemOperator P U, (U : EnergySpace P)⟫_ℂ).re =
      -∫ x in Ioo P.L₀ P.L, P.d₂Fun x * ‖U.1.η x‖ ^ 2 := by
  have hbd_u : (P.a₁ : ℂ) *
        (⟪derivIntervalL 0 P.L₀ U.1.u.1, derivIntervalL 0 P.L₀ (domVH1 U).1⟫_ℂ +
          ⟪deriv2H2 (domUH2 U), U.1.v⟫_ℂ) +
      (P.a₂ : ℂ) *
        (⟪derivIntervalL P.L₀ P.L U.1.φ.1, derivIntervalL P.L₀ P.L (domEtaH1 U).1⟫_ℂ +
          ⟪deriv2H2 (domPhiH2 U), U.1.η⟫_ℂ) = 0 := by
    rw [← value_domVH1 U, ← value_domEtaH1 U, ibp_wave_left P.L₀_pos (domUH2 U) (domVH1 U),
      ibp_wave_right P.L₀_lt_L (domPhiH2 U) (domEtaH1 U), dom_v_trans U]
    have hflux := congrArg (starRingEnd ℂ) (dom_u_flux U)
    simp only [map_mul, Complex.conj_ofReal] at hflux
    linear_combination evalLeftL P.L₀_lt_L (domEtaH1 U).1 * hflux
  have hbd_u_re :
      P.a₁ * (⟪derivIntervalL 0 P.L₀ (domVH1 U).1, derivIntervalL 0 P.L₀ U.1.u.1⟫_ℂ).re +
        P.a₁ * (⟪deriv2H2 (domUH2 U), U.1.v⟫_ℂ).re +
        P.a₂ * (⟪derivIntervalL P.L₀ P.L (domEtaH1 U).1, derivIntervalL P.L₀ P.L U.1.φ.1⟫_ℂ).re +
        P.a₂ * (⟪deriv2H2 (domPhiH2 U), U.1.η⟫_ℂ).re = 0 := by
    have h0 := congrArg Complex.re hbd_u
    rw [← inner_conj_symm (derivIntervalL 0 P.L₀ U.1.u.1),
      ← inner_conj_symm (derivIntervalL P.L₀ P.L U.1.φ.1)] at h0
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.conj_re, Complex.zero_re] at h0
    linarith
  have hbd_y : (⟪derivIntervalL 0 P.L₀ U.1.y.1, derivIntervalL 0 P.L₀ (domZH1 U).1⟫_ℂ +
        ⟪deriv2H2 (domYH2 U), U.1.z⟫_ℂ) +
      (⟪derivIntervalL P.L₀ P.L U.1.ψ.1, derivIntervalL P.L₀ P.L (domXiH1 U).1⟫_ℂ +
        ⟪deriv2H2 (domPsiH2 U), U.1.ξ⟫_ℂ) = 0 := by
    rw [← value_domZH1 U, ← value_domXiH1 U, ibp_wave_left P.L₀_pos (domYH2 U) (domZH1 U),
      ibp_wave_right P.L₀_lt_L (domPsiH2 U) (domXiH1 U), dom_z_trans U, dom_y_flux U]; ring
  have hbd_y_re : (⟪derivIntervalL 0 P.L₀ (domZH1 U).1, derivIntervalL 0 P.L₀ U.1.y.1⟫_ℂ).re +
      (⟪deriv2H2 (domYH2 U), U.1.z⟫_ℂ).re +
      (⟪derivIntervalL P.L₀ P.L (domXiH1 U).1, derivIntervalL P.L₀ P.L U.1.ψ.1⟫_ℂ).re +
      (⟪deriv2H2 (domPsiH2 U), U.1.ξ⟫_ℂ).re = 0 := by
    have h0 := congrArg Complex.re hbd_y
    rw [← inner_conj_symm (derivIntervalL 0 P.L₀ U.1.y.1),
      ← inner_conj_symm (derivIntervalL P.L₀ P.L U.1.ψ.1)] at h0
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h0
    linarith
  have hc1_re : -(⟪c₁MulL P (valueIntervalL 0 P.L₀ U.1.y.1), U.1.v⟫_ℂ).re -
      (⟪c₁MulL P (valueIntervalL 0 P.L₀ U.1.u.1), U.1.z⟫_ℂ).re +
      (⟪c₁MulL P (valueIntervalL 0 P.L₀ (domVH1 U).1), valueIntervalL 0 P.L₀ U.1.y.1⟫_ℂ).re +
      (⟪c₁MulL P (valueIntervalL 0 P.L₀ (domZH1 U).1), valueIntervalL 0 P.L₀ U.1.u.1⟫_ℂ).re =
      0 := by
    rw [c₁MulL_self_adj (valueIntervalL 0 P.L₀ (domVH1 U).1),
      c₁MulL_self_adj (valueIntervalL 0 P.L₀ (domZH1 U).1), value_domVH1 U, value_domZH1 U,
      ← inner_conj_symm U.1.v, ← inner_conj_symm U.1.z]
    simp only [Complex.conj_re]; ring
  have hc2_re : -(⟪c₂MulL P U.1.ξ, U.1.η⟫_ℂ).re + (⟪c₂MulL P U.1.η, U.1.ξ⟫_ℂ).re = 0 := by
    rw [c₂MulL_self_adj U.1.η U.1.ξ, ← inner_conj_symm U.1.η, Complex.conj_re]; ring
  rw [energyInner_eq]
  simp only [systemOperator_u, systemOperator_v, systemOperator_y, systemOperator_z,
    systemOperator_φ, systemOperator_η, systemOperator_ψ, systemOperator_ξ,
    inner_sub_left, inner_add_left, inner_smul_left, Complex.conj_ofReal,
    Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, inner_d₂MulL_self_re]
  linarith

/-- Localized form of the dissipativity identity on the active damping subinterval `(β₂, β₄)`. -/
theorem re_inner_systemOperator_self_eq_subinterval (P : TransmissionCoefficients)
    (U : (systemOperator P).domain) :
    (⟪systemOperator P U, (U : EnergySpace P)⟫_ℂ).re =
      -P.d₂ * ∫ x in Ioo P.β₂ P.β₄, ‖U.1.η x‖ ^ 2 := by
  have hsub : Ioo P.β₂ P.β₄ ⊆ Ioo P.L₀ P.L :=
    Ioo_subset_Ioo (P.L₀_lt_β₁.trans P.β₁_lt_β₂).le P.β₄_lt_L.le
  rw [re_inner_systemOperator_self, show (fun x ↦ P.d₂Fun x * ‖U.1.η x‖ ^ 2) =
      Set.indicator (Ioo P.β₂ P.β₄) (fun x ↦ P.d₂ * ‖U.1.η x‖ ^ 2) from
      funext fun x ↦ by by_cases hx : x ∈ Ioo P.β₂ P.β₄ <;> simp [hx],
    MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_self_of_subset_left hsub,
    MeasureTheory.integral_const_mul, neg_mul]

/-- The generator `\mathcal{A}` is dissipative (`Re ⟪\mathcal{A} U, U⟫_{\mathcal{H}} ≤ 0`). -/
theorem re_inner_systemOperator_nonpos (P : TransmissionCoefficients)
    (U : (systemOperator P).domain) : (⟪systemOperator P U, (U : EnergySpace P)⟫_ℂ).re ≤ 0 := by
  rw [re_inner_systemOperator_self, Left.neg_nonpos_iff]
  exact integral_nonneg fun x ↦ mul_nonneg (P.d₂Fun_nonneg x) (sq_nonneg _)

private lemma half_lt_inv_poincareConstLeft_one : (1 / 2 : ℝ) < 1 / poincareConstLeft 1 := by
  rw [poincareConstLeft_def]
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [lt_div_iff₀ (by positivity : 0 < 4 * (1 : ℝ) ^ 2 / Real.pi ^ 2)]
  have hpi_ne : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp; linarith

/-- Concrete non-degenerate parameter configuration in the equal-wave-speed regime `a₂ = 1`. -/
def exampleCoeffsExp : TransmissionCoefficients :=
  { a₁ := 1, a₂ := 1, d₁ := 1, d₂ := 1, c₁ := 1 / 2, c₂ := 1
    α₁ := 1 / 5, α₂ := 2 / 5, α₃ := 3 / 5, α₄ := 4 / 5, L₀ := 1
    β₁ := 6 / 5, β₂ := 7 / 5, β₃ := 8 / 5, β₄ := 9 / 5, L := 2
    a₁_pos := by norm_num, a₂_pos := by norm_num, d₁_pos := by norm_num, d₂_pos := by norm_num
    c₁_ne_zero := by norm_num, c₂_ne_zero := by norm_num
    c₁_lt := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.sqrt_one]
      exact half_lt_inv_poincareConstLeft_one
    α₁_pos := by norm_num, α₁_lt_α₂ := by norm_num, α₂_lt_α₃ := by norm_num
    α₃_lt_α₄ := by norm_num, α₄_lt_L₀ := by norm_num, L₀_lt_β₁ := by norm_num
    β₁_lt_β₂ := by norm_num, β₂_lt_β₃ := by norm_num, β₃_lt_β₄ := by norm_num
    β₄_lt_L := by norm_num }

@[simp] theorem exampleCoeffsExp_a₂ : exampleCoeffsExp.a₂ = 1 := by rfl

/-- Concrete non-degenerate parameter configuration in the distinct-wave-speed regime `a₂ = 2`. -/
def exampleCoeffsPoly : TransmissionCoefficients :=
  { exampleCoeffsExp with a₂ := 2, a₂_pos := by norm_num }

@[simp] theorem exampleCoeffsPoly_a₂ : exampleCoeffsPoly.a₂ = 2 := by rfl
theorem exampleCoeffsPoly_a₂_ne_one : exampleCoeffsPoly.a₂ ≠ 1 := by norm_num

/-- Nonzero state in `D(\mathcal{A})` for any `P : TransmissionCoefficients`, built from the first
Dirichlet mode `sin(π x / L₀)` in the velocity component `v`. -/
def exampleDomainState (P : TransmissionCoefficients) : (systemOperator P).domain :=
  let vMode := sinModeZero P.L₀_pos
  let vL : ↥(h1LeftSubmodule P.L₀_pos) :=
    ⟨vMode.1, (mem_h1LeftSubmodule_iff P.L₀_pos _).mpr
      ((mem_h1ZeroSubmodule_iff P.L₀_pos _).mp vMode.2).1⟩
  let U : EnergySpace P :=
    { u := 0, v := valueIntervalL 0 P.L₀ vL.1, y := 0, z := 0, φ := 0, η := 0, ψ := 0, ξ := 0
      u_trans := by simp, y_trans := by simp }
  ⟨U, (mem_systemOperator_domain_iff P U).mpr
    ⟨IsInH2.zero _ _, IsInH2.zero _ _, IsInH2.zero _ _, IsInH2.zero _ _, vL, 0, 0, 0,
      rfl, map_zero _, map_zero _, map_zero _,
      by rw [Submodule.coe_zero, map_zero]
         exact ((mem_h1ZeroSubmodule_iff P.L₀_pos _).mp vMode.2).2,
      by simp, by simp, by simp⟩⟩

theorem exampleDomainState_ne_zero (P : TransmissionCoefficients) :
    (exampleDomainState P : EnergySpace P) ≠ 0 := fun h0 ↦ by
  have hv : (exampleDomainState P : EnergySpace P).v = 0 := by rw [h0]; rfl
  have hsq : ‖(exampleDomainState P : EnergySpace P).v‖ ^ 2 = P.L₀ / 2 :=
    norm_value_sinModeZero_sq P.L₀_pos
  rw [hv, norm_zero] at hsq; linarith [P.L₀_pos]

end Papers.arxiv_2310_08290
end
