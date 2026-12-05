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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2310_08290.Defs
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Well-Posedness, Semigroup Generation, and Compact Resolvent (Section 2)

Variational solvability of `-\mathcal{A} U = F`, `0 ∈ ρ(\mathcal{A})`, compactness of
`R(0, \mathcal{A})`, contraction semigroup generation (Proposition 2.1), energy identity (2.2),
and classical/mild well-posedness (Theorem 2.2) for Case 1 (`d₁ = 0`) of `arXiv:2310.08290v1`.
-/

public section
noncomputable section
namespace Papers.arxiv_2310_08290

open Complex Filter MeasureTheory Set TauCeti.Semigroups TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Real Topology

local notation:max "rL_" P:max =>
  restrictLeftH1 (TransmissionCoefficients.L₀_pos P) (TransmissionCoefficients.L₀_lt_L P)
local notation:max "rR_" P:max =>
  restrictRightH1 (TransmissionCoefficients.L₀_pos P) (TransmissionCoefficients.L₀_lt_L P)
local notation:max "eL_" P:max =>
  extendLeftZero (TransmissionCoefficients.L₀_pos P) (TransmissionCoefficients.L₀_lt_L P)
local notation:max "eR_" P:max =>
  extendRightZero (TransmissionCoefficients.L₀_pos P) (TransmissionCoefficients.L₀_lt_L P)
local notation:max "vL_" P:max => valueIntervalL 0 (TransmissionCoefficients.L₀ P)
local notation:max "dL_" P:max => derivIntervalL 0 (TransmissionCoefficients.L₀ P)
local notation:max "vR_" P:max =>
  valueIntervalL (TransmissionCoefficients.L₀ P) (TransmissionCoefficients.L P)
local notation:max "dR_" P:max =>
  derivIntervalL (TransmissionCoefficients.L₀ P) (TransmissionCoefficients.L P)

/-! ### Variational Forms (2.19), Continuity, and Coercivity -/

/-- Variational test/trial Hilbert space `H¹_0(0, L) × H¹_0(0, L)` for problem (2.19). -/
abbrev VarSpace (P : TransmissionCoefficients) : Type :=
  ↥(h1ZeroSubmodule P.zero_lt_L) × ↥(h1ZeroSubmodule P.zero_lt_L)

/-- Left-subinterval sesquilinear form `ϑ₁((u, y), (Φ₁, Φ₂))` in (2.19). -/
def theta1Form (P : TransmissionCoefficients)
    (uy Φ : ↥(h1LeftSubmodule P.L₀_pos) × ↥(h1LeftSubmodule P.L₀_pos)) : ℂ :=
  (P.a₁ : ℂ) * ⟪dL_ P Φ.1.1, dL_ P uy.1.1⟫_ℂ + ⟪dL_ P Φ.2.1, dL_ P uy.2.1⟫_ℂ +
    ⟪c₁MulL P (vL_ P Φ.1.1), vL_ P uy.2.1⟫_ℂ + ⟪c₁MulL P (vL_ P Φ.2.1), vL_ P uy.1.1⟫_ℂ

/-- Right-subinterval sesquilinear form `ϑ₂((φ, ψ), (Φ₁, Φ₂))` in (2.19). -/
def theta2Form (P : TransmissionCoefficients)
    (φψ Φ : ↥(h1RightSubmodule P.L₀_lt_L) × ↥(h1RightSubmodule P.L₀_lt_L)) : ℂ :=
  (P.a₂ : ℂ) * ⟪dR_ P Φ.1.1, dR_ P φψ.1.1⟫_ℂ + ⟪dR_ P Φ.2.1, dR_ P φψ.2.1⟫_ℂ

/-- Coupled transmission sesquilinear form `Λ(W, Φ) = ϑ₁ + ϑ₂` on `VarSpace P` in (2.19). -/
def lambdaForm (P : TransmissionCoefficients) (W Φ : VarSpace P) : ℂ :=
  theta1Form P (rL_ P W.1, rL_ P W.2) (rL_ P Φ.1, rL_ P Φ.2) +
    theta2Form P (rR_ P W.1, rR_ P W.2) (rR_ P Φ.1, rR_ P Φ.2)

private def rhsRight1 (P : TransmissionCoefficients) (F : EnergySpace P) : L2Interval P.L₀ P.L :=
  F.η + c₂MulL P (vR_ P F.ψ.1) + d₂MulL P (vR_ P F.φ.1)
private def rhsRight2 (P : TransmissionCoefficients) (F : EnergySpace P) : L2Interval P.L₀ P.L :=
  F.ξ - c₂MulL P (vR_ P F.φ.1)
private def rhsRight1L (P : TransmissionCoefficients) : EnergySpace P →L[ℂ] L2Interval P.L₀ P.L :=
  let sR := (vR_ P).comp (h1RightSubmodule P.L₀_lt_L).subtypeL
  ηProjL P + (c₂MulL P).comp (sR.comp (ψProjL P)) + (d₂MulL P).comp (sR.comp (φProjL P))
private def rhsRight2L (P : TransmissionCoefficients) : EnergySpace P →L[ℂ] L2Interval P.L₀ P.L :=
  ξProjL P - (c₂MulL P).comp ((vR_ P).comp ((h1RightSubmodule P.L₀_lt_L).subtypeL.comp (φProjL P)))
@[simp] private lemma rhsRight1L_apply (P : TransmissionCoefficients) (F : EnergySpace P) :
    rhsRight1L P F = rhsRight1 P F := by simp [rhsRight1L, rhsRight1]
@[simp] private lemma rhsRight2L_apply (P : TransmissionCoefficients) (F : EnergySpace P) :
    rhsRight2L P F = rhsRight2 P F := by simp [rhsRight2L, rhsRight2]

/-- Right-hand side conjugate-linear functional `l(Φ₁, Φ₂)` on `VarSpace P` in (2.19). -/
def rhsFunctional (P : TransmissionCoefficients) (F : EnergySpace P) (Φ : VarSpace P) : ℂ :=
  ⟪vL_ P (rL_ P Φ.1).1, F.v⟫_ℂ + ⟪vL_ P (rL_ P Φ.2).1, F.z⟫_ℂ +
    ⟪vR_ P (rR_ P Φ.1).1, rhsRight1 P F⟫_ℂ + ⟪vR_ P (rR_ P Φ.2).1, rhsRight2 P F⟫_ℂ

theorem theta1Form_def (P : TransmissionCoefficients)
    (uy Φ : ↥(h1LeftSubmodule P.L₀_pos) × ↥(h1LeftSubmodule P.L₀_pos)) :
    theta1Form P uy Φ = (P.a₁ : ℂ) * ⟪dL_ P Φ.1.1, dL_ P uy.1.1⟫_ℂ + ⟪dL_ P Φ.2.1, dL_ P uy.2.1⟫_ℂ +
      ⟪c₁MulL P (vL_ P Φ.1.1), vL_ P uy.2.1⟫_ℂ + ⟪c₁MulL P (vL_ P Φ.2.1), vL_ P uy.1.1⟫_ℂ := by rfl
theorem theta2Form_def (P : TransmissionCoefficients)
    (φψ Φ : ↥(h1RightSubmodule P.L₀_lt_L) × ↥(h1RightSubmodule P.L₀_lt_L)) :
    theta2Form P φψ Φ =
      (P.a₂ : ℂ) * ⟪dR_ P Φ.1.1, dR_ P φψ.1.1⟫_ℂ + ⟪dR_ P Φ.2.1, dR_ P φψ.2.1⟫_ℂ := by rfl
theorem lambdaForm_def (P : TransmissionCoefficients) (W Φ : VarSpace P) :
    lambdaForm P W Φ = theta1Form P (rL_ P W.1, rL_ P W.2) (rL_ P Φ.1, rL_ P Φ.2) +
      theta2Form P (rR_ P W.1, rR_ P W.2) (rR_ P Φ.1, rR_ P Φ.2) := by rfl
theorem rhsFunctional_def (P : TransmissionCoefficients) (F : EnergySpace P) (Φ : VarSpace P) :
    rhsFunctional P F Φ = ⟪vL_ P (rL_ P Φ.1).1, F.v⟫_ℂ + ⟪vL_ P (rL_ P Φ.2).1, F.z⟫_ℂ +
      ⟪vR_ P (rR_ P Φ.1).1, F.η + c₂MulL P (vR_ P F.ψ.1) + d₂MulL P (vR_ P F.φ.1)⟫_ℂ +
      ⟪vR_ P (rR_ P Φ.2).1, F.ξ - c₂MulL P (vR_ P F.φ.1)⟫_ℂ := by rfl

private lemma intervalIntegral_congr_ae_Ioo' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {f g : ℝ → E}
    (h : ∀ᵐ x ∂volume.restrict (Ioo a b), f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h, volume.ae_ne b] with x hx hneb hxI
  rw [uIoc_of_le hab.le] at hxI; exact hx ⟨hxI.1, lt_of_le_of_ne hxI.2 hneb⟩
private lemma c₁MulL_self_adj' (P : TransmissionCoefficients) (f g : L2Interval 0 P.L₀) :
    ⟪c₁MulL P f, g⟫_ℂ = ⟪f, c₁MulL P g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [c₁MulL_ae P f, c₁MulL_ae P g] with x hf hg
  change ⟪c₁MulL P f x, g x⟫_ℂ = ⟪f x, c₁MulL P g x⟫_ℂ
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
private lemma norm_c₁MulL_apply_le (P : TransmissionCoefficients) (f : L2Interval 0 P.L₀) :
    ‖c₁MulL P f‖ ≤ |P.c₁| * ‖f‖ := by
  have hsq : ‖c₁MulL P f‖ ^ 2 ≤ (|P.c₁| * ‖f‖) ^ 2 := by
    rw [mul_pow, ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
      ← MeasureTheory.integral_const_mul]
    refine integral_mono_ae (Lp.memLp _).norm.integrable_sq
      ((Lp.memLp _).norm.integrable_sq.const_mul _) ((c₁MulL_ae P f).mono fun x hx ↦ ?_)
    change ‖c₁MulL P f x‖ ^ 2 ≤ _; rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (P.abs_c₁Fun_le x) 2)
      (sq_nonneg _)
  nlinarith [norm_nonneg (c₁MulL P f), mul_nonneg (abs_nonneg P.c₁) (norm_nonneg f)]
private lemma norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]

theorem theta1Form_eq_intervalIntegral (P : TransmissionCoefficients)
    (uy Φ : ↥(h1LeftSubmodule P.L₀_pos) × ↥(h1LeftSubmodule P.L₀_pos)) :
    theta1Form P uy Φ =
      (P.a₁ : ℂ) * (∫ x in (0 : ℝ)..P.L₀, dL_ P uy.1.1 x * starRingEnd ℂ (dL_ P Φ.1.1 x)) +
        (∫ x in (0 : ℝ)..P.L₀, dL_ P uy.2.1 x * starRingEnd ℂ (dL_ P Φ.2.1 x)) +
        (∫ x in (0 : ℝ)..P.L₀,
          (P.c₁Fun x : ℂ) * repFun P.L₀_pos uy.2.1 x * starRingEnd ℂ (repFun P.L₀_pos Φ.1.1 x)) +
        (∫ x in (0 : ℝ)..P.L₀,
          (P.c₁Fun x : ℂ) * repFun P.L₀_pos uy.1.1 x *
            starRingEnd ℂ (repFun P.L₀_pos Φ.2.1 x)) := by
  have ic (f g : ↥(h1LeftSubmodule P.L₀_pos)) :
      ⟪c₁MulL P (vL_ P f.1), vL_ P g.1⟫_ℂ = ∫ x in (0 : ℝ)..P.L₀,
        (P.c₁Fun x : ℂ) * repFun P.L₀_pos g.1 x * starRingEnd ℂ (repFun P.L₀_pos f.1 x) := by
    rw [c₁MulL_self_adj', inner_valueIntervalL_left_eq_intervalIntegral P.L₀_pos f.1]
    exact intervalIntegral_congr_ae_Ioo' P.L₀_pos ((c₁MulL_ae P (vL_ P g.1)).and
      (value_ae_eq_repFun P.L₀_pos g.1) |>.mono fun _ ⟨hc, hv⟩ ↦ by rw [hc, hv])
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg ((P.a₁ : ℂ) * ·)
    (inner_l2Interval_eq_intervalIntegral P.L₀_pos.le (dL_ P Φ.1.1) (dL_ P uy.1.1)))
    (inner_l2Interval_eq_intervalIntegral P.L₀_pos.le (dL_ P Φ.2.1) (dL_ P uy.2.1)))
    (ic Φ.1 uy.2)) (ic Φ.2 uy.1)

theorem theta2Form_eq_intervalIntegral (P : TransmissionCoefficients)
    (φψ Φ : ↥(h1RightSubmodule P.L₀_lt_L) × ↥(h1RightSubmodule P.L₀_lt_L)) :
    theta2Form P φψ Φ =
      (P.a₂ : ℂ) * (∫ x in P.L₀..P.L, dR_ P φψ.1.1 x * starRingEnd ℂ (dR_ P Φ.1.1 x)) +
        ∫ x in P.L₀..P.L, dR_ P φψ.2.1 x * starRingEnd ℂ (dR_ P Φ.2.1 x) :=
  congrArg₂ (· + ·) (congrArg ((P.a₂ : ℂ) * ·)
    (inner_l2Interval_eq_intervalIntegral P.L₀_lt_L.le (dR_ P Φ.1.1) (dR_ P φψ.1.1)))
    (inner_l2Interval_eq_intervalIntegral P.L₀_lt_L.le (dR_ P Φ.2.1) (dR_ P φψ.2.1))

theorem rhsFunctional_eq_intervalIntegral (P : TransmissionCoefficients) (F : EnergySpace P)
    (Φ : VarSpace P) :
    rhsFunctional P F Φ =
      (∫ x in (0 : ℝ)..P.L₀, F.v x * starRingEnd ℂ (repFun P.L₀_pos (rL_ P Φ.1).1 x)) +
        (∫ x in (0 : ℝ)..P.L₀, F.z x * starRingEnd ℂ (repFun P.L₀_pos (rL_ P Φ.2).1 x)) +
        (∫ x in P.L₀..P.L, (F.η x + (P.c₂Fun x : ℂ) * repFun P.L₀_lt_L F.ψ.1 x +
          (P.d₂Fun x : ℂ) * repFun P.L₀_lt_L F.φ.1 x) *
            starRingEnd ℂ (repFun P.L₀_lt_L (rR_ P Φ.1).1 x)) +
        (∫ x in P.L₀..P.L, (F.ξ x - (P.c₂Fun x : ℂ) * repFun P.L₀_lt_L F.φ.1 x) *
          starRingEnd ℂ (repFun P.L₀_lt_L (rR_ P Φ.2).1 x)) := by
  let a := c₂MulL P (vR_ P F.ψ.1); let b := d₂MulL P (vR_ P F.φ.1); let c := c₂MulL P (vR_ P F.φ.1)
  have hr1 : ∀ᵐ x ∂volume.restrict (Ioo P.L₀ P.L), rhsRight1 P F x = F.η x +
      (P.c₂Fun x : ℂ) * repFun P.L₀_lt_L F.ψ.1 x + (P.d₂Fun x : ℂ) * repFun P.L₀_lt_L F.φ.1 x := by
    filter_upwards [Lp.coeFn_add (F.η + a) b, Lp.coeFn_add F.η a, c₂MulL_ae P (vR_ P F.ψ.1),
      d₂MulL_ae P (vR_ P F.φ.1), value_ae_eq_repFun P.L₀_lt_L F.ψ.1,
      value_ae_eq_repFun P.L₀_lt_L F.φ.1] with x ha1 ha2 hc2 hd2 hvψ hvφ
    change (F.η + a + b) x = _; rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hc2, hd2, hvψ, hvφ]
  have hr2 : ∀ᵐ x ∂volume.restrict (Ioo P.L₀ P.L),
      rhsRight2 P F x = F.ξ x - (P.c₂Fun x : ℂ) * repFun P.L₀_lt_L F.φ.1 x := by
    filter_upwards [Lp.coeFn_sub F.ξ c, c₂MulL_ae P (vR_ P F.φ.1),
      value_ae_eq_repFun P.L₀_lt_L F.φ.1] with x hs hc2 hvφ
    change (F.ξ - c) x = _; rw [hs, Pi.sub_apply, hc2, hvφ]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (inner_valueIntervalL_left_eq_intervalIntegral P.L₀_pos (rL_ P Φ.1).1 F.v)
    (inner_valueIntervalL_left_eq_intervalIntegral P.L₀_pos (rL_ P Φ.2).1 F.z))
    ((inner_valueIntervalL_left_eq_intervalIntegral P.L₀_lt_L (rR_ P Φ.1).1 (rhsRight1 P F)).trans
      (intervalIntegral_congr_ae_Ioo' P.L₀_lt_L (hr1.mono fun _ hx ↦ by rw [hx]))))
    ((inner_valueIntervalL_left_eq_intervalIntegral P.L₀_lt_L (rR_ P Φ.2).1 (rhsRight2 P F)).trans
      (intervalIntegral_congr_ae_Ioo' P.L₀_lt_L (hr2.mono fun _ hx ↦ by rw [hx])))

private lemma inner_self_re_eq_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (w : H) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
  have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w); norm_cast at h
private lemma fst_norm_le {A B : Type*} [SeminormedAddCommGroup A] [SeminormedAddCommGroup B]
    (p : A × B) : ‖p.1‖ ≤ ‖p‖ := le_max_left ‖p.1‖ ‖p.2‖
private lemma snd_norm_le {A B : Type*} [SeminormedAddCommGroup A] [SeminormedAddCommGroup B]
    (p : A × B) : ‖p.2‖ ≤ ‖p‖ := le_max_right ‖p.1‖ ‖p.2‖
private lemma norm_inner_le_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : H} {A B : ℝ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) : ‖⟪x, y⟫_ℂ‖ ≤ B * A := by
  rw [mul_comm B A]
  exact (norm_inner_le_norm x y).trans (mul_le_mul hx hy (norm_nonneg y) ((norm_nonneg x).trans hx))

theorem theta1Form_bound (P : TransmissionCoefficients)
    (uy Φ : ↥(h1LeftSubmodule P.L₀_pos) × ↥(h1LeftSubmodule P.L₀_pos)) :
    ‖theta1Form P uy Φ‖ ≤ (P.a₁ + 1 + 2 * ‖c₁MulL P‖) * ‖uy‖ * ‖Φ‖ := by
  have b1 : ‖(P.a₁ : ℂ) * ⟪dL_ P Φ.1.1, dL_ P uy.1.1⟫_ℂ‖ ≤ P.a₁ * (‖uy‖ * ‖Φ‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.a₁_pos]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_mul
      ((norm_derivIntervalL_le 0 P.L₀ Φ.1.1).trans (fst_norm_le Φ))
      ((norm_derivIntervalL_le 0 P.L₀ uy.1.1).trans (fst_norm_le uy))) P.a₁_pos.le
  have b2 := norm_inner_le_mul ((norm_derivIntervalL_le 0 P.L₀ Φ.2.1).trans (snd_norm_le Φ))
    ((norm_derivIntervalL_le 0 P.L₀ uy.2.1).trans (snd_norm_le uy))
  have bc (f g : ↥(h1LeftSubmodule P.L₀_pos)) (hf : ‖f.1‖ ≤ ‖Φ‖) (hg : ‖g.1‖ ≤ ‖uy‖) :
      ‖⟪c₁MulL P (vL_ P f.1), vL_ P g.1⟫_ℂ‖ ≤ ‖c₁MulL P‖ * (‖uy‖ * ‖Φ‖) := by
    have hcf := ((c₁MulL P).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_valueIntervalL_le 0 P.L₀ f.1).trans hf) (norm_nonneg _))
    linarith [norm_inner_le_mul hcf ((norm_valueIntervalL_le 0 P.L₀ g.1).trans hg)]
  rw [theta1Form_def]; linarith [bc Φ.1 uy.2 (fst_norm_le Φ) (snd_norm_le uy),
    bc Φ.2 uy.1 (snd_norm_le Φ) (fst_norm_le uy),
    norm_add4_le ((P.a₁ : ℂ) * ⟪dL_ P Φ.1.1, dL_ P uy.1.1⟫_ℂ) ⟪dL_ P Φ.2.1, dL_ P uy.2.1⟫_ℂ
      ⟪c₁MulL P (vL_ P Φ.1.1), vL_ P uy.2.1⟫_ℂ ⟪c₁MulL P (vL_ P Φ.2.1), vL_ P uy.1.1⟫_ℂ]

/-- Coercivity constant for `ϑ₁` on `H¹_L(0, L₀) × H¹_L(0, L₀)`. -/
def theta1CoerciveConst (P : TransmissionCoefficients) : ℝ :=
  (1 - P.couplingRatio) * min P.a₁ 1 / (1 + poincareConstLeft P.L₀)
theorem theta1CoerciveConst_pos (P : TransmissionCoefficients) : 0 < theta1CoerciveConst P :=
  div_pos (mul_pos P.one_sub_couplingRatio_pos (lt_min P.a₁_pos zero_lt_one))
    (by linarith [P.poincareConstLeft_pos])

theorem theta1Form_coercive (P : TransmissionCoefficients)
    (uy : ↥(h1LeftSubmodule P.L₀_pos) × ↥(h1LeftSubmodule P.L₀_pos)) :
    theta1CoerciveConst P * (‖uy.1‖ ^ 2 + ‖uy.2‖ ^ 2) ≤ (theta1Form P uy uy).re := by
  let d1 := ‖dL_ P uy.1.1‖; let d2 := ‖dL_ P uy.2.1‖
  let v1 := vL_ P uy.1.1; let v2 := vL_ P uy.2.1; let cL := poincareConstLeft P.L₀
  have hp (w : ↥(h1LeftSubmodule P.L₀_pos)) : ‖vL_ P w.1‖ ≤ Real.sqrt cL * ‖dL_ P w.1‖ := by
    have h := poincare_h1Left P.L₀_pos w; rw [sub_zero, ← poincareConstLeft_def] at h
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (dL_ P w.1)),
      ← Real.sqrt_mul P.poincareConstLeft_pos.le]; exact Real.sqrt_le_sqrt h
  have hre : (theta1Form P uy uy).re = P.a₁ * d1 ^ 2 + d2 ^ 2 + 2 * (⟪c₁MulL P v2, v1⟫_ℂ).re := by
    rw [theta1Form_def, show ⟪c₁MulL P v1, v2⟫_ℂ = starRingEnd ℂ ⟪c₁MulL P v2, v1⟫_ℂ by
      rw [c₁MulL_self_adj', inner_conj_symm] ]
    simp only [Complex.add_re, Complex.re_ofReal_mul, inner_self_re_eq_sq, Complex.conj_re]
    dsimp only [d1, d2, v1, v2]; ring
  have hcs := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_c₁MulL_apply_le P v2) (norm_nonneg v1)))
  have hmul := mul_le_mul (hp uy.2) (hp uy.1) (norm_nonneg _) (by positivity)
  have hcoupl : 2 * |(⟪c₁MulL P v2, v1⟫_ℂ).re| ≤ P.couplingRatio * (P.a₁ * d1 ^ 2 + d2 ^ 2) := by
    have h1 : 2 * |(⟪c₁MulL P v2, v1⟫_ℂ).re| ≤
        (2 * |P.c₁|) * ((Real.sqrt cL * d2) * (Real.sqrt cL * d1)) := by nlinarith [abs_nonneg P.c₁]
    have h2 : (2 * |P.c₁|) * ((Real.sqrt cL * d2) * (Real.sqrt cL * d1)) =
        P.couplingRatio * (2 * (Real.sqrt P.a₁ * d1) * d2) := by
      have := (Real.sqrt_pos.mpr P.a₁_pos).ne'; dsimp only [cL]; rw [P.couplingRatio_def]
      field_simp; rw [Real.sq_sqrt P.poincareConstLeft_pos.le]; ring
    have hamgm : 2 * (Real.sqrt P.a₁ * d1) * d2 ≤ P.a₁ * d1 ^ 2 + d2 ^ 2 := by
      calc 2 * (Real.sqrt P.a₁ * d1) * d2
          ≤ (Real.sqrt P.a₁ * d1) ^ 2 + d2 ^ 2 := by
            nlinarith [sq_nonneg (Real.sqrt P.a₁ * d1 - d2)]
        _ = P.a₁ * d1 ^ 2 + d2 ^ 2 := by rw [mul_pow, Real.sq_sqrt P.a₁_pos.le]
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left hamgm P.couplingRatio_pos.le)
  have hn (w : ↥(h1LeftSubmodule P.L₀_pos)) : ‖w‖ ^ 2 ≤ (1 + cL) * ‖dL_ P w.1‖ ^ 2 := by
    have hp' := poincare_h1Left P.L₀_pos w; rw [sub_zero, ← poincareConstLeft_def] at hp'
    change ‖w.1‖ ^ 2 ≤ _; rw [norm_h1Interval_sq_eq]; linarith
  have hden : 0 < 1 + cL := by linarith [P.poincareConstLeft_pos]
  rw [theta1CoerciveConst, div_mul_eq_mul_div, div_le_iff₀ hden]
  have hlow : (1 - P.couplingRatio) * (min P.a₁ 1 * (d1 ^ 2 + d2 ^ 2)) ≤
      (theta1Form P uy uy).re := by
    have hm : min P.a₁ 1 * (d1 ^ 2 + d2 ^ 2) ≤ P.a₁ * d1 ^ 2 + d2 ^ 2 := by
      nlinarith [min_le_left P.a₁ 1, min_le_right P.a₁ 1, sq_nonneg d1, sq_nonneg d2]
    nlinarith [P.one_sub_couplingRatio_pos, neg_abs_le (⟪c₁MulL P v2, v1⟫_ℂ).re]
  have hsum : ‖uy.1‖ ^ 2 + ‖uy.2‖ ^ 2 ≤ (1 + cL) * (d1 ^ 2 + d2 ^ 2) := by
    linarith [hn uy.1, hn uy.2]
  nlinarith [mul_le_mul_of_nonneg_left hsum
    (mul_nonneg P.one_sub_couplingRatio_pos.le (le_min P.a₁_pos.le zero_le_one)),
    mul_le_mul_of_nonneg_right hlow hden.le]

theorem theta2Form_bound (P : TransmissionCoefficients)
    (φψ Φ : ↥(h1RightSubmodule P.L₀_lt_L) × ↥(h1RightSubmodule P.L₀_lt_L)) :
    ‖theta2Form P φψ Φ‖ ≤ (P.a₂ + 1) * ‖φψ‖ * ‖Φ‖ := by
  have t1 : ‖(P.a₂ : ℂ) * ⟪dR_ P Φ.1.1, dR_ P φψ.1.1⟫_ℂ‖ ≤ P.a₂ * (‖φψ‖ * ‖Φ‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.a₂_pos]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_mul
      ((norm_derivIntervalL_le P.L₀ P.L Φ.1.1).trans (fst_norm_le Φ))
      ((norm_derivIntervalL_le P.L₀ P.L φψ.1.1).trans (fst_norm_le φψ))) P.a₂_pos.le
  have t2 := norm_inner_le_mul ((norm_derivIntervalL_le P.L₀ P.L Φ.2.1).trans (snd_norm_le Φ))
    ((norm_derivIntervalL_le P.L₀ P.L φψ.2.1).trans (snd_norm_le φψ))
  rw [theta2Form_def]
  linarith [norm_add_le ((P.a₂ : ℂ) * ⟪dR_ P Φ.1.1, dR_ P φψ.1.1⟫_ℂ) ⟪dR_ P Φ.2.1, dR_ P φψ.2.1⟫_ℂ]

/-- Coercivity constant for `ϑ₂` on `H¹_R(L₀, L) × H¹_R(L₀, L)`. -/
def theta2CoerciveConst (P : TransmissionCoefficients) : ℝ :=
  min P.a₂ 1 / (1 + poincareConstLeft (P.L - P.L₀))
private lemma poincareConstLeft_sub_pos (P : TransmissionCoefficients) :
    0 < poincareConstLeft (P.L - P.L₀) := by
  rw [poincareConstLeft_def]; exact div_pos
    (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr P.L₀_lt_L))) (sq_pos_of_pos Real.pi_pos)
theorem theta2CoerciveConst_pos (P : TransmissionCoefficients) : 0 < theta2CoerciveConst P :=
  div_pos (lt_min P.a₂_pos zero_lt_one) (by linarith [poincareConstLeft_sub_pos P])

theorem theta2Form_coercive (P : TransmissionCoefficients)
    (φψ : ↥(h1RightSubmodule P.L₀_lt_L) × ↥(h1RightSubmodule P.L₀_lt_L)) :
    theta2CoerciveConst P * (‖φψ.1‖ ^ 2 + ‖φψ.2‖ ^ 2) ≤ (theta2Form P φψ φψ).re := by
  let d1 := ‖dR_ P φψ.1.1‖; let d2 := ‖dR_ P φψ.2.1‖; let cR := poincareConstLeft (P.L - P.L₀)
  have hre : (theta2Form P φψ φψ).re = P.a₂ * d1 ^ 2 + d2 ^ 2 := by
    rw [theta2Form_def]; simp only [Complex.add_re, Complex.re_ofReal_mul, inner_self_re_eq_sq]; rfl
  have hn (w : ↥(h1RightSubmodule P.L₀_lt_L)) : ‖w‖ ^ 2 ≤ (1 + cR) * ‖dR_ P w.1‖ ^ 2 := by
    have hp := poincare_h1Right P.L₀_lt_L w; rw [← poincareConstLeft_def] at hp
    change ‖w.1‖ ^ 2 ≤ _; rw [norm_h1Interval_sq_eq]; linarith
  have hden : 0 < 1 + cR := by linarith [poincareConstLeft_sub_pos P]
  rw [theta2CoerciveConst, div_mul_eq_mul_div, div_le_iff₀ hden]
  have hmin : min P.a₂ 1 * (d1 ^ 2 + d2 ^ 2) ≤ (theta2Form P φψ φψ).re := by
    rw [hre]; nlinarith [min_le_left P.a₂ 1, min_le_right P.a₂ 1, sq_nonneg d1, sq_nonneg d2]
  have hsum : ‖φψ.1‖ ^ 2 + ‖φψ.2‖ ^ 2 ≤ (1 + cR) * (d1 ^ 2 + d2 ^ 2) := by
    linarith [hn φψ.1, hn φψ.2]
  nlinarith [mul_le_mul_of_nonneg_left hsum (le_min P.a₂_pos.le zero_le_one),
    mul_le_mul_of_nonneg_right hmin hden.le]

private lemma norm_restrict_sq_eq (P : TransmissionCoefficients)
    (Ψ : ↥(h1ZeroSubmodule P.zero_lt_L)) : ‖Ψ‖ ^ 2 = ‖rL_ P Ψ‖ ^ 2 + ‖rR_ P Ψ‖ ^ 2 := by
  have hsq := norm_glueH1Zero_sq P.L₀_pos P.L₀_lt_L (rL_ P Ψ) (rR_ P Ψ)
    ((evalRightL_restrictLeftH1 P.L₀_pos P.L₀_lt_L Ψ).trans
      (evalLeftL_restrictRightH1 P.L₀_pos P.L₀_lt_L Ψ).symm)
  rwa [glueH1Zero_restrict P.L₀_pos P.L₀_lt_L Ψ] at hsq
private lemma norm_restrictLeftH1_le (P : TransmissionCoefficients)
    (Ψ : ↥(h1ZeroSubmodule P.zero_lt_L)) : ‖rL_ P Ψ‖ ≤ ‖Ψ‖ := by
  nlinarith [norm_restrict_sq_eq P Ψ, sq_nonneg ‖rR_ P Ψ‖, norm_nonneg (rL_ P Ψ), norm_nonneg Ψ]
private lemma norm_restrictRightH1_le (P : TransmissionCoefficients)
    (Ψ : ↥(h1ZeroSubmodule P.zero_lt_L)) : ‖rR_ P Ψ‖ ≤ ‖Ψ‖ := by
  nlinarith [norm_restrict_sq_eq P Ψ, sq_nonneg ‖rL_ P Ψ‖, norm_nonneg (rR_ P Ψ), norm_nonneg Ψ]

theorem lambdaForm_bound (P : TransmissionCoefficients) (W Φ : VarSpace P) :
    ‖lambdaForm P W Φ‖ ≤ (P.a₁ + P.a₂ + 2 + 2 * ‖c₁MulL P‖) * ‖W‖ * ‖Φ‖ := by
  let WL := (rL_ P W.1, rL_ P W.2); let ΦL := (rL_ P Φ.1, rL_ P Φ.2)
  let WR := (rR_ P W.1, rR_ P W.2); let ΦR := (rR_ P Φ.1, rR_ P Φ.2)
  have mL : ‖WL‖ * ‖ΦL‖ ≤ ‖W‖ * ‖Φ‖ := mul_le_mul
    (max_le ((norm_restrictLeftH1_le P W.1).trans (fst_norm_le W))
      ((norm_restrictLeftH1_le P W.2).trans (snd_norm_le W)))
    (max_le ((norm_restrictLeftH1_le P Φ.1).trans (fst_norm_le Φ))
      ((norm_restrictLeftH1_le P Φ.2).trans (snd_norm_le Φ))) (norm_nonneg ΦL) (norm_nonneg W)
  have mR : ‖WR‖ * ‖ΦR‖ ≤ ‖W‖ * ‖Φ‖ := mul_le_mul
    (max_le ((norm_restrictRightH1_le P W.1).trans (fst_norm_le W))
      ((norm_restrictRightH1_le P W.2).trans (snd_norm_le W)))
    (max_le ((norm_restrictRightH1_le P Φ.1).trans (fst_norm_le Φ))
      ((norm_restrictRightH1_le P Φ.2).trans (snd_norm_le Φ))) (norm_nonneg ΦR) (norm_nonneg W)
  have b1 : ‖theta1Form P WL ΦL‖ ≤ (P.a₁ + 1 + 2 * ‖c₁MulL P‖) * (‖W‖ * ‖Φ‖) :=
    (theta1Form_bound P WL ΦL).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left mL (by have := P.a₁_pos.le; positivity))
  have b2 : ‖theta2Form P WR ΦR‖ ≤ (P.a₂ + 1) * (‖W‖ * ‖Φ‖) :=
    (theta2Form_bound P WR ΦR).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left mR (by have := P.a₂_pos.le; positivity))
  change ‖theta1Form P WL ΦL + theta2Form P WR ΦR‖ ≤ _
  linarith [norm_add_le (theta1Form P WL ΦL) (theta2Form P WR ΦR)]

/-- Coercivity constant for `Λ` on `VarSpace P`. -/
def lambdaCoerciveConst (P : TransmissionCoefficients) : ℝ :=
  min (theta1CoerciveConst P) (theta2CoerciveConst P)
theorem lambdaCoerciveConst_pos (P : TransmissionCoefficients) : 0 < lambdaCoerciveConst P :=
  lt_min (theta1CoerciveConst_pos P) (theta2CoerciveConst_pos P)

theorem lambdaForm_coercive (P : TransmissionCoefficients) (W : VarSpace P) :
    lambdaCoerciveConst P * (‖W.1‖ ^ 2 + ‖W.2‖ ^ 2) ≤ (lambdaForm P W W).re := by
  let WL := (rL_ P W.1, rL_ P W.2); let WR := (rR_ P W.1, rR_ P W.2)
  have c1 := theta1Form_coercive P WL; have c2 := theta2Form_coercive P WR
  have m1 := mul_le_mul_of_nonneg_right
    (min_le_left (theta1CoerciveConst P) (theta2CoerciveConst P))
    (add_nonneg (sq_nonneg ‖WL.1‖) (sq_nonneg ‖WL.2‖))
  have m2 := mul_le_mul_of_nonneg_right
    (min_le_right (theta1CoerciveConst P) (theta2CoerciveConst P))
    (add_nonneg (sq_nonneg ‖WR.1‖) (sq_nonneg ‖WR.2‖))
  rw [lambdaCoerciveConst, norm_restrict_sq_eq P W.1, norm_restrict_sq_eq P W.2,
    lambdaForm_def, Complex.add_re]; dsimp only [WL, WR] at c1 c2 m1 m2; linarith

/-- Explicit continuity constant for `rhsFunctional P F` in terms of `‖F‖`. -/
def rhsBoundConst (P : TransmissionCoefficients) : ℝ :=
  ‖vProjL P‖ + ‖zProjL P‖ + ‖rhsRight1L P‖ + ‖rhsRight2L P‖
theorem rhsBoundConst_nonneg (P : TransmissionCoefficients) : 0 ≤ rhsBoundConst P := by
  unfold rhsBoundConst; positivity

theorem rhsFunctional_bound (P : TransmissionCoefficients) (F : EnergySpace P) (Φ : VarSpace P) :
    ‖rhsFunctional P F Φ‖ ≤ rhsBoundConst P * ‖F‖ * ‖Φ‖ := by
  let Φ₁L := (rL_ P Φ.1).1; let Φ₂L := (rL_ P Φ.2).1
  let Φ₁R := (rR_ P Φ.1).1; let Φ₂R := (rR_ P Φ.2).1
  have i1 := norm_inner_le_mul ((norm_valueIntervalL_le 0 P.L₀ Φ₁L).trans
    ((norm_restrictLeftH1_le P Φ.1).trans (fst_norm_le Φ))) (by simpa using (vProjL P).le_opNorm F)
  have i2 := norm_inner_le_mul ((norm_valueIntervalL_le 0 P.L₀ Φ₂L).trans
    ((norm_restrictLeftH1_le P Φ.2).trans (snd_norm_le Φ))) (by simpa using (zProjL P).le_opNorm F)
  have i3 := norm_inner_le_mul ((norm_valueIntervalL_le P.L₀ P.L Φ₁R).trans
    ((norm_restrictRightH1_le P Φ.1).trans (fst_norm_le Φ)))
    (by simpa using (rhsRight1L P).le_opNorm F)
  have i4 := norm_inner_le_mul ((norm_valueIntervalL_le P.L₀ P.L Φ₂R).trans
    ((norm_restrictRightH1_le P Φ.2).trans (snd_norm_le Φ)))
    (by simpa using (rhsRight2L P).le_opNorm F)
  unfold rhsFunctional rhsBoundConst
  linarith [norm_add4_le ⟪vL_ P Φ₁L, F.v⟫_ℂ ⟪vL_ P Φ₂L, F.z⟫_ℂ
    ⟪vR_ P Φ₁R, rhsRight1 P F⟫_ℂ ⟪vR_ P Φ₂R, rhsRight2 P F⟫_ℂ]

/-! ### Variational Solvability, Elliptic Regularity, and Stationary Problem -/

private def dispSubmodule (P : TransmissionCoefficients) : Submodule ℂ (EnergySpace P) :=
  LinearMap.ker (vProjL P : EnergySpace P →ₗ[ℂ] L2Interval 0 P.L₀) ⊓
    LinearMap.ker (zProjL P : EnergySpace P →ₗ[ℂ] L2Interval 0 P.L₀) ⊓
    LinearMap.ker (ηProjL P : EnergySpace P →ₗ[ℂ] L2Interval P.L₀ P.L) ⊓
    LinearMap.ker (ξProjL P : EnergySpace P →ₗ[ℂ] L2Interval P.L₀ P.L)
private local instance instCompleteSpaceDispSubmodule (P : TransmissionCoefficients) :
    CompleteSpace ↥(dispSubmodule P) :=
  ((((vProjL P).isClosed_ker.inter (zProjL P).isClosed_ker).inter
    (ηProjL P).isClosed_ker).inter (ξProjL P).isClosed_ker).completeSpace_coe
private def embedDisp (P : TransmissionCoefficients) (Φ : VarSpace P) : ↥(dispSubmodule P) :=
  ⟨⟨rL_ P Φ.1, 0, rL_ P Φ.2, 0, rR_ P Φ.1, 0, rR_ P Φ.2, 0,
    (evalRightL_restrictLeftH1 P.L₀_pos P.L₀_lt_L Φ.1).trans
      (evalLeftL_restrictRightH1 P.L₀_pos P.L₀_lt_L Φ.1).symm,
    (evalRightL_restrictLeftH1 P.L₀_pos P.L₀_lt_L Φ.2).trans
      (evalLeftL_restrictRightH1 P.L₀_pos P.L₀_lt_L Φ.2).symm⟩, by simp [dispSubmodule]⟩
private def glueVar (P : TransmissionCoefficients) (U : EnergySpace P) : VarSpace P :=
  (glueH1Zero P.L₀_pos P.L₀_lt_L U.u U.φ U.u_trans, glueH1Zero P.L₀_pos P.L₀_lt_L U.y U.ψ U.y_trans)
private def valLeftDispL (P : TransmissionCoefficients)
    (pr : EnergySpace P →L[ℂ] ↥(h1LeftSubmodule P.L₀_pos)) :
    ↥(dispSubmodule P) →L[ℂ] L2Interval 0 P.L₀ :=
  (vL_ P).comp ((h1LeftSubmodule P.L₀_pos).subtypeL.comp (pr.comp (dispSubmodule P).subtypeL))
private def valRightDispL (P : TransmissionCoefficients)
    (pr : EnergySpace P →L[ℂ] ↥(h1RightSubmodule P.L₀_lt_L)) :
    ↥(dispSubmodule P) →L[ℂ] L2Interval P.L₀ P.L :=
  (vR_ P).comp ((h1RightSubmodule P.L₀_lt_L).subtypeL.comp (pr.comp (dispSubmodule P).subtypeL))
private def dispSolL (P : TransmissionCoefficients) : EnergySpace P →L[ℂ] ↥(dispSubmodule P) :=
  (valLeftDispL P (uProjL P)).adjoint.comp (vProjL P) +
    (valLeftDispL P (yProjL P)).adjoint.comp (zProjL P) +
    (valRightDispL P (φProjL P)).adjoint.comp (rhsRight1L P) +
    (valRightDispL P (ψProjL P)).adjoint.comp (rhsRight2L P)
private def varSol (P : TransmissionCoefficients) (F : EnergySpace P) : VarSpace P :=
  glueVar P (dispSolL P F).1
private lemma varSol_spec (P : TransmissionCoefficients) (F : EnergySpace P) (Φ : VarSpace P) :
    lambdaForm P (varSol P F) Φ = rhsFunctional P F Φ := by
  let U := dispSolL P F
  have hlhs : ⟪embedDisp P Φ, U⟫_ℂ = lambdaForm P (varSol P F) Φ := by
    rw [Submodule.coe_inner, energyInner_eq, lambdaForm_def]
    simp only [embedDisp, varSol, glueVar, restrictLeftH1_glueH1Zero,
      restrictRightH1_glueH1Zero, theta1Form_def, theta2Form_def, inner_zero_left]; ring
  have hrhs : ⟪embedDisp P Φ, U⟫_ℂ = rhsFunctional P F Φ := by
    dsimp only [U, dispSolL]; simp only [add_apply, ContinuousLinearMap.comp_apply,
      inner_add_right, ContinuousLinearMap.adjoint_inner_right, valLeftDispL, valRightDispL,
      Submodule.subtypeL_apply, uProjL_apply, yProjL_apply, φProjL_apply, ψProjL_apply,
      vProjL_apply, zProjL_apply, rhsRight1L_apply, rhsRight2L_apply, embedDisp]; rfl
  exact hlhs.symm.trans hrhs
private lemma lambdaForm_add_left (P : TransmissionCoefficients) (W₁ W₂ Φ : VarSpace P) :
    lambdaForm P (W₁ + W₂) Φ = lambdaForm P W₁ Φ + lambdaForm P W₂ Φ := by
  unfold lambdaForm theta1Form theta2Form
  simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add, inner_add_right]; ring
private lemma lambdaForm_smul_left (P : TransmissionCoefficients) (c : ℂ) (W Φ : VarSpace P) :
    lambdaForm P (c • W) Φ = c * lambdaForm P W Φ := by
  unfold lambdaForm theta1Form theta2Form
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul_of_tower,
    inner_smul_right]; ring

/-- Lax--Milgram unique solvability of the variational problem (2.19) on `VarSpace P`. -/
theorem existsUnique_variational_solution (P : TransmissionCoefficients) (F : EnergySpace P) :
    ∃! W : VarSpace P, ∀ Φ : VarSpace P, lambdaForm P W Φ = rhsFunctional P F Φ := by
  refine ⟨varSol P F, varSol_spec P F, fun W' hW' ↦ ?_⟩
  let Δ := W' - varSol P F
  have h0 : (lambdaForm P Δ Δ).re = 0 := by
    rw [show Δ = W' + (-1 : ℂ) • varSol P F by dsimp [Δ]; rw [neg_one_smul, sub_eq_add_neg],
      lambdaForm_add_left, lambdaForm_smul_left, hW', varSol_spec]; simp
  have hsq : ‖Δ.1‖ ^ 2 + ‖Δ.2‖ ^ 2 = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right ((lambdaForm_coercive P Δ).trans h0.le) (lambdaCoerciveConst_pos P))
    (by positivity)
  have z1 : ‖Δ.1‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖Δ.2‖]) (sq_nonneg _)
  have z2 : ‖Δ.2‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖Δ.1‖]) (sq_nonneg _)
  exact sub_eq_zero.mp (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp z1))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp z2)))

theorem norm_of_variational_solution_le (P : TransmissionCoefficients) {F : EnergySpace P}
    {W : VarSpace P} (hW : ∀ Φ : VarSpace P, lambdaForm P W Φ = rhsFunctional P F Φ) :
    ‖W‖ ≤ rhsBoundConst P / lambdaCoerciveConst P * ‖F‖ := by
  have hsq : ‖W‖ ^ 2 ≤ ‖W.1‖ ^ 2 + ‖W.2‖ ^ 2 := by
    rcases max_choice ‖W.1‖ ‖W.2‖ with h | h <;>
      { change max ‖W.1‖ ‖W.2‖ ^ 2 ≤ _; rw [h]; linarith [sq_nonneg ‖W.1‖, sq_nonneg ‖W.2‖] }
  have hc : lambdaCoerciveConst P * ‖W‖ ^ 2 ≤ rhsBoundConst P * ‖F‖ * ‖W‖ :=
    (mul_le_mul_of_nonneg_left hsq (lambdaCoerciveConst_pos P).le).trans
      ((lambdaForm_coercive P W).trans ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        (by rw [hW W]; exact rhsFunctional_bound P F W))))
  rw [div_mul_eq_mul_div, le_div_iff₀ (lambdaCoerciveConst_pos P)]
  by_cases h0 : ‖W‖ = 0
  · rw [h0, zero_mul]; exact mul_nonneg (rhsBoundConst_nonneg P) (norm_nonneg F)
  · exact le_of_mul_le_mul_right (by nlinarith) (lt_of_le_of_ne (norm_nonneg W) (Ne.symm h0))

private lemma ibp_left_conj {b : ℝ} (hb : 0 < b) {u : H1Interval 0 b} (hu : IsInH2 0 b u)
    (v : ↥(h1LeftSubmodule hb)) :
    ⟪derivIntervalL 0 b v.1, derivIntervalL 0 b u⟫_ℂ + ⟪valueIntervalL 0 b v.1, deriv2H2 hu⟫_ℂ =
      starRingEnd ℂ (evalRightL hb v.1) * evalRightL hb (deriv1H2 hu) := by
  simpa only [map_add, inner_conj_symm, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    using congrArg (starRingEnd ℂ) (ibp_wave_left hb hu v)
private lemma ibp_right_conj {a b : ℝ} (hab : a < b) {φ : H1Interval a b} (hφ : IsInH2 a b φ)
    (η : ↥(h1RightSubmodule hab)) :
    ⟪derivIntervalL a b η.1, derivIntervalL a b φ⟫_ℂ + ⟪valueIntervalL a b η.1, deriv2H2 hφ⟫_ℂ =
      -(starRingEnd ℂ (evalLeftL hab η.1) * evalLeftL hab (deriv1H2 hφ)) := by
  simpa only [map_add, inner_conj_symm, map_neg, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply] using congrArg (starRingEnd ℂ) (ibp_wave_right hab hφ η)
private lemma neg_sub_sub_cancel {G : Type*} [AddCommGroup G] (a b c : G) :
    -(a - b - c) + -b + -c = -a := by abel
private lemma neg_add_sub_cancel {G : Type*} [AddCommGroup G] (a b : G) :
    -(a + b) - -b = -a := by abel
private lemma inner_c₁MulL_value_left (P : TransmissionCoefficients)
    (u : H1Interval 0 P.L₀) (g : L2Interval 0 P.L₀) :
    ⟪c₁MulL P (vL_ P u), g⟫_ℂ = ⟪vL_ P u, c₁MulL P g⟫_ℂ := c₁MulL_self_adj' P (vL_ P u) g

theorem lambdaForm_glue_eq_rhsFunctional_neg_systemOperator (P : TransmissionCoefficients)
    (U : (systemOperator P).domain) (Φ : VarSpace P) :
    lambdaForm P (glueH1Zero P.L₀_pos P.L₀_lt_L U.1.u U.1.φ U.1.u_trans,
      glueH1Zero P.L₀_pos P.L₀_lt_L U.1.y U.1.ψ U.1.y_trans) Φ =
      rhsFunctional P (-systemOperator P U) Φ := by
  let Φ₁L := rL_ P Φ.1; let Φ₂L := rL_ P Φ.2; let Φ₁R := rR_ P Φ.1; let Φ₂R := rR_ P Φ.2
  have htr1 : evalRightL P.L₀_pos Φ₁L.1 = evalLeftL P.L₀_lt_L Φ₁R.1 :=
    (evalRightL_restrictLeftH1 P.L₀_pos P.L₀_lt_L Φ.1).trans
      (evalLeftL_restrictRightH1 P.L₀_pos P.L₀_lt_L Φ.1).symm
  have htr2 : evalRightL P.L₀_pos Φ₂L.1 = evalLeftL P.L₀_lt_L Φ₂R.1 :=
    (evalRightL_restrictLeftH1 P.L₀_pos P.L₀_lt_L Φ.2).trans
      (evalLeftL_restrictRightH1 P.L₀_pos P.L₀_lt_L Φ.2).symm
  have hu := ibp_left_conj P.L₀_pos (domUH2 U) Φ₁L; have hy := ibp_left_conj P.L₀_pos (domYH2 U) Φ₂L
  have hφ := ibp_right_conj P.L₀_lt_L (domPhiH2 U) Φ₁R
  have hψ := ibp_right_conj P.L₀_lt_L (domPsiH2 U) Φ₂R
  have hr1 : rhsRight1 P (-systemOperator P U) = -((P.a₂ : ℂ) • deriv2H2 (domPhiH2 U)) := by
    unfold rhsRight1; simp only [EnergySpace.neg_η, EnergySpace.neg_ψ, EnergySpace.neg_φ,
      systemOperator_η, systemOperator_ψ, systemOperator_φ, Submodule.coe_neg, map_neg,
      value_domXiH1, value_domEtaH1]; exact neg_sub_sub_cancel _ _ _
  have hr2 : rhsRight2 P (-systemOperator P U) = -deriv2H2 (domPsiH2 U) := by
    unfold rhsRight2; simp only [EnergySpace.neg_ξ, EnergySpace.neg_φ, systemOperator_ξ,
      systemOperator_φ, Submodule.coe_neg, map_neg, value_domEtaH1]; exact neg_add_sub_cancel _ _
  have hrhs : rhsFunctional P (-systemOperator P U) Φ =
      -((P.a₁ : ℂ) * ⟪vL_ P Φ₁L.1, deriv2H2 (domUH2 U)⟫_ℂ -
          ⟪c₁MulL P (vL_ P Φ₁L.1), vL_ P U.1.y.1⟫_ℂ) -
        (⟪vL_ P Φ₂L.1, deriv2H2 (domYH2 U)⟫_ℂ - ⟪c₁MulL P (vL_ P Φ₂L.1), vL_ P U.1.u.1⟫_ℂ) -
        (P.a₂ : ℂ) * ⟪vR_ P Φ₁R.1, deriv2H2 (domPhiH2 U)⟫_ℂ -
        ⟪vR_ P Φ₂R.1, deriv2H2 (domPsiH2 U)⟫_ℂ := by
    change ⟪vL_ P Φ₁L.1, (-systemOperator P U).v⟫_ℂ + ⟪vL_ P Φ₂L.1, (-systemOperator P U).z⟫_ℂ +
      ⟪vR_ P Φ₁R.1, rhsRight1 P (-systemOperator P U)⟫_ℂ +
      ⟪vR_ P Φ₂R.1, rhsRight2 P (-systemOperator P U)⟫_ℂ = _
    simp only [hr1, hr2, EnergySpace.neg_v, EnergySpace.neg_z, systemOperator_v, systemOperator_z,
      inner_neg_right, inner_sub_right, inner_smul_right, inner_c₁MulL_value_left]; ring
  rw [hrhs, lambdaForm_def]
  simp only [restrictLeftH1_glueH1Zero, restrictRightH1_glueH1Zero, theta1Form_def, theta2Form_def]
  change (P.a₁ : ℂ) * ⟪dL_ P Φ₁L.1, dL_ P U.1.u.1⟫_ℂ + ⟪dL_ P Φ₂L.1, dL_ P U.1.y.1⟫_ℂ +
    ⟪c₁MulL P (vL_ P Φ₁L.1), vL_ P U.1.y.1⟫_ℂ + ⟪c₁MulL P (vL_ P Φ₂L.1), vL_ P U.1.u.1⟫_ℂ +
    ((P.a₂ : ℂ) * ⟪dR_ P Φ₁R.1, dR_ P U.1.φ.1⟫_ℂ + ⟪dR_ P Φ₂R.1, dR_ P U.1.ψ.1⟫_ℂ) = _
  rw [htr1] at hu; rw [htr2] at hy
  linear_combination (P.a₁ : ℂ) * hu + hy + (P.a₂ : ℂ) * hφ + hψ +
    starRingEnd ℂ (evalLeftL P.L₀_lt_L Φ₁R.1) * dom_u_flux U +
    starRingEnd ℂ (evalLeftL P.L₀_lt_L Φ₂R.1) * dom_y_flux U

theorem eq_zero_of_systemOperator_eq_zero (P : TransmissionCoefficients)
    (U : (systemOperator P).domain) (hU : systemOperator P U = 0) : U = 0 := by
  have hv0 : U.1.v = 0 := by rw [← value_domVH1 U, ← systemOperator_u, hU]; simp
  have hz0 : U.1.z = 0 := by rw [← value_domZH1 U, ← systemOperator_y, hU]; simp
  have hη0 : U.1.η = 0 := by rw [← value_domEtaH1 U, ← systemOperator_φ, hU]; simp
  have hξ0 : U.1.ξ = 0 := by rw [← value_domXiH1 U, ← systemOperator_ψ, hU]; simp
  have hW0 : glueVar P U.1 = 0 := (existsUnique_variational_solution P 0).unique
    (fun Φ ↦ by simpa [glueVar, hU] using lambdaForm_glue_eq_rhsFunctional_neg_systemOperator P U Φ)
    (fun Φ ↦ by unfold lambdaForm theta1Form theta2Form rhsFunctional rhsRight1 rhsRight2; simp)
  have hu0 : U.1.u = 0 := by simpa [glueVar] using congrArg (rL_ P ∘ Prod.fst) hW0
  have hφ0 : U.1.φ = 0 := by simpa [glueVar] using congrArg (rR_ P ∘ Prod.fst) hW0
  have hy0 : U.1.y = 0 := by simpa [glueVar] using congrArg (rL_ P ∘ Prod.snd) hW0
  have hψ0 : U.1.ψ = 0 := by simpa [glueVar] using congrArg (rR_ P ∘ Prod.snd) hW0
  exact Subtype.ext (EnergySpace.ext (hu0.trans EnergySpace.zero_u.symm)
    (hv0.trans EnergySpace.zero_v.symm) (hy0.trans EnergySpace.zero_y.symm)
    (hz0.trans EnergySpace.zero_z.symm) (hφ0.trans EnergySpace.zero_φ.symm)
    (hη0.trans EnergySpace.zero_η.symm) (hψ0.trans EnergySpace.zero_ψ.symm)
    (hξ0.trans EnergySpace.zero_ξ.symm))

theorem ker_systemOperator_eq_bot (P : TransmissionCoefficients) :
    LinearMap.ker (systemOperator P).toFun = ⊥ :=
  eq_bot_iff.mpr fun U hU ↦ eq_zero_of_systemOperator_eq_zero P U hU

private lemma isInH2_of_scaled_weak_poisson {a b : ℝ} (hab : a < b) {κ : ℝ} (hκ : 0 < κ)
    (w : H1Interval a b) (g : L2Interval a b) (hw : ∀ ψ : ↥(h1ZeroSubmodule hab),
      (κ : ℂ) * ⟪derivIntervalL a b ψ.1, derivIntervalL a b w⟫_ℂ = -⟪valueIntervalL a b ψ.1, g⟫_ℂ) :
    ∃ hw2 : IsInH2 a b w, (κ : ℂ) • deriv2H2 hw2 = g := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  obtain ⟨hw2, heq⟩ := isInH2_of_weak_poisson hab w (-((κ : ℂ)⁻¹ • g)) fun ψ ↦ by
    simp only [inner_neg_right, inner_smul_right]
    have h0 := congrArg ((κ : ℂ)⁻¹ * ·) (hw ψ); rwa [inv_mul_cancel_left₀ hκc, mul_neg] at h0
  exact ⟨hw2, by rw [heq, neg_neg, smul_smul, mul_inv_cancel₀ hκc, one_smul]⟩
private lemma eq_neg_sub_of_add_eq {x c r : ℂ} (h : x + c = r) : x = -(c - r) := by
  linear_combination h
private lemma flux_alg {κ₁ κ₂ d1 v1 f1 d2 v2 f2 c r1 r2 : ℂ}
    (hb1 : d1 + v1 = f1) (hb2 : d2 + v2 = -f2) (hp1 : κ₁ * v1 = c - r1) (hp2 : κ₂ * v2 = -r2)
    (hv : κ₁ * d1 + c + κ₂ * d2 = r1 + r2) : κ₁ * f1 = κ₂ * f2 := by
  linear_combination -κ₁ * hb1 - κ₂ * hb2 + hp1 + hp2 + hv
private lemma flux_alg1 {d1 v1 f1 d2 v2 f2 c r1 r2 : ℂ}
    (hb1 : d1 + v1 = f1) (hb2 : d2 + v2 = -f2) (hp1 : v1 = c - r1) (hp2 : v2 = -r2)
    (hv : d1 + c + d2 = r1 + r2) : f1 = f2 := by
  linear_combination -hb1 - hb2 + hp1 + hp2 + hv
private lemma expand_var {P : TransmissionCoefficients} {F D : EnergySpace P}
    (hspec : ∀ Φ : VarSpace P, lambdaForm P (glueVar P D) Φ = rhsFunctional P F Φ)
    (Φ : VarSpace P) :
    theta1Form P (D.u, D.y) (rL_ P Φ.1, rL_ P Φ.2) +
      theta2Form P (D.φ, D.ψ) (rR_ P Φ.1, rR_ P Φ.2) = rhsFunctional P F Φ := by
  have h := hspec Φ; rw [lambdaForm_def] at h
  simpa only [glueVar, restrictLeftH1_glueH1Zero, restrictRightH1_glueH1Zero] using h

private lemma elliptic_left_of_var {P : TransmissionCoefficients} {F D : EnergySpace P}
    (hspec : ∀ Φ : VarSpace P, lambdaForm P (glueVar P D) Φ = rhsFunctional P F Φ) :
    ∃ (hu : IsInH2 0 P.L₀ D.u.1) (hy : IsInH2 0 P.L₀ D.y.1),
      (P.a₁ : ℂ) • deriv2H2 hu = c₁MulL P (vL_ P D.y.1) - F.v ∧
      deriv2H2 hy = c₁MulL P (vL_ P D.u.1) - F.z := by
  obtain ⟨hu, hu_pde⟩ := isInH2_of_scaled_weak_poisson P.L₀_pos P.a₁_pos D.u.1
    (c₁MulL P (vL_ P D.y.1) - F.v) fun ψ₁ ↦ by
      have h := expand_var hspec (eL_ P ψ₁, 0); unfold rhsFunctional at h
      simp only [map_zero, restrictRightH1_extendLeftZero, theta1Form_def, theta2Form_def,
        Submodule.coe_zero, inner_zero_left, mul_zero, add_zero, restrictLeftH1_extendLeftZero,
        inner_c₁MulL_value_left] at h
      rw [inner_sub_right (vL_ P ψ₁.1)]; exact eq_neg_sub_of_add_eq h
  obtain ⟨hy, hy_pde'⟩ := isInH2_of_scaled_weak_poisson P.L₀_pos zero_lt_one D.y.1
    (c₁MulL P (vL_ P D.u.1) - F.z) fun ψ₂ ↦ by
      have h := expand_var hspec (0, eL_ P ψ₂); unfold rhsFunctional at h
      simp only [map_zero, restrictRightH1_extendLeftZero, theta1Form_def, theta2Form_def,
        Submodule.coe_zero, inner_zero_left, mul_zero, add_zero, zero_add,
        restrictLeftH1_extendLeftZero, inner_c₁MulL_value_left] at h
      rw [Complex.ofReal_one, one_mul, inner_sub_right (vL_ P ψ₂.1)]; exact eq_neg_sub_of_add_eq h
  exact ⟨hu, hy, hu_pde, by simpa only [Complex.ofReal_one, one_smul] using hy_pde'⟩

private lemma elliptic_right_of_var {P : TransmissionCoefficients} {F D : EnergySpace P}
    (hspec : ∀ Φ : VarSpace P, lambdaForm P (glueVar P D) Φ = rhsFunctional P F Φ) :
    ∃ (hφ : IsInH2 P.L₀ P.L D.φ.1) (hψ : IsInH2 P.L₀ P.L D.ψ.1),
      (P.a₂ : ℂ) • deriv2H2 hφ = -rhsRight1 P F ∧ deriv2H2 hψ = -rhsRight2 P F := by
  obtain ⟨hφ, hφ_pde⟩ := isInH2_of_scaled_weak_poisson P.L₀_lt_L P.a₂_pos D.φ.1
    (-rhsRight1 P F) fun ψ₃ ↦ by
      have h := expand_var hspec (eR_ P ψ₃, 0); unfold rhsFunctional at h
      simp only [map_zero, restrictLeftH1_extendRightZero, theta1Form_def, theta2Form_def,
        Submodule.coe_zero, inner_zero_left, mul_zero, add_zero, zero_add,
        restrictRightH1_extendRightZero] at h
      rw [inner_neg_right (vR_ P ψ₃.1), neg_neg]; exact h
  obtain ⟨hψ, hψ_eq⟩ := isInH2_of_weak_poisson P.L₀_lt_L D.ψ.1 (rhsRight2 P F) fun ψ₄ ↦ by
    have h := expand_var hspec (0, eR_ P ψ₄); unfold rhsFunctional at h
    simpa only [map_zero, restrictLeftH1_extendRightZero, theta1Form_def, theta2Form_def,
      Submodule.coe_zero, inner_zero_left, mul_zero, add_zero, zero_add,
      restrictRightH1_extendRightZero] using h
  exact ⟨hφ, hψ, hφ_pde, hψ_eq⟩

private lemma flux_of_var {P : TransmissionCoefficients} {F D : EnergySpace P}
    (hspec : ∀ Φ : VarSpace P, lambdaForm P (glueVar P D) Φ = rhsFunctional P F Φ)
    {hu : IsInH2 0 P.L₀ D.u.1} {hy : IsInH2 0 P.L₀ D.y.1}
    {hφ : IsInH2 P.L₀ P.L D.φ.1} {hψ : IsInH2 P.L₀ P.L D.ψ.1}
    (hu_pde : (P.a₁ : ℂ) • deriv2H2 hu = c₁MulL P (vL_ P D.y.1) - F.v)
    (hy_pde : deriv2H2 hy = c₁MulL P (vL_ P D.u.1) - F.z)
    (hφ_pde : (P.a₂ : ℂ) • deriv2H2 hφ = -rhsRight1 P F)
    (hψ_eq : deriv2H2 hψ = -rhsRight2 P F) :
    (P.a₁ : ℂ) * evalRightL P.L₀_pos (deriv1H2 hu) =
        (P.a₂ : ℂ) * evalLeftL P.L₀_lt_L (deriv1H2 hφ) ∧
      evalRightL P.L₀_pos (deriv1H2 hy) = evalLeftL P.L₀_lt_L (deriv1H2 hψ) := by
  obtain ⟨Φ₀, hΦ₀⟩ := exists_h1ZeroSubmodule_evalAtL_eq_one P.L₀_pos P.L₀_lt_L
  let Φ₀L := rL_ P Φ₀; let Φ₀R := rR_ P Φ₀; let wL := vL_ P Φ₀L.1; let wR := vR_ P Φ₀R.1
  have h₀L : evalRightL P.L₀_pos Φ₀L.1 = 1 :=
    (evalRightL_restrictLeftH1 P.L₀_pos P.L₀_lt_L Φ₀).trans hΦ₀
  have h₀R : evalLeftL P.L₀_lt_L Φ₀R.1 = 1 :=
    (evalLeftL_restrictRightH1 P.L₀_pos P.L₀_lt_L Φ₀).trans hΦ₀
  refine ⟨?_, ?_⟩
  · have hv := expand_var hspec (Φ₀, 0); unfold rhsFunctional at hv
    simp only [map_zero, theta1Form_def, theta2Form_def, Submodule.coe_zero, inner_zero_left,
      add_zero, inner_c₁MulL_value_left] at hv
    have ibu := ibp_left_conj P.L₀_pos hu Φ₀L; have ibφ := ibp_right_conj P.L₀_lt_L hφ Φ₀R
    simp only [h₀L, map_one, one_mul] at ibu; simp only [h₀R, map_one, one_mul] at ibφ
    have ip1 : (P.a₁ : ℂ) * ⟪wL, deriv2H2 hu⟫_ℂ = ⟪wL, c₁MulL P (vL_ P D.y.1)⟫_ℂ - ⟪wL, F.v⟫_ℂ := by
      rw [← inner_smul_right, hu_pde, inner_sub_right wL]
    have ip2 : (P.a₂ : ℂ) * ⟪wR, deriv2H2 hφ⟫_ℂ = -⟪wR, rhsRight1 P F⟫_ℂ := by
      rw [← inner_smul_right, hφ_pde, inner_neg_right wR]
    exact @flux_alg (P.a₁ : ℂ) (P.a₂ : ℂ) _ _ _ _ _ _ _ _ _ ibu ibφ ip1 ip2 hv
  · have hv := expand_var hspec (0, Φ₀); unfold rhsFunctional at hv
    simp only [map_zero, theta1Form_def, theta2Form_def, Submodule.coe_zero, inner_zero_left,
      mul_zero, add_zero, zero_add, inner_c₁MulL_value_left] at hv
    have iby := ibp_left_conj P.L₀_pos hy Φ₀L; have ibψ := ibp_right_conj P.L₀_lt_L hψ Φ₀R
    simp only [h₀L, map_one, one_mul] at iby; simp only [h₀R, map_one, one_mul] at ibψ
    have ip1 : ⟪wL, deriv2H2 hy⟫_ℂ = ⟪wL, c₁MulL P (vL_ P D.u.1)⟫_ℂ - ⟪wL, F.z⟫_ℂ := by
      rw [hy_pde, inner_sub_right wL]
    have ip2 : ⟪wR, deriv2H2 hψ⟫_ℂ = -⟪wR, rhsRight2 P F⟫_ℂ := by rw [hψ_eq, inner_neg_right wR]
    exact flux_alg1 iby ibψ ip1 ip2 hv

/-! ### Resolvent at Zero and Compactness of `R(0, \mathcal{A})` -/

private def mkEnergyIsoL {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {P : TransmissionCoefficients} (f : X →ₗ[ℂ] EnergySpace P)
    (hn : ∀ g : X, (⟪f g, f g⟫_ℂ).re = ‖g‖ ^ 2) : X →L[ℂ] EnergySpace P :=
  LinearMap.mkContinuous f 1 fun g ↦
    le_of_sq_le_sq (by rw [← inner_self_re_eq_sq, hn, one_mul]) (by positivity)
private def embedVL (P : TransmissionCoefficients) : L2Interval 0 P.L₀ →L[ℂ] EnergySpace P :=
  mkEnergyIsoL ⟨⟨fun g ↦ ⟨0, g, 0, 0, 0, 0, 0, 0, by simp, by simp⟩, fun _ _ ↦ by ext1 <;> simp⟩,
    fun _ _ ↦ by ext1 <;> simp⟩ fun g ↦ by rw [energyInner_eq]; simp; norm_cast
private def embedZL (P : TransmissionCoefficients) : L2Interval 0 P.L₀ →L[ℂ] EnergySpace P :=
  mkEnergyIsoL ⟨⟨fun g ↦ ⟨0, 0, 0, g, 0, 0, 0, 0, by simp, by simp⟩, fun _ _ ↦ by ext1 <;> simp⟩,
    fun _ _ ↦ by ext1 <;> simp⟩ fun g ↦ by rw [energyInner_eq]; simp; norm_cast
private def embedEtaL (P : TransmissionCoefficients) : L2Interval P.L₀ P.L →L[ℂ] EnergySpace P :=
  mkEnergyIsoL ⟨⟨fun g ↦ ⟨0, 0, 0, 0, 0, g, 0, 0, by simp, by simp⟩, fun _ _ ↦ by ext1 <;> simp⟩,
    fun _ _ ↦ by ext1 <;> simp⟩ fun g ↦ by rw [energyInner_eq]; simp; norm_cast
private def embedXiL (P : TransmissionCoefficients) : L2Interval P.L₀ P.L →L[ℂ] EnergySpace P :=
  mkEnergyIsoL ⟨⟨fun g ↦ ⟨0, 0, 0, 0, 0, 0, 0, g, by simp, by simp⟩, fun _ _ ↦ by ext1 <;> simp⟩,
    fun _ _ ↦ by ext1 <;> simp⟩ fun g ↦ by rw [energyInner_eq]; simp; norm_cast
private def velEmbedL (P : TransmissionCoefficients) : EnergySpace P →L[ℂ] EnergySpace P :=
  -((embedVL P).comp ((vL_ P).comp ((h1LeftSubmodule P.L₀_pos).subtypeL.comp (uProjL P)))) -
    (embedZL P).comp ((vL_ P).comp ((h1LeftSubmodule P.L₀_pos).subtypeL.comp (yProjL P))) -
    (embedEtaL P).comp ((vR_ P).comp ((h1RightSubmodule P.L₀_lt_L).subtypeL.comp (φProjL P))) -
    (embedXiL P).comp ((vR_ P).comp ((h1RightSubmodule P.L₀_lt_L).subtypeL.comp (ψProjL P)))
private def negSystemOperatorInvL (P : TransmissionCoefficients) :
    EnergySpace P →L[ℂ] EnergySpace P := (dispSubmodule P).subtypeL.comp (dispSolL P) + velEmbedL P

private lemma negSystemOperatorInvL_parts (P : TransmissionCoefficients) (F : EnergySpace P) :
    let U := negSystemOperatorInvL P F; let D := (dispSolL P F).1
    U.u = D.u ∧ U.v = -vL_ P F.u.1 ∧ U.y = D.y ∧ U.z = -vL_ P F.y.1 ∧
      U.φ = D.φ ∧ U.η = -vR_ P F.φ.1 ∧ U.ψ = D.ψ ∧ U.ξ = -vR_ P F.ψ.1 := by
  have hm := (dispSolL P F).2
  have hv0 : (dispSolL P F).1.v = 0 := by simpa using hm.1.1.1
  have hz0 : (dispSolL P F).1.z = 0 := by simpa using hm.1.1.2
  have hη0 : (dispSolL P F).1.η = 0 := by simpa using hm.1.2
  have hξ0 : (dispSolL P F).1.ξ = 0 := by simpa using hm.2
  dsimp only [negSystemOperatorInvL, velEmbedL, embedVL, embedZL, embedEtaL, embedXiL,
    mkEnergyIsoL, add_apply, sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    uProjL_apply, yProjL_apply, φProjL_apply, ψProjL_apply]
  exact ⟨by simp, by simp [hv0], by simp, by simp [hz0],
    by simp, by simp [hη0], by simp, by simp [hξ0]⟩
private lemma deriv1H2_congr {a b : ℝ} {u₁ u₂ : H1Interval a b} (h : u₁ = u₂)
    (h₁ : IsInH2 a b u₁) (h₂ : IsInH2 a b u₂) : deriv1H2 h₁ = deriv1H2 h₂ := by subst h; rfl
private lemma deriv2H2_congr {a b : ℝ} {u₁ u₂ : H1Interval a b} (h : u₁ = u₂)
    (h₁ : IsInH2 a b u₁) (h₂ : IsInH2 a b u₂) : deriv2H2 h₁ = deriv2H2 h₂ := by subst h; rfl

private lemma statSol_of_parts {P : TransmissionCoefficients} {F U₀ D : EnergySpace P}
    (hp : U₀.u = D.u ∧ U₀.v = -vL_ P F.u.1 ∧ U₀.y = D.y ∧ U₀.z = -vL_ P F.y.1 ∧
      U₀.φ = D.φ ∧ U₀.η = -vR_ P F.φ.1 ∧ U₀.ψ = D.ψ ∧ U₀.ξ = -vR_ P F.ψ.1)
    (hspec : ∀ Φ : VarSpace P, lambdaForm P (glueVar P D) Φ = rhsFunctional P F Φ) :
    ∃ hdom : U₀ ∈ (systemOperator P).domain, -systemOperator P ⟨U₀, hdom⟩ = F := by
  obtain ⟨hu, hy, hu_pde, hy_pde⟩ := elliptic_left_of_var hspec
  obtain ⟨hφ, hψ, hφ_pde, hψ_pde⟩ := elliptic_right_of_var hspec
  obtain ⟨hfu, hfy⟩ := flux_of_var hspec hu_pde hy_pde hφ_pde hψ_pde
  rcases hp with ⟨hu_eq, hv_eq, hy_eq, hz_eq, hφ_eq, hη_eq, hψ_eq, hξ_eq⟩
  have hu' : IsInH2 0 P.L₀ U₀.u.1 := by rwa [hu_eq]
  have hy' : IsInH2 0 P.L₀ U₀.y.1 := by rwa [hy_eq]
  have hφ' : IsInH2 P.L₀ P.L U₀.φ.1 := by rwa [hφ_eq]
  have hψ' : IsInH2 P.L₀ P.L U₀.ψ.1 := by rwa [hψ_eq]
  have hdom : U₀ ∈ (systemOperator P).domain := by
    rw [mem_systemOperator_domain_iff, inOperatorDomain_def]
    refine ⟨hu', hy', hφ', hψ', -F.u, -F.y, -F.φ, -F.ψ, by simp [hv_eq], by simp [hz_eq],
      by simp [hη_eq], by simp [hξ_eq],
      by rw [Submodule.coe_neg, Submodule.coe_neg, map_neg, map_neg, F.u_trans],
      by rw [Submodule.coe_neg, Submodule.coe_neg, map_neg, map_neg, F.y_trans], ?_, ?_⟩
    · rw [deriv1H2_congr (congrArg Subtype.val hu_eq) hu' hu,
        deriv1H2_congr (congrArg Subtype.val hφ_eq) hφ' hφ]; exact hfu
    · rw [deriv1H2_congr (congrArg Subtype.val hy_eq) hy' hy,
        deriv1H2_congr (congrArg Subtype.val hψ_eq) hψ' hψ]; exact hfy
  let U : (systemOperator P).domain := ⟨U₀, hdom⟩
  refine ⟨hdom, EnergySpace.ext
    (by rw [EnergySpace.neg_u, systemOperator_u,
      domVH1_eq_of_value U (w := -F.u) (by simp [U, hv_eq]), neg_neg]) ?_
    (by rw [EnergySpace.neg_y, systemOperator_y,
      domZH1_eq_of_value U (w := -F.y) (by simp [U, hz_eq]), neg_neg]) ?_
    (by rw [EnergySpace.neg_φ, systemOperator_φ,
      domEtaH1_eq_of_value U (w := -F.φ) (by simp [U, hη_eq]), neg_neg]) ?_
    (by rw [EnergySpace.neg_ψ, systemOperator_ψ,
      domXiH1_eq_of_value U (w := -F.ψ) (by simp [U, hξ_eq]), neg_neg]) ?_⟩
  · rw [EnergySpace.neg_v, systemOperator_v,
      deriv2H2_congr (congrArg Subtype.val hu_eq) (domUH2 U) hu,
      show U.1.y = D.y from hy_eq, hu_pde]; abel
  · rw [EnergySpace.neg_z, systemOperator_z,
      deriv2H2_congr (congrArg Subtype.val hy_eq) (domYH2 U) hy,
      show U.1.u = D.u from hu_eq, hy_pde]; abel
  · rw [EnergySpace.neg_η, systemOperator_η,
      deriv2H2_congr (congrArg Subtype.val hφ_eq) (domPhiH2 U) hφ, hφ_pde,
      show U.1.ξ = -vR_ P F.ψ.1 from hξ_eq, show U.1.η = -vR_ P F.φ.1 from hη_eq]
    unfold rhsRight1; simp only [map_neg]; abel
  · rw [EnergySpace.neg_ξ, systemOperator_ξ,
      deriv2H2_congr (congrArg Subtype.val hψ_eq) (domPsiH2 U) hψ, hψ_pde,
      show U.1.η = -vR_ P F.φ.1 from hη_eq]; unfold rhsRight2; simp only [map_neg]; abel

private lemma negSystemOperatorInvL_spec (P : TransmissionCoefficients) (F : EnergySpace P) :
    ∃ hdom : negSystemOperatorInvL P F ∈ (systemOperator P).domain,
      -systemOperator P ⟨negSystemOperatorInvL P F, hdom⟩ = F :=
  statSol_of_parts (negSystemOperatorInvL_parts P F) (varSol_spec P F)

/-- Unique solvability of the stationary transmission problem `-\mathcal{A} U = F` (2.6). -/
theorem existsUnique_neg_systemOperator_eq (P : TransmissionCoefficients) (F : EnergySpace P) :
    ∃! U : (systemOperator P).domain, -systemOperator P U = F := by
  obtain ⟨hdom, hspec⟩ := negSystemOperatorInvL_spec P F
  refine ⟨⟨negSystemOperatorInvL P F, hdom⟩, hspec, fun U hU ↦ ?_⟩
  have h0 : systemOperator P (U - ⟨negSystemOperatorInvL P F, hdom⟩) = 0 := by
    change (systemOperator P).toFun (U - ⟨negSystemOperatorInvL P F, hdom⟩) = 0
    rw [map_sub]; exact sub_eq_zero.mpr (neg_inj.mp (hU.trans hspec.symm))
  exact sub_eq_zero.mp (eq_zero_of_systemOperator_eq_zero P _ h0)

private lemma isResolventAt_zero_systemOperator (P : TransmissionCoefficients) :
    LinearPMap.IsResolventAt (systemOperator P) 0 (negSystemOperatorInvL P) where
  mem_domain y := (negSystemOperatorInvL_spec P y).1
  smul_sub_apply y := by rw [zero_smul, zero_sub]; exact (negSystemOperatorInvL_spec P y).2
  apply_smul_sub x := by
    rw [zero_smul, zero_sub]
    obtain ⟨hdom, hspec⟩ := negSystemOperatorInvL_spec P (-systemOperator P x)
    exact congrArg Subtype.val
      ((existsUnique_neg_systemOperator_eq P (-systemOperator P x)).unique hspec rfl)

theorem zero_mem_resolventSet_systemOperator (P : TransmissionCoefficients) :
    (0 : ℂ) ∈ LinearPMap.resolventSet (systemOperator P) :=
  (isResolventAt_zero_systemOperator P).mem_resolventSet

theorem norm_of_neg_systemOperator_eq_le (P : TransmissionCoefficients) {F : EnergySpace P}
    {U : (systemOperator P).domain} (hU : -systemOperator P U = F) :
    ‖(U : EnergySpace P)‖ ≤ ‖LinearPMap.resolvent (systemOperator P) 0‖ * ‖F‖ := by
  obtain ⟨hdom, hspec⟩ := negSystemOperatorInvL_spec P F
  rw [congrArg Subtype.val ((existsUnique_neg_systemOperator_eq P F).unique hU hspec),
    LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_zero_systemOperator P)]
  exact (negSystemOperatorInvL P).le_opNorm F

/-- Rellich--Kondrachov compactness of the resolvent `R(0, \mathcal{A})` on `\mathcal{H}`. -/
theorem isCompactOperator_resolvent_zero_systemOperator (P : TransmissionCoefficients) :
    IsCompactOperator
      (LinearPMap.resolvent (systemOperator P) 0 : EnergySpace P → EnergySpace P) := by
  rw [LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_zero_systemOperator P)]
  have hcL := isCompactOperator_valueIntervalL P.L₀_pos
  have hcR := isCompactOperator_valueIntervalL P.L₀_lt_L
  have hdisp : IsCompactOperator (dispSolL P) :=
    (((((hcL.comp_clm _).adjoint.comp_clm (vProjL P)).add
      ((hcL.comp_clm _).adjoint.comp_clm (zProjL P))).add
      ((hcR.comp_clm _).adjoint.comp_clm (rhsRight1L P))).add
      ((hcR.comp_clm _).adjoint.comp_clm (rhsRight2L P)))
  have hvel : IsCompactOperator (velEmbedL P) :=
    (((((hcL.comp_clm _).clm_comp (embedVL P)).neg.sub
      ((hcL.comp_clm _).clm_comp (embedZL P))).sub
      ((hcR.comp_clm _).clm_comp (embedEtaL P))).sub
      ((hcR.comp_clm _).clm_comp (embedXiL P)))
  exact (hdisp.clm_comp (dispSubmodule P).subtypeL).add hvel

/-! ### Proposition 2.1: Contraction Semigroup Generation -/

theorem isDissipative_systemOperator_real (P : TransmissionCoefficients) :
    IsDissipative ((systemOperator P).restrictScalars ℝ) := by
  rw [isDissipative_iff_real_inner_nonpos]; intro U; rw [LinearPMap.restrictScalars_apply]
  exact re_inner_systemOperator_nonpos P
    ⟨U.1, ((systemOperator P).mem_restrictScalars_domain ℝ).mp U.2⟩

theorem isMDissipative_systemOperator_real (P : TransmissionCoefficients) :
    IsMDissipative ((systemOperator P).restrictScalars ℝ) := by
  let R₀ := LinearPMap.resolvent (systemOperator P) 0; let lam : ℝ := (‖R₀‖ + 1)⁻¹
  have hlam : 0 < lam := inv_pos.mpr (by positivity)
  have hnorm : ‖((lam : ℂ) - 0)‖ * ‖R₀‖ < 1 := by
    rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
    dsimp only [lam]; rw [inv_mul_eq_div, div_lt_one (by positivity)]; linarith
  have hmem := TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one
    (zero_mem_resolventSet_systemOperator P) hnorm
  refine (isDissipative_systemOperator_real P).isMDissipative hlam fun y ↦ ?_
  obtain ⟨x, hx⟩ := (LinearPMap.smul_sub_bijective hmem).2 y
  exact ⟨⟨x.1, ((systemOperator P).mem_restrictScalars_domain ℝ).mpr x.2⟩,
    by dsimp only; rw [LinearPMap.restrictScalars_apply]; exact hx⟩

private lemma dense_restrictScalars_domain (P : TransmissionCoefficients) :
    Dense (((systemOperator P).restrictScalars ℝ).domain : Set (EnergySpace P)) := by
  let Dℝ : Submodule ℝ (EnergySpace P) := ((systemOperator P).restrictScalars ℝ).domain
  rw [Dℝ.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro y hy
  obtain ⟨x, hx⟩ := (isMDissipative_systemOperator_real P).smul_sub_surjective one_pos y
  dsimp only at hx; rw [one_smul] at hx
  have horth : ⟪(x : EnergySpace P), y⟫_ℝ = 0 := (Submodule.mem_orthogonal Dℝ y).mp hy x.1 x.2
  rw [← hx, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at horth
  have hdiss := (isDissipative_iff_real_inner_nonpos _).mp (isDissipative_systemOperator_real P) x
  have hxz : x = 0 := Subtype.ext
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))
  rw [← hx, hxz, Submodule.coe_zero, LinearPMap.map_zero, sub_zero]; rfl

theorem dense_systemOperator_domain (P : TransmissionCoefficients) :
    Dense ((systemOperator P).domain : Set (EnergySpace P)) := by
  have h := dense_restrictScalars_domain P
  rwa [LinearPMap.restrictScalars_domain, Submodule.coe_restrictScalars] at h

/-- **Proposition 2.1**: `C₀`-semigroup of contractions `(e^{t \mathcal{A}})_{t ≥ 0}` on
`EnergySpace P` generated by `systemOperator P`. -/
def systemSemigroup (P : TransmissionCoefficients) : ContractionSemigroup (EnergySpace P) :=
  (isMDissipative_systemOperator_real P).yosidaLimitSemigroup (dense_restrictScalars_domain P)

theorem generator_systemSemigroup (P : TransmissionCoefficients) :
    (systemSemigroup P).toStronglyContinuousSemigroup.generator =
      (systemOperator P).restrictScalars ℝ :=
  (isMDissipative_systemOperator_real P).yosidaLimitSemigroup_generator
    (dense_restrictScalars_domain P)

theorem systemSemigroup_isComplexLinear (P : TransmissionCoefficients) :
    (systemSemigroup P).toStronglyContinuousSemigroup.IsComplexLinear :=
  (systemSemigroup P).toStronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars
    (generator_systemSemigroup P)

theorem complexGenerator_systemSemigroup (P : TransmissionCoefficients) :
    (systemSemigroup P).toStronglyContinuousSemigroup.complexGenerator
        (systemSemigroup_isComplexLinear P) = systemOperator P :=
  (systemSemigroup
    P).toStronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars
    (systemSemigroup_isComplexLinear P) (generator_systemSemigroup P)

/-! ### Energy Identity (2.2) and Theorem 2.2 (Cauchy Problem Well-Posedness) -/

theorem hasDerivWithinAt_systemEnergy_of_isClassicalSolution (P : TransmissionCoefficients)
    {U₀ : EnergySpace P} {u : ℝ → EnergySpace P}
    (hu : IsClassicalSolution ((systemOperator P).restrictScalars ℝ) U₀ u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ systemEnergy P (u s))
      (-∫ x in P.L₀..P.L, P.d₂Fun x * ‖(u t).η x‖ ^ 2) (Set.Ici 0) t := by
  simp only [systemEnergy_def]
  have hut : u t ∈ (systemOperator P).domain :=
    ((systemOperator P).mem_restrictScalars_domain ℝ).mp (hu.mem_domain ht)
  have hdu : HasDerivWithinAt u (systemOperator P ⟨u t, hut⟩) (Set.Ici 0) t := by
    simpa [LinearPMap.restrictScalars_apply] using hu.hasDerivWithinAt ht
  refine (hdu.norm_sq.const_mul (1 / 2)).congr_deriv ?_
  have hre : (1 / 2 : ℝ) * (2 * ⟪u t, systemOperator P ⟨u t, hut⟩⟫_ℝ) =
      (⟪systemOperator P ⟨u t, hut⟩, u t⟫_ℂ).re := by rw [real_inner_comm]; ring_nf; rfl
  rw [hre, re_inner_systemOperator_self P ⟨u t, hut⟩, intervalIntegral.integral_of_le P.L₀_lt_L.le,
    ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- Energy dissipation identity (2.2): `E'(t) = -∫_{L₀}^L d₂(x) ‖η(t, x)‖² dx` for `t > 0`. -/
theorem hasDerivAt_systemEnergy_of_isClassicalSolution (P : TransmissionCoefficients)
    {U₀ : EnergySpace P} {u : ℝ → EnergySpace P}
    (hu : IsClassicalSolution ((systemOperator P).restrictScalars ℝ) U₀ u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ systemEnergy P (u s))
      (-∫ x in P.L₀..P.L, P.d₂Fun x * ‖(u t).η x‖ ^ 2) t :=
  (hasDerivWithinAt_systemEnergy_of_isClassicalSolution P hu ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem systemEnergy_antitone_on_Ici (P : TransmissionCoefficients)
    {U₀ : EnergySpace P} {u : ℝ → EnergySpace P}
    (hu : IsClassicalSolution ((systemOperator P).restrictScalars ℝ) U₀ u) :
    AntitoneOn (fun s ↦ systemEnergy P (u s)) (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
  · simp only [systemEnergy_def]
    exact ((continuous_norm.pow 2).const_mul (1 / 2)).comp_continuousOn hu.continuousOn
  · rw [interior_Ici]; exact fun t ht ↦
      (hasDerivAt_systemEnergy_of_isClassicalSolution P hu
        ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]; intro t ht
    rw [(hasDerivAt_systemEnergy_of_isClassicalSolution P hu ht).deriv,
      intervalIntegral.integral_of_le P.L₀_lt_L.le,
      ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, Left.neg_nonpos_iff]
    exact integral_nonneg fun x ↦ mul_nonneg (P.d₂Fun_nonneg x) (sq_nonneg _)

/-- **Theorem 2.2(1)** (Strong / classical well-posedness) on `ℝ₊ = [0, ∞)`. -/
theorem wellPosedness_classical (P : TransmissionCoefficients) (U₀ : (systemOperator P).domain) :
    let S := (systemSemigroup P).toStronglyContinuousSemigroup
    let u : ℝ → EnergySpace P := fun t ↦ S.realOperator t (U₀ : EnergySpace P)
    IsClassicalSolution ((systemOperator P).restrictScalars ℝ) (U₀ : EnergySpace P) u ∧
      ContDiffOn ℝ 1 u (Set.Ici 0) ∧
      (∃ hdom : ∀ t : ℝ, u t ∈ (systemOperator P).domain, ∀ t₀ ∈ Set.Ici (0 : ℝ),
        Tendsto (fun t ↦ graphNormSq P (⟨u t, hdom t⟩ - ⟨u t₀, hdom t₀⟩))
          (𝓝[Set.Ici 0] t₀) (𝓝 0)) ∧
      ∀ v : ℝ → EnergySpace P,
        IsClassicalSolution ((systemOperator P).restrictScalars ℝ) (U₀ : EnergySpace P) v →
          Set.EqOn v u (Set.Ici 0) := by
  dsimp only; let S := (systemSemigroup P).toStronglyContinuousSemigroup
  let u : ℝ → EnergySpace P := fun t ↦ S.realOperator t (U₀ : EnergySpace P)
  have hmemS : (U₀ : EnergySpace P) ∈ S.domain :=
    (S.mem_domain_iff_of_generator_eq_restrictScalars (generator_systemSemigroup P)).mpr U₀.2
  have hsol_gen := S.isClassicalSolution_realOperator ⟨U₀.1, hmemS⟩
  have hsol : IsClassicalSolution ((systemOperator P).restrictScalars ℝ) (U₀ : EnergySpace P) u :=
    generator_systemSemigroup P ▸ hsol_gen
  obtain ⟨-, u', hu'_cont, hderiv⟩ := isClassicalSolution_iff.mp hsol
  have hc1 : ContDiffOn ℝ 1 u (Set.Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    exact ⟨fun t ht ↦ (hderiv t ht).choose_spec.1.differentiableWithinAt,
      hu'_cont.congr fun t ht ↦ (hderiv t ht).choose_spec.1.derivWithin (uniqueDiffOn_Ici 0 t ht)⟩
  have hdom_all : ∀ t : ℝ, u t ∈ (systemOperator P).domain := fun t ↦ by
    by_cases ht : 0 ≤ t
    · exact ((systemOperator P).mem_restrictScalars_domain ℝ).mp (hsol.mem_domain ht)
    · rw [not_le] at ht; change S.realOperator t (U₀ : EnergySpace P) ∈ _
      rw [S.realOperator_of_nonpos_apply ht.le]; exact U₀.2
  have hAu_eq : ∀ t : ℝ, 0 ≤ t → systemOperator P ⟨u t, hdom_all t⟩ = u' t := fun t ht ↦ by
    obtain ⟨hut, -, hu't⟩ := hderiv t ht; rw [hu't, LinearPMap.restrictScalars_apply]
  refine ⟨hsol, hc1, ⟨hdom_all, fun t₀ ht₀ ↦ ?_⟩, fun v hv ↦
    ((generator_systemSemigroup P).symm ▸ hv).unique hsol_gen⟩
  have hcu : Tendsto (fun t ↦ ‖u t - u t₀‖ ^ 2) (𝓝[Set.Ici 0] t₀) (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hsol.continuousOn t₀ ht₀)).pow 2
  have hcAu : Tendsto
      (fun t ↦ ‖systemOperator P ⟨u t, hdom_all t⟩ - systemOperator P ⟨u t₀, hdom_all t₀⟩‖ ^ 2)
      (𝓝[Set.Ici 0] t₀) (𝓝 0) :=
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hu'_cont t₀ ht₀)).pow 2 :
      Tendsto (fun t ↦ ‖u' t - u' t₀‖ ^ 2) _ _).congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ by dsimp only; rw [hAu_eq t ht, hAu_eq t₀ ht₀])
  refine (by simpa using hcu.add hcAu : Tendsto _ _ _).congr fun t ↦ ?_
  rw [graphNormSq_def]
  change ‖u t - u t₀‖ ^ 2 +
    ‖systemOperator P ⟨u t, hdom_all t⟩ - systemOperator P ⟨u t₀, hdom_all t₀⟩‖ ^ 2 =
    ‖u t - u t₀‖ ^ 2 + ‖(systemOperator P).toFun (⟨u t, hdom_all t⟩ - ⟨u t₀, hdom_all t₀⟩)‖ ^ 2
  rw [map_sub]; rfl

/-- **Theorem 2.2(2)** (Weak / mild well-posedness) in `C⁰(ℝ₊, \mathcal{H})`. -/
theorem wellPosedness_mild (P : TransmissionCoefficients) (U₀ : EnergySpace P) :
    let S := (systemSemigroup P).toStronglyContinuousSemigroup
    let u : ℝ → EnergySpace P := fun t ↦ S.realOperator t U₀
    IsMildSolution ((systemOperator P).restrictScalars ℝ) U₀ u ∧ ContinuousOn u (Set.Ici 0) ∧
      ∀ v : ℝ → EnergySpace P,
        IsMildSolution ((systemOperator P).restrictScalars ℝ) U₀ v → Set.EqOn v u (Set.Ici 0) := by
  dsimp only; let S := (systemSemigroup P).toStronglyContinuousSemigroup
  have hsol_gen := S.isMildSolution_realOperator U₀
  have hsol : IsMildSolution ((systemOperator P).restrictScalars ℝ) U₀
      (fun t ↦ S.realOperator t U₀) := generator_systemSemigroup P ▸ hsol_gen
  exact ⟨hsol, hsol.continuousOn, fun v hv ↦
    ((generator_systemSemigroup P).symm ▸ hv).unique hsol_gen⟩

end Papers.arxiv_2310_08290
end
