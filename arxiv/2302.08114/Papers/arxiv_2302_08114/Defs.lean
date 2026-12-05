/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, Xiaoyan Li, "Energy decay for
   wave equations with a potential and a localized damping", arXiv:2302.08114,
   https://arxiv.org/abs/2302.08114, DOI: https://doi.org/10.1007/s00030-023-00906-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineH2

/-!
# Definitions, Standing Hypotheses, and Energy Functionals for Wave Damping

Core bounded continuous spaces, standing damping and potential hypotheses, virial monotonicity
properties, potential-energy operator, and wave energy functionals for the one-dimensional damped
wave equation `u_{tt} - u_{xx} + V(x) u + a(x) u_t = 0` on `ℝ`.

## Main declarations

* Bounded continuous spaces & `L^∞` / `L²` bridges: `IsBC`, `IsBC1`, `IsBC.toBCF`,
  `IsBC.linftyNorm`, `IsBC.toLpTop`, `IsBC.mulL2CLM`.
* Standing hypotheses: `IsDampingA1`, `IsDampingA2`, `IsPotentialV1`, `IsPotentialV2`.
* Potential monotonicity & endpoint bounds: `monotoneOn_Iic_zero_of_isPotentialV2`,
  `antitoneOn_Ici_zero_of_isPotentialV2`, `potential_le_zero`, `potential_min_endpoints_le`,
  `potential_le_max_endpoints`.
* Energy functionals: `sqrtPotentialMul`, `totalEnergy`, `energyNorm`.

## Source correspondence

From `main.tex` (`arXiv:2302.08114`, compiled lines 75–114, 580):

* Section 1 (`\eqref{eqn}`–`\eqref{initial}`, `(A.1)`–`(A.2)`, `(V.1)`–`(V.2)`,
  Remark 1.1): `IsBC`, `IsBC1`, `IsDampingA1`, `IsDampingA2`, `IsPotentialV1`, `IsPotentialV2`,
  `totalEnergy`, and monotonicity lemmas for potentials satisfying `V'(x) x ≤ 0`.
* Section 3 (`‖U(t)‖_E`): `energyNorm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2302_08114

/-! ### Bounded continuous functions and `L^∞` / `L²` operator bridges -/

/-- A real-valued function on `ℝ` is bounded and continuous (`BC(ℝ)`). -/
def IsBC (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C

theorem isBC_def (f : ℝ → ℝ) :
    IsBC f ↔ Continuous f ∧ ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C := Iff.rfl

@[simp, grind =]
theorem isBC_iff (f : ℝ → ℝ) :
    IsBC f ↔ Continuous f ∧ ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C := Iff.rfl

/-- Extract continuity from `IsBC`. -/
theorem IsBC.continuous {f : ℝ → ℝ} (hf : IsBC f) : Continuous f := hf.1

/-- Extract a uniform bound from `IsBC`. -/
theorem IsBC.exists_abs_le {f : ℝ → ℝ} (hf : IsBC f) : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C := hf.2

/-- Constant functions are bounded and continuous. -/
theorem isBC_const (c : ℝ) : IsBC (fun _ : ℝ ↦ c) := ⟨continuous_const, |c|, fun _ ↦ le_rfl⟩

/-- The zero function is bounded and continuous. -/
theorem isBC_zero : IsBC (0 : ℝ → ℝ) := isBC_const 0

/-- Sum of two bounded continuous functions is bounded and continuous. -/
theorem IsBC.add {f g : ℝ → ℝ} (hf : IsBC f) (hg : IsBC g) : IsBC (f + g) := by
  obtain ⟨Cf, hCf⟩ := hf.exists_abs_le; obtain ⟨Cg, hCg⟩ := hg.exists_abs_le
  exact ⟨hf.continuous.add hg.continuous, Cf + Cg, fun x ↦
    (abs_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))⟩

/-- Difference of two bounded continuous functions is bounded and continuous. -/
theorem IsBC.sub {f g : ℝ → ℝ} (hf : IsBC f) (hg : IsBC g) : IsBC (f - g) := by
  obtain ⟨Cf, hCf⟩ := hf.exists_abs_le; obtain ⟨Cg, hCg⟩ := hg.exists_abs_le
  exact ⟨hf.continuous.sub hg.continuous, Cf + Cg, fun x ↦
    (abs_sub (f x) (g x)).trans (add_le_add (hCf x) (hCg x))⟩

/-- Negation of a bounded continuous function is bounded and continuous. -/
theorem IsBC.neg {f : ℝ → ℝ} (hf : IsBC f) : IsBC (-f) := by
  obtain ⟨C, hC⟩ := hf.exists_abs_le
  exact ⟨hf.continuous.neg, C, fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hC x⟩

/-- Scalar multiple of a bounded continuous function is bounded and continuous. -/
theorem IsBC.smul {f : ℝ → ℝ} (c : ℝ) (hf : IsBC f) : IsBC (c • f) := by
  obtain ⟨C, hC⟩ := hf.exists_abs_le
  refine ⟨continuous_const.mul hf.continuous, |c| * C, fun x ↦ ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, abs_mul] using
    mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

/-- Pointwise product of two bounded continuous functions is bounded and continuous. -/
theorem IsBC.mul {f g : ℝ → ℝ} (hf : IsBC f) (hg : IsBC g) : IsBC (f * g) := by
  obtain ⟨Cf, hCf⟩ := hf.exists_abs_le
  obtain ⟨Cg, hCg⟩ := hg.exists_abs_le
  refine ⟨hf.continuous.mul hg.continuous, Cf * Cg, fun x ↦ ?_⟩
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (hCf x) (hCg x) (abs_nonneg _) ((abs_nonneg (f x)).trans (hCf x))

/-- Square root of the positive part `x ↦ Real.sqrt (max (f x) 0)` of a bounded continuous
function is bounded and continuous. -/
theorem IsBC.sqrt_posPart {f : ℝ → ℝ} (hf : IsBC f) :
    IsBC (fun x ↦ Real.sqrt (max (f x) 0)) := by
  obtain ⟨C, hC⟩ := hf.exists_abs_le
  refine ⟨(hf.continuous.max continuous_const).sqrt, Real.sqrt (max C 0), fun x ↦ ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (max_le ((le_abs_self (f x)).trans (hC x) |>.trans (le_max_left C 0))
    (le_max_right C 0))

/-- Canonical lift of an `IsBC` function to Mathlib's `ℝ →ᵇ ℝ`. -/
def IsBC.toBCF {f : ℝ → ℝ} (hf : IsBC f) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous
    (Classical.choose hf.exists_abs_le)
    (fun x ↦ Real.norm_eq_abs (f x) ▸ Classical.choose_spec hf.exists_abs_le x)

theorem IsBC.toBCF_def {f : ℝ → ℝ} (hf : IsBC f) :
    hf.toBCF = BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous
      (Classical.choose hf.exists_abs_le)
      (fun x ↦ Real.norm_eq_abs (f x) ▸ Classical.choose_spec hf.exists_abs_le x) := (rfl)

@[simp, grind =]
theorem IsBC.coe_toBCF {f : ℝ → ℝ} (hf : IsBC f) : (hf.toBCF : ℝ → ℝ) = f := (rfl)

theorem IsBC.toBCF_apply {f : ℝ → ℝ} (hf : IsBC f) (x : ℝ) : hf.toBCF x = f x := (rfl)

/-- Uniform (`L^∞`) supremum norm of a bounded continuous function. -/
def IsBC.linftyNorm {f : ℝ → ℝ} (hf : IsBC f) : ℝ := ‖hf.toBCF‖

theorem IsBC.linftyNorm_def {f : ℝ → ℝ} (hf : IsBC f) : hf.linftyNorm = ‖hf.toBCF‖ := (rfl)

/-- Nonnegativity of `IsBC.linftyNorm`. -/
theorem IsBC.linftyNorm_nonneg {f : ℝ → ℝ} (hf : IsBC f) : 0 ≤ hf.linftyNorm := norm_nonneg _

/-- Every pointwise absolute value is bounded by `hf.linftyNorm`. -/
theorem IsBC.abs_le_linftyNorm {f : ℝ → ℝ} (hf : IsBC f) (x : ℝ) : |f x| ≤ hf.linftyNorm := by
  simpa only [IsBC.linftyNorm_def, Real.norm_eq_abs, IsBC.coe_toBCF] using
    BoundedContinuousFunction.norm_coe_le_norm hf.toBCF x

/-- Any uniform bound bounds `hf.linftyNorm` from above. -/
theorem IsBC.linftyNorm_le_of_forall_abs_le {f : ℝ → ℝ} (hf : IsBC f) {C : ℝ}
    (hC : ∀ x : ℝ, |f x| ≤ C) : hf.linftyNorm ≤ C := by
  rw [IsBC.linftyNorm_def, BoundedContinuousFunction.norm_le_of_nonempty]
  exact fun x ↦ by simpa only [Real.norm_eq_abs, IsBC.coe_toBCF] using hC x

/-- Canonical `L^∞(ℝ)` class associated to an `IsBC` function. -/
def IsBC.toLpTop {f : ℝ → ℝ} (hf : IsBC f) : Lp ℝ ⊤ (volume : Measure ℝ) :=
  BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ hf.toBCF

theorem IsBC.toLpTop_def {f : ℝ → ℝ} (hf : IsBC f) :
    hf.toLpTop = BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ hf.toBCF := (rfl)

/-- Almost-everywhere representative of `hf.toLpTop` on `ℝ`. -/
theorem IsBC.coeFn_toLpTop_ae {f : ℝ → ℝ} (hf : IsBC f) : (hf.toLpTop : ℝ → ℝ) =ᵐ[volume] f := by
  rw [IsBC.toLpTop_def]
  exact (BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ) hf.toBCF).trans
    (Eventually.of_forall fun _ ↦ rfl)

/-- Essential supremum bound `‖hf.toLpTop‖ ≤ hf.linftyNorm`. -/
theorem IsBC.norm_toLpTop_le {f : ℝ → ℝ} (hf : IsBC f) : ‖hf.toLpTop‖ ≤ hf.linftyNorm :=
  BoundedContinuousFunction.norm_toLpTop_le (volume : Measure ℝ) (𝕜 := ℝ) hf.toBCF

/-- Pointwise multiplication by an `IsBC` function as a bounded linear operator on `L²(ℝ)`. -/
def IsBC.mulL2CLM {f : ℝ → ℝ} (hf : IsBC f) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  TauCeti.lpInftyMulL2 hf.toLpTop

theorem IsBC.mulL2CLM_def {f : ℝ → ℝ} (hf : IsBC f) :
    hf.mulL2CLM = TauCeti.lpInftyMulL2 hf.toLpTop := (rfl)

/-- Pointwise almost-everywhere action of `hf.mulL2CLM` on `L²(ℝ)`. -/
theorem IsBC.coeFn_mulL2CLM_ae {f : ℝ → ℝ} (hf : IsBC f) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    (hf.mulL2CLM u : ℝ → ℝ) =ᵐ[volume] fun x ↦ f x * u x := by
  rw [IsBC.mulL2CLM_def]
  filter_upwards [TauCeti.lpInftyMulL2_ae hf.toLpTop u, hf.coeFn_toLpTop_ae] with x h1 h2
  rw [h1, h2]

/-- Operator norm bound `‖hf.mulL2CLM‖ ≤ hf.linftyNorm`. -/
theorem IsBC.opNorm_mulL2CLM_le {f : ℝ → ℝ} (hf : IsBC f) : ‖hf.mulL2CLM‖ ≤ hf.linftyNorm :=
  ContinuousLinearMap.opNorm_le_bound _ hf.linftyNorm_nonneg fun u ↦
    (TauCeti.norm_lpInftyMulL2_le hf.toLpTop u).trans
      (mul_le_mul_of_nonneg_right hf.norm_toLpTop_le (norm_nonneg u))

/-- Applied `L²(ℝ)` norm bound `‖hf.mulL2CLM u‖ ≤ hf.linftyNorm * ‖u‖`. -/
theorem IsBC.norm_mulL2CLM_le {f : ℝ → ℝ} (hf : IsBC f) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖hf.mulL2CLM u‖ ≤ hf.linftyNorm * ‖u‖ :=
  (hf.mulL2CLM.le_opNorm u).trans (mul_le_mul_of_nonneg_right hf.opNorm_mulL2CLM_le (norm_nonneg u))

/-! ### Continuously differentiable bounded functions `BC¹(ℝ)` -/

/-- A differentiable function on `ℝ` such that both the function and its derivative are bounded and
continuous (`BC¹(ℝ)`). -/
def IsBC1 (f : ℝ → ℝ) : Prop := Differentiable ℝ f ∧ IsBC f ∧ IsBC (deriv f)

theorem isBC1_def (f : ℝ → ℝ) :
    IsBC1 f ↔ Differentiable ℝ f ∧ IsBC f ∧ IsBC (deriv f) := Iff.rfl

@[simp, grind =]
theorem isBC1_iff (f : ℝ → ℝ) :
    IsBC1 f ↔ Differentiable ℝ f ∧ IsBC f ∧ IsBC (deriv f) := Iff.rfl

/-- Extract differentiability from `IsBC1`. -/
theorem IsBC1.differentiable {f : ℝ → ℝ} (hf : IsBC1 f) : Differentiable ℝ f := hf.1

/-- Extract `IsBC` regularity of the function from `IsBC1`. -/
theorem IsBC1.isBC {f : ℝ → ℝ} (hf : IsBC1 f) : IsBC f := hf.2.1

/-- Extract `IsBC` regularity of `deriv f` from `IsBC1`. -/
theorem IsBC1.deriv_isBC {f : ℝ → ℝ} (hf : IsBC1 f) : IsBC (deriv f) := hf.2.2

/-- Every `IsBC1` function is `C¹` on `ℝ`. -/
theorem IsBC1.contDiff_one {f : ℝ → ℝ} (hf : IsBC1 f) : ContDiff ℝ 1 f :=
  contDiff_one_iff_deriv.mpr ⟨hf.differentiable, hf.deriv_isBC.continuous⟩

/-! ### Standing hypotheses on damping and potential -/

/-- Bounded continuous nonnegative damping hypothesis on `a : ℝ → ℝ`. -/
def IsDampingA1 (a : ℝ → ℝ) : Prop := IsBC a ∧ ∀ x : ℝ, 0 ≤ a x

theorem isDampingA1_def (a : ℝ → ℝ) : IsDampingA1 a ↔ IsBC a ∧ ∀ x : ℝ, 0 ≤ a x := Iff.rfl

@[simp, grind =]
theorem isDampingA1_iff (a : ℝ → ℝ) : IsDampingA1 a ↔ IsBC a ∧ ∀ x : ℝ, 0 ≤ a x := Iff.rfl

/-- Extract `IsBC` regularity from `IsDampingA1`. -/
theorem IsDampingA1.isBC {a : ℝ → ℝ} (ha : IsDampingA1 a) : IsBC a := ha.1

/-- Extract pointwise nonnegativity from `IsDampingA1`. -/
theorem IsDampingA1.nonneg {a : ℝ → ℝ} (ha : IsDampingA1 a) (x : ℝ) : 0 ≤ a x := ha.2 x

/-- Exterior coercivity hypothesis for the damping `a(x) ≥ ε₁` on `|x| ≥ L`. -/
def IsDampingA2 (a : ℝ → ℝ) (L ε₁ : ℝ) : Prop :=
  0 < L ∧ 0 < ε₁ ∧ ∀ x : ℝ, L ≤ |x| → ε₁ ≤ a x

theorem isDampingA2_def (a : ℝ → ℝ) (L ε₁ : ℝ) :
    IsDampingA2 a L ε₁ ↔ 0 < L ∧ 0 < ε₁ ∧ ∀ x : ℝ, L ≤ |x| → ε₁ ≤ a x := Iff.rfl

@[simp, grind =]
theorem isDampingA2_iff (a : ℝ → ℝ) (L ε₁ : ℝ) :
    IsDampingA2 a L ε₁ ↔ 0 < L ∧ 0 < ε₁ ∧ ∀ x : ℝ, L ≤ |x| → ε₁ ≤ a x := Iff.rfl

/-- Extract positivity of the localization radius `L` from `IsDampingA2`. -/
theorem IsDampingA2.L_pos {a : ℝ → ℝ} {L ε₁ : ℝ} (ha : IsDampingA2 a L ε₁) : 0 < L := ha.1

/-- Extract positivity of the exterior damping lower bound `ε₁` from `IsDampingA2`. -/
theorem IsDampingA2.eps_pos {a : ℝ → ℝ} {L ε₁ : ℝ} (ha : IsDampingA2 a L ε₁) : 0 < ε₁ := ha.2.1

/-- Extract exterior damping lower bound `ε₁ ≤ a x` for `L ≤ |x|` from `IsDampingA2`. -/
theorem IsDampingA2.ge_eps {a : ℝ → ℝ} {L ε₁ : ℝ} (ha : IsDampingA2 a L ε₁) {x : ℝ}
    (hx : L ≤ |x|) : ε₁ ≤ a x := ha.2.2 x hx

/-- Strictly positive `BC¹(ℝ)` potential hypothesis. -/
def IsPotentialV1 (V : ℝ → ℝ) : Prop := IsBC1 V ∧ ∀ x : ℝ, 0 < V x

theorem isPotentialV1_def (V : ℝ → ℝ) : IsPotentialV1 V ↔ IsBC1 V ∧ ∀ x : ℝ, 0 < V x := Iff.rfl

@[simp, grind =]
theorem isPotentialV1_iff (V : ℝ → ℝ) : IsPotentialV1 V ↔ IsBC1 V ∧ ∀ x : ℝ, 0 < V x := Iff.rfl

/-- Extract `IsBC1` regularity from `IsPotentialV1`. -/
theorem IsPotentialV1.isBC1 {V : ℝ → ℝ} (hV : IsPotentialV1 V) : IsBC1 V := hV.1

/-- Extract `IsBC` regularity from `IsPotentialV1`. -/
theorem IsPotentialV1.isBC {V : ℝ → ℝ} (hV : IsPotentialV1 V) : IsBC V := hV.1.isBC

/-- Extract pointwise strict positivity from `IsPotentialV1`. -/
theorem IsPotentialV1.pos {V : ℝ → ℝ} (hV : IsPotentialV1 V) (x : ℝ) : 0 < V x := hV.2 x

/-- Extract pointwise nonnegativity from `IsPotentialV1`. -/
theorem IsPotentialV1.nonneg {V : ℝ → ℝ} (hV : IsPotentialV1 V) (x : ℝ) : 0 ≤ V x :=
  (hV.pos x).le

/-- Virial sign hypothesis `deriv V x * x ≤ 0` for all `x : ℝ`. -/
def IsPotentialV2 (V : ℝ → ℝ) : Prop := ∀ x : ℝ, deriv V x * x ≤ 0

theorem isPotentialV2_def (V : ℝ → ℝ) : IsPotentialV2 V ↔ ∀ x : ℝ, deriv V x * x ≤ 0 := Iff.rfl

@[simp, grind =]
theorem isPotentialV2_iff (V : ℝ → ℝ) : IsPotentialV2 V ↔ ∀ x : ℝ, deriv V x * x ≤ 0 := Iff.rfl

/-- Extract the pointwise virial inequality `deriv V x * x ≤ 0` from `IsPotentialV2`. -/
theorem IsPotentialV2.deriv_mul_nonpos {V : ℝ → ℝ} (hV : IsPotentialV2 V) (x : ℝ) :
    deriv V x * x ≤ 0 := hV x

/-! ### Monotonicity and endpoint bounds for virial potentials -/

/-- A differentiable potential satisfying `V'(x) x ≤ 0` is monotone increasing on `(-∞, 0]`. -/
theorem monotoneOn_Iic_zero_of_isPotentialV2 {V : ℝ → ℝ} (hVd : Differentiable ℝ V)
    (hV2 : IsPotentialV2 V) : MonotoneOn V (Set.Iic 0) :=
  monotoneOn_of_deriv_nonneg (convex_Iic 0) hVd.continuous.continuousOn hVd.differentiableOn
    fun x hx ↦ by rw [interior_Iic] at hx; nlinarith [hV2.deriv_mul_nonpos x, show x < 0 from hx]

/-- A differentiable potential satisfying `V'(x) x ≤ 0` is monotone decreasing on `[0, ∞)`. -/
theorem antitoneOn_Ici_zero_of_isPotentialV2 {V : ℝ → ℝ} (hVd : Differentiable ℝ V)
    (hV2 : IsPotentialV2 V) : AntitoneOn V (Set.Ici 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ici 0) hVd.continuous.continuousOn hVd.differentiableOn
    fun x hx ↦ by rw [interior_Ici] at hx; nlinarith [hV2.deriv_mul_nonpos x, show 0 < x from hx]

/-- A differentiable potential satisfying `V'(x) x ≤ 0` attains its global maximum at `0`. -/
theorem potential_le_zero {V : ℝ → ℝ} (hVd : Differentiable ℝ V) (hV2 : IsPotentialV2 V)
    (x : ℝ) : V x ≤ V 0 := by
  rcases le_total x 0 with hx | hx
  · exact monotoneOn_Iic_zero_of_isPotentialV2 hVd hV2 hx (Set.mem_Iic.mpr le_rfl) hx
  · exact antitoneOn_Ici_zero_of_isPotentialV2 hVd hV2 (Set.mem_Ici.mpr le_rfl) hx hx

/-- On `[-L, L]`, a differentiable potential satisfying `V'(x) x ≤ 0` is bounded below by
`min (V L) (V (-L))`. -/
theorem potential_min_endpoints_le {V : ℝ → ℝ} (hVd : Differentiable ℝ V) (hV2 : IsPotentialV2 V)
    {L : ℝ} (hL : 0 ≤ L) {x : ℝ} (hx : |x| ≤ L) : min (V L) (V (-L)) ≤ V x := by
  have hx' := abs_le.mp hx
  rcases le_total x 0 with hx0 | hx0
  · exact (min_le_right _ _).trans (monotoneOn_Iic_zero_of_isPotentialV2 hVd hV2
      (Set.mem_Iic.mpr (neg_nonpos.mpr hL)) (Set.mem_Iic.mpr hx0) hx'.1)
  · exact (min_le_left _ _).trans (antitoneOn_Ici_zero_of_isPotentialV2 hVd hV2
      (Set.mem_Ici.mpr hx0) (Set.mem_Ici.mpr hL) hx'.2)

/-- For `|x| ≥ L`, a differentiable potential satisfying `V'(x) x ≤ 0` is bounded above by
`max (V L) (V (-L))`. -/
theorem potential_le_max_endpoints {V : ℝ → ℝ} (hVd : Differentiable ℝ V) (hV2 : IsPotentialV2 V)
    {L : ℝ} (hL : 0 ≤ L) {x : ℝ} (hx : L ≤ |x|) : V x ≤ max (V L) (V (-L)) := by
  rcases le_abs.mp hx with hxpos | hxneg
  · exact (antitoneOn_Ici_zero_of_isPotentialV2 hVd hV2 (Set.mem_Ici.mpr hL)
      (Set.mem_Ici.mpr (hL.trans hxpos)) hxpos).trans (le_max_left _ _)
  · have hxL : x ≤ -L := by linarith
    exact (monotoneOn_Iic_zero_of_isPotentialV2 hVd hV2
      (Set.mem_Iic.mpr (hxL.trans (neg_nonpos.mpr hL)))
      (Set.mem_Iic.mpr (neg_nonpos.mpr hL)) hxL).trans (le_max_right _ _)

/-! ### Total energy, energy norm, and weighted `L²(w)` space -/

/-- Multiplication operator `u ↦ √V_+ · u` from `H¹(ℝ)` into `L²(ℝ)`. -/
def sqrtPotentialMul (V : ℝ → ℝ) (hV : IsBC V) :
    TauCeti.W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  hV.sqrt_posPart.mulL2CLM.comp TauCeti.h1ValueL

theorem sqrtPotentialMul_def (V : ℝ → ℝ) (hV : IsBC V) :
    sqrtPotentialMul V hV = hV.sqrt_posPart.mulL2CLM.comp TauCeti.h1ValueL := (rfl)

@[grind =]
theorem sqrtPotentialMul_apply (V : ℝ → ℝ) (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    sqrtPotentialMul V hV u = hV.sqrt_posPart.mulL2CLM (TauCeti.h1ValueL u) := (rfl)

/-- Almost-everywhere formula for `sqrtPotentialMul` when `V ≥ 0`. -/
theorem coeFn_sqrtPotentialMul_ae {V : ℝ → ℝ} (hV : IsBC V) (hV_nonneg : ∀ x : ℝ, 0 ≤ V x)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    (sqrtPotentialMul V hV u : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ Real.sqrt (V x) * TauCeti.h1ValueL u x := by
  rw [sqrtPotentialMul_apply]
  filter_upwards [hV.sqrt_posPart.coeFn_mulL2CLM_ae (TauCeti.h1ValueL u)] with x hx
  simpa only [max_eq_left (hV_nonneg x)] using hx

/-- Integrability of `V(x) * (u x)^2` on `ℝ` for `u ∈ H¹(ℝ)` and `IsBC V`. -/
theorem integrable_potential_mul_sq {V : ℝ → ℝ} (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (fun x : ℝ ↦ V x * (TauCeti.h1ValueL u x) ^ 2) volume := by
  have hu2 := (Lp.memLp (TauCeti.h1ValueL u)).integrable_sq
  have hm := hV.continuous.measurable.aestronglyMeasurable.mul hu2.aestronglyMeasurable
  refine (hu2.const_mul hV.linftyNorm).mono' hm (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_sq]
  exact mul_le_mul_of_nonneg_right (hV.abs_le_linftyNorm x) (sq_nonneg _)

/-- Exact `L²` norm squared identity `‖√V u‖² = ∫ V(x) u(x)² dx` for nonnegative `V`. -/
theorem norm_sq_sqrtPotentialMul_eq_integral {V : ℝ → ℝ} (hV : IsBC V)
    (hV_nonneg : ∀ x : ℝ, 0 ≤ V x) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ‖sqrtPotentialMul V hV u‖ ^ 2 = ∫ x : ℝ, V x * (TauCeti.h1ValueL u x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sqrtPotentialMul_ae hV hV_nonneg u] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx,
    show Real.sqrt (V x) * TauCeti.h1ValueL u x * (Real.sqrt (V x) * TauCeti.h1ValueL u x) =
      (Real.sqrt (V x)) ^ 2 * (TauCeti.h1ValueL u x) ^ 2 by ring,
    Real.sq_sqrt (hV_nonneg x)]

/-- Congruence of `sqrtPotentialMul` under pointwise equality of potentials. -/
theorem sqrtPotentialMul_eq_of_eq {V₁ V₂ : ℝ → ℝ} (hV₁ : IsBC V₁) (hV₂ : IsBC V₂)
    (h : ∀ x : ℝ, V₁ x = V₂ x) : sqrtPotentialMul V₁ hV₁ = sqrtPotentialMul V₂ hV₂ := by
  obtain rfl : V₁ = V₂ := funext h; rfl

/-- Total wave energy `E(u, v) = (1/2) (‖v‖² + ‖u'‖² + ‖√V_+ u‖²)` on `H¹(ℝ) × L²(ℝ)`. -/
def totalEnergy (V : ℝ → ℝ) (hV : IsBC V) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v : Lp ℝ 2 (volume : Measure ℝ)) : ℝ :=
  2⁻¹ * (‖v‖ ^ 2 + ‖TauCeti.h1DerivL u‖ ^ 2 + ‖sqrtPotentialMul V hV u‖ ^ 2)

theorem totalEnergy_def (V : ℝ → ℝ) (hV : IsBC V) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    totalEnergy V hV u v =
      2⁻¹ * (‖v‖ ^ 2 + ‖TauCeti.h1DerivL u‖ ^ 2 + ‖sqrtPotentialMul V hV u‖ ^ 2) := (rfl)

/-- Nonnegativity of `totalEnergy`. -/
theorem totalEnergy_nonneg (V : ℝ → ℝ) (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    0 ≤ totalEnergy V hV u v := by rw [totalEnergy_def]; positivity

@[simp, grind =]
theorem totalEnergy_zero (V : ℝ → ℝ) (hV : IsBC V) : totalEnergy V hV 0 0 = 0 := by
  simp [totalEnergy_def]

@[simp, grind =]
theorem totalEnergy_neg (V : ℝ → ℝ) (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    totalEnergy V hV (-u) (-v) = totalEnergy V hV u v := by simp [totalEnergy_def]

private lemma norm_add_sq_le {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Quadratic triangle bound for `totalEnergy` under addition. -/
theorem totalEnergy_add_le (V : ℝ → ℝ) (hV : IsBC V)
    (u₁ u₂ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v₁ v₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    totalEnergy V hV (u₁ + u₂) (v₁ + v₂) ≤
      2 * (totalEnergy V hV u₁ v₁ + totalEnergy V hV u₂ v₂) := by
  rw [totalEnergy_def, totalEnergy_def, totalEnergy_def, map_add, map_add]
  linarith [norm_add_sq_le v₁ v₂, norm_add_sq_le (TauCeti.h1DerivL u₁) (TauCeti.h1DerivL u₂),
    norm_add_sq_le (sqrtPotentialMul V hV u₁) (sqrtPotentialMul V hV u₂)]

/-- Homogeneous scaling of `totalEnergy`. -/
theorem totalEnergy_smul (V : ℝ → ℝ) (hV : IsBC V) (c : ℝ)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    totalEnergy V hV (c • u) (c • v) = c ^ 2 * totalEnergy V hV u v := by
  simp only [totalEnergy_def, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Kinetic `L²` bound `‖v‖² ≤ 2 E(u, v)`. -/
theorem norm_v_sq_le_totalEnergy (V : ℝ → ℝ) (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖v‖ ^ 2 ≤ 2 * totalEnergy V hV u v := by
  rw [totalEnergy_def]
  nlinarith [sq_nonneg ‖TauCeti.h1DerivL u‖, sq_nonneg ‖sqrtPotentialMul V hV u‖]

/-- Gradient `L²` bound `‖u'‖² ≤ 2 E(u, v)`. -/
theorem norm_h1DerivL_sq_le_totalEnergy (V : ℝ → ℝ) (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖TauCeti.h1DerivL u‖ ^ 2 ≤ 2 * totalEnergy V hV u v := by
  rw [totalEnergy_def]; nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖sqrtPotentialMul V hV u‖]

/-- Potential `L²` bound `‖√V_+ u‖² ≤ 2 E(u, v)`. -/
theorem norm_sqrtPotentialMul_sq_le_totalEnergy (V : ℝ → ℝ) (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖sqrtPotentialMul V hV u‖ ^ 2 ≤ 2 * totalEnergy V hV u v := by
  rw [totalEnergy_def]; nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖TauCeti.h1DerivL u‖]

/-- Potential integral bound `∫ V(x) u(x)² dx ≤ 2 E(u, v)` for nonnegative `V`. -/
theorem integral_potential_sq_le_totalEnergy {V : ℝ → ℝ} (hV : IsBC V)
    (hV_nonneg : ∀ x : ℝ, 0 ≤ V x) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, V x * (TauCeti.h1ValueL u x) ^ 2 ≤ 2 * totalEnergy V hV u v := by
  rw [← norm_sq_sqrtPotentialMul_eq_integral hV hV_nonneg u]
  exact norm_sqrtPotentialMul_sq_le_totalEnergy V hV u v

/-- Representation of `totalEnergy` using the potential integral `∫ V(x) u(x)² dx` when `V ≥ 0`. -/
theorem totalEnergy_eq_norm_sq_add_integral {V : ℝ → ℝ} (hV : IsBC V)
    (hV_nonneg : ∀ x : ℝ, 0 ≤ V x) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    totalEnergy V hV u v =
      2⁻¹ * (‖v‖ ^ 2 + ‖TauCeti.h1DerivL u‖ ^ 2 + ∫ x : ℝ, V x * (TauCeti.h1ValueL u x) ^ 2) := by
  rw [totalEnergy_def, norm_sq_sqrtPotentialMul_eq_integral hV hV_nonneg u]

/-- Linear energy norm `‖(u, v)‖_E = ‖v‖ + ‖u'‖ + ‖√V_+ u‖` on `H¹(ℝ) × L²(ℝ)`. -/
def energyNorm (V : ℝ → ℝ) (hV : IsBC V) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v : Lp ℝ 2 (volume : Measure ℝ)) : ℝ :=
  ‖v‖ + ‖TauCeti.h1DerivL u‖ + ‖sqrtPotentialMul V hV u‖

theorem energyNorm_def (V : ℝ → ℝ) (hV : IsBC V) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    energyNorm V hV u v = ‖v‖ + ‖TauCeti.h1DerivL u‖ + ‖sqrtPotentialMul V hV u‖ := (rfl)

/-- Nonnegativity of `energyNorm`. -/
theorem energyNorm_nonneg (V : ℝ → ℝ) (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    0 ≤ energyNorm V hV u v := by rw [energyNorm_def]; positivity

@[simp, grind =]
theorem energyNorm_zero (V : ℝ → ℝ) (hV : IsBC V) : energyNorm V hV 0 0 = 0 := by
  simp [energyNorm_def]

@[simp, grind =]
theorem energyNorm_neg (V : ℝ → ℝ) (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    energyNorm V hV (-u) (-v) = energyNorm V hV u v := by simp [energyNorm_def]

/-- Triangle inequality for `energyNorm`. -/
theorem energyNorm_add_le (V : ℝ → ℝ) (hV : IsBC V)
    (u₁ u₂ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v₁ v₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    energyNorm V hV (u₁ + u₂) (v₁ + v₂) ≤ energyNorm V hV u₁ v₁ + energyNorm V hV u₂ v₂ := by
  rw [energyNorm_def, energyNorm_def, energyNorm_def, map_add, map_add]
  linarith [norm_add_le v₁ v₂, norm_add_le (TauCeti.h1DerivL u₁) (TauCeti.h1DerivL u₂),
    norm_add_le (sqrtPotentialMul V hV u₁) (sqrtPotentialMul V hV u₂)]

/-- Homogeneous scaling of `energyNorm`. -/
theorem energyNorm_smul (V : ℝ → ℝ) (hV : IsBC V) (c : ℝ)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    energyNorm V hV (c • u) (c • v) = |c| * energyNorm V hV u v := by
  simp only [energyNorm_def, map_smul, norm_smul, Real.norm_eq_abs]; ring

/-- Upper bound `‖(u, v)‖_E² ≤ 6 E(u, v)`. -/
theorem energyNorm_sq_le_six_mul_totalEnergy (V : ℝ → ℝ) (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    energyNorm V hV u v ^ 2 ≤ 6 * totalEnergy V hV u v := by
  rw [energyNorm_def, totalEnergy_def]
  nlinarith [sq_nonneg (‖v‖ - ‖TauCeti.h1DerivL u‖),
    sq_nonneg (‖TauCeti.h1DerivL u‖ - ‖sqrtPotentialMul V hV u‖),
    sq_nonneg (‖sqrtPotentialMul V hV u‖ - ‖v‖)]

/-- Sharp upper bound `E(u, v) ≤ (1/2) ‖(u, v)‖_E²`. -/
theorem totalEnergy_le_half_energyNorm_sq (V : ℝ → ℝ) (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    totalEnergy V hV u v ≤ 2⁻¹ * energyNorm V hV u v ^ 2 := by
  rw [totalEnergy_def, energyNorm_def]
  nlinarith [norm_nonneg v, norm_nonneg (TauCeti.h1DerivL u), norm_nonneg (sqrtPotentialMul V hV u)]

/-- Upper bound `E(u, v) ≤ ‖(u, v)‖_E²`. -/
theorem totalEnergy_le_energyNorm_sq (V : ℝ → ℝ) (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    totalEnergy V hV u v ≤ energyNorm V hV u v ^ 2 :=
  (totalEnergy_le_half_energyNorm_sq V hV u v).trans
    (by nlinarith [sq_nonneg (energyNorm V hV u v)])

/-- Square-root comparison `‖(u, v)‖_E ≤ √6 √(E(u, v))`. -/
theorem energyNorm_le_sqrt_six_mul_sqrt_totalEnergy (V : ℝ → ℝ) (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    energyNorm V hV u v ≤ Real.sqrt 6 * Real.sqrt (totalEnergy V hV u v) := by
  have hsq : energyNorm V hV u v ^ 2 ≤ (Real.sqrt 6 * Real.sqrt (totalEnergy V hV u v)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (totalEnergy_nonneg V hV u v)]
    exact energyNorm_sq_le_six_mul_totalEnergy V hV u v
  exact le_of_sq_le_sq hsq (by positivity)


end Papers.arxiv_2302_08114
