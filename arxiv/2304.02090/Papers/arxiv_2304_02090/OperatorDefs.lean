module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Kuznetsova, "Uniform stability of
   recovering the Sturm-Liouville operators with frozen argument", arXiv:2304.02090,
   https://arxiv.org/abs/2304.02090v1, DOI: https://doi.org/10.1007/s00025-023-01945-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2304_02090.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sturm–Liouville Operators with Frozen Argument: Sobolev Domain and Root Subspaces

Sobolev carrier $W^{2,2}(0, \pi; \mathbb{C})$, boundary-value domain
$y^{(\alpha)}(0) = y^{(\beta)}(\pi) = 0$, frozen-argument differential operator $\ell y = -y'' +
y(a)\,q$, eigenvalues, root subspaces, and algebraic multiplicities in Lean with standard Lean
axioms for Maria Kuznetsova, *Uniform stability of recovering the Sturm-Liouville operators with
frozen argument* (`arXiv:2304.02090v1`, `main.tex`).

## Main declarations

* **Continuous-potential constructors**: `Papers.arxiv_2304_02090.potentialL2OfContinuousOn`,
  `Papers.arxiv_2304_02090.coeFn_potentialL2OfContinuousOn_ae`,
  `Papers.arxiv_2304_02090.integral_potentialL2OfContinuousOn_mul`.
* **Sobolev carrier**: `Papers.arxiv_2304_02090.IntervalH2Pi`,
  `Papers.arxiv_2304_02090.IntervalH2Pi.ext_val`,
  `Papers.arxiv_2304_02090.IntervalH2Pi.toL2`,
  `Papers.arxiv_2304_02090.IntervalH2Pi.toL2_injective`,
  `Papers.arxiv_2304_02090.IntervalH2Pi.evalAt`,
  `Papers.arxiv_2304_02090.IntervalH2Pi.traceOrder`.
* **BVP and spectral multiplicity**: `Papers.arxiv_2304_02090.bvpDomain`,
  `Papers.arxiv_2304_02090.frozenSLOp`, `Papers.arxiv_2304_02090.IsEigenvalue`,
  `Papers.arxiv_2304_02090.rootSubspaceStep`, `Papers.arxiv_2304_02090.rootSubspace`,
  `Papers.arxiv_2304_02090.algebraicMultiplicity`,
  `Papers.arxiv_2304_02090.isEigenvalue_iff_rootSubspace_ne_bot`.

## Source correspondence

* `main.tex` (`arXiv:2304.02090v1`):
  - Section 1, `\eqref{SL-equation}` and `\eqref{bc}` (`lines 54–62`): `IntervalH2Pi`,
    `bvpDomain`, `frozenSLOp`, `IsEigenvalue`.
  - Section 2, spectral multiplicities (`line 141`): `rootSubspaceStep`, `rootSubspace`,
    `algebraicMultiplicity`, `isEigenvalue_iff_rootSubspace_ne_bot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02090

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

/-! ### 1. Continuous functions in $L_2(0, \pi; \mathbb{C})$ -/

/-- Construct an element of `PotentialL2` from a function continuous on `[0, π]`. -/
noncomputable def potentialL2OfContinuousOn (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc (0 : ℝ) Real.pi)) : PotentialL2 :=
  potentialL2OfMemLp f (TauCeti.isInL2Interval_iff.mp (TauCeti.isInL2Interval_of_continuousOn hf))

theorem potentialL2OfContinuousOn_def (f : ℝ → ℂ) (hf : ContinuousOn f (Icc (0 : ℝ) Real.pi)) :
    potentialL2OfContinuousOn f hf =
      potentialL2OfMemLp f
        (TauCeti.isInL2Interval_iff.mp (TauCeti.isInL2Interval_of_continuousOn hf)) := by rfl

/-- Almost-everywhere agreement of `potentialL2OfContinuousOn f hf` with `f` on `(0, π)`. -/
theorem coeFn_potentialL2OfContinuousOn_ae (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc (0 : ℝ) Real.pi)) :
    (potentialL2OfContinuousOn f hf : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)] f :=
  coeFn_potentialL2OfMemLp_ae f
    (TauCeti.isInL2Interval_iff.mp (TauCeti.isInL2Interval_of_continuousOn hf))

/-- Interval-integral congruence for `potentialL2OfContinuousOn f hf` multiplied by `g` on `a..b`
with `a, b ∈ [0, π]`. -/
theorem integral_potentialL2OfContinuousOn_mul (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc (0 : ℝ) Real.pi)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (hb : b ∈ Icc (0 : ℝ) Real.pi) (g : ℝ → ℂ) :
    (∫ t in a..b, (potentialL2OfContinuousOn f hf : ℝ → ℂ) t * g t) =
      ∫ t in a..b, f t * g t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_ae_Ioo (coeFn_potentialL2OfContinuousOn_ae f hf) ha hb] with t ht hm
  rw [ht hm]

/-! ### 2. Sobolev carrier $W^{2,2}(0, \pi; \mathbb{C})$ -/

/-- Elements of the complex second-order Sobolev space $W^{2,2}(0, \pi; \mathbb{C})$ represented
via their unique $C^1([0, \pi]; \mathbb{C})$ trace `(val, deriv1)` and $L_2(0, \pi; \mathbb{C})$
second derivative `deriv2`. -/
@[ext]
structure IntervalH2Pi where
  /-- Continuous point-value trace $y \in C([0, \pi]; \mathbb{C})$. -/
  val : C(Icc (0 : ℝ) Real.pi, ℂ)
  /-- Continuous first-derivative trace $y' \in C([0, \pi]; \mathbb{C})$. -/
  deriv1 : C(Icc (0 : ℝ) Real.pi, ℂ)
  /-- Weak second derivative $y'' \in L_2(0, \pi; \mathbb{C})$. -/
  deriv2 : PotentialL2
  /-- Fundamental theorem of calculus $y(x) = y(0) + \int_0^x y'(t)\,dt$ on $[0, \pi]$. -/
  val_eq_integral : ∀ x : Icc (0 : ℝ) Real.pi,
    val x = val ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ +
      ∫ t in (0 : ℝ)..x.1, deriv1 (projIcc 0 Real.pi Real.pi_pos.le t)
  /-- Fundamental theorem of calculus $y'(x) = y'(0) + \int_0^x y''(t)\,dt$ on $[0, \pi]$. -/
  deriv1_eq_integral : ∀ x : Icc (0 : ℝ) Real.pi,
    deriv1 x = deriv1 ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ +
      ∫ t in (0 : ℝ)..x.1, (deriv2 : ℝ → ℂ) t

namespace IntervalH2Pi

/-- Two elements of `IntervalH2Pi` are equal as soon as their continuous point-value traces
`val` agree on `[0, π]`. -/
theorem ext_val {y₁ y₂ : IntervalH2Pi}
    (h : ∀ x : Icc (0 : ℝ) Real.pi, y₁.val x = y₂.val x) : y₁ = y₂ := by
  have hval : y₁.val = y₂.val := ContinuousMap.ext h
  have hderiv1 : y₁.deriv1 = y₂.deriv1 := by
    let g : ℝ → ℂ := fun t ↦ y₁.deriv1 (projIcc 0 Real.pi Real.pi_pos.le t) -
      y₂.deriv1 (projIcc 0 Real.pi Real.pi_pos.le t)
    have hg_cont : Continuous g := by fun_prop
    have hG0 : ∀ x ∈ Icc (0 : ℝ) Real.pi, ∫ t in (0 : ℝ)..x, g t = 0 := fun x hx ↦ by
      have h1 := y₁.val_eq_integral ⟨x, hx⟩; have h2 := y₂.val_eq_integral ⟨x, hx⟩
      rw [hval] at h1; dsimp only [g]
      rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 x)
        ((by fun_prop : Continuous _).intervalIntegrable 0 x)]
      linear_combination h1.symm.trans h2
    have hg_Ioo : EqOn (fun t : ℝ ↦ y₁.deriv1 (projIcc 0 Real.pi Real.pi_pos.le t))
        (fun t : ℝ ↦ y₂.deriv1 (projIcc 0 Real.pi Real.pi_pos.le t))
        (Ioo (0 : ℝ) Real.pi) := fun x hx ↦ by
      have hd := (hg_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
      have hev : (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, g t) =ᶠ[𝓝 x] 0 :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun u hu ↦ hG0 u (Ioo_subset_Icc_self hu)
      have hgx : g x = 0 := by rw [← hd.deriv, hev.deriv_eq]; simp
      exact sub_eq_zero.mp hgx
    have hg_Icc : EqOn (fun t : ℝ ↦ y₁.deriv1 (projIcc 0 Real.pi Real.pi_pos.le t))
        (fun t : ℝ ↦ y₂.deriv1 (projIcc 0 Real.pi Real.pi_pos.le t)) (Icc (0 : ℝ) Real.pi) :=
      hg_Ioo.of_subset_closure (by fun_prop) (by fun_prop) Ioo_subset_Icc_self
        (closure_Ioo Real.pi_pos.ne ▸ Subset.rfl)
    ext x; simpa [projIcc_val] using hg_Icc x.2
  have hderiv2 : y₁.deriv2 = y₂.deriv2 := by
    let w : PotentialL2 := y₁.deriv2 - y₂.deriv2
    have hw_int0 : ∀ x ∈ Ioo (0 : ℝ) Real.pi, ∫ t in (0 : ℝ)..x, (w : ℝ → ℂ) t = 0 := by
      intro x hx
      have hxIcc := Ioo_subset_Icc_self hx; have h0Icc := left_mem_Icc.mpr Real.pi_pos.le
      have h1 := y₁.deriv1_eq_integral ⟨x, hxIcc⟩; have h2 := y₂.deriv1_eq_integral ⟨x, hxIcc⟩
      rw [hderiv1] at h1
      have hsub := (integral_potentialL2_add_mul y₁.deriv2 (-y₂.deriv2) h0Icc hxIcc
        (g := fun _ ↦ 1) continuousOn_const).trans
        (by rw [integral_potentialL2_neg_mul y₂.deriv2 h0Icc hxIcc (fun _ ↦ 1)])
      simp only [mul_one, ← sub_eq_add_neg] at hsub
      rw [show w = y₁.deriv2 - y₂.deriv2 from rfl, hsub]; linear_combination h1.symm.trans h2
    have hweak0 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) Real.pi, isOpen_Ioo⟩
        (0 : ℝ → ℂ) (w : ℝ → ℂ) 1 := by
      refine (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        (integrableOn_potentialL2 w)).congr_ae ?_
      change (fun t ↦ ∫ s in (0 : ℝ)..t, (w : ℝ → ℂ) s) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) Real.pi)] (0 : ℝ → ℂ)
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun x hx ↦ hw_int0 x hx
    have hae0 : (w : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)] 0 := by
      filter_upwards [(TauCeti.isInH1Interval_zero 0 Real.pi).ae_eq_deriv hweak0] with t ht
      simpa using ht
    exact sub_eq_zero.mp (Lp.ext_iff.mpr (hae0.trans (Lp.coeFn_zero ℂ 2 _).symm))
  exact IntervalH2Pi.ext hval hderiv1 hderiv2

/-- Zero element of `IntervalH2Pi`. -/
noncomputable instance instZero : Zero IntervalH2Pi where
  zero :=
    { val := 0, deriv1 := 0, deriv2 := 0, val_eq_integral := fun _ ↦ by simp
      deriv1_eq_integral := fun x ↦ by
        have h0 := integral_potentialL2_zero_mul (left_mem_Icc.mpr Real.pi_pos.le) x.2 (fun _ ↦ 1)
        simp only [mul_one] at h0; simp only [ContinuousMap.zero_apply, zero_add]; exact h0.symm }

/-- Pointwise addition on `IntervalH2Pi`. -/
noncomputable instance instAdd : Add IntervalH2Pi where
  add y₁ y₂ :=
    { val := y₁.val + y₂.val, deriv1 := y₁.deriv1 + y₂.deriv1, deriv2 := y₁.deriv2 + y₂.deriv2
      val_eq_integral := fun x ↦ by
        simp only [ContinuousMap.add_apply]
        rw [y₁.val_eq_integral x, y₂.val_eq_integral x, intervalIntegral.integral_add
          ((by fun_prop : Continuous _).intervalIntegrable 0 x.1)
          ((by fun_prop : Continuous _).intervalIntegrable 0 x.1)]; ring
      deriv1_eq_integral := fun x ↦ by
        simp only [ContinuousMap.add_apply]
        have hadd := integral_potentialL2_add_mul y₁.deriv2 y₂.deriv2
          (left_mem_Icc.mpr Real.pi_pos.le) x.2 (g := fun _ ↦ 1) continuousOn_const
        simp only [mul_one] at hadd
        rw [hadd, y₁.deriv1_eq_integral x, y₂.deriv1_eq_integral x]; ring }

/-- Pointwise negation on `IntervalH2Pi`. -/
noncomputable instance instNeg : Neg IntervalH2Pi where
  neg y :=
    { val := -y.val, deriv1 := -y.deriv1, deriv2 := -y.deriv2
      val_eq_integral := fun x ↦ by
        simp only [ContinuousMap.neg_apply, intervalIntegral.integral_neg]
        rw [y.val_eq_integral x]; ring
      deriv1_eq_integral := fun x ↦ by
        simp only [ContinuousMap.neg_apply]
        have hneg := integral_potentialL2_neg_mul y.deriv2
          (left_mem_Icc.mpr Real.pi_pos.le) x.2 (fun _ ↦ 1)
        simp only [mul_one] at hneg; rw [hneg, y.deriv1_eq_integral x]; ring }

/-- Pointwise subtraction on `IntervalH2Pi`. -/
noncomputable instance instSub : Sub IntervalH2Pi where sub y₁ y₂ := y₁ + -y₂

/-- Scalar multiplication by `ℂ` on `IntervalH2Pi`. -/
noncomputable instance instSMulComplex : SMul ℂ IntervalH2Pi where
  smul c y :=
    { val := c • y.val, deriv1 := c • y.deriv1, deriv2 := c • y.deriv2
      val_eq_integral := fun x ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
        rw [y.val_eq_integral x]; ring
      deriv1_eq_integral := fun x ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        have hsmul := integral_potentialL2_smul_mul c y.deriv2
          (left_mem_Icc.mpr Real.pi_pos.le) x.2 (fun _ ↦ 1)
        simp only [mul_one] at hsmul; rw [hsmul, y.deriv1_eq_integral x]; ring }

@[simp] theorem val_zero : (0 : IntervalH2Pi).val = 0 := by rfl
@[simp] theorem deriv1_zero : (0 : IntervalH2Pi).deriv1 = 0 := by rfl
@[simp] theorem deriv2_zero : (0 : IntervalH2Pi).deriv2 = 0 := by rfl
@[simp] theorem val_add (y₁ y₂ : IntervalH2Pi) : (y₁ + y₂).val = y₁.val + y₂.val := by rfl
@[simp] theorem deriv1_add (y₁ y₂ : IntervalH2Pi) :
    (y₁ + y₂).deriv1 = y₁.deriv1 + y₂.deriv1 := by rfl
@[simp] theorem deriv2_add (y₁ y₂ : IntervalH2Pi) :
    (y₁ + y₂).deriv2 = y₁.deriv2 + y₂.deriv2 := by rfl
@[simp] theorem val_neg (y : IntervalH2Pi) : (-y).val = -y.val := by rfl
@[simp] theorem deriv1_neg (y : IntervalH2Pi) : (-y).deriv1 = -y.deriv1 := by rfl
@[simp] theorem deriv2_neg (y : IntervalH2Pi) : (-y).deriv2 = -y.deriv2 := by rfl
@[simp] theorem val_sub (y₁ y₂ : IntervalH2Pi) : (y₁ - y₂).val = y₁.val - y₂.val :=
  (sub_eq_add_neg y₁.val y₂.val).symm
@[simp] theorem deriv1_sub (y₁ y₂ : IntervalH2Pi) : (y₁ - y₂).deriv1 = y₁.deriv1 - y₂.deriv1 :=
  (sub_eq_add_neg y₁.deriv1 y₂.deriv1).symm
@[simp] theorem deriv2_sub (y₁ y₂ : IntervalH2Pi) : (y₁ - y₂).deriv2 = y₁.deriv2 - y₂.deriv2 :=
  (sub_eq_add_neg y₁.deriv2 y₂.deriv2).symm
@[simp] theorem val_smul (c : ℂ) (y : IntervalH2Pi) : (c • y).val = c • y.val := by rfl
@[simp] theorem deriv1_smul (c : ℂ) (y : IntervalH2Pi) : (c • y).deriv1 = c • y.deriv1 := by rfl
@[simp] theorem deriv2_smul (c : ℂ) (y : IntervalH2Pi) : (c • y).deriv2 = c • y.deriv2 := by rfl

/-- Additive commutative group structure on `IntervalH2Pi`. -/
noncomputable instance instAddCommGroup : AddCommGroup IntervalH2Pi where
  add_assoc a b c := ext_val fun x ↦ add_assoc (a.val x) (b.val x) (c.val x)
  zero_add a := ext_val fun x ↦ zero_add (a.val x)
  add_zero a := ext_val fun x ↦ add_zero (a.val x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext_val fun x ↦ neg_add_cancel (a.val x)
  add_comm a b := ext_val fun x ↦ add_comm (a.val x) (b.val x)
  sub_eq_add_neg _ _ := rfl

/-- Complex vector space structure on `IntervalH2Pi`. -/
noncomputable instance instModuleComplex : Module ℂ IntervalH2Pi where
  one_smul a := ext_val fun x ↦ one_smul ℂ (a.val x)
  mul_smul c₁ c₂ a := ext_val fun x ↦ mul_smul c₁ c₂ (a.val x)
  smul_zero c := ext_val fun _ ↦ smul_zero c
  smul_add c a b := ext_val fun x ↦ smul_add c (a.val x) (b.val x)
  add_smul c₁ c₂ a := ext_val fun x ↦ add_smul c₁ c₂ (a.val x)
  zero_smul a := ext_val fun x ↦ zero_smul ℂ (a.val x)

private lemma continuousOn_val_projIcc (y : IntervalH2Pi) :
    ContinuousOn (fun t ↦ y.val (projIcc 0 Real.pi Real.pi_pos.le t)) (Icc (0 : ℝ) Real.pi) :=
  (by fun_prop : Continuous fun t ↦ y.val (projIcc 0 Real.pi Real.pi_pos.le t)).continuousOn

/-- Canonical `ℂ`-linear embedding of `IntervalH2Pi` into `PotentialL2`
($L_2(0, \pi; \mathbb{C})$). -/
noncomputable def toL2 : IntervalH2Pi →ₗ[ℂ] PotentialL2 where
  toFun y := potentialL2OfContinuousOn _ (continuousOn_val_projIcc y)
  map_add' y₁ y₂ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [coeFn_potentialL2OfContinuousOn_ae _ (continuousOn_val_projIcc (y₁ + y₂)),
      coeFn_potentialL2OfContinuousOn_ae _ (continuousOn_val_projIcc y₁),
      coeFn_potentialL2OfContinuousOn_ae _ (continuousOn_val_projIcc y₂),
      Lp.coeFn_add (potentialL2OfContinuousOn _ (continuousOn_val_projIcc y₁))
        (potentialL2OfContinuousOn _ (continuousOn_val_projIcc y₂))] with t h1 h2 h3 hadd
    rw [h1, hadd, Pi.add_apply, h2, h3]; rfl
  map_smul' c y := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [coeFn_potentialL2OfContinuousOn_ae _ (continuousOn_val_projIcc (c • y)),
      coeFn_potentialL2OfContinuousOn_ae _ (continuousOn_val_projIcc y),
      Lp.coeFn_smul c (potentialL2OfContinuousOn _ (continuousOn_val_projIcc y))] with t h1 h2 hsm
    rw [RingHom.id_apply, h1, hsm, Pi.smul_apply, h2]; rfl

theorem toL2_def (y : IntervalH2Pi) :
    y.toL2 = potentialL2OfContinuousOn (fun t ↦ y.val (projIcc 0 Real.pi Real.pi_pos.le t))
      ((by fun_prop : Continuous fun t ↦ y.val (projIcc 0 Real.pi Real.pi_pos.le t)).continuousOn
        ) := by rfl

/-- Almost-everywhere agreement of `(y.toL2 : ℝ → ℂ)` with `y.val` on `(0, π)`. -/
theorem coeFn_toL2_ae (y : IntervalH2Pi) :
    (y.toL2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun t ↦ y.val (projIcc 0 Real.pi Real.pi_pos.le t) :=
  coeFn_potentialL2OfContinuousOn_ae _ (continuousOn_val_projIcc y)

/-- Injectivity of the canonical inclusion `IntervalH2Pi.toL2` into $L_2(0, \pi; \mathbb{C})$. -/
theorem toL2_injective : Function.Injective toL2 := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy; rw [LinearMap.mem_ker] at hy
  have hae0 := (coeFn_toL2_ae y).symm.trans (hy ▸ Lp.coeFn_zero ℂ 2 _)
  have hcont : Continuous (fun t : ℝ ↦ y.val (projIcc 0 Real.pi Real.pi_pos.le t)) := by fun_prop
  have heq_Ioo := Measure.eqOn_open_of_ae_eq hae0 isOpen_Ioo hcont.continuousOn continuousOn_const
  have heq_Icc : EqOn (fun t : ℝ ↦ y.val (projIcc 0 Real.pi Real.pi_pos.le t)) 0
      (Icc (0 : ℝ) Real.pi) :=
    heq_Ioo.of_subset_closure hcont.continuousOn continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo Real.pi_pos.ne ▸ Subset.rfl)
  exact ext_val fun x ↦ by simpa [projIcc_val] using heq_Icc x.2

/-- The extended trace `t ↦ y.val (projIcc 0 π t)` belongs to `TauCeti.IsInH1Interval 0 π`. -/
theorem isInH1Interval_val (y : IntervalH2Pi) :
    TauCeti.IsInH1Interval 0 Real.pi (fun t ↦ y.val (projIcc 0 Real.pi Real.pi_pos.le t)) := by
  refine TauCeti.isInH1Interval_of_integral_eq_sub (continuousOn_val_projIcc y)
    (TauCeti.isInL2Interval_iff.mp (TauCeti.isInL2Interval_of_continuousOn
      ((by fun_prop : Continuous fun t ↦ y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le t)).continuousOn
        ))) fun t ht ↦ ?_
  have hftc := y.val_eq_integral ⟨t, Ioo_subset_Icc_self ht⟩
  simp only [projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self ht), projIcc_left]
  linear_combination -hftc

/-- The extended first-derivative trace `t ↦ y.deriv1 (projIcc 0 π t)` belongs to
`TauCeti.IsInH1Interval 0 π`. -/
theorem isInH1Interval_deriv1 (y : IntervalH2Pi) :
    TauCeti.IsInH1Interval 0 Real.pi (fun t ↦ y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le t)) := by
  refine TauCeti.isInH1Interval_of_integral_eq_sub
    ((by fun_prop : Continuous _).continuousOn) (memLp_potentialL2 y.deriv2) fun t ht ↦ ?_
  have hftc := y.deriv1_eq_integral ⟨t, Ioo_subset_Icc_self ht⟩
  simp only [projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self ht), projIcc_left]
  linear_combination -hftc

/-- Linear point-evaluation functional $y \mapsto y(x)$ (clamped to $[0, \pi]$) on
`IntervalH2Pi`. -/
noncomputable def evalAt (x : ℝ) : IntervalH2Pi →ₗ[ℂ] ℂ where
  toFun y := y.val (projIcc 0 Real.pi Real.pi_pos.le x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalAt_def (x : ℝ) (y : IntervalH2Pi) :
    evalAt x y = y.val (projIcc 0 Real.pi Real.pi_pos.le x) := by rfl

@[simp, grind =] theorem evalAt_apply (x : ℝ) (y : IntervalH2Pi) :
    evalAt x y = y.val (projIcc 0 Real.pi Real.pi_pos.le x) := by rfl

/-- Linear trace functional of order $\gamma \in \{0, 1\}$ at $x$: point evaluation $y(x)$ for
$\gamma = 0$ and first-derivative evaluation $y'(x)$ for $\gamma = 1$. -/
noncomputable def traceOrder (γ : Fin 2) (x : ℝ) : IntervalH2Pi →ₗ[ℂ] ℂ where
  toFun y := if γ = 0 then evalAt x y else y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le x)
  map_add' y₁ y₂ := by by_cases hγ : γ = 0 <;> simp [hγ]
  map_smul' c y := by by_cases hγ : γ = 0 <;> simp [hγ]

theorem traceOrder_def (γ : Fin 2) (x : ℝ) (y : IntervalH2Pi) :
    traceOrder γ x y =
      if γ = 0 then evalAt x y else y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le x) := by rfl

@[simp, grind =] theorem traceOrder_zero (x : ℝ) (y : IntervalH2Pi) :
    traceOrder 0 x y = evalAt x y := by rfl

@[simp, grind =] theorem traceOrder_one (x : ℝ) (y : IntervalH2Pi) :
    traceOrder 1 x y = y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le x) := by rfl

/-- On `[0, π]`, `traceOrder γ x y` equals the classical within-interval iterated derivative
`iteratedDerivWithin (γ : ℕ) (fun t ↦ y.val (projIcc 0 π t)) [0, π] x`. -/
theorem traceOrder_eq_iteratedDerivWithin (γ : Fin 2) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) Real.pi) (y : IntervalH2Pi) :
    traceOrder γ x y = iteratedDerivWithin (γ : ℕ)
      (fun t ↦ y.val (projIcc 0 Real.pi Real.pi_pos.le t)) (Icc (0 : ℝ) Real.pi) x := by
  fin_cases γ
  · simp
  · change traceOrder 1 x y = iteratedDerivWithin 1
      (fun t ↦ y.val (projIcc 0 Real.pi Real.pi_pos.le t)) (Icc (0 : ℝ) Real.pi) x
    rw [traceOrder_one, iteratedDerivWithin_one]
    let f : ℝ → ℂ := fun t ↦ y.val (projIcc 0 Real.pi Real.pi_pos.le t)
    let f' : ℝ → ℂ := fun t ↦ y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le t)
    let F : ℝ → ℂ := fun u ↦ y.val ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ + ∫ t in (0 : ℝ)..u, f' t
    have hF_deriv : HasDerivAt F (f' x) x := by
      simpa [F] using (((by fun_prop : Continuous f').integral_hasStrictDerivAt 0 x
        ).hasDerivAt).const_add (y.val ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩)
    have hEqOn : EqOn f F (Icc (0 : ℝ) Real.pi) := fun u hu ↦ by
      simpa [f, F, f', projIcc_of_mem Real.pi_pos.le hu] using y.val_eq_integral ⟨u, hu⟩
    exact ((hF_deriv.hasDerivWithinAt.congr hEqOn (hEqOn hx)).derivWithin
      (uniqueDiffOn_Icc Real.pi_pos x hx)).symm

end IntervalH2Pi

/-! ### 3. Boundary domain, frozen-argument operator, and algebraic multiplicity -/

/-- Domain of the Sturm–Liouville boundary conditions $y^{(\alpha)}(0) = y^{(\beta)}(\pi) = 0$
inside $W^{2,2}(0, \pi; \mathbb{C})$. -/
noncomputable def bvpDomain (α β : Fin 2) : Submodule ℂ IntervalH2Pi where
  carrier := {y | IntervalH2Pi.traceOrder α 0 y = 0 ∧ IntervalH2Pi.traceOrder β Real.pi y = 0}
  zero_mem' := by simp
  add_mem' {y₁ y₂} hy₁ hy₂ := ⟨by simp [hy₁.1, hy₂.1], by simp [hy₁.2, hy₂.2]⟩
  smul_mem' c {y} hy := ⟨by simp [hy.1], by simp [hy.2]⟩

theorem bvpDomain_def (α β : Fin 2) :
    (bvpDomain α β : Set IntervalH2Pi) =
      {y | IntervalH2Pi.traceOrder α 0 y = 0 ∧ IntervalH2Pi.traceOrder β Real.pi y = 0} := by rfl

@[simp, grind =] theorem mem_bvpDomain_iff {α β : Fin 2} {y : IntervalH2Pi} :
    y ∈ bvpDomain α β ↔
      IntervalH2Pi.traceOrder α 0 y = 0 ∧ IntervalH2Pi.traceOrder β Real.pi y = 0 := by rfl

/-- Nonlocal Sturm–Liouville differential expression with frozen argument
$(\ell y)(x) = -y''(x) + y(a)\,q(x)$ as a `ℂ`-linear operator from `IntervalH2Pi` to
`PotentialL2`. -/
noncomputable def frozenSLOp (q : PotentialL2) (a : ℝ) : IntervalH2Pi →ₗ[ℂ] PotentialL2 where
  toFun y := -y.deriv2 + (IntervalH2Pi.evalAt a y) • q
  map_add' y₁ y₂ := by simp only [IntervalH2Pi.deriv2_add, neg_add_rev, map_add, add_smul]; abel
  map_smul' c y := by
    simp only [IntervalH2Pi.deriv2_smul, map_smul, smul_eq_mul, RingHom.id_apply, smul_add,
      smul_neg, mul_smul]

theorem frozenSLOp_def (q : PotentialL2) (a : ℝ) (y : IntervalH2Pi) :
    frozenSLOp q a y = -y.deriv2 + (IntervalH2Pi.evalAt a y) • q := by rfl

@[simp, grind =] theorem frozenSLOp_apply (q : PotentialL2) (a : ℝ) (y : IntervalH2Pi) :
    frozenSLOp q a y = -y.deriv2 + (IntervalH2Pi.evalAt a y) • q := by rfl

/-- A complex number $\mu \in \mathbb{C}$ is an eigenvalue of $\mathcal{B}_{a,\alpha,\beta}(q)$ if
there exists a nonzero $y \in \mathrm{dom}(\mathcal{B})$ satisfying $\ell y = \mu y$ in
$L_2(0, \pi; \mathbb{C})$. -/
def IsEigenvalue (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) : Prop :=
  ∃ y ∈ bvpDomain α β, y ≠ 0 ∧ frozenSLOp q a y = μ • y.toL2

theorem isEigenvalue_def (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    IsEigenvalue q a α β μ =
      (∃ y ∈ bvpDomain α β, y ≠ 0 ∧ frozenSLOp q a y = μ • y.toL2) := by rfl

@[simp, grind =] theorem isEigenvalue_iff {q : PotentialL2} {a : ℝ} {α β : Fin 2} {μ : ℂ} :
    IsEigenvalue q a α β μ ↔
      ∃ y ∈ bvpDomain α β, y ≠ 0 ∧ frozenSLOp q a y = μ • y.toL2 := by rfl

private noncomputable def nextRootSubspace (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ)
    (S : Submodule ℂ (bvpDomain α β)) : Submodule ℂ (bvpDomain α β) where
  carrier := {y : bvpDomain α β | ∃ z ∈ S, frozenSLOp q a y.1 - μ • y.1.toL2 = z.1.toL2}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := fun {y₁ y₂} ⟨z₁, hz₁, heq₁⟩ ⟨z₂, hz₂, heq₂⟩ ↦
    ⟨z₁ + z₂, add_mem hz₁ hz₂, by
      calc frozenSLOp q a (y₁ + y₂).1 - μ • (y₁ + y₂).1.toL2
          = (frozenSLOp q a y₁.1 - μ • y₁.1.toL2) + (frozenSLOp q a y₂.1 - μ • y₂.1.toL2) := by
              simp only [Submodule.coe_add, map_add, smul_add]; abel
        _ = z₁.1.toL2 + z₂.1.toL2 := by rw [heq₁, heq₂]
        _ = (z₁ + z₂).1.toL2 := by simp⟩
  smul_mem' := fun c {y} ⟨z, hz, heq⟩ ↦
    ⟨c • z, Submodule.smul_mem _ c hz, by
      simp only [SetLike.val_smul, map_smul, smul_comm μ c, ← smul_sub, heq]⟩

/-- Iterated Jordan-chain root subspace of order $k \in \mathbb{N}$ for
$\mathcal{B}_{a,\alpha,\beta}(q)$ at spectral parameter $\mu \in \mathbb{C}$. -/
noncomputable def rootSubspaceStep (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    ℕ → Submodule ℂ (bvpDomain α β)
  | 0 => ⊥
  | k + 1 => nextRootSubspace q a α β μ (rootSubspaceStep q a α β μ k)

@[simp] theorem rootSubspaceStep_zero (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    rootSubspaceStep q a α β μ 0 = ⊥ := by rfl

@[simp] theorem mem_rootSubspaceStep_succ_iff {q : PotentialL2} {a : ℝ} {α β : Fin 2} {μ : ℂ}
    {k : ℕ} {y : bvpDomain α β} :
    y ∈ rootSubspaceStep q a α β μ (k + 1) ↔
      ∃ z ∈ rootSubspaceStep q a α β μ k, frozenSLOp q a y.1 - μ • y.1.toL2 = z.1.toL2 := by rfl

/-- First root subspace step coincides with the geometric eigenspace inside `bvpDomain α β`. -/
@[grind =] theorem mem_rootSubspaceStep_one_iff {q : PotentialL2} {a : ℝ} {α β : Fin 2}
    {μ : ℂ} {y : bvpDomain α β} :
    y ∈ rootSubspaceStep q a α β μ 1 ↔ frozenSLOp q a y.1 = μ • y.1.toL2 := by
  rw [mem_rootSubspaceStep_succ_iff]; simp [sub_eq_zero]

/-- Monotonicity of the ascending root-subspace filtration `rootSubspaceStep`. -/
theorem rootSubspaceStep_mono (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    Monotone (rootSubspaceStep q a α β μ) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    intro y hy
    obtain ⟨z, hz, heq⟩ := mem_rootSubspaceStep_succ_iff.mp hy
    exact mem_rootSubspaceStep_succ_iff.mpr ⟨z, ih hz, heq⟩

/-- Full algebraic root subspace $\bigcup_{k \ge 0} \ker((\ell - \mu)^k)$ of
$\mathcal{B}_{a,\alpha,\beta}(q)$ at $\mu \in \mathbb{C}$. -/
noncomputable def rootSubspace (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    Submodule ℂ (bvpDomain α β) := ⨆ k : ℕ, rootSubspaceStep q a α β μ k

theorem rootSubspace_def (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    rootSubspace q a α β μ = ⨆ k : ℕ, rootSubspaceStep q a α β μ k := by rfl

/-- Membership in `rootSubspace` holds iff the element lies in `rootSubspaceStep` at some finite
Jordan step $k$. -/
theorem mem_rootSubspace_iff {q : PotentialL2} {a : ℝ} {α β : Fin 2} {μ : ℂ}
    {y : bvpDomain α β} :
    y ∈ rootSubspace q a α β μ ↔ ∃ k : ℕ, y ∈ rootSubspaceStep q a α β μ k :=
  Submodule.mem_iSup_of_directed _ (rootSubspaceStep_mono q a α β μ).directed_le

/-- Algebraic multiplicity of $\mu \in \mathbb{C}$ for $\mathcal{B}_{a,\alpha,\beta}(q)$, defined
as the complex dimension of `rootSubspace q a α β μ`. -/
noncomputable def algebraicMultiplicity (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) : ℕ :=
  Module.finrank ℂ (rootSubspace q a α β μ)

theorem algebraicMultiplicity_def (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    algebraicMultiplicity q a α β μ = Module.finrank ℂ (rootSubspace q a α β μ) := by rfl

/-- A complex number $\mu$ is an eigenvalue of $\mathcal{B}_{a,\alpha,\beta}(q)$ if and only if its
root subspace is nontrivial. -/
theorem isEigenvalue_iff_rootSubspace_ne_bot {q : PotentialL2} {a : ℝ} {α β : Fin 2} {μ : ℂ} :
    IsEigenvalue q a α β μ ↔ rootSubspace q a α β μ ≠ ⊥ := by
  refine ⟨fun ⟨y, hyDom, hy0, hEq⟩ hbot ↦ ?_, fun hne ↦ ?_⟩
  · have hmem : (⟨y, hyDom⟩ : bvpDomain α β) ∈ rootSubspace q a α β μ :=
      mem_rootSubspace_iff.mpr ⟨1, mem_rootSubspaceStep_one_iff.mpr hEq⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact hy0 (congrArg Subtype.val hmem)
  · obtain ⟨y, hyMem, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨k, hyk⟩ := mem_rootSubspace_iff.mp hyMem
    suffices ∀ m : ℕ, ∀ w : bvpDomain α β, w ≠ 0 →
        w ∈ rootSubspaceStep q a α β μ m → IsEigenvalue q a α β μ from this k y hy0 hyk
    intro m; induction m with
    | zero =>
      intro w hw0 hwm; rw [rootSubspaceStep_zero, Submodule.mem_bot] at hwm; exact (hw0 hwm).elim
    | succ m ih =>
      intro w hw0 hwm
      obtain ⟨z, hz, heq⟩ := mem_rootSubspaceStep_succ_iff.mp hwm
      by_cases hz0 : z = 0
      · subst hz0; simp only [ZeroMemClass.coe_zero, map_zero, sub_eq_zero] at heq
        exact ⟨w.1, w.2, fun h ↦ hw0 (Subtype.ext h), heq⟩
      · exact ih z hz0 hz

end Papers.arxiv_2304_02090
end
