module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourav Arora, Rajesh Kumar, Youcef Mammeri,
   "Elzaki Transform Based Accelerated Homotopy Perturbation Method for Multi-dimensional
   Smoluchowski's Coagulation and Coupled Coagulation-fragmentation Equations",
   arXiv:2301.03215v1, https://arxiv.org/abs/2301.03215. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.03215/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import Papers.arxiv_2301_03215.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Analytical Benchmarks and AHPETM Series for Smoluchowski Coagulation (`arXiv:2301.03215v1`)

Section 6.1 (one-dimensional Smoluchowski coagulation benchmarks for constant, additive, and
multiplicative kernels with exponential initial data) of Gourav Arora, Rajesh Kumar, and Youcef
Mammeri (`arXiv:2301.03215v1`), formalized under standard Lean axioms.

## Main declarations

- **Constant kernel ($K = 1$)**: `sceConstInit`, `sceConstExact`, `sceConstExact_zero`,
  `sceConstExact_pos`, `hasDerivAt_sceConstExact_eq_smoluchowskiOp`,
  `deriv_sceConstExact_eq_smoluchowskiOp`, `moment_zero_sceConstExact`,
  `moment_one_sceConstExact`, `moment_two_sceConstExact`, `sceTerm_constKernel_zero`,
  `sceTerm_constKernel_one`, `sceTerm_constKernel_two`, `sceTerm_constKernel_three`,
  `moment_one_psiCE_constKernel_three`.
- **Additive kernel ($K = x + y$)**: `sceSumExact`, `sceSumExact_pos`, `hasSum_sceSumExact`,
  `tendsto_sceSumExact_nhdsGT_zero`, `sceTerm_sumKernel_zero`, `sceTerm_sumKernel_one`,
  `sceTerm_sumKernel_two`, `moment_one_psiCE_sumKernel_two`.
- **Multiplicative kernel ($K = x y$)**: `sceProdExactTerm`, `sceProdExact`,
  `summable_sceProdExactTerm`, `sceProdExact_zero`, `sceProdExact_pos`,
  `sceTerm_prodKernel_zero`, `sceTerm_prodKernel_one`, `sceTerm_prodKernel_two`,
  `moment_one_psiCE_prodKernel_two`.

## Source correspondence

- `files/numerical_implimentation.tex` lines 3--67 (Example 6.1), lines 68--121 (Example 6.2),
  and lines 122--156 (Example 6.3).

-/

@[expose] public section

namespace Papers.arxiv_2301_03215

open Filter Function MeasureTheory Set Topology

/-! ### 1. Polynomial-Exponential Convolution and Volterra Evaluators -/

private lemma hasDerivAt_const_sub (x y : ℝ) : HasDerivAt (fun u : ℝ ↦ x - u) (-1) y :=
  (((hasDerivAt_const y x).sub (hasDerivAt_id y)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma hasDerivAt_pow_fun {f : ℝ → ℝ} {f' y : ℝ} (hf : HasDerivAt f f' y) (n : ℕ) :
    HasDerivAt (fun u ↦ f u ^ n) ((n : ℝ) * f y ^ (n - 1) * f') y :=
  (hf.pow n).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma intervalIntegral_sub_pow_mul_pow (x : ℝ) (m n : ℕ) :
    (∫ y in (0 : ℝ)..x, (x - y) ^ m * y ^ n) =
      (Nat.factorial m * Nat.factorial n : ℝ) / (Nat.factorial (m + n + 1) : ℝ) *
        x ^ (m + n + 1) := by
  induction n generalizing m with
  | zero =>
    let F : ℝ → ℝ := fun y ↦ -(x - y) ^ (m + 1) / ((m : ℝ) + 1)
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hderiv : ∀ y : ℝ, HasDerivAt F ((x - y) ^ m * y ^ 0) y := fun y ↦
      ((hasDerivAt_pow_fun (hasDerivAt_const_sub x y) (m + 1)).neg.div_const
        ((m : ℝ) + 1)).congr_deriv (by simp only [Nat.add_sub_cancel]; push_cast; field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
      ((by fun_prop : Continuous fun y : ℝ ↦ (x - y) ^ m * y ^ 0).intervalIntegrable 0 x)]
    simp only [F, sub_self, sub_zero, zero_pow (Nat.succ_ne_zero m), neg_zero, zero_div, zero_sub,
      neg_div, neg_neg, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    have hm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  | succ k ih =>
    let F : ℝ → ℝ := fun y ↦ -((x - y) ^ (m + 1) / ((m : ℝ) + 1)) * y ^ (k + 1)
    let g₁ : ℝ → ℝ := fun y ↦ (x - y) ^ m * y ^ (k + 1)
    let g₂ : ℝ → ℝ := fun y ↦ (x - y) ^ (m + 1) * y ^ k
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hderiv : ∀ y : ℝ, HasDerivAt F (g₁ y - (((k : ℝ) + 1) / ((m : ℝ) + 1)) * g₂ y) y :=
      fun y ↦ by
        have hu : HasDerivAt (fun u ↦ -((x - u) ^ (m + 1) / ((m : ℝ) + 1))) ((x - y) ^ m) y :=
          (((hasDerivAt_pow_fun (hasDerivAt_const_sub x y) (m + 1)).div_const
            ((m : ℝ) + 1)).neg).congr_deriv
            (by simp only [Nat.add_sub_cancel]; push_cast; field_simp)
        refine (hu.mul (hasDerivAt_pow_fun (hasDerivAt_id y) (k + 1))).congr_deriv ?_
        simp only [g₁, g₂, id_eq, Nat.add_sub_cancel]; push_cast; field_simp; ring
    have hg₁ : IntervalIntegrable g₁ volume 0 x :=
      (by fun_prop : Continuous g₁).intervalIntegrable 0 x
    have hg₂ : IntervalIntegrable g₂ volume 0 x :=
      (by fun_prop : Continuous g₂).intervalIntegrable 0 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (fun y _ ↦ hderiv y) (hg₁.sub (hg₂.const_mul _))
    simp only [F, sub_self, zero_pow (Nat.succ_ne_zero m), zero_pow (Nat.succ_ne_zero k), zero_div,
      neg_zero, zero_mul, mul_zero, sub_zero] at hftc
    rw [intervalIntegral.integral_sub hg₁ (hg₂.const_mul _),
      intervalIntegral.integral_const_mul] at hftc
    change (∫ y in (0 : ℝ)..x, g₁ y) = _
    rw [sub_eq_zero.mp hftc, ih (m + 1), show m + 1 + k + 1 = m + (k + 1) + 1 by omega]
    simp only [Nat.factorial_succ m, Nat.factorial_succ k]; push_cast
    have hden : (Nat.factorial (m + (k + 1) + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp

private lemma setIntegral_sub_pow_mul_pow_Ioo {x : ℝ} (hx : 0 ≤ x) (m n : ℕ) :
    (∫ y in Ioo 0 x, (x - y) ^ m * y ^ n) =
      (Nat.factorial m * Nat.factorial n : ℝ) / (Nat.factorial (m + n + 1) : ℝ) *
        x ^ (m + n + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
    intervalIntegral_sub_pow_mul_pow]

private noncomputable def polyExp (d : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑ i ∈ Finset.range d, c i * x ^ i) * Real.exp (-x)

private lemma pow_mul_polyExp_eq (j d : ℕ) (c : ℕ → ℝ) :
    (fun x : ℝ ↦ x ^ j * polyExp d c x) =
      fun x ↦ ∑ i ∈ Finset.range d, c i * (x ^ (i + j) * Real.exp (-(1 * x))) := by
  ext x; simp only [polyExp, Finset.mul_sum, Finset.sum_mul, one_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring

private lemma integrableOn_pow_mul_polyExp_Ioi (j d : ℕ) (c : ℕ → ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ j * polyExp d c x) (Ioi 0) := by
  rw [pow_mul_polyExp_eq]; exact integrable_finsetSum _ fun i _ ↦
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (i + j) zero_lt_one).const_mul (c i)

private lemma setIntegral_pow_mul_polyExp_Ioi (j d : ℕ) (c : ℕ → ℝ) :
    (∫ x in Ioi (0 : ℝ), x ^ j * polyExp d c x) =
      ∑ i ∈ Finset.range d, c i * (Nat.factorial (i + j) : ℝ) := by
  rw [pow_mul_polyExp_eq, integral_finsetSum _ fun i _ ↦
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (i + j) zero_lt_one).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi (i + j) zero_lt_one, one_pow,
      div_one]

private lemma setIntegral_pow_mul_polyExp_Ioo {x : ℝ} (hx : 0 ≤ x) (a b d : ℕ) (c : ℕ → ℝ) :
    (∫ y in Ioo 0 x, (x - y) ^ a * y ^ b * polyExp d c (x - y) * polyExp d c y) =
      Real.exp (-x) * ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        c i * c j * ((Nat.factorial (i + a) * Nat.factorial (j + b) : ℝ) /
          (Nat.factorial (i + a + (j + b) + 1) : ℝ) * x ^ (i + a + (j + b) + 1)) := by
  have hfn : (fun y : ℝ ↦ (x - y) ^ a * y ^ b * polyExp d c (x - y) * polyExp d c y) =
      fun y ↦ Real.exp (-x) * ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        c i * c j * ((x - y) ^ (i + a) * y ^ (j + b)) := by
    ext y
    have hexp : Real.exp (-(x - y)) * Real.exp (-y) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul : (x - y) ^ a * y ^ b * polyExp d c (x - y) * polyExp d c y =
        (Real.exp (-(x - y)) * Real.exp (-y)) *
          ((∑ i ∈ Finset.range d, (x - y) ^ a * (c i * (x - y) ^ i)) *
            ∑ j ∈ Finset.range d, y ^ b * (c j * y ^ j)) := by
      simp only [polyExp, ← Finset.mul_sum]; ring
    rw [hmul, hexp, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, pow_add]; ring
  have hint : ∀ i j : ℕ,
      IntegrableOn (fun y : ℝ ↦ c i * c j * ((x - y) ^ (i + a) * y ^ (j + b))) (Ioo 0 x) :=
    fun i j ↦ (by fun_prop : Continuous fun y : ℝ ↦
      c i * c j * ((x - y) ^ (i + a) * y ^ (j + b))).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
  rw [hfn, integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hint i j]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_const_mul, setIntegral_sub_pow_mul_pow_Ioo hx (i + a) (j + b)]

private lemma smoluchowskiOp_congr_Ioi {K : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hfg : EqOn f g (Ioi 0)) :
    Coagulation.smoluchowskiOp K f x = Coagulation.smoluchowskiOp K g x := by
  simp only [Coagulation.smoluchowskiOp_apply, Coagulation.gainOp_apply, Coagulation.lossOp_apply,
    Coagulation.lossRate_apply]
  rw [setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by rw [hfg (sub_pos.mpr hy.2), hfg hy.1],
    setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by rw [hfg hy], hfg hx]

private lemma moment_congr_Ioi (j : ℕ) {f g : ℝ → ℝ} (hfg : EqOn f g (Ioi 0)) :
    moment j f = moment j g :=
  setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp only [hfg hx]

private abbrev vec4 (c₀ c₁ c₂ c₃ : ℝ) : ℕ → ℝ
  | 0 => c₀ | 1 => c₁ | 2 => c₂ | 3 => c₃ | _ => 0

private lemma smoluchowskiOp_constKernel_polyExp {x : ℝ} (hx : 0 ≤ x) (d : ℕ) (c : ℕ → ℝ) :
    Coagulation.smoluchowskiOp (Coagulation.constKernel 1) (polyExp d c) x =
      1 / 2 * (Real.exp (-x) * ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        c i * c j * ((Nat.factorial i * Nat.factorial j : ℝ) /
          (Nat.factorial (i + j + 1) : ℝ) * x ^ (i + j + 1))) -
        polyExp d c x * ∑ i ∈ Finset.range d, c i * (Nat.factorial i : ℝ) := by
  simp only [Coagulation.smoluchowskiOp_apply, Coagulation.gainOp_apply, Coagulation.lossOp_apply,
    Coagulation.lossRate_apply, Coagulation.constKernel_apply, one_mul]
  have hgain := setIntegral_pow_mul_polyExp_Ioo hx 0 0 d c
  have hloss := setIntegral_pow_mul_polyExp_Ioi 0 d c
  simp only [pow_zero, one_mul, add_zero] at hgain hloss; rw [hgain, hloss]

private lemma smoluchowskiOp_sumKernel_polyExp {x : ℝ} (hx : 0 ≤ x) (d : ℕ) (c : ℕ → ℝ) :
    Coagulation.smoluchowskiOp (Coagulation.sumKernel 1) (polyExp d c) x =
      1 / 2 * (x * (Real.exp (-x) * ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        c i * c j * ((Nat.factorial i * Nat.factorial j : ℝ) /
          (Nat.factorial (i + j + 1) : ℝ) * x ^ (i + j + 1)))) -
        polyExp d c x * (x * ∑ i ∈ Finset.range d, c i * (Nat.factorial i : ℝ) +
          ∑ i ∈ Finset.range d, c i * (Nat.factorial (i + 1) : ℝ)) := by
  simp only [Coagulation.smoluchowskiOp_apply, Coagulation.gainOp_apply, Coagulation.lossOp_apply,
    Coagulation.lossRate_apply, Coagulation.sumKernel_apply, Real.rpow_one]
  rw [show (fun y : ℝ ↦ (x - y + y) * polyExp d c (x - y) * polyExp d c y) =
      fun y ↦ x * ((x - y) ^ 0 * y ^ 0 * polyExp d c (x - y) * polyExp d c y) by ext y; ring,
    integral_const_mul, setIntegral_pow_mul_polyExp_Ioo hx 0 0 d c,
    show (fun y : ℝ ↦ (x + y) * polyExp d c y) =
      fun y ↦ x * (y ^ 0 * polyExp d c y) + y ^ 1 * polyExp d c y by ext y; ring,
    integral_add ((integrableOn_pow_mul_polyExp_Ioi 0 d c).const_mul x)
      (integrableOn_pow_mul_polyExp_Ioi 1 d c),
    integral_const_mul, setIntegral_pow_mul_polyExp_Ioi 0 d c,
    setIntegral_pow_mul_polyExp_Ioi 1 d c]
  simp only [add_zero]

private lemma smoluchowskiOp_prodKernel_polyExp {x : ℝ} (hx : 0 ≤ x) (d : ℕ) (c : ℕ → ℝ) :
    Coagulation.smoluchowskiOp prodKernel (polyExp d c) x =
      1 / 2 * (Real.exp (-x) * ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        c i * c j * ((Nat.factorial (i + 1) * Nat.factorial (j + 1) : ℝ) /
          (Nat.factorial (i + 1 + (j + 1) + 1) : ℝ) * x ^ (i + 1 + (j + 1) + 1))) -
        polyExp d c x * (x * ∑ i ∈ Finset.range d, c i * (Nat.factorial (i + 1) : ℝ)) := by
  simp only [Coagulation.smoluchowskiOp_apply, Coagulation.gainOp_apply, Coagulation.lossOp_apply,
    Coagulation.lossRate_apply, prodKernel_apply]
  rw [show (fun y : ℝ ↦ (x - y) * y * polyExp d c (x - y) * polyExp d c y) =
      fun y ↦ (x - y) ^ 1 * y ^ 1 * polyExp d c (x - y) * polyExp d c y by ext y; ring,
    setIntegral_pow_mul_polyExp_Ioo hx 1 1 d c,
    show (fun y : ℝ ↦ x * y * polyExp d c y) = fun y ↦ x * (y ^ 1 * polyExp d c y) by ext y; ring,
    integral_const_mul, setIntegral_pow_mul_polyExp_Ioi 1 d c]

private lemma volterraIntegral_pow_mul (k : ℕ) (C : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ElzakiTransform.volterraIntegral (fun s ↦ s ^ k * C) t = t ^ (k + 1) / ((k : ℝ) + 1) * C := by
  rw [ElzakiTransform.volterraIntegral_eq_intervalIntegral _ ht,
    intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

private lemma sceTerm_succ_succ_of_eqOn {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {m r : ℕ} {x t : ℝ}
    (hx : 0 < x) (ht : 0 ≤ t) (f₁ f₀ : ℝ → ℝ → ℝ) (a : ℕ → ℝ)
    (hf₁ : ∀ s, 0 ≤ s →
      EqOn (fun y ↦ ∑ i ∈ Finset.range (m + 2), sceTerm K u₀ i y s) (f₁ s) (Ioi 0))
    (hf₀ : ∀ s, 0 ≤ s →
      EqOn (fun y ↦ ∑ i ∈ Finset.range (m + 1), sceTerm K u₀ i y s) (f₀ s) (Ioi 0))
    (hQ : ∀ s, 0 ≤ s → Coagulation.smoluchowskiOp K (f₁ s) x -
      Coagulation.smoluchowskiOp K (f₀ s) x = ∑ k ∈ Finset.range r, a k * s ^ k) :
    sceTerm K u₀ (m + 2) x t = ∑ k ∈ Finset.range r, a k * (t ^ (k + 1) / ((k : ℝ) + 1)) := by
  rw [sceTerm_succ, ElzakiTransform.volterraIntegral_apply]
  have hcongr : EqOn (accelHePoly (fun w x' s ↦ Coagulation.smoluchowskiOp K (fun y ↦ w y s) x')
      (sceTerm K u₀) (m + 1) x) (fun s ↦ ∑ k ∈ Finset.range r, s ^ k * a k) (Ioc 0 t) :=
    fun s hs ↦ by
      rw [accelHePoly_succ_eq_sub]; simp only [Pi.sub_apply]
      rw [show (fun y ↦ (∑ i ∈ Finset.range (m + 2), sceTerm K u₀ i) y s) =
          fun y ↦ ∑ i ∈ Finset.range (m + 2), sceTerm K u₀ i y s by ext y; simp [Finset.sum_apply],
        show (fun y ↦ (∑ i ∈ Finset.range (m + 1), sceTerm K u₀ i) y s) =
          fun y ↦ ∑ i ∈ Finset.range (m + 1), sceTerm K u₀ i y s by ext y; simp [Finset.sum_apply],
        smoluchowskiOp_congr_Ioi hx (hf₁ s hs.1.le),
        smoluchowskiOp_congr_Ioi hx (hf₀ s hs.1.le), hQ s hs.1.le]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← ElzakiTransform.volterraIntegral_apply,
    ElzakiTransform.volterraIntegral_finset_sum _ fun k _ ↦
      (by fun_prop : Continuous fun s : ℝ ↦ s ^ k * a k).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [volterraIntegral_pow_mul k (a k) ht, mul_comm]

/-! ### 2. Constant-Kernel Smoluchowski Benchmark ($K(x, y) = 1$, $u_0(x) = \mathrm{e}^{-x}$) -/

/-- Exponential initial particle size density $u_0(x) = \mathrm{e}^{-x}$. -/
noncomputable def sceConstInit (x : ℝ) : ℝ := Real.exp (-x)

/-- Function-level unfolding of `sceConstInit`. -/
lemma sceConstInit_def : sceConstInit = fun x ↦ Real.exp (-x) := rfl

/-- Pointwise evaluation of `sceConstInit`. -/
@[simp, grind =] lemma sceConstInit_apply (x : ℝ) : sceConstInit x = Real.exp (-x) := rfl

/-- Exact number density $u(x, t) = \frac{4}{(2 + t)^2} \mathrm{e}^{-2 x / (2 + t)}$ for
constant-kernel Smoluchowski coagulation ($K \equiv 1$) with initial density $\mathrm{e}^{-x}$. -/
noncomputable def sceConstExact (x t : ℝ) : ℝ := 4 / (2 + t) ^ 2 * Real.exp (-2 * x / (2 + t))

/-- Function-level unfolding of `sceConstExact`. -/
lemma sceConstExact_def :
    sceConstExact = fun x t ↦ 4 / (2 + t) ^ 2 * Real.exp (-2 * x / (2 + t)) := rfl

/-- Pointwise evaluation of `sceConstExact`. -/
@[simp, grind =] lemma sceConstExact_apply (x t : ℝ) :
    sceConstExact x t = 4 / (2 + t) ^ 2 * Real.exp (-2 * x / (2 + t)) := rfl

/-- At $t = 0$, `sceConstExact` recovers the initial density `sceConstInit`. -/
theorem sceConstExact_zero (x : ℝ) : sceConstExact x 0 = sceConstInit x := by
  simp only [sceConstExact_apply, sceConstInit_apply]
  rw [show (4 : ℝ) / (2 + 0) ^ 2 = 1 by norm_num, show -2 * x / (2 + (0 : ℝ)) = -x by ring, one_mul]

/-- Strict positivity of `sceConstExact x t` for all $x \in \mathbb{R}$ and $t > -2$. -/
theorem sceConstExact_pos {x t : ℝ} (ht : -2 < t) : 0 < sceConstExact x t := by
  have h2t : 0 < 2 + t := by linarith
  rw [sceConstExact_apply]; positivity

private lemma moment_sceConstExact (j : ℕ) {t : ℝ} (ht : -2 < t) :
    moment j (fun x ↦ sceConstExact x t) =
      4 * (Nat.factorial j : ℝ) * (2 + t) ^ (j + 1) / ((2 + t) ^ 2 * 2 ^ (j + 1)) := by
  have h2t : 0 < 2 + t := by linarith
  have h2t_ne : 2 + t ≠ 0 := h2t.ne'
  have ha : 0 < 2 / (2 + t) := by positivity
  have hfn : (fun x : ℝ ↦ x ^ j * sceConstExact x t) =
      fun x ↦ 4 / (2 + t) ^ 2 * (x ^ j * Real.exp (-((2 / (2 + t)) * x))) := by
    ext x; simp only [sceConstExact_apply, show -2 * x / (2 + t) = -((2 / (2 + t)) * x) by ring]
    ring
  rw [moment_apply, hfn, integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi j ha, div_pow]
  field_simp

/-- Exact zeroth moment $\mu_0(t) = \frac{2}{2 + t}$ of `sceConstExact` for $t > -2$. -/
theorem moment_zero_sceConstExact {t : ℝ} (ht : -2 < t) :
    moment 0 (fun x ↦ sceConstExact x t) = 2 / (2 + t) := by
  have h2t : 2 + t ≠ 0 := by linarith
  rw [moment_sceConstExact 0 ht, Nat.factorial_zero, Nat.cast_one]; field_simp; ring

/-- Exact first moment (mass conservation) $\mu_1(t) = 1$ of `sceConstExact` for $t > -2$. -/
theorem moment_one_sceConstExact {t : ℝ} (ht : -2 < t) :
    moment 1 (fun x ↦ sceConstExact x t) = 1 := by
  have h2t : 2 + t ≠ 0 := by linarith
  rw [moment_sceConstExact 1 ht, Nat.factorial_one, Nat.cast_one]; field_simp; ring

/-- Exact second moment $\mu_2(t) = 2 + t$ of `sceConstExact` for $t > -2$. -/
theorem moment_two_sceConstExact {t : ℝ} (ht : -2 < t) :
    moment 2 (fun x ↦ sceConstExact x t) = 2 + t := by
  have h2t : 2 + t ≠ 0 := by linarith
  rw [moment_sceConstExact 2 ht, show (Nat.factorial 2 : ℝ) = 2 by norm_num]; field_simp; ring

/-- `sceConstExact` satisfies the constant-kernel Smoluchowski coagulation equation pointwise for
all $x > 0$ and $t > -2$ (`HasDerivAt` form). -/
theorem hasDerivAt_sceConstExact_eq_smoluchowskiOp {x t : ℝ} (hx : 0 < x) (ht : -2 < t) :
    HasDerivAt (sceConstExact x)
      (Coagulation.smoluchowskiOp (Coagulation.constKernel 1) (fun y ↦ sceConstExact y t) x) t := by
  have h2t : 0 < 2 + t := by linarith
  have h2t_ne : 2 + t ≠ 0 := h2t.ne'
  have hgain : Coagulation.gainOp (Coagulation.constKernel 1) (fun y ↦ sceConstExact y t) x =
      8 * x / (2 + t) ^ 4 * Real.exp (-2 * x / (2 + t)) := by
    rw [Coagulation.gainOp_apply]
    have hfn : (fun y : ℝ ↦ Coagulation.constKernel 1 (x - y) y *
          sceConstExact (x - y) t * sceConstExact y t) =
        fun _ ↦ 16 / (2 + t) ^ 4 * Real.exp (-2 * x / (2 + t)) := by
      ext y; simp only [Coagulation.constKernel_apply, sceConstExact_apply, one_mul]
      have hexp : Real.exp (-2 * (x - y) / (2 + t)) * Real.exp (-2 * y / (2 + t)) =
          Real.exp (-2 * x / (2 + t)) := by rw [← Real.exp_add]; congr 1; ring
      rw [show 4 / (2 + t) ^ 2 * Real.exp (-2 * (x - y) / (2 + t)) *
          (4 / (2 + t) ^ 2 * Real.exp (-2 * y / (2 + t))) = (4 / (2 + t) ^ 2) * (4 / (2 + t) ^ 2) *
          (Real.exp (-2 * (x - y) / (2 + t)) * Real.exp (-2 * y / (2 + t))) by ring, hexp]
      field_simp; ring
    rw [hfn, setIntegral_const, Real.volume_real_Ioo_of_le hx.le, sub_zero, smul_eq_mul]; ring
  have hloss : Coagulation.lossOp (Coagulation.constKernel 1) (fun y ↦ sceConstExact y t) x =
      8 / (2 + t) ^ 3 * Real.exp (-2 * x / (2 + t)) := by
    have hrate : Coagulation.lossRate (Coagulation.constKernel 1) (fun y ↦ sceConstExact y t) x =
        2 / (2 + t) := by
      simpa [Coagulation.lossRate_apply, moment_zero_eq] using moment_zero_sceConstExact ht
    rw [Coagulation.lossOp_apply, hrate, sceConstExact_apply]; field_simp; ring
  have h2s : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 t :=
    (((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id t)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hsq : HasDerivAt (fun s : ℝ ↦ (2 + s) ^ 2) (2 * (2 + t)) t :=
    (hasDerivAt_pow_fun h2s 2).congr_deriv (by push_cast; ring)
  have hpref : HasDerivAt (fun s : ℝ ↦ 4 / (2 + s) ^ 2) (-8 / (2 + t) ^ 3) t :=
    ((((hsq.inv (pow_ne_zero 2 h2t_ne)).const_mul (4 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ div_eq_mul_inv 4 ((2 + s) ^ 2)))).congr_deriv
      (by field_simp; ring)
  have hexp_arg : HasDerivAt (fun s : ℝ ↦ -2 * x / (2 + s)) (2 * x / (2 + t) ^ 2) t :=
    ((((h2s.inv h2t_ne).const_mul (-2 * x)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ div_eq_mul_inv (-2 * x) (2 + s)))).congr_deriv (by field_simp)
  refine ((hpref.mul hexp_arg.exp).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [Coagulation.smoluchowskiOp_apply, hgain, hloss]; field_simp; ring

/-- `deriv` form of the constant-kernel Smoluchowski PDE for `sceConstExact` on $x > 0$,
$t > -2$. -/
theorem deriv_sceConstExact_eq_smoluchowskiOp {x t : ℝ} (hx : 0 < x) (ht : -2 < t) :
    deriv (sceConstExact x) t =
      Coagulation.smoluchowskiOp (Coagulation.constKernel 1) (fun y ↦ sceConstExact y t) x :=
  (hasDerivAt_sceConstExact_eq_smoluchowskiOp hx ht).deriv

/-- Zeroth AHPETM component $v_0(x, t) = \mathrm{e}^{-x}$ for constant-kernel coagulation. -/
theorem sceTerm_constKernel_zero (x t : ℝ) :
    sceTerm (Coagulation.constKernel 1) sceConstInit 0 x t = Real.exp (-x) := by simp

/-- First AHPETM component $v_1(x, t) = \frac{1}{2} t \mathrm{e}^{-x} (x - 2)$ for constant-kernel
coagulation on $x > 0$, $t \ge 0$. -/
theorem sceTerm_constKernel_one {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    sceTerm (Coagulation.constKernel 1) sceConstInit 1 x t =
      (1 / 2) * t * Real.exp (-x) * (x - 2) := by
  have hu₀ : sceConstInit = polyExp 1 (vec4 1 0 0 0) := by ext y; simp [polyExp, vec4]
  rw [sceTerm_one_of_nonneg _ _ _ ht, hu₀, smoluchowskiOp_constKernel_polyExp hx.le]
  simp only [polyExp, vec4, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast; ring

/-- Second AHPETM component $v_2(x, t)$ for constant-kernel coagulation on $x > 0$, $t \ge 0$. -/
theorem sceTerm_constKernel_two {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    sceTerm (Coagulation.constKernel 1) sceConstInit 2 x t =
      t ^ 3 * (x ^ 3 / 144 - x ^ 2 / 12 + x / 4 - 1 / 6) * Real.exp (-x) +
        t ^ 2 * (x ^ 2 / 8 - 3 * x / 4 + 3 / 4) * Real.exp (-x) := by
  rw [sceTerm_succ_succ_of_eqOn hx ht (fun s ↦ polyExp 2 (vec4 (1 - s) (s / 2) 0 0))
    (fun _ ↦ polyExp 1 (vec4 1 0 0 0)) (r := 3)
    (fun k ↦ match k with
      | 1 => Real.exp (-x) * (x ^ 2 / 4 - 3 * x / 2 + 3 / 2)
      | 2 => Real.exp (-x) * (x ^ 3 / 48 - x ^ 2 / 4 + 3 * x / 4 - 1 / 2) | _ => 0)
    (fun s hs y hy ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sceTerm_constKernel_zero,
        sceTerm_constKernel_one hy hs, polyExp, vec4]; ring)
    (fun _ _ y _ ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sceTerm_constKernel_zero,
        polyExp, vec4]; ring)
    (fun s _ ↦ by
      rw [smoluchowskiOp_constKernel_polyExp hx.le, smoluchowskiOp_constKernel_polyExp hx.le]
      simp only [polyExp, vec4, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast; ring)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

/-- Third AHPETM component $v_3(x, t)$ for constant-kernel coagulation on $x > 0$, $t \ge 0$. -/
theorem sceTerm_constKernel_three {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    sceTerm (Coagulation.constKernel 1) sceConstInit 3 x t =
      (1 / 40642560) * t ^ 3 * Real.exp (-x) *
        (t ^ 4 * x ^ 7 + 14 * t ^ 3 * (7 - 4 * t) * x ^ 6 +
          588 * (t - 2) * t ^ 2 * (2 * t - 3) * x ^ 5 -
          2940 * t * (t * (t * (4 * t - 21) + 36) - 24) * x ^ 4 +
          11760 * (5 * (t - 4) * t * ((t - 3) * t + 6) + 48) * x ^ 3 -
          35280 * (t * (t * (t * (4 * t - 35) + 120) - 240) + 192) * x ^ 2 +
          70560 * (t * (t * (t * (2 * t - 21) + 90) - 240) + 288) * x -
          10080 * (t * (t * (t * (4 * t - 49) + 252) - 840) + 1344)) := by
  rw [sceTerm_succ_succ_of_eqOn hx ht
    (fun s ↦ polyExp 4 (vec4 (1 - s + 3 / 4 * s ^ 2 - 1 / 6 * s ^ 3)
      (s / 2 - 3 / 4 * s ^ 2 + 1 / 4 * s ^ 3) (1 / 8 * s ^ 2 - 1 / 12 * s ^ 3) (1 / 144 * s ^ 3)))
    (fun s ↦ polyExp 2 (vec4 (1 - s) (s / 2) 0 0)) (r := 7)
    (fun k ↦ match k with
      | 2 => Real.exp (-x) * (x ^ 3 / 24 - x ^ 2 / 2 + 3 * x / 2 - 1)
      | 3 => Real.exp (-x) * (x ^ 4 / 144 - 5 * x ^ 3 / 36 + 5 * x ^ 2 / 6 - 5 * x / 3 + 5 / 6)
      | 4 => Real.exp (-x) * (x ^ 5 / 2304 - 5 * x ^ 4 / 384 + 25 * x ^ 3 / 192 -
          25 * x ^ 2 / 48 + 25 * x / 32 - 5 / 16)
      | 5 => Real.exp (-x) * (x ^ 6 / 69120 - 7 * x ^ 5 / 11520 + 7 * x ^ 4 / 768 -
          35 * x ^ 3 / 576 + 35 * x ^ 2 / 192 - 7 * x / 32 + 7 / 96)
      | 6 => Real.exp (-x) * (x ^ 7 / 5806080 - x ^ 6 / 103680 + 7 * x ^ 5 / 34560 -
          7 * x ^ 4 / 3456 + 35 * x ^ 3 / 3456 - 7 * x ^ 2 / 288 + 7 * x / 288 - 1 / 144)
      | _ => 0)
    (fun s hs y hy ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
        sceTerm_constKernel_zero, sceTerm_constKernel_one hy hs, sceTerm_constKernel_two hy hs,
        polyExp, vec4]; ring)
    (fun s hs y hy ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sceTerm_constKernel_zero,
        sceTerm_constKernel_one hy hs, polyExp, vec4]; ring)
    (fun s _ ↦ by
      rw [smoluchowskiOp_constKernel_polyExp hx.le, smoluchowskiOp_constKernel_polyExp hx.le]
      simp only [polyExp, vec4, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast; ring)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

/-- Exact mass conservation $\mu_1(\Psi_3^{\mathrm{CE}}(\cdot, t)) = 1$ for the four-term
constant-kernel AHPETM truncation on $t \ge 0$. -/
theorem moment_one_psiCE_constKernel_three {t : ℝ} (ht : 0 ≤ t) :
    moment 1 (fun x ↦ psiCE (Coagulation.constKernel 1) sceConstInit 3 x t) = 1 := by
  let c : ℕ → ℝ := fun i ↦ match i with
    | 0 => 1 - t + 3 / 4 * t ^ 2 - (1 / 6 + 10080 * 1344 / 40642560) * t ^ 3 +
        10080 * (840 * t ^ 4 - 252 * t ^ 5 + 49 * t ^ 6 - 4 * t ^ 7) / 40642560
    | 1 => t / 2 - 3 / 4 * t ^ 2 + (1 / 4 + 70560 * 288 / 40642560) * t ^ 3 -
        70560 * (240 * t ^ 4 - 90 * t ^ 5 + 21 * t ^ 6 - 2 * t ^ 7) / 40642560
    | 2 => 1 / 8 * t ^ 2 - (1 / 12 + 35280 * 192 / 40642560) * t ^ 3 +
        35280 * (240 * t ^ 4 - 120 * t ^ 5 + 35 * t ^ 6 - 4 * t ^ 7) / 40642560
    | 3 => (1 / 144 + 11760 * 48 / 40642560) * t ^ 3 -
        11760 * (120 * t ^ 4 - 90 * t ^ 5 + 35 * t ^ 6 - 5 * t ^ 7) / 40642560
    | 4 => 2940 * (24 * t ^ 4 - 36 * t ^ 5 + 21 * t ^ 6 - 4 * t ^ 7) / 40642560
    | 5 => 588 * (6 * t ^ 5 - 7 * t ^ 6 + 2 * t ^ 7) / 40642560
    | 6 => 14 * (7 * t ^ 6 - 4 * t ^ 7) / 40642560 | 7 => t ^ 7 / 40642560 | _ => 0
  have hcongr : EqOn (fun x ↦ psiCE (Coagulation.constKernel 1) sceConstInit 3 x t)
      (polyExp 8 c) (Ioi 0) := fun x hx ↦ by
    simp only [psiCE_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      sceTerm_constKernel_zero, sceTerm_constKernel_one hx ht, sceTerm_constKernel_two hx ht,
      sceTerm_constKernel_three hx ht, polyExp, c]; ring
  rw [moment_congr_Ioi 1 hcongr, moment_apply, setIntegral_pow_mul_polyExp_Ioi]
  simp only [c, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring

/-! ### 3. Additive-Kernel Smoluchowski Benchmark ($K(x, y) = x + y$, $u_0(x) = \mathrm{e}^{-x}$) -/

/-- Exact number density for additive-kernel Smoluchowski coagulation ($K(x, y) = x + y$) with
initial density $\mathrm{e}^{-x}$. -/
noncomputable def sceSumExact (x t : ℝ) : ℝ :=
  Real.exp ((Real.exp (-t) - 2) * x - t) *
    Real.besselI 1 (2 * Real.sqrt (1 - Real.exp (-t)) * x) / (Real.sqrt (1 - Real.exp (-t)) * x)

/-- Function-level unfolding of `sceSumExact`. -/
lemma sceSumExact_def :
    sceSumExact = fun x t ↦ Real.exp ((Real.exp (-t) - 2) * x - t) *
      Real.besselI 1 (2 * Real.sqrt (1 - Real.exp (-t)) * x) /
      (Real.sqrt (1 - Real.exp (-t)) * x) := rfl

/-- Pointwise evaluation of `sceSumExact`. -/
@[simp, grind =] lemma sceSumExact_apply (x t : ℝ) :
    sceSumExact x t = Real.exp ((Real.exp (-t) - 2) * x - t) *
      Real.besselI 1 (2 * Real.sqrt (1 - Real.exp (-t)) * x) /
      (Real.sqrt (1 - Real.exp (-t)) * x) := rfl

/-- Strict positivity of `sceSumExact x t` on $x > 0$, $t > 0$. -/
theorem sceSumExact_pos {x t : ℝ} (hx : 0 < x) (ht : 0 < t) : 0 < sceSumExact x t := by
  have hsq : 0 < Real.sqrt (1 - Real.exp (-t)) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hb : 0 < Real.besselI 1 (2 * Real.sqrt (1 - Real.exp (-t)) * x) :=
    Real.besselI_pos (by norm_num) (by positivity)
  rw [sceSumExact_apply]; positivity

/-- Radical-free power-series expansion of `sceSumExact x t` for $x > 0$ and $t > 0$. -/
theorem hasSum_sceSumExact {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    HasSum (fun j : ℕ ↦
      Real.exp ((Real.exp (-t) - 2) * x - t) * (1 - Real.exp (-t)) ^ j * x ^ (2 * j) /
        ((Nat.factorial j : ℝ) * (Nat.factorial (j + 1) : ℝ))) (sceSumExact x t) := by
  have h1 : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let r : ℝ := Real.sqrt (1 - Real.exp (-t)) * x
  have hr_ne : r ≠ 0 := (mul_pos (Real.sqrt_pos.mpr h1) hx).ne'
  have hb := (Real.hasSum_besselI_natCast 1 (2 * r)).mul_left
    (Real.exp ((Real.exp (-t) - 2) * x - t) / r)
  simp only [Nat.cast_one] at hb
  have hrhs : Real.exp ((Real.exp (-t) - 2) * x - t) / r * Real.besselI 1 (2 * r) =
      sceSumExact x t := by
    dsimp only [r]; rw [sceSumExact_apply, mul_div_right_comm]; congr 2; ring
  rw [hrhs] at hb; refine hb.congr_fun fun j ↦ ?_
  rw [show 2 * r / 2 = r by ring, show r ^ (2 * j + 1) = (1 - Real.exp (-t)) ^ j * x ^ (2 * j) * r
    by rw [pow_succ, pow_mul, mul_pow (Real.sqrt (1 - Real.exp (-t))) x, Real.sq_sqrt h1.le,
      mul_pow, ← pow_mul]]
  field_simp

/-- Right-hand initial-value limit $\lim_{t \to 0^+} u(x, t) = \mathrm{e}^{-x}$ of `sceSumExact`. -/
theorem tendsto_sceSumExact_nhdsGT_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (sceSumExact x) (𝓝[>] 0) (𝓝 (Real.exp (-x))) := by
  let z : ℝ → ℝ := fun t ↦ 2 * Real.sqrt (1 - Real.exp (-t)) * x
  have hz_cont : Tendsto z (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h := (by fun_prop : Continuous z).tendsto 0
    rwa [show z 0 = 0 by simp [z]] at h
  have hz_pos : ∀ t : ℝ, 0 < t → 0 < z t := fun t ht ↦ by
    have hsq : 0 < Real.sqrt (1 - Real.exp (-t)) :=
      Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    dsimp only [z]; positivity
  have hz_gt : Tendsto z (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hz_cont.mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall hz_pos⟩
  have hbessel : Tendsto (fun t ↦ (z t / 2) ^ (-1 : ℝ) * Real.besselI 1 (z t)) (𝓝[>] 0) (𝓝 1) := by
    have hlim := (Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero 1).comp hz_gt
    rwa [show (Real.Gamma (1 + 1))⁻¹ = (1 : ℝ) by norm_num [Real.Gamma_two]] at hlim
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((Real.exp (-t) - 2) * x - t))
      (𝓝[>] 0) (𝓝 (Real.exp (-x))) := by
    have h := ((by fun_prop : Continuous fun t : ℝ ↦
      Real.exp ((Real.exp (-t) - 2) * x - t)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [show Real.exp ((Real.exp (-(0 : ℝ)) - 2) * x - 0) = Real.exp (-x) by
      congr 1; norm_num] at h
  have hmul := hexp.mul hbessel; rw [mul_one] at hmul
  refine hmul.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  have hr : 0 < Real.sqrt (1 - Real.exp (-t)) * x :=
    mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))) hx
  change Real.exp ((Real.exp (-t) - 2) * x - t) *
    ((z t / 2) ^ (-1 : ℝ) * Real.besselI 1 (z t)) = sceSumExact x t
  rw [show z t / 2 = Real.sqrt (1 - Real.exp (-t)) * x by dsimp only [z]; ring,
    Real.rpow_neg_one, sceSumExact_apply]
  dsimp only [z]; field_simp

/-- Zeroth AHPETM component $v_0(x, t) = \mathrm{e}^{-x}$ for additive-kernel coagulation. -/
theorem sceTerm_sumKernel_zero (x t : ℝ) :
    sceTerm (Coagulation.sumKernel 1) sceConstInit 0 x t = Real.exp (-x) := by simp

/-- First AHPETM component $v_1(x, t) = \frac{1}{2} t \mathrm{e}^{-x} (x^2 - 2 x - 2)$ for
additive-kernel coagulation on $x > 0$, $t \ge 0$. -/
theorem sceTerm_sumKernel_one {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    sceTerm (Coagulation.sumKernel 1) sceConstInit 1 x t =
      (1 / 2) * t * Real.exp (-x) * (x ^ 2 - 2 * x - 2) := by
  have hu₀ : sceConstInit = polyExp 1 (vec4 1 0 0 0) := by ext y; simp [polyExp, vec4]
  rw [sceTerm_one_of_nonneg _ _ _ ht, hu₀, smoluchowskiOp_sumKernel_polyExp hx.le]
  simp only [polyExp, vec4, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast; ring

/-- Second AHPETM component $v_2(x, t)$ for additive-kernel coagulation on $x > 0$, $t \ge 0$. -/
theorem sceTerm_sumKernel_two {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    sceTerm (Coagulation.sumKernel 1) sceConstInit 2 x t =
      (1 / 720) * t ^ 2 * Real.exp (-x) *
        (t * x * (x ^ 5 - 10 * x ^ 4 - 20 * x ^ 3 + 240 * x ^ 2 - 120 * x - 240) +
          60 * x ^ 4 - 360 * x ^ 3 - 180 * x ^ 2 + 1080 * x + 360) := by
  rw [sceTerm_succ_succ_of_eqOn hx ht (fun s ↦ polyExp 3 (vec4 (1 - s) (-s) (s / 2) 0))
    (fun _ ↦ polyExp 1 (vec4 1 0 0 0)) (r := 3)
    (fun k ↦ match k with
      | 1 => Real.exp (-x) * (x ^ 4 / 6 - x ^ 3 - x ^ 2 / 2 + 3 * x + 1)
      | 2 => Real.exp (-x) * (x ^ 6 / 240 - x ^ 5 / 24 - x ^ 4 / 12 + x ^ 3 - x ^ 2 / 2 - x)
      | _ => 0)
    (fun s hs y hy ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sceTerm_sumKernel_zero,
        sceTerm_sumKernel_one hy hs, polyExp, vec4]; ring)
    (fun _ _ y _ ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sceTerm_sumKernel_zero,
        polyExp, vec4]; ring)
    (fun s _ ↦ by
      rw [smoluchowskiOp_sumKernel_polyExp hx.le, smoluchowskiOp_sumKernel_polyExp hx.le]
      simp only [polyExp, vec4, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast; ring)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

/-- Exact mass conservation $\mu_1(\Psi_2^{\mathrm{CE}}(\cdot, t)) = 1$ for the three-term
additive-kernel AHPETM truncation on $t \ge 0$. -/
theorem moment_one_psiCE_sumKernel_two {t : ℝ} (ht : 0 ≤ t) :
    moment 1 (fun x ↦ psiCE (Coagulation.sumKernel 1) sceConstInit 2 x t) = 1 := by
  have hcongr : EqOn (fun x ↦ psiCE (Coagulation.sumKernel 1) sceConstInit 2 x t)
      (polyExp 7 (fun i ↦ match i with
        | 0 => 1 - t + 1 / 2 * t ^ 2 | 1 => -t + 3 / 2 * t ^ 2 - 1 / 3 * t ^ 3
        | 2 => 1 / 2 * t - 1 / 4 * t ^ 2 - 1 / 6 * t ^ 3 | 3 => -1 / 2 * t ^ 2 + 1 / 3 * t ^ 3
        | 4 => 1 / 12 * t ^ 2 - 1 / 36 * t ^ 3 | 5 => -1 / 72 * t ^ 3
        | 6 => 1 / 720 * t ^ 3 | _ => 0)) (Ioi 0) := fun x hx ↦ by
    simp only [psiCE_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      sceTerm_sumKernel_zero, sceTerm_sumKernel_one hx ht, sceTerm_sumKernel_two hx ht, polyExp]
    ring
  rw [moment_congr_Ioi 1 hcongr, moment_apply, setIntegral_pow_mul_polyExp_Ioi]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring

/-! ### 4. Multiplicative-Kernel Benchmark ($K(x, y) = x y$, $u_0(x) = \mathrm{e}^{-x}$) -/

/-- $k$-th series term $\frac{t^k x^{3 k} \mathrm{e}^{-(t + 1) x}}{(k + 1)!\,\Gamma(2 k + 2)}$ of
the exact number density for multiplicative-kernel Smoluchowski coagulation ($K(x, y) = x y$). -/
noncomputable def sceProdExactTerm (x t : ℝ) (k : ℕ) : ℝ :=
  t ^ k * x ^ (3 * k) * Real.exp (-(t + 1) * x) /
    ((Nat.factorial (k + 1) : ℝ) * Real.Gamma (2 * (k : ℝ) + 2))

/-- Function-level unfolding of `sceProdExactTerm`. -/
lemma sceProdExactTerm_def :
    sceProdExactTerm = fun x t k ↦ t ^ k * x ^ (3 * k) * Real.exp (-(t + 1) * x) /
      ((Nat.factorial (k + 1) : ℝ) * Real.Gamma (2 * (k : ℝ) + 2)) := rfl

/-- Pointwise evaluation of `sceProdExactTerm`. -/
@[simp, grind =] lemma sceProdExactTerm_apply (x t : ℝ) (k : ℕ) :
    sceProdExactTerm x t k = t ^ k * x ^ (3 * k) * Real.exp (-(t + 1) * x) /
      ((Nat.factorial (k + 1) : ℝ) * Real.Gamma (2 * (k : ℝ) + 2)) := rfl

/-- Series number density $u(x, t) = \sum_{k=0}^\infty
\frac{t^k x^{3 k} \mathrm{e}^{-(t + 1) x}}{(k + 1)!\,\Gamma(2 k + 2)}$ for multiplicative-kernel
Smoluchowski coagulation ($K(x, y) = x y$) with initial density $\mathrm{e}^{-x}$. -/
noncomputable def sceProdExact (x t : ℝ) : ℝ := ∑' k : ℕ, sceProdExactTerm x t k

/-- Function-level unfolding of `sceProdExact`. -/
lemma sceProdExact_def : sceProdExact = fun x t ↦ ∑' k : ℕ, sceProdExactTerm x t k := rfl

/-- Pointwise evaluation of `sceProdExact`. -/
@[simp, grind =] lemma sceProdExact_apply (x t : ℝ) :
    sceProdExact x t = ∑' k : ℕ, sceProdExactTerm x t k := rfl

/-- Absolute summability of `sceProdExactTerm x t` for all $x, t \in \mathbb{R}$. -/
theorem summable_sceProdExactTerm (x t : ℝ) : Summable (sceProdExactTerm x t) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (|t| * |x| ^ 3)).mul_left (Real.exp (-(t + 1) * x)))
    fun k ↦ ?_
  rw [sceProdExactTerm_apply, Real.norm_eq_abs, abs_div]
  have hgamma : Real.Gamma (2 * (k : ℝ) + 2) = (Nat.factorial (2 * k + 1) : ℝ) := by
    rw [show 2 * (k : ℝ) + 2 = ((2 * k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hfac_ge : (Nat.factorial k : ℝ) ≤
      (Nat.factorial (k + 1) : ℝ) * Real.Gamma (2 * (k : ℝ) + 2) := by
    rw [hgamma]; exact_mod_cast le_trans (Nat.factorial_le (Nat.le_succ k))
      (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  have hfk_pos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) * Real.Gamma (2 * (k : ℝ) + 2) :=
    lt_of_lt_of_le hfk_pos hfac_ge
  have hpow_nn : 0 ≤ (|t| * |x| ^ 3) ^ k :=
    pow_nonneg (mul_nonneg (abs_nonneg t) (pow_nonneg (abs_nonneg x) 3)) k
  rw [abs_of_pos hden_pos, abs_mul, abs_mul, abs_pow, abs_pow, pow_mul,
    abs_of_pos (Real.exp_pos _), ← mul_pow, mul_comm (_ ^ k), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hpow_nn hfk_pos hfac_ge)
    (Real.exp_nonneg _)

/-- At $t = 0$, `sceProdExact` recovers $\mathrm{e}^{-x}$. -/
theorem sceProdExact_zero (x : ℝ) : sceProdExact x 0 = Real.exp (-x) := by
  rw [sceProdExact_apply, tsum_eq_single 0]
  · simp only [sceProdExactTerm_apply, pow_zero, mul_zero, one_mul, zero_add, Nat.factorial_one,
      Nat.cast_one, Nat.cast_zero, Real.Gamma_two, div_one]; congr 1; ring
  · intro k hk; simp [sceProdExactTerm_apply, zero_pow hk]

/-- Strict positivity of `sceProdExact x t` for $x > 0$ and $t \ge 0$. -/
theorem sceProdExact_pos {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) : 0 < sceProdExact x t := by
  rw [sceProdExact_apply]
  refine (summable_sceProdExactTerm x t).tsum_pos (fun k ↦ ?_) 0 ?_
  · rw [sceProdExactTerm_apply]
    have hf : (0 : ℝ) < Nat.factorial (k + 1) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hg : 0 < Real.Gamma (2 * (k : ℝ) + 2) := Real.Gamma_pos_of_pos (by positivity)
    have hxpow : 0 < x ^ (3 * k) := pow_pos hx (3 * k)
    positivity
  · simp only [sceProdExactTerm_apply, pow_zero, mul_zero, one_mul, zero_add, Nat.factorial_one,
      Nat.cast_one, Nat.cast_zero, Real.Gamma_two, div_one]; exact Real.exp_pos _

/-- Zeroth AHPETM component $v_0(x, t) = \mathrm{e}^{-x}$ for multiplicative-kernel coagulation. -/
theorem sceTerm_prodKernel_zero (x t : ℝ) :
    sceTerm prodKernel sceConstInit 0 x t = Real.exp (-x) := by simp

/-- First AHPETM component $v_1(x, t) = \frac{1}{12} t \mathrm{e}^{-x} x (x^2 - 12)$ for
multiplicative-kernel coagulation on $x > 0$, $t \ge 0$. -/
theorem sceTerm_prodKernel_one {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    sceTerm prodKernel sceConstInit 1 x t =
      (1 / 12) * t * Real.exp (-x) * x * (x ^ 2 - 12) := by
  have hu₀ : sceConstInit = polyExp 1 (vec4 1 0 0 0) := by ext y; simp [polyExp, vec4]
  rw [sceTerm_one_of_nonneg _ _ _ ht, hu₀, smoluchowskiOp_prodKernel_polyExp hx.le]
  simp only [polyExp, vec4, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast; ring

/-- Second AHPETM component $v_2(x, t)$ for multiplicative-kernel coagulation on $x > 0$,
$t \ge 0$. -/
theorem sceTerm_prodKernel_two {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    sceTerm prodKernel sceConstInit 2 x t =
      (1 / 544320) * (t ^ 2 * Real.exp (-x) * x ^ 2 *
        (t * x ^ 7 - 144 * t * x ^ 5 + 3024 * t * x ^ 3 +
          756 * x ^ 4 - 45360 * x ^ 2 + 272160)) := by
  rw [sceTerm_succ_succ_of_eqOn hx ht (fun s ↦ polyExp 4 (vec4 1 (-s) 0 (s / 12)))
    (fun _ ↦ polyExp 1 (vec4 1 0 0 0)) (r := 3)
    (fun k ↦ match k with
      | 1 => Real.exp (-x) * (x ^ 6 / 360 - x ^ 4 / 6 + x ^ 2)
      | 2 => Real.exp (-x) * (x ^ 9 / 181440 - x ^ 7 / 1260 + x ^ 5 / 60) | _ => 0)
    (fun s hs y hy ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sceTerm_prodKernel_zero,
        sceTerm_prodKernel_one hy hs, polyExp, vec4]; ring)
    (fun _ _ y _ ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sceTerm_prodKernel_zero,
        polyExp, vec4]; ring)
    (fun s _ ↦ by
      rw [smoluchowskiOp_prodKernel_polyExp hx.le, smoluchowskiOp_prodKernel_polyExp hx.le]
      simp only [polyExp, vec4, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast; ring)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

/-- Exact mass conservation $\mu_1(\Psi_2^{\mathrm{CE}}(\cdot, t)) = 1$ for the three-term
multiplicative-kernel AHPETM truncation on $t \ge 0$. -/
theorem moment_one_psiCE_prodKernel_two {t : ℝ} (ht : 0 ≤ t) :
    moment 1 (fun x ↦ psiCE prodKernel sceConstInit 2 x t) = 1 := by
  have hcongr : EqOn (fun x ↦ psiCE prodKernel sceConstInit 2 x t)
      (polyExp 10 (fun i ↦ match i with
        | 0 => 1 | 1 => -t | 2 => 1 / 2 * t ^ 2 | 3 => 1 / 12 * t | 4 => -1 / 12 * t ^ 2
        | 5 => 1 / 180 * t ^ 3 | 6 => 1 / 720 * t ^ 2 | 7 => -1 / 3780 * t ^ 3
        | 9 => 1 / 544320 * t ^ 3 | _ => 0)) (Ioi 0) := fun x hx ↦ by
    simp only [psiCE_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      sceTerm_prodKernel_zero, sceTerm_prodKernel_one hx ht, sceTerm_prodKernel_two hx ht, polyExp]
    ring
  rw [moment_congr_Ioi 1 hcongr, moment_apply, setIntegral_pow_mul_polyExp_Ioi]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring

end Papers.arxiv_2301_03215
