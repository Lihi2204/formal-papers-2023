module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Differential and linear integral operators representing polynomial
   covariance commutation relations in $C^\infty$", arXiv:2307.08028,
   https://arxiv.org/abs/2307.08028. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth functions on compact intervals and integral-differential operators

This module constructs the algebra `SmoothIcc α β` representing $C^\infty[\alpha, \beta]$, the
zero-boundary submodule `zeroBoundarySubmodule α β` representing $D_{[\alpha, \beta]}$, and the
algebra `SmoothIccSq α β` representing bivariate smooth kernels $C^\infty([\alpha, \beta]^2)$,
together with differentiation, weighted differentiation, partial differentiation, kernel integral
operators, iterated kernels, and polynomial operator action.

## Main declarations

* `Papers.arxiv_2307_08028.SmoothIcc`: smooth real-valued functions on `Set.Icc α β`, equipped
  with `CommRing`, `Algebra ℝ`, zero-extension `SmoothIcc.extend`, `SmoothIcc.deriv`, and
  `SmoothIcc.derivOp`.
* `Papers.arxiv_2307_08028.zeroBoundarySubmodule`: the submodule $D_{[\alpha, \beta]}$ of
  functions vanishing at both endpoints $\alpha$ and $\beta$.
* `Papers.arxiv_2307_08028.mulDiffOp`: the weighted differentiation operator
  $(Bx)(t) = b(t) x'(t)$.
* `Papers.arxiv_2307_08028.SmoothIccSq`: smooth bivariate kernels on
  `Set.Icc α β ×ˢ Set.Icc α β`, equipped with `CommRing`, `Algebra ℝ`, `SmoothIccSq.separable`,
  `SmoothIccSq.partialDerivFst`, and `SmoothIccSq.partialDerivSnd`.
* `Papers.arxiv_2307_08028.integralKernelOp`, `Papers.arxiv_2307_08028.iteratedKernel`,
  `Papers.arxiv_2307_08028.pow_integralKernelOp`, `Papers.arxiv_2307_08028.polyKernelSum`,
  `Papers.arxiv_2307_08028.aeval_integralKernelOp_extend`: kernel integral operators, their
  differentiation under the integral sign, iterated kernels, and polynomial functional calculus.

## Source correspondence

Formalizes the ambient $C^\infty[\alpha, \beta]$ and $C^\infty([\alpha, \beta]^2)$ spaces,
$D_{[\alpha, \beta]}$, differentiation and integral
operators, and iterated kernel formulas used in `\label{SecIntOpDiffOp}`
of `arXiv:2307.08028v1`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff Interval

namespace Papers.arxiv_2307_08028

section SmoothIcc

/-- Smooth real-valued functions on the compact interval `[α, β]`. -/
structure SmoothIcc (α β : ℝ) where
  /-- Underlying function on `[α, β]`. -/
  protected toFun : Set.Icc α β → ℝ
  /-- Smoothness on `[α, β]` of the zero-extension to `ℝ`. -/
  protected contDiffOn' :
    ContDiffOn ℝ ∞ (Function.extend Subtype.val toFun (0 : ℝ → ℝ)) (Set.Icc α β)

namespace SmoothIcc

variable {α β : ℝ}

instance : FunLike (SmoothIcc α β) (Set.Icc α β) ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : SmoothIcc α β} (h : ∀ t : Set.Icc α β, f t = g t) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_mk (f : Set.Icc α β → ℝ)
    (hf : ContDiffOn ℝ ∞ (Function.extend Subtype.val f (0 : ℝ → ℝ)) (Set.Icc α β)) :
    ⇑(mk f hf) = f := rfl

/-- Extension of a smooth function on `[α, β]` to `ℝ` by `0` outside `[α, β]`. -/
noncomputable def extend (f : SmoothIcc α β) : ℝ → ℝ :=
  Function.extend Subtype.val f.toFun (0 : ℝ → ℝ)

theorem extend_def (f : SmoothIcc α β) :
    f.extend = Function.extend Subtype.val f.toFun (0 : ℝ → ℝ) := rfl

@[simp, grind =]
theorem extend_apply_of_mem (f : SmoothIcc α β) {t : ℝ} (ht : t ∈ Set.Icc α β) :
    f.extend t = f ⟨t, ht⟩ :=
  Subtype.val_injective.extend_apply f.toFun 0 ⟨t, ht⟩

@[simp, grind =]
theorem extend_apply_of_notMem (f : SmoothIcc α β) {t : ℝ} (ht : t ∉ Set.Icc α β) :
    f.extend t = 0 := by
  refine Function.extend_apply' f.toFun (0 : ℝ → ℝ) t ?_
  rintro ⟨x, rfl⟩
  exact ht x.2

theorem extend_coe (f : SmoothIcc α β) (t : Set.Icc α β) : f.extend t = f t :=
  f.extend_apply_of_mem t.2

theorem ext_extend {f g : SmoothIcc α β} (h : ∀ t ∈ Set.Icc α β, f.extend t = g.extend t) :
    f = g := by
  ext t
  simpa only [← extend_coe] using h t.1 t.2

theorem contDiffOn_extend (f : SmoothIcc α β) : ContDiffOn ℝ ∞ f.extend (Set.Icc α β) :=
  f.contDiffOn'

theorem continuousOn_extend (f : SmoothIcc α β) : ContinuousOn f.extend (Set.Icc α β) :=
  f.contDiffOn'.continuousOn

theorem continuous (f : SmoothIcc α β) : Continuous f := by
  have hc : Continuous (fun t : Set.Icc α β ↦ f.extend t) :=
    continuousOn_iff_continuous_domRestrict.mp f.continuousOn_extend
  simpa only [extend_coe] using hc

theorem differentiableWithinAt_extend (f : SmoothIcc α β) {t : ℝ} (ht : t ∈ Set.Icc α β) :
    DifferentiableWithinAt ℝ f.extend (Set.Icc α β) t :=
  f.contDiffOn'.differentiableOn (by simp) t ht

theorem intervalIntegrable_extend (f : SmoothIcc α β) (hab : α ≤ β) :
    IntervalIntegrable f.extend volume α β :=
  f.continuousOn_extend.intervalIntegrable_of_Icc hab

/-- Construct an element of `SmoothIcc α β` from a function smooth on `[α, β]`. -/
noncomputable def ofContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Icc α β)) :
    SmoothIcc α β where
  toFun t := f t
  contDiffOn' := hf.congr fun t ht ↦
    Subtype.val_injective.extend_apply (fun x : Set.Icc α β ↦ f x) 0 ⟨t, ht⟩

@[simp, grind =]
theorem ofContDiffOn_apply {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Icc α β))
    (t : Set.Icc α β) : ofContDiffOn hf t = f t := rfl

theorem ofContDiffOn_extend_of_mem {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Icc α β))
    {t : ℝ} (ht : t ∈ Set.Icc α β) : (ofContDiffOn hf).extend t = f t := by
  simp [ht]

/-- Construct an element of `SmoothIcc α β` from a globally smooth function on `ℝ`. -/
noncomputable def ofContDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : SmoothIcc α β :=
  ofContDiffOn hf.contDiffOn

@[simp, grind =]
theorem ofContDiff_apply {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : Set.Icc α β) :
    ofContDiff hf t = f t := rfl

theorem ofContDiff_extend_of_mem (α β : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {t : ℝ} (ht : t ∈ Set.Icc α β) : (ofContDiff (α := α) (β := β) hf).extend t = f t := by
  simp [ht]

/-- Constant smooth function on `[α, β]`. -/
noncomputable def const (α β c : ℝ) : SmoothIcc α β :=
  ofContDiff (f := fun _ ↦ c) contDiff_const

@[simp, grind =]
theorem const_apply (α β c : ℝ) (t : Set.Icc α β) : const α β c t = c := rfl

theorem const_extend_of_mem (c : ℝ) {t : ℝ} (ht : t ∈ Set.Icc α β) :
    (const α β c).extend t = c := by
  rw [extend_apply_of_mem _ ht, const_apply]

/-! ### Algebraic structure on `SmoothIcc` -/

noncomputable instance : Zero (SmoothIcc α β) := ⟨const α β 0⟩
noncomputable instance : One (SmoothIcc α β) := ⟨const α β 1⟩

noncomputable instance : Add (SmoothIcc α β) where
  add f g :=
    { toFun := f + g
      contDiffOn' := (f.contDiffOn'.add g.contDiffOn').congr fun t ht ↦ by
        change Function.extend Subtype.val (⇑f + ⇑g) (0 : ℝ → ℝ) t = f.extend t + g.extend t
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ → ℝ) ⟨t, ht⟩, Pi.add_apply,
          ← f.extend_apply_of_mem ht, ← g.extend_apply_of_mem ht] }

noncomputable instance : Neg (SmoothIcc α β) where
  neg f :=
    { toFun := -f
      contDiffOn' := f.contDiffOn'.neg.congr fun t ht ↦ by
        change Function.extend Subtype.val (-⇑f) (0 : ℝ → ℝ) t = -f.extend t
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ → ℝ) ⟨t, ht⟩, Pi.neg_apply,
          ← f.extend_apply_of_mem ht] }

noncomputable instance : Sub (SmoothIcc α β) where
  sub f g :=
    { toFun := f - g
      contDiffOn' := (f.contDiffOn'.sub g.contDiffOn').congr fun t ht ↦ by
        change Function.extend Subtype.val (⇑f - ⇑g) (0 : ℝ → ℝ) t = f.extend t - g.extend t
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ → ℝ) ⟨t, ht⟩, Pi.sub_apply,
          ← f.extend_apply_of_mem ht, ← g.extend_apply_of_mem ht] }

noncomputable instance : Mul (SmoothIcc α β) where
  mul f g :=
    { toFun := f * g
      contDiffOn' := (f.contDiffOn'.mul g.contDiffOn').congr fun t ht ↦ by
        change Function.extend Subtype.val (⇑f * ⇑g) (0 : ℝ → ℝ) t = f.extend t * g.extend t
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ → ℝ) ⟨t, ht⟩, Pi.mul_apply,
          ← f.extend_apply_of_mem ht, ← g.extend_apply_of_mem ht] }

noncomputable instance instSMulReal : SMul ℝ (SmoothIcc α β) where
  smul c f :=
    { toFun := c • ⇑f
      contDiffOn' := (contDiffOn_const (c := c) |>.mul f.contDiffOn').congr fun t ht ↦ by
        change Function.extend Subtype.val (c • ⇑f) (0 : ℝ → ℝ) t = c * f.extend t
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ → ℝ) ⟨t, ht⟩, Pi.smul_apply, smul_eq_mul,
          ← f.extend_apply_of_mem ht] }

noncomputable instance instSMulNat : SMul ℕ (SmoothIcc α β) where
  smul n f :=
    { toFun := n • ⇑f
      contDiffOn' := ((contDiffOn_const (c := (n : ℝ))).mul f.contDiffOn').congr fun t ht ↦ by
        change Function.extend Subtype.val (n • ⇑f) (0 : ℝ → ℝ) t = (n : ℝ) * f.extend t
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ → ℝ) ⟨t, ht⟩, Pi.smul_apply, nsmul_eq_mul,
          ← f.extend_apply_of_mem ht] }

noncomputable instance instSMulInt : SMul ℤ (SmoothIcc α β) where
  smul n f :=
    { toFun := n • ⇑f
      contDiffOn' := ((contDiffOn_const (c := (n : ℝ))).mul f.contDiffOn').congr fun t ht ↦ by
        change Function.extend Subtype.val (n • ⇑f) (0 : ℝ → ℝ) t = (n : ℝ) * f.extend t
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ → ℝ) ⟨t, ht⟩, Pi.smul_apply, zsmul_eq_mul,
          ← f.extend_apply_of_mem ht] }

noncomputable instance : Pow (SmoothIcc α β) ℕ where
  pow f n :=
    { toFun := (⇑f) ^ n
      contDiffOn' := (f.contDiffOn'.pow n).congr fun t ht ↦ by
        change Function.extend Subtype.val ((⇑f) ^ n) (0 : ℝ → ℝ) t = f.extend t ^ n
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ → ℝ) ⟨t, ht⟩, Pi.pow_apply,
          ← f.extend_apply_of_mem ht] }

noncomputable instance : NatCast (SmoothIcc α β) := ⟨fun n ↦ const α β n⟩
noncomputable instance : IntCast (SmoothIcc α β) := ⟨fun n ↦ const α β n⟩

@[simp] theorem coe_zero : ⇑(0 : SmoothIcc α β) = 0 := rfl
@[simp] theorem zero_apply (t : Set.Icc α β) : (0 : SmoothIcc α β) t = 0 := rfl
@[simp] theorem coe_one : ⇑(1 : SmoothIcc α β) = 1 := rfl
@[simp] theorem one_apply (t : Set.Icc α β) : (1 : SmoothIcc α β) t = 1 := rfl
@[simp] theorem coe_add (f g : SmoothIcc α β) : ⇑(f + g) = f + g := rfl
@[simp] theorem add_apply (f g : SmoothIcc α β) (t : Set.Icc α β) : (f + g) t = f t + g t := rfl
@[simp] theorem coe_neg (f : SmoothIcc α β) : ⇑(-f) = -f := rfl
@[simp] theorem neg_apply (f : SmoothIcc α β) (t : Set.Icc α β) : (-f) t = -f t := rfl
@[simp] theorem coe_sub (f g : SmoothIcc α β) : ⇑(f - g) = f - g := rfl
@[simp] theorem sub_apply (f g : SmoothIcc α β) (t : Set.Icc α β) : (f - g) t = f t - g t := rfl
@[simp] theorem coe_mul (f g : SmoothIcc α β) : ⇑(f * g) = f * g := rfl
@[simp] theorem mul_apply (f g : SmoothIcc α β) (t : Set.Icc α β) : (f * g) t = f t * g t := rfl
@[simp] theorem coe_smul (c : ℝ) (f : SmoothIcc α β) : ⇑(c • f) = c • ⇑f := rfl

@[simp]
theorem smul_apply (c : ℝ) (f : SmoothIcc α β) (t : Set.Icc α β) : (c • f) t = c * f t := rfl

theorem coe_nsmul (n : ℕ) (f : SmoothIcc α β) : ⇑(n • f) = n • ⇑f := rfl
theorem coe_zsmul (n : ℤ) (f : SmoothIcc α β) : ⇑(n • f) = n • ⇑f := rfl
@[simp] theorem coe_pow (f : SmoothIcc α β) (n : ℕ) : ⇑(f ^ n) = (⇑f) ^ n := rfl
@[simp] theorem pow_apply (f : SmoothIcc α β) (n : ℕ) (t : Set.Icc α β) : (f ^ n) t = f t ^ n := rfl
@[simp] theorem coe_natCast (n : ℕ) : ⇑(n : SmoothIcc α β) = n := rfl
@[simp] theorem coe_intCast (n : ℤ) : ⇑(n : SmoothIcc α β) = n := rfl

noncomputable instance : CommRing (SmoothIcc α β) :=
  DFunLike.coe_injective.commRing _ coe_zero coe_one coe_add coe_mul coe_neg coe_sub
    coe_nsmul coe_zsmul coe_pow coe_natCast coe_intCast

noncomputable instance : Module ℝ (SmoothIcc α β) :=
  Function.Injective.module ℝ
    { toFun := DFunLike.coe
      map_zero' := coe_zero
      map_add' := coe_add }
    DFunLike.coe_injective coe_smul

noncomputable instance : Algebra ℝ (SmoothIcc α β) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext; simp [mul_assoc])
    (fun _ _ _ ↦ by ext; simp [mul_left_comm])

@[simp]
theorem algebraMap_apply (c : ℝ) (t : Set.Icc α β) :
    algebraMap ℝ (SmoothIcc α β) c t = c := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply, mul_one]

@[simp]
theorem extend_zero : (0 : SmoothIcc α β).extend = 0 := by
  ext t; by_cases ht : t ∈ Set.Icc α β <;> simp [ht]

@[simp]
theorem extend_add (f g : SmoothIcc α β) : (f + g).extend = f.extend + g.extend := by
  ext t; by_cases ht : t ∈ Set.Icc α β <;> simp [ht]

@[simp]
theorem extend_neg (f : SmoothIcc α β) : (-f).extend = -f.extend := by
  ext t; by_cases ht : t ∈ Set.Icc α β <;> simp [ht]

@[simp]
theorem extend_sub (f g : SmoothIcc α β) : (f - g).extend = f.extend - g.extend := by
  ext t; by_cases ht : t ∈ Set.Icc α β <;> simp [ht]

@[simp]
theorem extend_smul (c : ℝ) (f : SmoothIcc α β) : (c • f).extend = c • f.extend := by
  ext t; by_cases ht : t ∈ Set.Icc α β <;> simp [ht]

@[simp]
theorem extend_mul (f g : SmoothIcc α β) : (f * g).extend = f.extend * g.extend := by
  ext t; by_cases ht : t ∈ Set.Icc α β <;> simp [ht]

@[simp]
theorem extend_one : (1 : SmoothIcc α β).extend = (Set.Icc α β).indicator 1 := by
  ext t; by_cases ht : t ∈ Set.Icc α β <;> simp [ht]

theorem extend_one_of_mem {t : ℝ} (ht : t ∈ Set.Icc α β) :
    (1 : SmoothIcc α β).extend t = 1 := by simp [ht]

@[simp]
theorem extend_sum {ι : Type*} (s : Finset ι) (f : ι → SmoothIcc α β) :
    (∑ i ∈ s, f i).extend = ∑ i ∈ s, (f i).extend := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

end SmoothIcc

/-- The `ℝ`-submodule `D_{[α, β]}` of smooth functions on `[α, β]` vanishing at both endpoints. -/
noncomputable def zeroBoundarySubmodule (α β : ℝ) : Submodule ℝ (SmoothIcc α β) where
  carrier := {x : SmoothIcc α β | x.extend α = 0 ∧ x.extend β = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by simp [hx.1, hx.2, hy.1, hy.2]
  smul_mem' c x hx := by simp [hx.1, hx.2]

theorem mem_zeroBoundarySubmodule_iff {α β : ℝ} {x : SmoothIcc α β} :
    x ∈ zeroBoundarySubmodule α β ↔ x.extend α = 0 ∧ x.extend β = 0 := Iff.rfl

theorem mem_zeroBoundarySubmodule_iff_of_le {α β : ℝ} (hab : α ≤ β) {x : SmoothIcc α β} :
    x ∈ zeroBoundarySubmodule α β ↔
      x ⟨α, Set.left_mem_Icc.2 hab⟩ = 0 ∧ x ⟨β, Set.right_mem_Icc.2 hab⟩ = 0 := by
  rw [mem_zeroBoundarySubmodule_iff, x.extend_apply_of_mem (Set.left_mem_Icc.2 hab),
    x.extend_apply_of_mem (Set.right_mem_Icc.2 hab)]

/-! ### Differentiation and weighted differentiation operators on `SmoothIcc` -/

namespace SmoothIcc

variable {α β : ℝ}

/-- Derivative of a smooth function on `[α, β]` (for `α < β`), taken within `[α, β]`. -/
protected noncomputable def deriv (hab : α < β) (x : SmoothIcc α β) : SmoothIcc α β :=
  ofContDiffOn (x.contDiffOn'.derivWithin (uniqueDiffOn_Icc hab) le_rfl)

theorem deriv_apply (hab : α < β) (x : SmoothIcc α β) (t : Set.Icc α β) :
    x.deriv hab t = derivWithin x.extend (Set.Icc α β) t := rfl

theorem deriv_extend_eq (hab : α < β) (x : SmoothIcc α β) {t : ℝ} (ht : t ∈ Set.Icc α β) :
    (x.deriv hab).extend t = derivWithin x.extend (Set.Icc α β) t := by simp [ht, deriv_apply]

theorem hasDerivWithinAt_extend (hab : α < β) (x : SmoothIcc α β)
    {t : ℝ} (ht : t ∈ Set.Icc α β) :
    HasDerivWithinAt x.extend ((x.deriv hab).extend t) (Set.Icc α β) t := by
  rw [deriv_extend_eq hab x ht]
  exact (x.differentiableWithinAt_extend ht).hasDerivWithinAt

@[simp]
theorem deriv_const (hab : α < β) (c : ℝ) : (const α β c).deriv hab = 0 := by
  refine ext_extend fun t ht ↦ ?_
  have hconst : HasDerivWithinAt (const α β c).extend 0 (Set.Icc α β) t :=
    (hasDerivWithinAt_const t (Set.Icc α β) c).congr
      (fun u hu ↦ const_extend_of_mem c hu) (const_extend_of_mem c ht)
  rw [deriv_extend_eq hab _ ht, hconst.derivWithin (uniqueDiffOn_Icc hab t ht), extend_zero,
    Pi.zero_apply]

@[simp]
theorem deriv_zero (hab : α < β) : (0 : SmoothIcc α β).deriv hab = 0 := deriv_const hab 0

@[simp]
theorem deriv_one (hab : α < β) : (1 : SmoothIcc α β).deriv hab = 0 := deriv_const hab 1

@[simp]
theorem deriv_add (hab : α < β) (x y : SmoothIcc α β) :
    (x + y).deriv hab = x.deriv hab + y.deriv hab := by
  refine ext_extend fun t ht ↦ ?_
  have hsum : HasDerivWithinAt (x + y).extend
      ((x.deriv hab).extend t + (y.deriv hab).extend t) (Set.Icc α β) t := by
    rw [extend_add]
    exact (x.hasDerivWithinAt_extend hab ht).add (y.hasDerivWithinAt_extend hab ht)
  rw [deriv_extend_eq hab _ ht, hsum.derivWithin (uniqueDiffOn_Icc hab t ht), extend_add,
    Pi.add_apply]

@[simp]
theorem deriv_neg (hab : α < β) (x : SmoothIcc α β) : (-x).deriv hab = -x.deriv hab := by
  refine ext_extend fun t ht ↦ ?_
  have hneg : HasDerivWithinAt (-x).extend (-(x.deriv hab).extend t) (Set.Icc α β) t := by
    rw [extend_neg]
    exact (x.hasDerivWithinAt_extend hab ht).neg
  rw [deriv_extend_eq hab _ ht, hneg.derivWithin (uniqueDiffOn_Icc hab t ht), extend_neg,
    Pi.neg_apply]

@[simp]
theorem deriv_sub (hab : α < β) (x y : SmoothIcc α β) :
    (x - y).deriv hab = x.deriv hab - y.deriv hab := by
  refine ext_extend fun t ht ↦ ?_
  have hsub : HasDerivWithinAt (x - y).extend
      ((x.deriv hab).extend t - (y.deriv hab).extend t) (Set.Icc α β) t := by
    rw [extend_sub]
    exact (x.hasDerivWithinAt_extend hab ht).sub (y.hasDerivWithinAt_extend hab ht)
  rw [deriv_extend_eq hab _ ht, hsub.derivWithin (uniqueDiffOn_Icc hab t ht), extend_sub,
    Pi.sub_apply]

@[simp]
theorem deriv_smul (hab : α < β) (c : ℝ) (x : SmoothIcc α β) :
    (c • x).deriv hab = c • x.deriv hab := by
  refine ext_extend fun t ht ↦ ?_
  have hsmul : HasDerivWithinAt (c • x).extend (c * (x.deriv hab).extend t) (Set.Icc α β) t := by
    rw [extend_smul]
    simpa only [smul_eq_mul] using (x.hasDerivWithinAt_extend hab ht).const_smul c
  rw [deriv_extend_eq hab _ ht, hsmul.derivWithin (uniqueDiffOn_Icc hab t ht), extend_smul,
    Pi.smul_apply, smul_eq_mul]

@[simp]
theorem deriv_mul (hab : α < β) (x y : SmoothIcc α β) :
    (x * y).deriv hab = x.deriv hab * y + x * y.deriv hab := by
  refine ext_extend fun t ht ↦ ?_
  have hmul : HasDerivWithinAt (x * y).extend
      ((x.deriv hab).extend t * y.extend t + x.extend t * (y.deriv hab).extend t)
      (Set.Icc α β) t := by
    rw [extend_mul]
    exact (x.hasDerivWithinAt_extend hab ht).mul (y.hasDerivWithinAt_extend hab ht)
  rw [deriv_extend_eq hab _ ht, hmul.derivWithin (uniqueDiffOn_Icc hab t ht), extend_add,
    Pi.add_apply, extend_mul, extend_mul, Pi.mul_apply, Pi.mul_apply]

@[simp]
theorem deriv_sum {ι : Type*} (hab : α < β) (s : Finset ι) (f : ι → SmoothIcc α β) :
    (∑ i ∈ s, f i).deriv hab = ∑ i ∈ s, (f i).deriv hab := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Differentiation operator `x ↦ x'` as an `ℝ`-linear endomorphism of `SmoothIcc α β`. -/
noncomputable def derivOp (hab : α < β) : Module.End ℝ (SmoothIcc α β) where
  toFun := SmoothIcc.deriv hab
  map_add' := deriv_add hab
  map_smul' c x := deriv_smul hab c x

@[simp]
theorem derivOp_apply (hab : α < β) (x : SmoothIcc α β) : derivOp hab x = x.deriv hab := rfl

end SmoothIcc

/-- Weighted differentiation operator `(Bx)(t) = b(t) * x'(t)` on `SmoothIcc α β`. -/
noncomputable def mulDiffOp {α β : ℝ} (hab : α < β) (b : SmoothIcc α β) :
    Module.End ℝ (SmoothIcc α β) where
  toFun x := b * x.deriv hab
  map_add' x y := by simp [mul_add]
  map_smul' c x := by
    ext t
    simp only [SmoothIcc.deriv_smul, SmoothIcc.mul_apply, SmoothIcc.smul_apply, RingHom.id_apply]
    ring

@[simp]
theorem mulDiffOp_apply {α β : ℝ} (hab : α < β) (b x : SmoothIcc α β) :
    mulDiffOp hab b x = b * x.deriv hab := rfl

theorem mulDiffOp_apply_extend_eq {α β : ℝ} (hab : α < β) (b x : SmoothIcc α β) (t : ℝ) :
    (mulDiffOp hab b x).extend t = b.extend t * (x.deriv hab).extend t := by simp

theorem mulDiffOp_apply_extend {α β : ℝ} (hab : α < β) (b x : SmoothIcc α β)
    {t : ℝ} (ht : t ∈ Set.Icc α β) :
    (mulDiffOp hab b x).extend t = b.extend t * derivWithin x.extend (Set.Icc α β) t := by
  rw [mulDiffOp_apply_extend_eq, SmoothIcc.deriv_extend_eq hab x ht]

end SmoothIcc

section SmoothIccSq

/-- Smooth real-valued functions on the compact square `[α, β] × [α, β]`. -/
structure SmoothIccSq (α β : ℝ) where
  /-- Underlying function on `[α, β] × [α, β]`. -/
  protected toFun : ↥(Set.Icc α β ×ˢ Set.Icc α β) → ℝ
  /-- Smoothness on `[α, β] × [α, β]` of the zero-extension to `ℝ × ℝ`. -/
  protected contDiffOn' :
    ContDiffOn ℝ ∞ (Function.extend Subtype.val toFun (0 : ℝ × ℝ → ℝ))
      (Set.Icc α β ×ˢ Set.Icc α β)

namespace SmoothIccSq

variable {α β : ℝ}

instance : FunLike (SmoothIccSq α β) ↥(Set.Icc α β ×ˢ Set.Icc α β) ℝ where
  coe k := k.toFun
  coe_injective k₁ k₂ h := by cases k₁; cases k₂; congr

@[ext]
theorem ext {k₁ k₂ : SmoothIccSq α β}
    (h : ∀ p : ↥(Set.Icc α β ×ˢ Set.Icc α β), k₁ p = k₂ p) : k₁ = k₂ :=
  DFunLike.ext k₁ k₂ h

@[simp]
theorem coe_mk (k : ↥(Set.Icc α β ×ˢ Set.Icc α β) → ℝ)
    (hk : ContDiffOn ℝ ∞ (Function.extend Subtype.val k (0 : ℝ × ℝ → ℝ))
      (Set.Icc α β ×ˢ Set.Icc α β)) : ⇑(mk k hk) = k := rfl

/-- Extension of a smooth kernel on `[α, β] × [α, β]` to `ℝ → ℝ → ℝ` by `0` outside the
square. -/
noncomputable def extend (k : SmoothIccSq α β) (t s : ℝ) : ℝ :=
  Function.extend Subtype.val k.toFun (0 : ℝ × ℝ → ℝ) (t, s)

theorem extend_def (k : SmoothIccSq α β) :
    Function.uncurry k.extend = Function.extend Subtype.val k.toFun (0 : ℝ × ℝ → ℝ) := rfl

@[simp, grind =]
theorem extend_apply_of_mem (k : SmoothIccSq α β) {t s : ℝ}
    (ht : t ∈ Set.Icc α β) (hs : s ∈ Set.Icc α β) :
    k.extend t s = k ⟨(t, s), Set.mk_mem_prod ht hs⟩ :=
  Subtype.val_injective.extend_apply k.toFun 0 ⟨(t, s), Set.mk_mem_prod ht hs⟩

theorem extend_apply_of_notMem (k : SmoothIccSq α β) {t s : ℝ}
    (h : (t, s) ∉ Set.Icc α β ×ˢ Set.Icc α β) : k.extend t s = 0 := by
  refine Function.extend_apply' k.toFun (0 : ℝ × ℝ → ℝ) (t, s) ?_
  rintro ⟨p, hp⟩
  exact h (hp ▸ p.2)

@[simp, grind =]
theorem extend_apply_of_notMem_fst (k : SmoothIccSq α β) {t s : ℝ} (ht : t ∉ Set.Icc α β) :
    k.extend t s = 0 := k.extend_apply_of_notMem fun h ↦ ht h.1

@[simp, grind =]
theorem extend_apply_of_notMem_snd (k : SmoothIccSq α β) {t s : ℝ} (hs : s ∉ Set.Icc α β) :
    k.extend t s = 0 := k.extend_apply_of_notMem fun h ↦ hs h.2

theorem extend_coe (k : SmoothIccSq α β) (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) :
    k.extend p.1.1 p.1.2 = k p := k.extend_apply_of_mem p.2.1 p.2.2

theorem ext_extend {k₁ k₂ : SmoothIccSq α β}
    (h : ∀ t ∈ Set.Icc α β, ∀ s ∈ Set.Icc α β, k₁.extend t s = k₂.extend t s) :
    k₁ = k₂ := by
  ext p
  rw [← extend_coe k₁ p, ← extend_coe k₂ p]
  exact h p.1.1 p.2.1 p.1.2 p.2.2

theorem contDiffOn_extend (k : SmoothIccSq α β) :
    ContDiffOn ℝ ∞ (Function.uncurry k.extend) (Set.Icc α β ×ˢ Set.Icc α β) :=
  k.contDiffOn'

theorem continuousOn_extend (k : SmoothIccSq α β) :
    ContinuousOn (Function.uncurry k.extend) (Set.Icc α β ×ˢ Set.Icc α β) :=
  k.contDiffOn'.continuousOn

theorem contDiffOn_fst_slice (k : SmoothIccSq α β) {s : ℝ} (hs : s ∈ Set.Icc α β) :
    ContDiffOn ℝ ∞ (fun t ↦ k.extend t s) (Set.Icc α β) :=
  k.contDiffOn_extend.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun _ ht ↦ Set.mk_mem_prod ht hs

theorem contDiffOn_snd_slice (k : SmoothIccSq α β) {t : ℝ} (ht : t ∈ Set.Icc α β) :
    ContDiffOn ℝ ∞ (fun s ↦ k.extend t s) (Set.Icc α β) :=
  k.contDiffOn_extend.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hs ↦ Set.mk_mem_prod ht hs

theorem continuousOn_fst_slice (k : SmoothIccSq α β) {s : ℝ} (hs : s ∈ Set.Icc α β) :
    ContinuousOn (fun t ↦ k.extend t s) (Set.Icc α β) :=
  (k.contDiffOn_fst_slice hs).continuousOn

theorem continuousOn_snd_slice (k : SmoothIccSq α β) {t : ℝ} (ht : t ∈ Set.Icc α β) :
    ContinuousOn (fun s ↦ k.extend t s) (Set.Icc α β) :=
  (k.contDiffOn_snd_slice ht).continuousOn

/-- Construct an element of `SmoothIccSq α β` from a function smooth on `[α, β] × [α, β]`. -/
noncomputable def ofContDiffOn {k : ℝ → ℝ → ℝ}
    (hk : ContDiffOn ℝ ∞ (Function.uncurry k) (Set.Icc α β ×ˢ Set.Icc α β)) :
    SmoothIccSq α β where
  toFun p := k p.1.1 p.1.2
  contDiffOn' := hk.congr fun p hp ↦
    Subtype.val_injective.extend_apply (fun q : ↥(Set.Icc α β ×ˢ Set.Icc α β) ↦ k q.1.1 q.1.2)
      0 ⟨p, hp⟩

@[simp, grind =]
theorem ofContDiffOn_apply {k : ℝ → ℝ → ℝ}
    (hk : ContDiffOn ℝ ∞ (Function.uncurry k) (Set.Icc α β ×ˢ Set.Icc α β))
    (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) :
    ofContDiffOn hk p = k p.1.1 p.1.2 := rfl

theorem ofContDiffOn_extend_of_mem {k : ℝ → ℝ → ℝ}
    (hk : ContDiffOn ℝ ∞ (Function.uncurry k) (Set.Icc α β ×ˢ Set.Icc α β))
    {t s : ℝ} (ht : t ∈ Set.Icc α β) (hs : s ∈ Set.Icc α β) :
    (ofContDiffOn hk).extend t s = k t s := by simp [ht, hs]

/-- Construct an element of `SmoothIccSq α β` from a globally smooth bivariate function. -/
noncomputable def ofContDiff {k : ℝ → ℝ → ℝ} (hk : ContDiff ℝ ∞ (Function.uncurry k)) :
    SmoothIccSq α β := ofContDiffOn hk.contDiffOn

@[simp, grind =]
theorem ofContDiff_apply {k : ℝ → ℝ → ℝ} (hk : ContDiff ℝ ∞ (Function.uncurry k))
    (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) :
    ofContDiff hk p = k p.1.1 p.1.2 := rfl

theorem ofContDiff_extend_of_mem (α β : ℝ) {k : ℝ → ℝ → ℝ}
    (hk : ContDiff ℝ ∞ (Function.uncurry k))
    {t s : ℝ} (ht : t ∈ Set.Icc α β) (hs : s ∈ Set.Icc α β) :
    (ofContDiff (α := α) (β := β) hk).extend t s = k t s := by simp [ht, hs]

/-- Constant smooth kernel on `[α, β] × [α, β]`. -/
noncomputable def const (α β c : ℝ) : SmoothIccSq α β :=
  ofContDiff (k := fun _ _ ↦ c) contDiff_const

@[simp, grind =]
theorem const_apply (α β c : ℝ) (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) : const α β c p = c := rfl

/-- Separable smooth kernel `(t, s) ↦ a(t) * c(s)` on `[α, β] × [α, β]`. -/
noncomputable def separable (a c : SmoothIcc α β) : SmoothIccSq α β :=
  ofContDiffOn (k := fun t s ↦ a.extend t * c.extend s)
    (((a.contDiffOn_extend.comp contDiffOn_fst fun _ hp ↦ (Set.mem_prod.mp hp).1).mul
      (c.contDiffOn_extend.comp contDiffOn_snd fun _ hp ↦ (Set.mem_prod.mp hp).2)).congr
      fun _ _ ↦ rfl)

@[simp, grind =]
theorem separable_apply (a c : SmoothIcc α β) (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) :
    separable a c p = a ⟨p.1.1, p.2.1⟩ * c ⟨p.1.2, p.2.2⟩ := by
  rw [separable, ofContDiffOn_apply, a.extend_apply_of_mem p.2.1, c.extend_apply_of_mem p.2.2]

@[simp]
theorem separable_extend (a c : SmoothIcc α β) (t s : ℝ) :
    (separable a c).extend t s = a.extend t * c.extend s := by
  by_cases ht : t ∈ Set.Icc α β <;> by_cases hs : s ∈ Set.Icc α β <;> simp [ht, hs]

/-! ### Algebraic structure on `SmoothIccSq` -/

noncomputable instance : Zero (SmoothIccSq α β) := ⟨const α β 0⟩
noncomputable instance : One (SmoothIccSq α β) := ⟨const α β 1⟩

noncomputable instance : Add (SmoothIccSq α β) where
  add k₁ k₂ :=
    { toFun := k₁ + k₂
      contDiffOn' := (k₁.contDiffOn'.add k₂.contDiffOn').congr fun p hp ↦ by
        change Function.extend Subtype.val (⇑k₁ + ⇑k₂) (0 : ℝ × ℝ → ℝ) p =
          k₁.extend p.1 p.2 + k₂.extend p.1 p.2
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ × ℝ → ℝ) ⟨p, hp⟩, Pi.add_apply,
          ← k₁.extend_apply_of_mem hp.1 hp.2, ← k₂.extend_apply_of_mem hp.1 hp.2] }

noncomputable instance : Neg (SmoothIccSq α β) where
  neg k :=
    { toFun := -k
      contDiffOn' := k.contDiffOn'.neg.congr fun p hp ↦ by
        change Function.extend Subtype.val (-⇑k) (0 : ℝ × ℝ → ℝ) p = -k.extend p.1 p.2
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ × ℝ → ℝ) ⟨p, hp⟩, Pi.neg_apply,
          ← k.extend_apply_of_mem hp.1 hp.2] }

noncomputable instance : Sub (SmoothIccSq α β) where
  sub k₁ k₂ :=
    { toFun := k₁ - k₂
      contDiffOn' := (k₁.contDiffOn'.sub k₂.contDiffOn').congr fun p hp ↦ by
        change Function.extend Subtype.val (⇑k₁ - ⇑k₂) (0 : ℝ × ℝ → ℝ) p =
          k₁.extend p.1 p.2 - k₂.extend p.1 p.2
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ × ℝ → ℝ) ⟨p, hp⟩, Pi.sub_apply,
          ← k₁.extend_apply_of_mem hp.1 hp.2, ← k₂.extend_apply_of_mem hp.1 hp.2] }

noncomputable instance : Mul (SmoothIccSq α β) where
  mul k₁ k₂ :=
    { toFun := k₁ * k₂
      contDiffOn' := (k₁.contDiffOn'.mul k₂.contDiffOn').congr fun p hp ↦ by
        change Function.extend Subtype.val (⇑k₁ * ⇑k₂) (0 : ℝ × ℝ → ℝ) p =
          k₁.extend p.1 p.2 * k₂.extend p.1 p.2
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ × ℝ → ℝ) ⟨p, hp⟩, Pi.mul_apply,
          ← k₁.extend_apply_of_mem hp.1 hp.2, ← k₂.extend_apply_of_mem hp.1 hp.2] }

noncomputable instance instSMulReal : SMul ℝ (SmoothIccSq α β) where
  smul c k :=
    { toFun := c • ⇑k
      contDiffOn' := ((contDiffOn_const (c := c)).mul k.contDiffOn').congr fun p hp ↦ by
        change Function.extend Subtype.val (c • ⇑k) (0 : ℝ × ℝ → ℝ) p = c * k.extend p.1 p.2
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ × ℝ → ℝ) ⟨p, hp⟩, Pi.smul_apply,
          smul_eq_mul, ← k.extend_apply_of_mem hp.1 hp.2] }

noncomputable instance instSMulNat : SMul ℕ (SmoothIccSq α β) where
  smul n k :=
    { toFun := n • ⇑k
      contDiffOn' := ((contDiffOn_const (c := (n : ℝ))).mul k.contDiffOn').congr fun p hp ↦ by
        change Function.extend Subtype.val (n • ⇑k) (0 : ℝ × ℝ → ℝ) p =
          (n : ℝ) * k.extend p.1 p.2
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ × ℝ → ℝ) ⟨p, hp⟩, Pi.smul_apply,
          nsmul_eq_mul, ← k.extend_apply_of_mem hp.1 hp.2] }

noncomputable instance instSMulInt : SMul ℤ (SmoothIccSq α β) where
  smul n k :=
    { toFun := n • ⇑k
      contDiffOn' := ((contDiffOn_const (c := (n : ℝ))).mul k.contDiffOn').congr fun p hp ↦ by
        change Function.extend Subtype.val (n • ⇑k) (0 : ℝ × ℝ → ℝ) p =
          (n : ℝ) * k.extend p.1 p.2
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ × ℝ → ℝ) ⟨p, hp⟩, Pi.smul_apply,
          zsmul_eq_mul, ← k.extend_apply_of_mem hp.1 hp.2] }

noncomputable instance : Pow (SmoothIccSq α β) ℕ where
  pow k n :=
    { toFun := (⇑k) ^ n
      contDiffOn' := (k.contDiffOn'.pow n).congr fun p hp ↦ by
        change Function.extend Subtype.val ((⇑k) ^ n) (0 : ℝ × ℝ → ℝ) p = k.extend p.1 p.2 ^ n
        rw [Subtype.val_injective.extend_apply _ (0 : ℝ × ℝ → ℝ) ⟨p, hp⟩, Pi.pow_apply,
          ← k.extend_apply_of_mem hp.1 hp.2] }

noncomputable instance : NatCast (SmoothIccSq α β) := ⟨fun n ↦ const α β n⟩
noncomputable instance : IntCast (SmoothIccSq α β) := ⟨fun n ↦ const α β n⟩

@[simp] theorem coe_zero : ⇑(0 : SmoothIccSq α β) = 0 := rfl
@[simp] theorem zero_apply (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) : (0 : SmoothIccSq α β) p = 0 := rfl
@[simp] theorem coe_one : ⇑(1 : SmoothIccSq α β) = 1 := rfl
@[simp] theorem one_apply (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) : (1 : SmoothIccSq α β) p = 1 := rfl
@[simp] theorem coe_add (k₁ k₂ : SmoothIccSq α β) : ⇑(k₁ + k₂) = k₁ + k₂ := rfl

@[simp]
theorem add_apply (k₁ k₂ : SmoothIccSq α β) (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) :
    (k₁ + k₂) p = k₁ p + k₂ p := rfl

@[simp] theorem coe_neg (k : SmoothIccSq α β) : ⇑(-k) = -k := rfl

@[simp]
theorem neg_apply (k : SmoothIccSq α β) (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) : (-k) p = -k p := rfl

@[simp] theorem coe_sub (k₁ k₂ : SmoothIccSq α β) : ⇑(k₁ - k₂) = k₁ - k₂ := rfl

@[simp]
theorem sub_apply (k₁ k₂ : SmoothIccSq α β) (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) :
    (k₁ - k₂) p = k₁ p - k₂ p := rfl

@[simp] theorem coe_mul (k₁ k₂ : SmoothIccSq α β) : ⇑(k₁ * k₂) = k₁ * k₂ := rfl

@[simp]
theorem mul_apply (k₁ k₂ : SmoothIccSq α β) (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) :
    (k₁ * k₂) p = k₁ p * k₂ p := rfl

@[simp] theorem coe_smul (c : ℝ) (k : SmoothIccSq α β) : ⇑(c • k) = c • ⇑k := rfl

@[simp]
theorem smul_apply (c : ℝ) (k : SmoothIccSq α β) (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) :
    (c • k) p = c * k p := rfl

theorem coe_nsmul (n : ℕ) (k : SmoothIccSq α β) : ⇑(n • k) = n • ⇑k := rfl
theorem coe_zsmul (n : ℤ) (k : SmoothIccSq α β) : ⇑(n • k) = n • ⇑k := rfl
@[simp] theorem coe_pow (k : SmoothIccSq α β) (n : ℕ) : ⇑(k ^ n) = (⇑k) ^ n := rfl

@[simp]
theorem pow_apply (k : SmoothIccSq α β) (n : ℕ) (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) :
    (k ^ n) p = k p ^ n := rfl

@[simp] theorem coe_natCast (n : ℕ) : ⇑(n : SmoothIccSq α β) = n := rfl
@[simp] theorem coe_intCast (n : ℤ) : ⇑(n : SmoothIccSq α β) = n := rfl

noncomputable instance : CommRing (SmoothIccSq α β) :=
  DFunLike.coe_injective.commRing _ coe_zero coe_one coe_add coe_mul coe_neg coe_sub
    coe_nsmul coe_zsmul coe_pow coe_natCast coe_intCast

noncomputable instance : Module ℝ (SmoothIccSq α β) :=
  Function.Injective.module ℝ
    { toFun := DFunLike.coe
      map_zero' := coe_zero
      map_add' := coe_add }
    DFunLike.coe_injective coe_smul

noncomputable instance : Algebra ℝ (SmoothIccSq α β) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext; simp [mul_assoc])
    (fun _ _ _ ↦ by ext; simp [mul_left_comm])

@[simp]
theorem algebraMap_apply (c : ℝ) (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) :
    algebraMap ℝ (SmoothIccSq α β) c p = c := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply, mul_one]

@[simp]
theorem extend_zero : (0 : SmoothIccSq α β).extend = 0 := by
  ext t s; by_cases ht : t ∈ Set.Icc α β <;> by_cases hs : s ∈ Set.Icc α β <;> simp [ht, hs]

@[simp]
theorem extend_add (k₁ k₂ : SmoothIccSq α β) :
    (k₁ + k₂).extend = k₁.extend + k₂.extend := by
  ext t s; by_cases ht : t ∈ Set.Icc α β <;> by_cases hs : s ∈ Set.Icc α β <;> simp [ht, hs]

@[simp]
theorem extend_neg (k : SmoothIccSq α β) : (-k).extend = -k.extend := by
  ext t s; by_cases ht : t ∈ Set.Icc α β <;> by_cases hs : s ∈ Set.Icc α β <;> simp [ht, hs]

@[simp]
theorem extend_sub (k₁ k₂ : SmoothIccSq α β) :
    (k₁ - k₂).extend = k₁.extend - k₂.extend := by
  ext t s; by_cases ht : t ∈ Set.Icc α β <;> by_cases hs : s ∈ Set.Icc α β <;> simp [ht, hs]

@[simp]
theorem extend_smul (c : ℝ) (k : SmoothIccSq α β) :
    (c • k).extend = c • k.extend := by
  ext t s; by_cases ht : t ∈ Set.Icc α β <;> by_cases hs : s ∈ Set.Icc α β <;> simp [ht, hs]

@[simp]
theorem extend_mul (k₁ k₂ : SmoothIccSq α β) :
    (k₁ * k₂).extend = k₁.extend * k₂.extend := by
  ext t s; by_cases ht : t ∈ Set.Icc α β <;> by_cases hs : s ∈ Set.Icc α β <;> simp [ht, hs]

theorem extend_one_of_mem {t s : ℝ} (ht : t ∈ Set.Icc α β) (hs : s ∈ Set.Icc α β) :
    (1 : SmoothIccSq α β).extend t s = 1 := by simp [ht, hs]

@[simp]
theorem extend_sum {ι : Type*} (s : Finset ι) (k : ι → SmoothIccSq α β) :
    (∑ i ∈ s, k i).extend = ∑ i ∈ s, (k i).extend := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-! ### Partial derivatives on `SmoothIccSq` -/

/-- Partial derivative of a smooth kernel in its first variable, within `[α, β]`. -/
noncomputable def partialDerivFst (hab : α < β) (k : SmoothIccSq α β) : SmoothIccSq α β :=
  ofContDiffOn
    (k := fun t s ↦
      fderivWithin ℝ (Function.uncurry k.extend) (Set.Icc α β ×ˢ Set.Icc α β) (t, s) (1, 0))
    (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (k.contDiffOn_extend.fderivWithin
        ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hab)) le_rfl)).congr
      fun _ _ ↦ rfl)

/-- Partial derivative of a smooth kernel in its second variable, within `[α, β]`. -/
noncomputable def partialDerivSnd (hab : α < β) (k : SmoothIccSq α β) : SmoothIccSq α β :=
  ofContDiffOn
    (k := fun t s ↦
      fderivWithin ℝ (Function.uncurry k.extend) (Set.Icc α β ×ˢ Set.Icc α β) (t, s) (0, 1))
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      (k.contDiffOn_extend.fderivWithin
        ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hab)) le_rfl)).congr
      fun _ _ ↦ rfl)

theorem partialDerivFst_extend (hab : α < β) (k : SmoothIccSq α β)
    {t s : ℝ} (ht : t ∈ Set.Icc α β) (hs : s ∈ Set.Icc α β) :
    (k.partialDerivFst hab).extend t s = derivWithin (fun u ↦ k.extend u s) (Set.Icc α β) t := by
  have hDiff : HasFDerivWithinAt (Function.uncurry k.extend)
      (fderivWithin ℝ (Function.uncurry k.extend) (Set.Icc α β ×ˢ Set.Icc α β) (t, s))
      (Set.Icc α β ×ˢ Set.Icc α β) (t, s) :=
    (k.contDiffOn_extend.differentiableOn (by simp) (t, s)
      (Set.mk_mem_prod ht hs)).hasFDerivWithinAt
  have hCurve : HasDerivWithinAt (fun u : ℝ ↦ (u, s)) ((1 : ℝ), (0 : ℝ)) (Set.Icc α β) t :=
    (hasDerivAt_id t).hasDerivWithinAt.prodMk (hasDerivAt_const t s).hasDerivWithinAt
  have hComp : HasDerivWithinAt (fun u ↦ k.extend u s)
      (fderivWithin ℝ (Function.uncurry k.extend) (Set.Icc α β ×ˢ Set.Icc α β) (t, s) (1, 0))
      (Set.Icc α β) t :=
    hDiff.comp_hasDerivWithinAt t hCurve fun u hu ↦ Set.mk_mem_prod hu hs
  rw [partialDerivFst, ofContDiffOn_extend_of_mem _ ht hs,
    hComp.derivWithin (uniqueDiffOn_Icc hab t ht)]

theorem partialDerivSnd_extend (hab : α < β) (k : SmoothIccSq α β)
    {t s : ℝ} (ht : t ∈ Set.Icc α β) (hs : s ∈ Set.Icc α β) :
    (k.partialDerivSnd hab).extend t s = derivWithin (fun v ↦ k.extend t v) (Set.Icc α β) s := by
  have hDiff : HasFDerivWithinAt (Function.uncurry k.extend)
      (fderivWithin ℝ (Function.uncurry k.extend) (Set.Icc α β ×ˢ Set.Icc α β) (t, s))
      (Set.Icc α β ×ˢ Set.Icc α β) (t, s) :=
    (k.contDiffOn_extend.differentiableOn (by simp) (t, s)
      (Set.mk_mem_prod ht hs)).hasFDerivWithinAt
  have hCurve : HasDerivWithinAt (fun v : ℝ ↦ (t, v)) ((0 : ℝ), (1 : ℝ)) (Set.Icc α β) s :=
    (hasDerivAt_const s t).hasDerivWithinAt.prodMk (hasDerivAt_id s).hasDerivWithinAt
  have hComp : HasDerivWithinAt (fun v ↦ k.extend t v)
      (fderivWithin ℝ (Function.uncurry k.extend) (Set.Icc α β ×ˢ Set.Icc α β) (t, s) (0, 1))
      (Set.Icc α β) s :=
    hDiff.comp_hasDerivWithinAt s hCurve fun v hv ↦ Set.mk_mem_prod ht hv
  rw [partialDerivSnd, ofContDiffOn_extend_of_mem _ ht hs,
    hComp.derivWithin (uniqueDiffOn_Icc hab s hs)]

theorem hasDerivWithinAt_fst (hab : α < β) (k : SmoothIccSq α β)
    {t s : ℝ} (ht : t ∈ Set.Icc α β) (hs : s ∈ Set.Icc α β) :
    HasDerivWithinAt (fun u ↦ k.extend u s) ((k.partialDerivFst hab).extend t s)
      (Set.Icc α β) t := by
  rw [k.partialDerivFst_extend hab ht hs]
  exact ((k.contDiffOn_fst_slice hs).differentiableOn (by simp) t ht).hasDerivWithinAt

theorem hasDerivWithinAt_snd (hab : α < β) (k : SmoothIccSq α β)
    {t s : ℝ} (ht : t ∈ Set.Icc α β) (hs : s ∈ Set.Icc α β) :
    HasDerivWithinAt (fun v ↦ k.extend t v) ((k.partialDerivSnd hab).extend t s)
      (Set.Icc α β) s := by
  rw [k.partialDerivSnd_extend hab ht hs]
  exact ((k.contDiffOn_snd_slice ht).differentiableOn (by simp) s hs).hasDerivWithinAt

@[simp]
theorem partialDerivFst_zero (hab : α < β) : (0 : SmoothIccSq α β).partialDerivFst hab = 0 := by
  refine ext_extend fun t ht s hs ↦ ?_
  have h0 : HasDerivWithinAt (fun u ↦ (0 : SmoothIccSq α β).extend u s) 0 (Set.Icc α β) t :=
    (hasDerivWithinAt_const t (Set.Icc α β) (0 : ℝ)).congr
      (fun u _ ↦ by rw [extend_zero]; rfl) (by rw [extend_zero]; rfl)
  rw [partialDerivFst_extend hab _ ht hs, h0.derivWithin (uniqueDiffOn_Icc hab t ht), extend_zero]
  rfl

@[simp]
theorem partialDerivFst_add (hab : α < β) (k₁ k₂ : SmoothIccSq α β) :
    (k₁ + k₂).partialDerivFst hab = k₁.partialDerivFst hab + k₂.partialDerivFst hab := by
  refine ext_extend fun t ht s hs ↦ ?_
  have hsum : HasDerivWithinAt (fun u ↦ (k₁ + k₂).extend u s)
      ((k₁.partialDerivFst hab).extend t s + (k₂.partialDerivFst hab).extend t s)
      (Set.Icc α β) t := by
    simp only [extend_add, Pi.add_apply]
    exact (k₁.hasDerivWithinAt_fst hab ht hs).add (k₂.hasDerivWithinAt_fst hab ht hs)
  rw [partialDerivFst_extend hab _ ht hs, hsum.derivWithin (uniqueDiffOn_Icc hab t ht),
    extend_add, Pi.add_apply, Pi.add_apply]

@[simp]
theorem partialDerivFst_neg (hab : α < β) (k : SmoothIccSq α β) :
    (-k).partialDerivFst hab = -k.partialDerivFst hab := by
  refine ext_extend fun t ht s hs ↦ ?_
  have hneg : HasDerivWithinAt (fun u ↦ (-k).extend u s)
      (-(k.partialDerivFst hab).extend t s) (Set.Icc α β) t := by
    simp only [extend_neg, Pi.neg_apply]
    exact (k.hasDerivWithinAt_fst hab ht hs).neg
  rw [partialDerivFst_extend hab _ ht hs, hneg.derivWithin (uniqueDiffOn_Icc hab t ht),
    extend_neg, Pi.neg_apply, Pi.neg_apply]

@[simp]
theorem partialDerivFst_sub (hab : α < β) (k₁ k₂ : SmoothIccSq α β) :
    (k₁ - k₂).partialDerivFst hab = k₁.partialDerivFst hab - k₂.partialDerivFst hab := by
  refine ext_extend fun t ht s hs ↦ ?_
  have hsub : HasDerivWithinAt (fun u ↦ (k₁ - k₂).extend u s)
      ((k₁.partialDerivFst hab).extend t s - (k₂.partialDerivFst hab).extend t s)
      (Set.Icc α β) t := by
    simp only [extend_sub, Pi.sub_apply]
    exact (k₁.hasDerivWithinAt_fst hab ht hs).sub (k₂.hasDerivWithinAt_fst hab ht hs)
  rw [partialDerivFst_extend hab _ ht hs, hsub.derivWithin (uniqueDiffOn_Icc hab t ht),
    extend_sub, Pi.sub_apply, Pi.sub_apply]

@[simp]
theorem partialDerivFst_smul (hab : α < β) (c : ℝ) (k : SmoothIccSq α β) :
    (c • k).partialDerivFst hab = c • k.partialDerivFst hab := by
  refine ext_extend fun t ht s hs ↦ ?_
  have hsmul : HasDerivWithinAt (fun u ↦ (c • k).extend u s)
      (c * (k.partialDerivFst hab).extend t s) (Set.Icc α β) t := by
    simp only [extend_smul, Pi.smul_apply]
    exact (k.hasDerivWithinAt_fst hab ht hs).const_smul c
  rw [partialDerivFst_extend hab _ ht hs, hsmul.derivWithin (uniqueDiffOn_Icc hab t ht),
    extend_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]

@[simp]
theorem partialDerivFst_mul (hab : α < β) (k₁ k₂ : SmoothIccSq α β) :
    (k₁ * k₂).partialDerivFst hab =
      k₁.partialDerivFst hab * k₂ + k₁ * k₂.partialDerivFst hab := by
  refine ext_extend fun t ht s hs ↦ ?_
  have hmul : HasDerivWithinAt (fun u ↦ (k₁ * k₂).extend u s)
      ((k₁.partialDerivFst hab).extend t s * k₂.extend t s +
        k₁.extend t s * (k₂.partialDerivFst hab).extend t s) (Set.Icc α β) t := by
    simp only [extend_mul, Pi.mul_apply]
    exact (k₁.hasDerivWithinAt_fst hab ht hs).mul (k₂.hasDerivWithinAt_fst hab ht hs)
  rw [partialDerivFst_extend hab _ ht hs, hmul.derivWithin (uniqueDiffOn_Icc hab t ht),
    extend_add, extend_mul, extend_mul, Pi.add_apply, Pi.add_apply, Pi.mul_apply, Pi.mul_apply,
    Pi.mul_apply, Pi.mul_apply]

@[simp]
theorem partialDerivFst_sum {ι : Type*} (hab : α < β) (s : Finset ι) (k : ι → SmoothIccSq α β) :
    (∑ i ∈ s, k i).partialDerivFst hab = ∑ i ∈ s, (k i).partialDerivFst hab := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp]
theorem partialDerivFst_separable (hab : α < β) (a c : SmoothIcc α β) :
    (separable a c).partialDerivFst hab = separable (a.deriv hab) c := by
  refine ext_extend fun t ht s hs ↦ ?_
  have hsep : HasDerivWithinAt (fun u ↦ (separable a c).extend u s)
      ((a.deriv hab).extend t * c.extend s) (Set.Icc α β) t := by
    simpa only [separable_extend] using (a.hasDerivWithinAt_extend hab ht).mul_const (c.extend s)
  rw [partialDerivFst_extend hab _ ht hs, hsep.derivWithin (uniqueDiffOn_Icc hab t ht),
    separable_extend]

@[simp]
theorem partialDerivSnd_zero (hab : α < β) : (0 : SmoothIccSq α β).partialDerivSnd hab = 0 := by
  refine ext_extend fun t ht s hs ↦ ?_
  have h0 : HasDerivWithinAt (fun v ↦ (0 : SmoothIccSq α β).extend t v) 0 (Set.Icc α β) s :=
    (hasDerivWithinAt_const s (Set.Icc α β) (0 : ℝ)).congr
      (fun v _ ↦ by rw [extend_zero]; rfl) (by rw [extend_zero]; rfl)
  rw [partialDerivSnd_extend hab _ ht hs, h0.derivWithin (uniqueDiffOn_Icc hab s hs), extend_zero]
  rfl

@[simp]
theorem partialDerivSnd_add (hab : α < β) (k₁ k₂ : SmoothIccSq α β) :
    (k₁ + k₂).partialDerivSnd hab = k₁.partialDerivSnd hab + k₂.partialDerivSnd hab := by
  refine ext_extend fun t ht s hs ↦ ?_
  have hsum : HasDerivWithinAt (fun v ↦ (k₁ + k₂).extend t v)
      ((k₁.partialDerivSnd hab).extend t s + (k₂.partialDerivSnd hab).extend t s)
      (Set.Icc α β) s := by
    simp only [extend_add, Pi.add_apply]
    exact (k₁.hasDerivWithinAt_snd hab ht hs).add (k₂.hasDerivWithinAt_snd hab ht hs)
  rw [partialDerivSnd_extend hab _ ht hs, hsum.derivWithin (uniqueDiffOn_Icc hab s hs),
    extend_add, Pi.add_apply, Pi.add_apply]

@[simp]
theorem partialDerivSnd_neg (hab : α < β) (k : SmoothIccSq α β) :
    (-k).partialDerivSnd hab = -k.partialDerivSnd hab := by
  refine ext_extend fun t ht s hs ↦ ?_
  have hneg : HasDerivWithinAt (fun v ↦ (-k).extend t v)
      (-(k.partialDerivSnd hab).extend t s) (Set.Icc α β) s := by
    simp only [extend_neg, Pi.neg_apply]
    exact (k.hasDerivWithinAt_snd hab ht hs).neg
  rw [partialDerivSnd_extend hab _ ht hs, hneg.derivWithin (uniqueDiffOn_Icc hab s hs),
    extend_neg, Pi.neg_apply, Pi.neg_apply]

@[simp]
theorem partialDerivSnd_sub (hab : α < β) (k₁ k₂ : SmoothIccSq α β) :
    (k₁ - k₂).partialDerivSnd hab = k₁.partialDerivSnd hab - k₂.partialDerivSnd hab := by
  refine ext_extend fun t ht s hs ↦ ?_
  have hsub : HasDerivWithinAt (fun v ↦ (k₁ - k₂).extend t v)
      ((k₁.partialDerivSnd hab).extend t s - (k₂.partialDerivSnd hab).extend t s)
      (Set.Icc α β) s := by
    simp only [extend_sub, Pi.sub_apply]
    exact (k₁.hasDerivWithinAt_snd hab ht hs).sub (k₂.hasDerivWithinAt_snd hab ht hs)
  rw [partialDerivSnd_extend hab _ ht hs, hsub.derivWithin (uniqueDiffOn_Icc hab s hs),
    extend_sub, Pi.sub_apply, Pi.sub_apply]

@[simp]
theorem partialDerivSnd_smul (hab : α < β) (c : ℝ) (k : SmoothIccSq α β) :
    (c • k).partialDerivSnd hab = c • k.partialDerivSnd hab := by
  refine ext_extend fun t ht s hs ↦ ?_
  have hsmul : HasDerivWithinAt (fun v ↦ (c • k).extend t v)
      (c * (k.partialDerivSnd hab).extend t s) (Set.Icc α β) s := by
    simp only [extend_smul, Pi.smul_apply]
    exact (k.hasDerivWithinAt_snd hab ht hs).const_smul c
  rw [partialDerivSnd_extend hab _ ht hs, hsmul.derivWithin (uniqueDiffOn_Icc hab s hs),
    extend_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]

@[simp]
theorem partialDerivSnd_mul (hab : α < β) (k₁ k₂ : SmoothIccSq α β) :
    (k₁ * k₂).partialDerivSnd hab =
      k₁.partialDerivSnd hab * k₂ + k₁ * k₂.partialDerivSnd hab := by
  refine ext_extend fun t ht s hs ↦ ?_
  have hmul : HasDerivWithinAt (fun v ↦ (k₁ * k₂).extend t v)
      ((k₁.partialDerivSnd hab).extend t s * k₂.extend t s +
        k₁.extend t s * (k₂.partialDerivSnd hab).extend t s) (Set.Icc α β) s := by
    simp only [extend_mul, Pi.mul_apply]
    exact (k₁.hasDerivWithinAt_snd hab ht hs).mul (k₂.hasDerivWithinAt_snd hab ht hs)
  rw [partialDerivSnd_extend hab _ ht hs, hmul.derivWithin (uniqueDiffOn_Icc hab s hs),
    extend_add, extend_mul, extend_mul, Pi.add_apply, Pi.add_apply, Pi.mul_apply, Pi.mul_apply,
    Pi.mul_apply, Pi.mul_apply]

@[simp]
theorem partialDerivSnd_sum {ι : Type*} (hab : α < β) (s : Finset ι) (k : ι → SmoothIccSq α β) :
    (∑ i ∈ s, k i).partialDerivSnd hab = ∑ i ∈ s, (k i).partialDerivSnd hab := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp]
theorem partialDerivSnd_separable (hab : α < β) (a c : SmoothIcc α β) :
    (separable a c).partialDerivSnd hab = separable a (c.deriv hab) := by
  refine ext_extend fun t ht s hs ↦ ?_
  have hsep : HasDerivWithinAt (fun v ↦ (separable a c).extend t v)
      (a.extend t * (c.deriv hab).extend s) (Set.Icc α β) s := by
    simpa only [separable_extend] using (c.hasDerivWithinAt_extend hab hs).const_mul (a.extend t)
  rw [partialDerivSnd_extend hab _ ht hs, hsep.derivWithin (uniqueDiffOn_Icc hab s hs),
    separable_extend]

end SmoothIccSq

end SmoothIccSq

section IntegralOperators

variable {α β : ℝ}

private theorem intervalIntegral_eq_integral_comap (hab : α ≤ β) (f : ℝ → ℝ) :
    ∫ s in α..β, f s =
      ∫ s : Set.Icc α β, f s.1 ∂(Measure.comap Subtype.val volume) := by
  rw [MeasureTheory.integral_subtype_comap measurableSet_Icc f,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private theorem integrable_comap_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc α β)) :
    Integrable (fun s : Set.Icc α β ↦ f s.1) (Measure.comap Subtype.val volume) :=
  (MeasureTheory.integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hf.integrableOn_Icc

private theorem intervalIntegrable_kernel_mul (hab : α ≤ β) (k : SmoothIccSq α β)
    (x : SmoothIcc α β) (t : ℝ) :
    IntervalIntegrable (fun s ↦ k.extend t s * x.extend s) volume α β := by
  by_cases ht : t ∈ Set.Icc α β
  · exact ((k.continuousOn_snd_slice ht).mul x.continuousOn_extend).intervalIntegrable_of_Icc hab
  · have hzero : (fun s ↦ k.extend t s * x.extend s) = 0 := by ext s; simp [ht]
    rw [hzero]
    exact IntervalIntegrable.zero

/-- Smooth function on `[α, β]` obtained by applying the integral operator with kernel `k` to
`x`. -/
noncomputable def integralKernelSmooth (hab : α < β) (k : SmoothIccSq α β)
    (x : SmoothIcc α β) : SmoothIcc α β :=
  SmoothIcc.ofContDiffOn
    (f := fun t ↦ ∫ s in α..β, k.extend t s * x.extend s)
    (by
      have hreg : ContDiffOn ℝ ∞
          (fun t ↦ ∫ s : Set.Icc α β,
            x.extend s.1 • Function.uncurry k.extend (t, s.1)
              ∂(Measure.comap Subtype.val volume))
          (Set.Icc α β) :=
        (convex_Icc α β).contDiffOn_integral_smul_of_contDiffOn
          (integrable_comap_of_continuousOn x.continuousOn_extend)
          continuous_subtype_val (uniqueDiffOn_Icc hab)
          ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hab))
          k.contDiffOn_extend fun t ht s ↦ Set.mk_mem_prod ht s.2
      refine hreg.congr fun t _ ↦ ?_
      rw [intervalIntegral_eq_integral_comap hab.le]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      simp [smul_eq_mul, mul_comm])

@[simp]
theorem integralKernelSmooth_extend (hab : α < β) (k : SmoothIccSq α β)
    (x : SmoothIcc α β) (t : ℝ) :
    (integralKernelSmooth hab k x).extend t = ∫ s in α..β, k.extend t s * x.extend s := by
  by_cases ht : t ∈ Set.Icc α β
  · exact SmoothIcc.ofContDiffOn_extend_of_mem _ ht
  · rw [SmoothIcc.extend_apply_of_notMem _ ht]
    have hzero : (fun s ↦ k.extend t s * x.extend s) = 0 := by ext s; simp [ht]
    rw [hzero, Pi.zero_def, intervalIntegral.integral_zero]

theorem hasDerivWithinAt_integralKernelSmooth (hab : α < β) (k : SmoothIccSq α β)
    (x : SmoothIcc α β) {t : ℝ} (ht : t ∈ Set.Icc α β) :
    HasDerivWithinAt (fun u ↦ ∫ s in α..β, k.extend u s * x.extend s)
      (∫ s in α..β, (k.partialDerivFst hab).extend t s * x.extend s) (Set.Icc α β) t := by
  let μI : Measure (Set.Icc α β) := Measure.comap Subtype.val volume
  let W : Set (ℝ × ℝ) := Set.Icc α β ×ˢ Set.Icc α β
  have hW : UniqueDiffOn ℝ W := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hab)
  have hfderiv : HasFDerivWithinAt
      (fun u ↦ ∫ s : Set.Icc α β,
        x.extend s.1 • Function.uncurry k.extend (u, s.1) ∂μI)
      (∫ s : Set.Icc α β,
        x.extend s.1 • fderivWithin ℝ (fun u ↦ k.extend u s.1) (Set.Icc α β) t ∂μI)
      (Set.Icc α β) t :=
    (convex_Icc α β).hasFDerivWithinAt_integral_smul_of_contDiffOn
      (integrable_comap_of_continuousOn x.continuousOn_extend)
      continuous_subtype_val hW (k.contDiffOn_extend.of_le (by simp))
      (fun u hu s ↦ Set.mk_mem_prod hu s.2) ht (uniqueDiffOn_Icc hab t ht)
  have hcongr : (fun u ↦ ∫ s : Set.Icc α β,
      x.extend s.1 • Function.uncurry k.extend (u, s.1) ∂μI) =
      fun u ↦ ∫ s in α..β, k.extend u s * x.extend s := by
    ext u
    rw [intervalIntegral_eq_integral_comap hab.le]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  have hderiv : HasDerivWithinAt (fun u ↦ ∫ s in α..β, k.extend u s * x.extend s)
      ((∫ s : Set.Icc α β,
        x.extend s.1 • fderivWithin ℝ (fun u ↦ k.extend u s.1) (Set.Icc α β) t ∂μI) 1)
      (Set.Icc α β) t := by
    simpa only [hcongr] using hfderiv.hasDerivWithinAt
  have hint_deriv : Integrable
      (fun s : Set.Icc α β ↦
        x.extend s.1 • fderivWithin ℝ (fun u ↦ k.extend u s.1) (Set.Icc α β) t)
      μI := by
    let D : ℝ → ℝ →L[ℝ] ℝ := fun s ↦
      (fderivWithin ℝ (Function.uncurry k.extend) W (t, s)).comp (.inl ℝ ℝ ℝ)
    have hDcont : ContinuousOn D (Set.Icc α β) :=
      (ContinuousLinearMap.precomp ℝ (.inl ℝ ℝ ℝ)).continuous.comp_continuousOn
        ((k.contDiffOn_extend.continuousOn_fderivWithin hW (by simp)).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ Set.mk_mem_prod ht hs)
    have hInt : Integrable (fun s : Set.Icc α β ↦ x.extend s.1 • D s.1) μI :=
      integrable_comap_of_continuousOn (x.continuousOn_extend.smul hDcont)
    refine hInt.congr (ae_of_all _ fun s ↦ ?_)
    have hpart : HasFDerivWithinAt (fun u ↦ k.extend u s.1) (D s.1) (Set.Icc α β) t :=
      (k.contDiffOn_extend.differentiableOn (by simp) (t, s.1)
        (Set.mk_mem_prod ht s.2)).hasFDerivWithinAt.comp t
          (hasFDerivAt_prodMk_left t s.1).hasFDerivWithinAt
          fun u hu ↦ Set.mk_mem_prod hu s.2
    dsimp only
    rw [hpart.fderivWithin (uniqueDiffOn_Icc hab t ht)]
  have hval : (∫ s : Set.Icc α β,
      x.extend s.1 • fderivWithin ℝ (fun u ↦ k.extend u s.1) (Set.Icc α β) t ∂μI) 1 =
      ∫ s in α..β, (k.partialDerivFst hab).extend t s * x.extend s := by
    rw [ContinuousLinearMap.integral_apply hint_deriv, intervalIntegral_eq_integral_comap hab.le]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [smul_apply, smul_eq_mul, fderivWithin_derivWithin]
    rw [← k.partialDerivFst_extend hab ht s.2, mul_comm]
  rwa [hval] at hderiv

theorem deriv_integralKernelSmooth (hab : α < β) (k : SmoothIccSq α β) (x : SmoothIcc α β)
    {t : ℝ} (ht : t ∈ Set.Icc α β) :
    derivWithin (fun u ↦ ∫ s in α..β, k.extend u s * x.extend s) (Set.Icc α β) t =
      ∫ s in α..β, (k.partialDerivFst hab).extend t s * x.extend s :=
  (hasDerivWithinAt_integralKernelSmooth hab k x ht).derivWithin (uniqueDiffOn_Icc hab t ht)

@[simp]
theorem deriv_integralKernelSmooth_eq (hab : α < β) (k : SmoothIccSq α β) (x : SmoothIcc α β) :
    (integralKernelSmooth hab k x).deriv hab =
      integralKernelSmooth hab (k.partialDerivFst hab) x := by
  refine SmoothIcc.ext_extend fun t ht ↦ ?_
  have hcongr : derivWithin (integralKernelSmooth hab k x).extend (Set.Icc α β) t =
      derivWithin (fun u ↦ ∫ s in α..β, k.extend u s * x.extend s) (Set.Icc α β) t :=
    derivWithin_congr (fun u _ ↦ integralKernelSmooth_extend hab k x u)
      (integralKernelSmooth_extend hab k x t)
  rw [SmoothIcc.deriv_extend_eq hab _ ht, hcongr, deriv_integralKernelSmooth hab k x ht,
    integralKernelSmooth_extend]

/-- Linear integral operator `(Ax)(t) = ∫ s in α..β, k(t, s) * x(s) ds` on `SmoothIcc α β`. -/
noncomputable def integralKernelOp (hab : α < β) (k : SmoothIccSq α β) :
    Module.End ℝ (SmoothIcc α β) where
  toFun := integralKernelSmooth hab k
  map_add' x y := by
    refine SmoothIcc.ext_extend fun t _ ↦ ?_
    simp only [integralKernelSmooth_extend, SmoothIcc.extend_add, Pi.add_apply, mul_add]
    exact intervalIntegral.integral_add
      (intervalIntegrable_kernel_mul hab.le k x t)
      (intervalIntegrable_kernel_mul hab.le k y t)
  map_smul' c x := by
    refine SmoothIcc.ext_extend fun t _ ↦ ?_
    rw [RingHom.id_apply, integralKernelSmooth_extend]
    have hsmul :
        (c • integralKernelSmooth hab k x).extend t =
          c * ∫ s in α..β, k.extend t s * x.extend s := by
      rw [SmoothIcc.extend_smul, Pi.smul_apply, smul_eq_mul, integralKernelSmooth_extend]
    rw [hsmul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [SmoothIcc.extend_smul, Pi.smul_apply, smul_eq_mul]
    ring

@[simp]
theorem integralKernelOp_apply (hab : α < β) (k : SmoothIccSq α β) (x : SmoothIcc α β) :
    integralKernelOp hab k x = integralKernelSmooth hab k x := rfl

theorem integralKernelOp_apply_extend (hab : α < β) (k : SmoothIccSq α β)
    (x : SmoothIcc α β) (t : ℝ) :
    (integralKernelOp hab k x).extend t = ∫ s in α..β, k.extend t s * x.extend s :=
  integralKernelSmooth_extend hab k x t

@[simp]
theorem integralKernelOp_zero (hab : α < β) :
    integralKernelOp hab (0 : SmoothIccSq α β) = 0 := by
  ext x t
  rw [LinearMap.zero_apply, SmoothIcc.zero_apply, ← SmoothIcc.extend_coe,
    integralKernelOp_apply_extend]
  simp

@[simp]
theorem integralKernelOp_add (hab : α < β) (k₁ k₂ : SmoothIccSq α β) :
    integralKernelOp hab (k₁ + k₂) = integralKernelOp hab k₁ + integralKernelOp hab k₂ := by
  ext x t
  rw [LinearMap.add_apply, SmoothIcc.add_apply, ← SmoothIcc.extend_coe,
    ← SmoothIcc.extend_coe, ← SmoothIcc.extend_coe, integralKernelOp_apply_extend,
    integralKernelOp_apply_extend, integralKernelOp_apply_extend]
  simp only [SmoothIccSq.extend_add, Pi.add_apply, add_mul]
  exact intervalIntegral.integral_add
    (intervalIntegrable_kernel_mul hab.le k₁ x t.1)
    (intervalIntegrable_kernel_mul hab.le k₂ x t.1)

@[simp]
theorem integralKernelOp_smul (hab : α < β) (c : ℝ) (k : SmoothIccSq α β) :
    integralKernelOp hab (c • k) = c • integralKernelOp hab k := by
  ext x t
  rw [LinearMap.smul_apply, SmoothIcc.smul_apply, ← SmoothIcc.extend_coe,
    ← SmoothIcc.extend_coe, integralKernelOp_apply_extend, integralKernelOp_apply_extend]
  simp only [SmoothIccSq.extend_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact intervalIntegral.integral_const_mul c _

theorem mulDiffOp_integralKernelOp_extend (hab : α < β) (b x : SmoothIcc α β)
    (k : SmoothIccSq α β) (t : ℝ) :
    (mulDiffOp hab b (integralKernelOp hab k x)).extend t =
      b.extend t * ∫ s in α..β, (k.partialDerivFst hab).extend t s * x.extend s := by
  rw [mulDiffOp_apply_extend_eq, integralKernelOp_apply, deriv_integralKernelSmooth_eq,
    integralKernelSmooth_extend]

/-- Composition of two smooth kernels on `[α, β] × [α, β]`. -/
noncomputable def kernelComp (hab : α < β) (k₁ k₂ : SmoothIccSq α β) : SmoothIccSq α β :=
  SmoothIccSq.ofContDiffOn
    (k := fun t s ↦ ∫ τ in α..β, k₁.extend t τ * k₂.extend τ s)
    (by
      let μI : Measure (Set.Icc α β) := Measure.comap Subtype.val volume
      let W : Set ((ℝ × ℝ) × ℝ) := (Set.Icc α β ×ˢ Set.Icc α β) ×ˢ Set.Icc α β
      have hW : UniqueDiffOn ℝ W :=
        ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hab)).prod (uniqueDiffOn_Icc hab)
      have hk₁ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ k₁.extend q.1.1 q.2) W :=
        k₁.contDiffOn_extend.comp
          ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
          fun q hq ↦ Set.mk_mem_prod hq.1.1 hq.2
      have hk₂ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ k₂.extend q.2 q.1.2) W :=
        k₂.contDiffOn_extend.comp
          (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
          fun q hq ↦ Set.mk_mem_prod hq.2 hq.1.2
      have hreg : ContDiffOn ℝ ∞
          (fun p : ℝ × ℝ ↦ ∫ τ : Set.Icc α β,
            (1 : ℝ) • (k₁.extend p.1 τ.1 * k₂.extend τ.1 p.2) ∂μI)
          (Set.Icc α β ×ˢ Set.Icc α β) :=
        ((convex_Icc α β).prod (convex_Icc α β)).contDiffOn_integral_smul_of_contDiffOn
          (integrable_comap_of_continuousOn continuousOn_const) continuous_subtype_val
          ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hab)) hW (hk₁.mul hk₂)
          fun p hp τ ↦ Set.mk_mem_prod hp τ.2
      refine hreg.congr fun p _ ↦ ?_
      rw [Function.uncurry_apply_pair, intervalIntegral_eq_integral_comap hab.le]
      simp only [one_smul]
      rfl)

theorem kernelComp_extend (hab : α < β) (k₁ k₂ : SmoothIccSq α β) (t s : ℝ) :
    (kernelComp hab k₁ k₂).extend t s = ∫ τ in α..β, k₁.extend t τ * k₂.extend τ s := by
  by_cases ht : t ∈ Set.Icc α β <;> by_cases hs : s ∈ Set.Icc α β
  · exact SmoothIccSq.ofContDiffOn_extend_of_mem _ ht hs
  · rw [SmoothIccSq.extend_apply_of_notMem_snd _ hs]
    have hzero : (fun τ ↦ k₁.extend t τ * k₂.extend τ s) = 0 := by ext τ; simp [hs]
    rw [hzero, Pi.zero_def, intervalIntegral.integral_zero]
  · rw [SmoothIccSq.extend_apply_of_notMem_fst _ ht]
    have hzero : (fun τ ↦ k₁.extend t τ * k₂.extend τ s) = 0 := by ext τ; simp [ht]
    rw [hzero, Pi.zero_def, intervalIntegral.integral_zero]
  · rw [SmoothIccSq.extend_apply_of_notMem_fst _ ht]
    have hzero : (fun τ ↦ k₁.extend t τ * k₂.extend τ s) = 0 := by ext τ; simp [ht]
    rw [hzero, Pi.zero_def, intervalIntegral.integral_zero]

/-- Iterated kernels `k_m` defined recursively by `k_0 = k` and
`k_{m+1}(t, s) = ∫ τ in α..β, k(t, τ) * k_m(τ, s) dτ`. -/
noncomputable def iteratedKernel (hab : α < β) (k : SmoothIccSq α β) : ℕ → SmoothIccSq α β
  | 0 => k
  | m + 1 => kernelComp hab k (iteratedKernel hab k m)

@[simp]
theorem iteratedKernel_zero (hab : α < β) (k : SmoothIccSq α β) :
    iteratedKernel hab k 0 = k := rfl

theorem iteratedKernel_succ (hab : α < β) (k : SmoothIccSq α β) (m : ℕ) :
    iteratedKernel hab k (m + 1) = kernelComp hab k (iteratedKernel hab k m) := rfl

theorem iteratedKernel_succ_extend (hab : α < β) (k : SmoothIccSq α β) (m : ℕ) (t s : ℝ) :
    (iteratedKernel hab k (m + 1)).extend t s =
      ∫ τ in α..β, k.extend t τ * (iteratedKernel hab k m).extend τ s :=
  kernelComp_extend hab k (iteratedKernel hab k m) t s

/-- The `(m + 1)`-st power of `integralKernelOp hab k` is the integral operator with kernel
`iteratedKernel hab k m`. -/
theorem pow_integralKernelOp (hab : α < β) (k : SmoothIccSq α β) (m : ℕ) (x : SmoothIcc α β)
    (t : ℝ) :
    ((integralKernelOp hab k ^ (m + 1)) x).extend t =
      ∫ s in α..β, (iteratedKernel hab k m).extend t s * x.extend s := by
  induction m generalizing t with
  | zero =>
    rw [zero_add, pow_one, iteratedKernel_zero, integralKernelOp_apply_extend]
  | succ m ih =>
    have hmul :
        (integralKernelOp hab k ^ (m + 2)) x =
          integralKernelOp hab k ((integralKernelOp hab k ^ (m + 1)) x) := by
      rw [pow_succ']
      rfl
    rw [hmul, integralKernelOp_apply_extend]
    have hcongr1 :
        ∫ τ in α..β, k.extend t τ * ((integralKernelOp hab k ^ (m + 1)) x).extend τ =
          ∫ τ in α..β, ∫ s in α..β,
            k.extend t τ * ((iteratedKernel hab k m).extend τ s * x.extend s) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [ih τ, intervalIntegral.integral_const_mul]
    rw [hcongr1]
    have hassoc :
        ∫ τ in α..β, ∫ s in α..β,
          k.extend t τ * ((iteratedKernel hab k m).extend τ s * x.extend s) =
        ∫ τ in α..β, ∫ s in α..β,
          (k.extend t τ * (iteratedKernel hab k m).extend τ s) * x.extend s := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    rw [hassoc]
    have hint : IntegrableOn
        (Function.uncurry fun τ s ↦
          (k.extend t τ * (iteratedKernel hab k m).extend τ s) * x.extend s)
        (Set.uIoc α β ×ˢ Set.uIoc α β) := by
      by_cases ht : t ∈ Set.Icc α β
      · have hcont : ContinuousOn
            (Function.uncurry fun τ s ↦
              (k.extend t τ * (iteratedKernel hab k m).extend τ s) * x.extend s)
            (Set.Icc α β ×ˢ Set.Icc α β) :=
          (((k.continuousOn_snd_slice ht).comp continuousOn_fst
              fun _ hp ↦ (Set.mem_prod.mp hp).1).mul
            (iteratedKernel hab k m).continuousOn_extend).mul
              (x.continuousOn_extend.comp continuousOn_snd
                fun _ hp ↦ (Set.mem_prod.mp hp).2)
        refine (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
        have hsub : Set.uIoc α β ⊆ Set.Icc α β := by
          rw [Set.uIoc_of_le hab.le]
          exact Set.Ioc_subset_Icc_self
        exact Set.prod_mono hsub hsub
      · have hzero : (Function.uncurry fun τ s ↦
            (k.extend t τ * (iteratedKernel hab k m).extend τ s) * x.extend s) = 0 := by
          ext ⟨τ, s⟩
          simp [ht]
        rw [hzero]
        exact integrableOn_zero
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, iteratedKernel_succ_extend]

/-- Weighted sum of iterated kernels `∑ j ∈ Finset.Icc 1 m, F.coeff j • k_{j-1}` associated
with a polynomial `F`. -/
noncomputable def polyKernelSum (hab : α < β) (k : SmoothIccSq α β) (F : Polynomial ℝ)
    (m : ℕ) : SmoothIccSq α β :=
  ∑ j ∈ Finset.Icc 1 m, F.coeff j • iteratedKernel hab k (j - 1)

theorem polyKernelSum_extend (hab : α < β) (k : SmoothIccSq α β) (F : Polynomial ℝ)
    (m : ℕ) (t s : ℝ) :
    (polyKernelSum hab k F m).extend t s =
      ∑ j ∈ Finset.Icc 1 m, F.coeff j * (iteratedKernel hab k (j - 1)).extend t s := by
  simp [polyKernelSum]

/-- Explicit kernel representation for the polynomial action `Polynomial.aeval (integralKernelOp
hab k) F x` on `SmoothIcc α β`. -/
theorem aeval_integralKernelOp_extend (hab : α < β) (k : SmoothIccSq α β) (F : Polynomial ℝ)
    (x : SmoothIcc α β) (t : ℝ) :
    (Polynomial.aeval (integralKernelOp hab k) F x).extend t =
      F.coeff 0 * x.extend t +
        ∫ s in α..β, (polyKernelSum hab k F F.natDegree).extend t s * x.extend s := by
  rw [Polynomial.aeval_eq_sum_range, LinearMap.coe_sum, Finset.sum_apply, SmoothIcc.extend_sum,
    Finset.sum_apply, Finset.sum_range_succ']
  simp only [pow_zero, LinearMap.smul_apply, one_apply_eq_self]
  have hconst : (F.coeff 0 • x).extend t = F.coeff 0 * x.extend t := by
    rw [SmoothIcc.extend_smul, Pi.smul_apply, smul_eq_mul]
  rw [hconst, add_comm]
  congr 1
  have hsum :
      ∑ j ∈ Finset.range F.natDegree,
          (F.coeff (j + 1) • (integralKernelOp hab k ^ (j + 1)) x).extend t =
        ∑ j ∈ Finset.Icc 1 F.natDegree,
          ∫ s in α..β, (F.coeff j * (iteratedKernel hab k (j - 1)).extend t s) * x.extend s := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [SmoothIcc.extend_smul, Pi.smul_apply, smul_eq_mul,
        pow_integralKernelOp, Nat.add_sub_cancel, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
  rw [hsum, ← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [polyKernelSum_extend, Finset.sum_mul]
  · intro j _
    simpa only [mul_assoc] using
      (intervalIntegrable_kernel_mul hab.le (iteratedKernel hab k (j - 1)) x t).const_mul
        (F.coeff j)

end IntegralOperators

end Papers.arxiv_2307_08028
