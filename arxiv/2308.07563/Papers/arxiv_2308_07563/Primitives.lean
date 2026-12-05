module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean P. Carney, Milica Dussinger, Bjorn
   Engquist, "On the nature of the boundary resonance error in numerical homogenization and its
   reduction", arXiv:2308.07563 (v1), https://arxiv.org/abs/2308.07563. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Zero-Mean Iterated Primitives and Periodic Arithmetic Averages

This module formalizes the zero-mean iterated primitives $g^{[k]}$ of continuous functions on
$\mathbb{R}$, their regularity, $1$-periodicity, parity, and uniform norm bounds, together with
the $O(\varepsilon / \eta)$ bound for unsmoothed arithmetic averages of $1$-periodic mean-zero
oscillatory functions.

## Main declarations

* `Papers.arxiv_2308_07563.unitPeriodMean`: arithmetic mean $\langle f \rangle$ on $[0, 1]$.
* `Papers.arxiv_2308_07563.supNormR`: uniform norm $\sup_{x \in \mathbb{R}} |f(x)|$.
* `Papers.arxiv_2308_07563.supNormIcc`: uniform norm $\sup_{x \in [a, b]} |f(x)|$ on $[a, b]$.
* `Papers.arxiv_2308_07563.zeroMeanPrimitiveConst`: additive normalization constant $c_{k+1}$.
* `Papers.arxiv_2308_07563.zeroMeanPrimitive`: iterated zero-mean primitive $g^{[k]}$.
* `Papers.arxiv_2308_07563.zeroMeanPrimitive_one_properties`: continuity, $1$-periodicity,
  zero-mean property, and boundedness of $g^{[1]}$ for continuous $1$-periodic mean-zero $g$.
* `Papers.arxiv_2308_07563.incorrect_arith_avg_bound`: exact fractional-period reduction and
  $O(\varepsilon / \eta)$ bound for the unsmoothed average over $[0, \eta]$.

## Source correspondence

* `averaging_kernels.tex`, `\label{dfn:primitive}` (`arXiv:2308.07563v1`): `zeroMeanPrimitive`,
  `zeroMeanPrimitiveConst`.
* `averaging_kernels.tex`, `\label{lemma:primitives}` and `appendix_proofs.tex` lines 1--11
  (`arXiv:2308.07563v1`): `continuous_zeroMeanPrimitive`, `periodic_zeroMeanPrimitive_one`,
  `bdd_zeroMeanPrimitive_one`, `zeroMeanPrimitive_one_properties`.
* `averaging_kernels.tex`, `\label{eq:arith_averaging_bound}` (`arXiv:2308.07563v1`):
  `incorrect_arith_avg_eq_fract`, `incorrect_arith_avg_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_07563

open MeasureTheory Set Function intervalIntegral

/-! ### Uniform norms and unit-period arithmetic averages -/

/-- Arithmetic average $\langle f \rangle = \int_0^1 f(s)\,ds$ over one unit period. -/
noncomputable def unitPeriodMean (f : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, f s

theorem unitPeriodMean_def (f : ℝ → ℝ) :
    unitPeriodMean f = ∫ s in (0 : ℝ)..1, f s := by rfl

/-- Uniform supremum norm $\sup_{x \in \mathbb{R}} |f(x)|$ of a real function on $\mathbb{R}$. -/
noncomputable def supNormR (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' Set.univ)

theorem supNormR_def (f : ℝ → ℝ) :
    supNormR f = sSup ((fun x ↦ |f x|) '' Set.univ) := by rfl

/-- Uniform supremum norm $\sup_{x \in [a, b]} |f(x)|$ on a closed interval $[a, b]$. -/
noncomputable def supNormIcc (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' Set.Icc a b)

theorem supNormIcc_def (a b : ℝ) (f : ℝ → ℝ) :
    supNormIcc a b f = sSup ((fun x ↦ |f x|) '' Set.Icc a b) := by rfl

/-- A continuous periodic function with positive period is globally bounded in absolute value. -/
theorem bddAbove_abs_range_of_periodic {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf : Continuous f)
    (hper : Periodic f T) :
    BddAbove ((fun x ↦ |f x|) '' Set.univ) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image hf.abs.continuousOn
  refine ⟨M, ?_⟩
  rintro _ ⟨x, -, rfl⟩
  have hmem : Int.fract (x / T) * T ∈ Set.Icc (0 : ℝ) T :=
    mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T x hT)
  have hfx : f x = f (Int.fract (x / T) * T) := by
    conv_lhs => rw [← Int.fract_div_mul_self_add_zsmul_eq T x hT.ne']
    exact (hper.zsmul ⌊x / T⌋) (Int.fract (x / T) * T)
  dsimp only
  rw [hfx]
  exact hM (mem_image_of_mem (fun y ↦ |f y|) hmem)

/-- Pointwise bound $|f(x)| \le \sup_{y \in \mathbb{R}} |f(y)|$ for continuous $1$-periodic $f$. -/
theorem abs_le_supNormR_of_periodic {f : ℝ → ℝ} (hf : Continuous f) (hper : Periodic f 1)
    (x : ℝ) : |f x| ≤ supNormR f :=
  le_csSup (bddAbove_abs_range_of_periodic one_pos hf hper) ⟨x, trivial, rfl⟩

/-- Nonnegativity of `supNormR` for continuous $1$-periodic functions. -/
theorem supNormR_nonneg_of_periodic {f : ℝ → ℝ} (hf : Continuous f) (hper : Periodic f 1) :
    0 ≤ supNormR f :=
  (abs_nonneg (f 0)).trans (abs_le_supNormR_of_periodic hf hper 0)

/-- Least-upper-bound inequality for `supNormR` given a uniform bound. -/
theorem supNormR_le_of_forall_abs_le {f : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    supNormR f ≤ M := by
  refine csSup_le ⟨|f 0|, ⟨0, trivial, rfl⟩⟩ ?_
  rintro _ ⟨x, -, rfl⟩
  exact hM x

@[simp]
theorem supNormR_const (c : ℝ) : supNormR (fun _ ↦ c) = |c| := by
  apply le_antisymm
  · exact supNormR_le_of_forall_abs_le (fun _ ↦ le_rfl)
  · exact le_csSup ⟨|c|, by rintro _ ⟨_, -, rfl⟩; exact le_rfl⟩ ⟨0, trivial, rfl⟩

/-- Pointwise bound $|f(x)| \le \sup_{y \in [a, b]} |f(y)|$ on a compact interval $[a, b]$. -/
theorem abs_le_supNormIcc {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) : |f x| ≤ supNormIcc a b f :=
  le_csSup (isCompact_Icc.bddAbove_image hf.abs) ⟨x, hx, rfl⟩

/-- Nonnegativity of `supNormIcc a b f` when $a \le b$ and $f$ is continuous on $[a, b]$. -/
theorem supNormIcc_nonneg {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : 0 ≤ supNormIcc a b f :=
  (abs_nonneg (f a)).trans (abs_le_supNormIcc hf (left_mem_Icc.mpr hab))

/-- Least-upper-bound inequality for `supNormIcc a b f` when $a \le b$. -/
theorem supNormIcc_le_of_forall_abs_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) : supNormIcc a b f ≤ M := by
  refine csSup_le ⟨|f a|, ⟨a, left_mem_Icc.mpr hab, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

/-- The unit-period mean is bounded in magnitude by `supNormR f`. -/
theorem abs_unitPeriodMean_le_supNormR {f : ℝ → ℝ} (hf : Continuous f) (hper : Periodic f 1) :
    |unitPeriodMean f| ≤ supNormR f := by
  rw [unitPeriodMean_def]
  have hbound : ∀ x ∈ uIoc (0 : ℝ) 1, ‖f x‖ ≤ supNormR f := fun x _ ↦ by
    simpa [Real.norm_eq_abs] using abs_le_supNormR_of_periodic hf hper x
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa [Real.norm_eq_abs] using h

/-! ### Iterated zero-mean primitives -/

/-- Normalization constant $c = -\int_0^1 \left(\int_0^t h(s)\,ds\right) dt$ ensuring that
$x \mapsto \int_0^x h(s)\,ds + c$ has zero integral on $[0, 1]$. -/
noncomputable def zeroMeanPrimitiveConst (h : ℝ → ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, h s)

theorem zeroMeanPrimitiveConst_def (h : ℝ → ℝ) :
    zeroMeanPrimitiveConst h = -∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, h s) := by rfl

/-- Iterated zero-mean primitive $g^{[k]}$ of $g : \mathbb{R} \to \mathbb{R}$:
$g^{[0]}(x) = g(x)$ and $g^{[k+1]}(x) = \int_0^x g^{[k]}(s)\,ds + c_{k+1}$, where $c_{k+1}$ is
chosen so that $\int_0^1 g^{[k+1]}(s)\,ds = 0$. -/
noncomputable def zeroMeanPrimitive (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => g
  | k + 1 => fun x ↦
      (∫ s in (0 : ℝ)..x, zeroMeanPrimitive g k s) +
        zeroMeanPrimitiveConst (zeroMeanPrimitive g k)

@[simp]
theorem zeroMeanPrimitive_zero (g : ℝ → ℝ) : zeroMeanPrimitive g 0 = g := by rfl

@[simp]
theorem zeroMeanPrimitive_zero_apply (g : ℝ → ℝ) (x : ℝ) :
    zeroMeanPrimitive g 0 x = g x := by rfl

theorem zeroMeanPrimitive_succ_apply (g : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    zeroMeanPrimitive g (k + 1) x =
      (∫ s in (0 : ℝ)..x, zeroMeanPrimitive g k s) +
        zeroMeanPrimitiveConst (zeroMeanPrimitive g k) := by rfl

/-- Continuity of all iterated primitives $g^{[k]}$ of a continuous function $g$. -/
theorem continuous_zeroMeanPrimitive {g : ℝ → ℝ} (hg : Continuous g) (k : ℕ) :
    Continuous (zeroMeanPrimitive g k) := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    have hprim : Continuous (fun x ↦ ∫ s in (0 : ℝ)..x, zeroMeanPrimitive g k s) :=
      intervalIntegral.continuous_primitive (fun a b ↦ ih.intervalIntegrable a b) 0
    exact hprim.add continuous_const

/-- Pointwise derivative $\frac{d}{dx} g^{[k+1]}(x) = g^{[k]}(x)$ for continuous $g$. -/
theorem hasDerivAt_zeroMeanPrimitive_succ {g : ℝ → ℝ} (hg : Continuous g) (k : ℕ) (x : ℝ) :
    HasDerivAt (zeroMeanPrimitive g (k + 1)) (zeroMeanPrimitive g k x) x := by
  have ih := continuous_zeroMeanPrimitive hg k
  have h1 : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, zeroMeanPrimitive g k s)
      (zeroMeanPrimitive g k x) x :=
    intervalIntegral.integral_hasStrictDerivAt_right (ih.intervalIntegrable 0 x)
      (ih.stronglyMeasurableAtFilter volume (nhds x)) ih.continuousAt |>.hasDerivAt
  have heq : zeroMeanPrimitive g (k + 1) =
      fun y ↦ (∫ s in (0 : ℝ)..y, zeroMeanPrimitive g k s) +
        zeroMeanPrimitiveConst (zeroMeanPrimitive g k) := by
    funext y
    exact zeroMeanPrimitive_succ_apply g k y
  rw [heq]
  exact h1.add_const (zeroMeanPrimitiveConst (zeroMeanPrimitive g k))

/-- Smoothness $g^{[k]} \in C^k(\mathbb{R})$ of the $k$-th zero-mean primitive of continuous $g$. -/
theorem contDiff_zeroMeanPrimitive {g : ℝ → ℝ} (hg : Continuous g) (k : ℕ) :
    ContDiff ℝ k (zeroMeanPrimitive g k) := by
  induction k with
  | zero => exact contDiff_zero.mpr hg
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_zeroMeanPrimitive_succ hg k x).differentiableAt, by simp, ?_⟩
    have hderiv : deriv (zeroMeanPrimitive g (k + 1)) = zeroMeanPrimitive g k :=
      funext fun x ↦ (hasDerivAt_zeroMeanPrimitive_succ hg k x).deriv
    rwa [hderiv]

/-- Iterated derivative identity $\frac{d^m}{dx^m} g^{[m + n]}(x) = g^{[n]}(x)$. -/
theorem iteratedDeriv_zeroMeanPrimitive_add {g : ℝ → ℝ} (hg : Continuous g) (m n : ℕ) :
    iteratedDeriv m (zeroMeanPrimitive g (m + n)) = zeroMeanPrimitive g n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', Nat.succ_add]
    have hderiv : deriv (zeroMeanPrimitive g (m + n + 1)) = zeroMeanPrimitive g (m + n) :=
      funext fun x ↦ (hasDerivAt_zeroMeanPrimitive_succ hg (m + n) x).deriv
    rw [hderiv, ih n]

/-- Iterated derivative identity $\frac{d^k}{dx^k} g^{[k]}(x) = g(x)$ for continuous $g$. -/
theorem iteratedDeriv_zeroMeanPrimitive {g : ℝ → ℝ} (hg : Continuous g) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (zeroMeanPrimitive g k) x = g x := by
  have h := congrFun (iteratedDeriv_zeroMeanPrimitive_add hg k 0) x
  simpa using h

/-- Every positive-order primitive $g^{[k+1]}$ has unit-period mean zero:
$\int_0^1 g^{[k+1]}(s)\,ds = 0$. -/
theorem unitPeriodMean_zeroMeanPrimitive_succ {g : ℝ → ℝ} (hg : Continuous g) (k : ℕ) :
    unitPeriodMean (zeroMeanPrimitive g (k + 1)) = 0 := by
  rw [unitPeriodMean_def]
  have ih := continuous_zeroMeanPrimitive hg k
  have hprim : Continuous (fun x ↦ ∫ s in (0 : ℝ)..x, zeroMeanPrimitive g k s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ ih.intervalIntegrable a b) 0
  simp only [zeroMeanPrimitive_succ_apply, zeroMeanPrimitiveConst_def]
  rw [intervalIntegral.integral_add (hprim.intervalIntegrable 0 1) intervalIntegrable_const]
  simp

/-- The primitive $x \mapsto \int_0^x g(s)\,ds$ of a continuous $1$-periodic mean-zero function is
$1$-periodic. -/
theorem periodic_primitive_of_unitPeriodMean_zero {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Periodic g 1) (hmean : unitPeriodMean g = 0) :
    Periodic (fun x ↦ ∫ s in (0 : ℝ)..x, g s) 1 := by
  intro x
  dsimp only
  rw [hper.intervalIntegral_add_eq_add 0 x (fun a b ↦ hg.intervalIntegrable a b)]
  rw [zero_add, ← unitPeriodMean_def, hmean, add_zero]

/-- If $g \in C(\mathbb{R})$ is $1$-periodic and mean-zero, then $g^{[1]}$ is $1$-periodic. -/
theorem periodic_zeroMeanPrimitive_one {g : ℝ → ℝ} (hg : Continuous g) (hper : Periodic g 1)
    (hmean : unitPeriodMean g = 0) :
    Periodic (zeroMeanPrimitive g 1) 1 := by
  intro x
  simp only [zeroMeanPrimitive_succ_apply, zeroMeanPrimitive_zero]
  have hp := periodic_primitive_of_unitPeriodMean_zero hg hper hmean x
  dsimp only at hp
  rw [hp]

/-- All iterated primitives $g^{[k]}$ of a continuous $1$-periodic mean-zero function are
$1$-periodic. -/
theorem periodic_zeroMeanPrimitive {g : ℝ → ℝ} (hg : Continuous g) (hper : Periodic g 1)
    (hmean : unitPeriodMean g = 0) (k : ℕ) :
    Periodic (zeroMeanPrimitive g k) 1 := by
  induction k with
  | zero => exact hper
  | succ k ih =>
    have hmean_k : unitPeriodMean (zeroMeanPrimitive g k) = 0 := by
      cases k with
      | zero => simpa using hmean
      | succ m => exact unitPeriodMean_zeroMeanPrimitive_succ hg m
    intro x
    simp only [zeroMeanPrimitive_succ_apply]
    have hp := periodic_primitive_of_unitPeriodMean_zero (continuous_zeroMeanPrimitive hg k) ih
      hmean_k x
    dsimp only at hp
    rw [hp]

/-- Sharp fluctuation bound $\left|\int_0^x g(s)\,ds\right| \le \frac{1}{2} \|g\|_\infty$
for any continuous $1$-periodic mean-zero function $g$. -/
theorem abs_integral_zero_to_le_half_supNormR {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Periodic g 1) (hmean : unitPeriodMean g = 0) (x : ℝ) :
    |∫ s in (0 : ℝ)..x, g s| ≤ (1 / 2 : ℝ) * supNormR g := by
  have hprim_per := periodic_primitive_of_unitPeriodMean_zero hg hper hmean
  have hfx : (∫ s in (0 : ℝ)..x, g s) = ∫ s in (0 : ℝ)..Int.fract x, g s := by
    conv_lhs => rw [← Int.fract_add_floor x]
    simpa [mul_one] using (hprim_per.int_mul ⌊x⌋) (Int.fract x)
  rw [hfx]
  set u := Int.fract x
  have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hu1 : u ≤ 1 := (Int.fract_lt_one x).le
  have hM0 : 0 ≤ supNormR g := supNormR_nonneg_of_periodic hg hper
  by_cases hu_half : u ≤ 1 / 2
  · have hb : ∀ s ∈ uIoc (0 : ℝ) u, ‖g s‖ ≤ supNormR g := fun s _ ↦ by
      simpa [Real.norm_eq_abs] using abs_le_supNormR_of_periodic hg hper s
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu0] at hle
    exact hle.trans (by nlinarith)
  · push Not at hu_half
    have hsplit : (∫ s in (0 : ℝ)..u, g s) + (∫ s in u..1, g s) = 0 := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 u)
        (hg.intervalIntegrable u 1), ← unitPeriodMean_def, hmean]
    have heq : (∫ s in (0 : ℝ)..u, g s) = -∫ s in u..1, g s := eq_neg_of_add_eq_zero_left hsplit
    rw [heq, abs_neg]
    have hb : ∀ s ∈ uIoc u 1, ‖g s‖ ≤ supNormR g := fun s _ ↦ by
      simpa [Real.norm_eq_abs] using abs_le_supNormR_of_periodic hg hper s
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    rw [Real.norm_eq_abs, abs_of_nonneg h1u] at hle
    exact hle.trans (by nlinarith)

/-- Corollary bound $\left|\int_0^x g(s)\,ds\right| \le \|g\|_\infty$ for continuous $1$-periodic
mean-zero $g$. -/
theorem abs_integral_zero_to_le_supNormR {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Periodic g 1) (hmean : unitPeriodMean g = 0) (x : ℝ) :
    |∫ s in (0 : ℝ)..x, g s| ≤ supNormR g := by
  have hM0 : 0 ≤ supNormR g := supNormR_nonneg_of_periodic hg hper
  exact (abs_integral_zero_to_le_half_supNormR hg hper hmean x).trans (by linarith)

/-- Uniform bound $\|g^{[1]}\|_\infty \le \|g\|_\infty$ for a continuous $1$-periodic mean-zero
function $g$. -/
theorem supNormR_zeroMeanPrimitive_one_le {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Periodic g 1) (hmean : unitPeriodMean g = 0) :
    supNormR (zeroMeanPrimitive g 1) ≤ supNormR g := by
  refine supNormR_le_of_forall_abs_le (fun x ↦ ?_)
  have hc : |zeroMeanPrimitiveConst g| ≤ (1 / 2 : ℝ) * supNormR g := by
    rw [zeroMeanPrimitiveConst_def, abs_neg]
    have hb : ∀ t ∈ uIoc (0 : ℝ) 1, ‖∫ s in (0 : ℝ)..t, g s‖ ≤ (1 / 2 : ℝ) * supNormR g :=
      fun t _ ↦ by
        simpa [Real.norm_eq_abs] using abs_integral_zero_to_le_half_supNormR hg hper hmean t
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
    simpa [Real.norm_eq_abs] using hle
  have hx := abs_integral_zero_to_le_half_supNormR hg hper hmean x
  rw [zeroMeanPrimitive_succ_apply, zeroMeanPrimitive_zero]
  exact (abs_add_le _ _).trans (by linarith)

/-- Uniform bound $\|g^{[k]}\|_\infty \le \|g\|_\infty$ for all iterated primitives $g^{[k]}$ of a
continuous $1$-periodic mean-zero function $g$. -/
theorem supNormR_zeroMeanPrimitive_le {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Periodic g 1) (hmean : unitPeriodMean g = 0) (k : ℕ) :
    supNormR (zeroMeanPrimitive g k) ≤ supNormR g := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hmean_k : unitPeriodMean (zeroMeanPrimitive g k) = 0 := by
      cases k with
      | zero => simpa using hmean
      | succ m => exact unitPeriodMean_zeroMeanPrimitive_succ hg m
    have hstep := supNormR_zeroMeanPrimitive_one_le (continuous_zeroMeanPrimitive hg k)
      (periodic_zeroMeanPrimitive hg hper hmean k) hmean_k
    have heq : zeroMeanPrimitive g (k + 1) = zeroMeanPrimitive (zeroMeanPrimitive g k) 1 := by
      funext x
      simp [zeroMeanPrimitive_succ_apply]
    rw [heq]
    exact hstep.trans ih

/-- Boundedness of the first zero-mean primitive $g^{[1]}$ of a continuous $1$-periodic mean-zero
function $g$. -/
theorem bdd_zeroMeanPrimitive_one {g : ℝ → ℝ} (hg : Continuous g) (hper : Periodic g 1)
    (hmean : unitPeriodMean g = 0) :
    ∃ M : ℝ, ∀ x : ℝ, |zeroMeanPrimitive g 1 x| ≤ M :=
  ⟨supNormR g, fun x ↦ (abs_le_supNormR_of_periodic (continuous_zeroMeanPrimitive hg 1)
    (periodic_zeroMeanPrimitive_one hg hper hmean) x).trans
      (supNormR_zeroMeanPrimitive_one_le hg hper hmean)⟩

/-- Continuity, $1$-periodicity, unit-period mean zero, and uniform boundedness of $g^{[1]}$ for any
continuous $1$-periodic mean-zero function $g : \mathbb{R} \to \mathbb{R}$
(`averaging_kernels.tex`). -/
theorem zeroMeanPrimitive_one_properties {g : ℝ → ℝ} (hg : Continuous g) (hper : Periodic g 1)
    (hmean : unitPeriodMean g = 0) :
    Continuous (zeroMeanPrimitive g 1) ∧
      Periodic (zeroMeanPrimitive g 1) 1 ∧
      unitPeriodMean (zeroMeanPrimitive g 1) = 0 ∧
      ∃ M : ℝ, ∀ x : ℝ, |zeroMeanPrimitive g 1 x| ≤ M :=
  ⟨continuous_zeroMeanPrimitive hg 1, periodic_zeroMeanPrimitive_one hg hper hmean,
    unitPeriodMean_zeroMeanPrimitive_succ hg 0, bdd_zeroMeanPrimitive_one hg hper hmean⟩

/-- Pointwise bound $|F^{[k]}(x)| \le 2 \|f\|_\infty$ for the iterated zero-mean primitives of
$F^{[0]}(s) = f(s) - \langle f \rangle$ when $f$ is continuous and $1$-periodic. -/
theorem abs_zeroMeanPrimitive_sub_mean_le {f : ℝ → ℝ} (hf : Continuous f) (hper : Periodic f 1)
    (k : ℕ) (x : ℝ) :
    |zeroMeanPrimitive (fun s ↦ f s - unitPeriodMean f) k x| ≤ 2 * supNormR f := by
  let g := fun s ↦ f s - unitPeriodMean f
  have hg_cont : Continuous g := hf.sub continuous_const
  have hg_per : Periodic g 1 := fun s ↦ by simp [g, hper s]
  have hg_mean : unitPeriodMean g = 0 := by
    rw [unitPeriodMean_def]
    simp only [g]
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 1) intervalIntegrable_const]
    simp [unitPeriodMean_def]
  have h1 : |zeroMeanPrimitive g k x| ≤ supNormR (zeroMeanPrimitive g k) :=
    abs_le_supNormR_of_periodic (continuous_zeroMeanPrimitive hg_cont k)
      (periodic_zeroMeanPrimitive hg_cont hg_per hg_mean k) x
  have h2 : supNormR (zeroMeanPrimitive g k) ≤ supNormR g :=
    supNormR_zeroMeanPrimitive_le hg_cont hg_per hg_mean k
  have h3 : supNormR g ≤ 2 * supNormR f := by
    refine supNormR_le_of_forall_abs_le (fun s ↦ ?_)
    have hs1 := abs_le_supNormR_of_periodic hf hper s
    have hs2 := abs_unitPeriodMean_le_supNormR hf hper
    calc |f s - unitPeriodMean f| ≤ |f s| + |unitPeriodMean f| := abs_sub _ _
      _ ≤ supNormR f + supNormR f := add_le_add hs1 hs2
      _ = 2 * supNormR f := by ring
  exact h1.trans (h2.trans h3)

/-! ### Parity of primitives and symmetric-interval integrals -/

/-- If $g : \mathbb{R} \to \mathbb{R}$ is even ($g(-s) = g(s)$), then its primitive
$Q(x) = \int_0^x g(s)\,ds$ is an odd function ($Q(-x) = -Q(x)$). -/
theorem odd_primitive_of_even {g : ℝ → ℝ} (heven : ∀ s, g (-s) = g s) (x : ℝ) :
    (∫ s in (0 : ℝ)..(-x), g s) = -∫ s in (0 : ℝ)..x, g s := by
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) g
  simp only [neg_zero, heven] at hcomp
  have hsymm := intervalIntegral.integral_symm (μ := volume) (f := g) (-x) (0 : ℝ)
  linarith

/-- An odd continuous function integrates to zero over any symmetric interval $[-a, a]$. -/
theorem integral_symm_interval_eq_zero_of_odd {q : ℝ → ℝ} (hq : Continuous q)
    (hodd : ∀ u, q (-u) = -q u) (a : ℝ) :
    (∫ u in (-a)..a, q u) = 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable (-a) 0)
    (hq.intervalIntegrable 0 a)]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a) q
  simp only [neg_zero, hodd] at hcomp
  rw [intervalIntegral.integral_neg] at hcomp
  linarith

/-- If $q$ is continuous, $1$-periodic, and odd, then $\int_0^1 q(u)\,du = 0$. -/
theorem unitPeriodMean_eq_zero_of_periodic_odd {q : ℝ → ℝ} (hq : Continuous q)
    (hper : Periodic q 1) (hodd : ∀ u, q (-u) = -q u) :
    unitPeriodMean q = 0 := by
  rw [unitPeriodMean_def]
  have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-1 / 2 : ℝ)
  have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  have h0 : (0 : ℝ) + 1 = 1 := by ring
  rw [h0, h1] at hshift
  rw [hshift]
  simpa [neg_div] using integral_symm_interval_eq_zero_of_odd hq hodd (1 / 2)

/-- Over a symmetric interval $[-a, a]$, the integral of any continuous function equals twice the
integral over $[0, a]$ of its even part $g_{\mathrm{even}}(s) = \frac{1}{2}(g(s) + g(-s))$. -/
theorem integral_symm_eq_two_mul_integral_even {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    (∫ s in (-a)..a, g s) = 2 * ∫ s in (0 : ℝ)..a, ((1 / 2 : ℝ) * (g s + g (-s))) := by
  rw [← intervalIntegral.integral_const_mul]
  have hsimp : (fun s ↦ (2 : ℝ) * ((1 / 2 : ℝ) * (g s + g (-s)))) = fun s ↦ g s + g (-s) := by
    ext s; ring
  rw [hsimp]
  have hadd := intervalIntegral.integral_add (μ := volume) (a := (0 : ℝ)) (b := a) (f := g)
    (g := fun s ↦ g (-s)) (hg.intervalIntegrable 0 a)
    ((hg.comp continuous_neg).intervalIntegrable 0 a)
  rw [hadd]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a) g
  simp only [neg_zero] at hcomp
  rw [hcomp, add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (-a) 0) (hg.intervalIntegrable 0 a)).symm

/-! ### Unsmoothed arithmetic averaging bound -/

/-- Exact reduction of the unsmoothed average $\frac{1}{\eta} \int_0^\eta f(x/\varepsilon)\,dx$ of a
continuous $1$-periodic mean-zero function to the fractional-period remainder
$\frac{\varepsilon}{\eta} \int_0^{\eta/\varepsilon - \lfloor \eta/\varepsilon \rfloor} f(u)\,du$. -/
theorem incorrect_arith_avg_eq_fract {f : ℝ → ℝ} (hf : Continuous f) (hper : Periodic f 1)
    (hmean : unitPeriodMean f = 0) {ε : ℝ} (hε : 0 < ε) (η : ℝ) :
    (1 / η) * (∫ x in (0 : ℝ)..η, f (x / ε)) =
      (ε / η) * ∫ u in (0 : ℝ)..(η / ε - ⌊η / ε⌋), f u := by
  have hsub : (∫ x in (0 : ℝ)..η, f (x / ε)) = ε * ∫ u in (0 : ℝ)..(η / ε), f u := by
    have hc := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := η) f hε.ne'
    rw [zero_div, smul_eq_mul] at hc
    exact hc
  rw [hsub]
  set r := η / ε - ⌊η / ε⌋
  have hsplit : η / ε = r + ⌊η / ε⌋ • (1 : ℝ) := by
    simp [r]
  have hint_eq : (∫ u in (0 : ℝ)..(η / ε), f u) = ∫ u in (0 : ℝ)..r, f u := by
    rw [hsplit, ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 r)
      (hf.intervalIntegrable r (r + ⌊η / ε⌋ • (1 : ℝ)))]
    rw [hper.intervalIntegral_add_zsmul_eq ⌊η / ε⌋ r (fun a b ↦ hf.intervalIntegrable a b)]
    rw [hper.intervalIntegral_add_eq r 0, zero_add, ← unitPeriodMean_def, hmean, smul_zero,
      add_zero]
  rw [hint_eq]
  ring

/-- For a continuous $1$-periodic mean-zero function $f$, $\varepsilon > 0$, $\eta > \varepsilon$,
and $\eta / \varepsilon \notin \mathbb{N}$, the unsmoothed average over $[0, \eta]$ satisfies
`|(1 / η) * ∫_0^η f(x / ε) dx| = |(ε / η) * ∫_0^{η/ε - ⌊η/ε⌋} f(u) du| ≤ C * ‖f‖_∞ * (ε / η)`
with $C = \eta / \varepsilon - \lfloor \eta / \varepsilon \rfloor \in (0, 1)$
(`averaging_kernels.tex`). -/
theorem incorrect_arith_avg_bound {f : ℝ → ℝ} (hf : Continuous f) (hper : Periodic f 1)
    (hmean : unitPeriodMean f = 0) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    (hnotNat : ∀ n : ℕ, η / ε ≠ (n : ℝ)) :
    let C := η / ε - ⌊η / ε⌋
    0 < C ∧ C < 1 ∧
      |(1 / η) * ∫ x in (0 : ℝ)..η, f (x / ε)| =
        |(ε / η) * ∫ u in (0 : ℝ)..C, f u| ∧
      |(1 / η) * ∫ x in (0 : ℝ)..η, f (x / ε)| ≤ C * supNormR f * (ε / η) := by
  have hη0 : 0 < η := hε.trans hη
  intro C
  have hC_lt : C < 1 := Int.fract_lt_one (η / ε)
  have hC_nonneg : 0 ≤ C := Int.fract_nonneg (η / ε)
  have hC_ne : C ≠ 0 := by
    intro h0
    have hfl : (⌊η / ε⌋ : ℝ) = η / ε := by linarith [show η / ε - ⌊η / ε⌋ = 0 from h0]
    have hpos : 0 ≤ ⌊η / ε⌋ := Int.floor_nonneg.mpr (div_nonneg hη0.le hε.le)
    lift ⌊η / ε⌋ to ℕ using hpos with n
    exact hnotNat n (by push_cast at hfl; exact hfl.symm)
  have hC_pos : 0 < C := lt_of_le_of_ne hC_nonneg hC_ne.symm
  have heq := incorrect_arith_avg_eq_fract hf hper hmean hε η
  refine ⟨hC_pos, hC_lt, congrArg abs heq, ?_⟩
  rw [heq, abs_mul, abs_of_pos (div_pos hε hη0)]
  have hb : ∀ u ∈ uIoc (0 : ℝ) C, ‖f u‖ ≤ supNormR f := fun u _ ↦ by
    simpa [Real.norm_eq_abs] using abs_le_supNormR_of_periodic hf hper u
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hC_pos] at hle
  have hle' : |∫ u in (0 : ℝ)..C, f u| ≤ C * supNormR f := by linarith
  calc (ε / η) * |∫ u in (0 : ℝ)..C, f u|
      ≤ (ε / η) * (C * supNormR f) := mul_le_mul_of_nonneg_left hle' (div_nonneg hε.le hη0.le)
    _ = C * supNormR f * (ε / η) := by ring

end Papers.arxiv_2308_07563
