module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Noah
   Palmer, "Inverse problem for the nonlinear long wave runup on a plane sloping beach",
   arXiv:2304.04975 (v1), https://arxiv.org/abs/2304.04975v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04975.AbelTransform
public import PaperLib.Analysis.RadonTransform.AbelFunkInversion

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Abel Transform Inversion Pair via Abel–Funk Fubini Reduction

This module proves the two-sided Abel transform inversion theorems for Section 3 of Alexei Rybkin,
Efim Pelinovsky, and Noah Palmer, *Inverse problem for the nonlinear long wave runup on a plane
sloping beach* (`arXiv:2304.04975v1`, Section 3).

Using the canonical $n = 3$ Abel–Funk kernel Fubini swap
(`MeasureTheory.integral_abel_funk_kernel_swap` from
`PaperLib.Analysis.RadonTransform.AbelFunkInversion`) applied to a clamped continuous extension,
we evaluate the weighted Abel moment of $\mathcal{A} f$,
$$\int_0^x \frac{q (\mathcal{A} f)(q)}{\sqrt{x^2 - q^2}}\,dq = \frac{\pi}{2}\int_0^x f(r)\,dr,$$
and deduce both left inversion $\mathcal{A}^{-1}(\mathcal{A} f) = f$ (for continuous $f$) and
right inversion $\mathcal{A}(\mathcal{A}^{-1} f) = f$ (for $C^1$ $f$), together with injectivity of
both operators on $(0, X)$ and $[0, X]$.

## Main declarations

- `Papers.arxiv_2304_04975.abelWeightedMoment_abelTransform`: Fubini moment identity
  $\int_0^x q (\mathcal{A} f)(q) / \sqrt{x^2 - q^2}\,dq = \frac{\pi}{2} \int_0^x f(r)\,dr$,
  bridged canonically to `MeasureTheory.integral_abel_funk_kernel_swap` at $n = 3$.
- `Papers.arxiv_2304_04975.hasDerivAt_abelWeightedMoment_abelTransform`: differentiability and
  exact derivative $\frac{\pi}{2} f(x)$ of the iterated weighted moment on $(0, X)$.
- `Papers.arxiv_2304_04975.abelInvTransform_abelTransform`: left inversion
  $(\mathcal{A}^{-1}(\mathcal{A} f))(x) = f(x)$ on $(0, X)$ for $f \in C([0, X])$.
- `Papers.arxiv_2304_04975.abelTransform_abelInvTransform`: right inversion
  $(\mathcal{A}(\mathcal{A}^{-1} f))(x) = f(x)$ on $(0, X)$ for $f \in C^1([0, X])$.
- `Papers.arxiv_2304_04975.abelTransform_injOn_continuousOn`,
  `Papers.arxiv_2304_04975.abelInvTransform_injOn_contDiffOn`: uniqueness on $[0, X]$.

## Source correspondence

- Source file: `RybkinetalAML2023.tex` (`arXiv:2304.04975v1`),
  Section 3 (*The shoreline equation*), unnumbered Abel transform pair and inversion identities.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2304_04975

section FubiniMoment

private lemma abelFunk_prefactor_three :
    Real.Gamma (((3 : ℕ) - 2 : ℝ) / 2) * Real.Gamma (((3 : ℕ) - 2 : ℝ) / 2) /
      (2 * Real.Gamma ((3 : ℕ) - 2 : ℝ)) = Real.pi / 2 := by
  have h1 : (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 := by norm_num
  have h2 : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
  rw [h1, h2, Real.Gamma_one_half_eq, Real.Gamma_one, Real.mul_self_sqrt Real.pi_pos.le, mul_one]

private lemma inv_sqrt_eq_rpow_neg_half {a : ℝ} (ha : 0 ≤ a) :
    (Real.sqrt a)⁻¹ = a ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha]

private lemma clamped_mem_Icc {x t : ℝ} (hx : 0 ≤ x) : max 0 (min x t) ∈ Icc 0 x :=
  ⟨le_max_left 0 _, max_le hx (min_le_left x t)⟩

private lemma clamped_eq_self {x t : ℝ} (ht : t ∈ Icc 0 x) : max 0 (min x t) = t := by
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Weighted Abel moment of the forward Abel transform: for $x \ge 0$ and continuous $f$ on
$[0, x]$,
$$\int_0^x \frac{q\,(\mathcal{A} f)(q)}{\sqrt{x^2 - q^2}}\,dq =
  \frac{\pi}{2} \int_0^x f(r)\,dr.$$
Bridged canonically to `MeasureTheory.integral_abel_funk_kernel_swap` at $n = 3$ via the clamped
continuous extension $t \mapsto f(\max(0, \min(x, t)))$. -/
theorem abelWeightedMoment_abelTransform {f : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf : ContinuousOn f (Icc 0 x)) :
    abelWeightedMoment (abelTransform f) x = (Real.pi / 2) * ∫ r in (0 : ℝ)..x, f r := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  let ψ : ℝ → ℝ := fun t ↦ f (max 0 (min x t))
  have hψ_cont : Continuous ψ :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun t ↦ clamped_mem_Icc hx
  have hψ_eq : EqOn ψ f (Icc 0 x) := fun t ht ↦ congrArg f (clamped_eq_self ht)
  have hswap := MeasureTheory.integral_abel_funk_kernel_swap (n := 3) (by norm_num) hx hψ_cont
  have hlhs : abelWeightedMoment (abelTransform f) x =
      ∫ q in (0 : ℝ)..x,
        (∫ τ in (0 : ℝ)..q, ψ τ * (q ^ 2 - τ ^ 2) ^ ((((3 : ℕ) : ℝ) - 4) / 2)) *
          q * (x ^ 2 - q ^ 2) ^ (((3 : ℕ) : ℝ) / 2 - 2) := by
    rw [abelWeightedMoment_def]
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [uIcc_of_le hx] at hq
    have hinner : abelTransform f q =
        ∫ τ in (0 : ℝ)..q, ψ τ * (q ^ 2 - τ ^ 2) ^ ((((3 : ℕ) : ℝ) - 4) / 2) := by
      rw [abelTransform_def]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hq.1] at hτ
      have hτ_mem : τ ∈ Icc 0 x := ⟨hτ.1, hτ.2.trans hq.2⟩
      have hnonneg : 0 ≤ q ^ 2 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
      have hexp : (((3 : ℕ) : ℝ) - 4) / 2 = -(1 / 2 : ℝ) := by norm_num
      rw [div_eq_mul_inv, inv_sqrt_eq_rpow_neg_half hnonneg, hψ_eq hτ_mem, hexp]
    have hnonneg_x : 0 ≤ x ^ 2 - q ^ 2 := by nlinarith [hq.1, hq.2]
    have hexp_x : ((3 : ℕ) : ℝ) / 2 - 2 = -(1 / 2 : ℝ) := by norm_num
    rw [div_eq_mul_inv, inv_sqrt_eq_rpow_neg_half hnonneg_x, hinner, hexp_x]
    ring
  have hrhs : (∫ τ in (0 : ℝ)..x, ψ τ * (x ^ 2 - τ ^ 2) ^ (3 - 3)) =
      ∫ r in (0 : ℝ)..x, f r := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hx] at hτ
    simp [hψ_eq hτ]
  rw [hlhs, hswap, abelFunk_prefactor_three, hrhs]

/-- Weighted Abel moment formula for globally continuous functions on $[0, \infty)$. -/
theorem abelWeightedMoment_abelTransform_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ}
    (hx : 0 ≤ x) :
    abelWeightedMoment (abelTransform f) x = (Real.pi / 2) * ∫ r in (0 : ℝ)..x, f r :=
  abelWeightedMoment_abelTransform hx hf.continuousOn

/-- Continuity of $x \mapsto \int_0^x q (\mathcal{A} f)(q) / \sqrt{x^2 - q^2}\,dq$ on $[0, X]$
when $f$ is continuous on $[0, X]$. -/
theorem continuousOn_abelWeightedMoment_abelTransform {f : ℝ → ℝ} {X : ℝ} (hX : 0 ≤ X)
    (hf : ContinuousOn f (Icc 0 X)) :
    ContinuousOn (abelWeightedMoment (abelTransform f)) (Icc 0 X) := by
  have hint_cont : ContinuousOn (fun x ↦ (Real.pi / 2) * ∫ r in (0 : ℝ)..x, f r) (Icc 0 X) := by
    refine continuousOn_const.mul ?_
    have hf_u : ContinuousOn f (uIcc 0 X) := by rwa [uIcc_of_le hX]
    have hprim := intervalIntegral.continuousOn_primitive_interval' (a := 0)
      (hf_u.intervalIntegrable (μ := volume)) (by rw [uIcc_of_le hX]; exact ⟨le_rfl, hX⟩)
    rwa [uIcc_of_le hX] at hprim
  refine hint_cont.congr fun x hx ↦ ?_
  exact abelWeightedMoment_abelTransform hx.1 (hf.mono (Icc_subset_Icc_right hx.2))

/-- Differentiability and exact derivative of
$x \mapsto \mathrm{abelWeightedMoment}\,(\mathcal{A} f)\,x$
at $x \in (0, X)$ for continuous $f$ on $[0, X]$:
$$\frac{d}{dx} \int_0^x \frac{q\,(\mathcal{A} f)(q)}{\sqrt{x^2 - q^2}}\,dq =
  \frac{\pi}{2}\,f(x).$$ -/
theorem hasDerivAt_abelWeightedMoment_abelTransform {f : ℝ → ℝ} {x X : ℝ} (hx0 : 0 < x)
    (hxX : x < X) (hf : ContinuousOn f (Icc 0 X)) :
    HasDerivAt (abelWeightedMoment (abelTransform f)) ((Real.pi / 2) * f x) x := by
  have hev : abelWeightedMoment (abelTransform f) =ᶠ[nhds x]
      fun t ↦ (Real.pi / 2) * ∫ r in (0 : ℝ)..t, f r := by
    filter_upwards [Ioo_mem_nhds hx0 hxX] with t ht
    exact abelWeightedMoment_abelTransform ht.1.le (hf.mono (Icc_subset_Icc_right ht.2.le))
  have hf_int : IntervalIntegrable f volume 0 x :=
    (hf.mono (by rw [uIcc_of_le hx0.le]; exact Icc_subset_Icc_right hxX.le)).intervalIntegrable
  have hf_meas : StronglyMeasurableAtFilter f (nhds x) volume :=
    (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x ⟨hx0, hxX⟩
  have hf_at : ContinuousAt f x := hf.continuousAt (Icc_mem_nhds hx0 hxX)
  have hd : HasDerivAt (fun t ↦ (Real.pi / 2) * ∫ r in (0 : ℝ)..t, f r) ((Real.pi / 2) * f x) x :=
    (intervalIntegral.integral_hasDerivAt_right hf_int hf_meas hf_at).const_mul (Real.pi / 2)
  exact hd.congr_of_eventuallyEq hev

end FubiniMoment

section LeftInversion

/-- Left Abel inversion formula: for continuous $f$ on $[0, X]$ and $x \in (0, X)$,
$$(\mathcal{A}^{-1}(\mathcal{A} f))(x) = f(x).$$ -/
theorem abelInvTransform_abelTransform {f : ℝ → ℝ} {x X : ℝ} (hx0 : 0 < x) (hxX : x < X)
    (hf : ContinuousOn f (Icc 0 X)) :
    abelInvTransform (abelTransform f) x = f x := by
  have hd := hasDerivAt_abelWeightedMoment_abelTransform hx0 hxX hf
  rw [abelInvTransform_def, hd.deriv]
  field_simp [Real.pi_ne_zero]

/-- Left Abel inversion for globally continuous functions at every $x > 0$. -/
theorem abelInvTransform_abelTransform_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ}
    (hx : 0 < x) :
    abelInvTransform (abelTransform f) x = f x :=
  abelInvTransform_abelTransform hx (lt_add_one x) hf.continuousOn

/-- Uniqueness of the forward Abel transform on $(0, X)$: if $f, g$ are continuous on $[0, X]$
and $\mathcal{A} f = \mathcal{A} g$ on $(0, X)$, then $f = g$ on $(0, X)$. -/
theorem abelTransform_eqOn_Ioo_imp {f g : ℝ → ℝ} {X : ℝ} (hf : ContinuousOn f (Icc 0 X))
    (hg : ContinuousOn g (Icc 0 X)) (heq : EqOn (abelTransform f) (abelTransform g) (Ioo 0 X)) :
    EqOn f g (Ioo 0 X) := by
  intro x hx
  have hmom : EqOn (abelWeightedMoment (abelTransform f))
      (abelWeightedMoment (abelTransform g)) (Ioo 0 X) := by
    intro t ht
    rw [abelWeightedMoment_def, abelWeightedMoment_def]
    refine intervalIntegral.integral_congr_uIoo fun q hq ↦ ?_
    rw [uIoo_of_le ht.1.le] at hq
    have hq_mem : q ∈ Ioo 0 X := ⟨hq.1, hq.2.trans ht.2⟩
    rw [heq hq_mem]
  have hev : abelWeightedMoment (abelTransform f) =ᶠ[nhds x]
      abelWeightedMoment (abelTransform g) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact hmom ht
  have hinv : abelInvTransform (abelTransform f) x = abelInvTransform (abelTransform g) x := by
    rw [abelInvTransform_def, abelInvTransform_def, hev.deriv_eq]
  rwa [abelInvTransform_abelTransform hx.1 hx.2 hf,
    abelInvTransform_abelTransform hx.1 hx.2 hg] at hinv

private lemma eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hf : ContinuousOn f (Icc 0 X)) (hg : ContinuousOn g (Icc 0 X))
    (heq : EqOn f g (Ioo 0 X)) : EqOn f g (Icc 0 X) := by
  intro x hx
  have hne : (nhdsWithin x (Ioo 0 X)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hX.ne]; exact hx)
  have hf_t : Filter.Tendsto f (nhdsWithin x (Ioo 0 X)) (nhds (f x)) :=
    (hf x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)
  have hg_t : Filter.Tendsto g (nhdsWithin x (Ioo 0 X)) (nhds (g x)) :=
    (hg x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)
  exact tendsto_nhds_unique hf_t
    (hg_t.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ (heq hy).symm))

/-- Uniqueness of the forward Abel transform on $[0, X]$ for $X > 0$: if $f, g \in C([0, X])$
satisfy $\mathcal{A} f = \mathcal{A} g$ on $(0, X)$, then $f = g$ on $[0, X]$. -/
theorem abelTransform_injOn_continuousOn {f g : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hf : ContinuousOn f (Icc 0 X)) (hg : ContinuousOn g (Icc 0 X))
    (heq : EqOn (abelTransform f) (abelTransform g) (Ioo 0 X)) :
    EqOn f g (Icc 0 X) :=
  eqOn_Icc_of_eqOn_Ioo hX hf hg (abelTransform_eqOn_Ioo_imp hf hg heq)

end LeftInversion

section RightInversion

private lemma mul_sin_mul_sin_mem_Icc {x X θ φ : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X)
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) (hφ : φ ∈ Icc 0 (Real.pi / 2)) :
    x * Real.sin θ * Real.sin φ ∈ Icc 0 X := by
  have hsθ : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
  have hsφ : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_mem_Icc ⟨hφ.1, hφ.2.trans (by linarith [Real.pi_pos])⟩
  refine ⟨mul_nonneg (mul_nonneg hx0 hsθ) hsφ, ?_⟩
  have h1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have h2 : Real.sin φ ≤ 1 := Real.sin_le_one φ
  calc x * Real.sin θ * Real.sin φ ≤ x * 1 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 hx0) h2 hsφ (mul_nonneg hx0 zero_le_one)
    _ = x := by ring
    _ ≤ X := hxX

private lemma continuousOn_integral_sin_comp {g : ℝ → ℝ} {x X : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X)
    (hg : ContinuousOn g (Icc 0 X)) :
    ContinuousOn
      (fun θ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 2), g (x * Real.sin θ * Real.sin φ))
      (Icc 0 (Real.pi / 2)) := by
  have hX : 0 ≤ X := hx0.trans hxX
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  simp_rw [intervalIntegral.integral_of_le hpi2]
  refine MeasureTheory.continuousOn_of_dominated
    (μ := volume.restrict (Ioc 0 (Real.pi / 2)))
    (F := fun θ φ ↦ g (x * Real.sin θ * Real.sin φ))
    (bound := fun _ ↦ M) ?_ ?_ ?_ ?_
  · intro θ hθ
    have hcont : ContinuousOn (fun φ ↦ g (x * Real.sin θ * Real.sin φ)) (Ioc 0 (Real.pi / 2)) :=
      hg.comp (continuous_const.mul Real.continuous_sin).continuousOn
        fun φ hφ ↦ mul_sin_mul_sin_mem_Icc hx0 hxX hθ (Ioc_subset_Icc_self hφ)
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  · intro θ hθ
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun φ hφ ↦ ?_
    exact hM _ (mul_sin_mul_sin_mem_Icc hx0 hxX hθ (Ioc_subset_Icc_self hφ))
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun φ hφ ↦ ?_
    exact hg.comp ((continuous_const.mul Real.continuous_sin).mul_const (Real.sin φ)).continuousOn
      fun θ hθ ↦ mul_sin_mul_sin_mem_Icc hx0 hxX hθ (Ioc_subset_Icc_self hφ)

private lemma abelTransform_deriv_eq {f : ℝ → ℝ} {s X : ℝ} (hs0 : 0 ≤ s) (hsX : s ≤ X) :
    abelTransform (deriv f) s = abelTransform (derivWithin f (Icc 0 X)) s := by
  rw [abelTransform_def, abelTransform_def]
  refine intervalIntegral.integral_congr_uIoo fun τ hτ ↦ ?_
  rw [uIoo_of_le hs0] at hτ
  have hτ_mem : τ ∈ Ioo 0 X := ⟨hτ.1, hτ.2.trans_le hsX⟩
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hτ_mem.1 hτ_mem.2)]

/-- Right Abel inversion formula: for $f \in C^1([0, X])$ and $x \in (0, X)$,
$$(\mathcal{A}(\mathcal{A}^{-1} f))(x) = f(x).$$ -/
theorem abelTransform_abelInvTransform {f : ℝ → ℝ} {x X : ℝ} (hx0 : 0 < x) (hxX : x < X)
    (hf : ContDiffOn ℝ 1 f (Icc 0 X)) :
    abelTransform (abelInvTransform f) x = f x := by
  have hX : 0 < X := hx0.trans hxX
  set f' : ℝ → ℝ := derivWithin f (Icc 0 X)
  have hf'_cont : ContinuousOn f' (Icc 0 X) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hX) le_rfl
  let G : ℝ → ℝ := fun θ ↦
    (x * Real.sin θ) * ∫ φ in (0 : ℝ)..(Real.pi / 2), f' (x * Real.sin θ * Real.sin φ)
  have hG_cont : ContinuousOn G (Icc 0 (Real.pi / 2)) :=
    (continuous_const.mul Real.continuous_sin).continuousOn.mul
      (continuousOn_integral_sin_comp hx0.le hxX.le hf'_cont)
  have hG_int : IntervalIntegrable G volume 0 (Real.pi / 2) := by
    rw [← uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hG_cont
    exact hG_cont.intervalIntegrable
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ f 0) volume 0 (Real.pi / 2) :=
    intervalIntegrable_const
  have h_eq_G : ∀ θ ∈ uIoo 0 (Real.pi / 2),
      abelInvTransform f (x * Real.sin θ) = (2 / Real.pi) * (f 0 + G θ) := by
    intro θ hθ
    rw [uIoo_of_le (by positivity)] at hθ
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
    have hsin_lt : Real.sin θ < 1 := by
      have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [hθ.1, Real.pi_pos]) le_rfl hθ.2
      rwa [Real.sin_pi_div_two] at hlt
    have hs0 : 0 < x * Real.sin θ := mul_pos hx0 hsin_pos
    have hsx : x * Real.sin θ < x := by nlinarith
    have hsX : x * Real.sin θ < X := hsx.trans hxX
    rw [abelInvTransform_eq_of_contDiff hs0 hsX hf,
      abelTransform_deriv_eq hs0.le hsX.le, abelTransform_eq_integral_sin hs0]
  have houter : abelTransform (abelInvTransform f) x =
      (2 / Real.pi) * ((∫ _ in (0 : ℝ)..(Real.pi / 2), f 0) +
        ∫ θ in (0 : ℝ)..(Real.pi / 2), G θ) := by
    rw [abelTransform_eq_integral_sin hx0,
      intervalIntegral.integral_congr_uIoo h_eq_G,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hconst_int hG_int]
  have hG_eq_moment : (∫ θ in (0 : ℝ)..(Real.pi / 2), G θ) =
      abelWeightedMoment (abelTransform f') x := by
    have hcongr : EqOn G (fun θ ↦ (x * Real.sin θ) * abelTransform f' (x * Real.sin θ))
        (uIoo 0 (Real.pi / 2)) := by
      intro θ hθ
      rw [uIoo_of_le (by positivity)] at hθ
      have hs0 : 0 < x * Real.sin θ :=
        mul_pos hx0 (Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩)
      dsimp only [G]
      rw [abelTransform_eq_integral_sin hs0]
    rw [intervalIntegral.integral_congr_uIoo hcongr,
      ← abelTransform_eq_integral_sin hx0 (f := fun s ↦ s * abelTransform f' s),
      ← abelWeightedMoment_eq_abelTransform]
  have hmom : abelWeightedMoment (abelTransform f') x =
      (Real.pi / 2) * ∫ r in (0 : ℝ)..x, f' r :=
    abelWeightedMoment_abelTransform hx0.le (hf'_cont.mono (Icc_subset_Icc_right hxX.le))
  have hftc : (∫ r in (0 : ℝ)..x, f' r) = f x - f 0 := by
    have hcont_sub : ContinuousOn f (Icc 0 x) :=
      hf.continuousOn.mono (Icc_subset_Icc_right hxX.le)
    have h_nhds0 : Filter.Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds (f 0)) := by
      refine (hcont_sub 0 ⟨le_rfl, hx0.le⟩).mono_left (nhdsWithin_le_iff.mpr ?_)
      exact Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi 0) (Iic_mem_nhds hx0))
        fun _ ht ↦ ⟨ht.1.le, ht.2⟩
    have h_nhdsx : Filter.Tendsto f (nhdsWithin x (Iio x)) (nhds (f x)) :=
      (hf.continuousOn.continuousAt (Icc_mem_nhds hx0 hxX)).tendsto.mono_left nhdsWithin_le_nhds
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx0 ?_ ?_ h_nhds0 h_nhdsx
    · intro r hr
      have hrX : r ∈ Ioo 0 X := ⟨hr.1, hr.2.trans hxX⟩
      have hd := (hf.differentiableOn one_ne_zero r (Ioo_subset_Icc_self hrX)).differentiableAt
        (Icc_mem_nhds hrX.1 hrX.2)
      have hdw : f' r = deriv f r := derivWithin_of_mem_nhds (Icc_mem_nhds hrX.1 hrX.2)
      rw [hdw]
      exact hd.hasDerivAt
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx0.le]
      exact (hf'_cont.mono (Icc_subset_Icc_right hxX.le)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have hconst_eval : (∫ _ in (0 : ℝ)..(Real.pi / 2), f 0) = (Real.pi / 2) * f 0 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [houter, hG_eq_moment, hmom, hftc, hconst_eval]
  field_simp [Real.pi_ne_zero]
  ring

/-- Right Abel inversion for globally $C^1$ functions at every $x > 0$. -/
theorem abelTransform_abelInvTransform_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {x : ℝ}
    (hx : 0 < x) :
    abelTransform (abelInvTransform f) x = f x :=
  abelTransform_abelInvTransform hx (lt_add_one x) hf.contDiffOn

/-- Uniqueness of the inverse Abel transform on $(0, X)$: if $f, g \in C^1([0, X])$ satisfy
$\mathcal{A}^{-1} f = \mathcal{A}^{-1} g$ on $(0, X)$, then $f = g$ on $(0, X)$. -/
theorem abelInvTransform_eqOn_Ioo_imp {f g : ℝ → ℝ} {X : ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 X))
    (hg : ContDiffOn ℝ 1 g (Icc 0 X))
    (heq : EqOn (abelInvTransform f) (abelInvTransform g) (Ioo 0 X)) :
    EqOn f g (Ioo 0 X) := by
  intro x hx
  have htr : abelTransform (abelInvTransform f) x = abelTransform (abelInvTransform g) x := by
    rw [abelTransform_def, abelTransform_def]
    refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
    rw [uIoo_of_le hx.1.le] at hs
    rw [heq ⟨hs.1, hs.2.trans hx.2⟩]
  rwa [abelTransform_abelInvTransform hx.1 hx.2 hf,
    abelTransform_abelInvTransform hx.1 hx.2 hg] at htr

/-- Uniqueness of the inverse Abel transform on $[0, X]$ for $X > 0$: if $f, g \in C^1([0, X])$
satisfy $\mathcal{A}^{-1} f = \mathcal{A}^{-1} g$ on $(0, X)$, then $f = g$ on $[0, X]$. -/
theorem abelInvTransform_injOn_contDiffOn {f g : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hf : ContDiffOn ℝ 1 f (Icc 0 X)) (hg : ContDiffOn ℝ 1 g (Icc 0 X))
    (heq : EqOn (abelInvTransform f) (abelInvTransform g) (Ioo 0 X)) :
    EqOn f g (Icc 0 X) :=
  eqOn_Icc_of_eqOn_Ioo hX hf.continuousOn hg.continuousOn
    (abelInvTransform_eqOn_Ioo_imp hf hg heq)

end RightInversion

end Papers.arxiv_2304_04975
