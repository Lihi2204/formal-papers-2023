module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Neishtadt, "On change of slow
   variables at crossing the separatrices", arXiv:2306.05765, https://arxiv.org/abs/2306.05765.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2306_05765.AdiabaticInvariant
public import Papers.arxiv_2306_05765.DuffingWitness
public import Papers.arxiv_2306_05765.PerturbedSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Section 2 and Section 4.2 Separatrix Homoclinic Contour Integrals

Evaluates the improper separatrix contour integrals $\int_{-\infty}^{\infty} f_h(\gamma(t))\,dt =
-\Theta_i$ and $\int_{-\infty}^{\infty} F_z(\gamma(t))\,dt = A_i$ along the concrete homoclinic
orbits of `asymmDuffingSystem` and `slowFastDuffingSystem`, together with the general slow-fast
identity for $F_z$ in `slowFastHamSystem`, proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_05765.asymmRightOrbit_integral_fh`,
  `Papers.arxiv_2306_05765.asymmLeftOrbit_integral_fh`: right/left separatrix contour integrals
  $\int f_h(\gamma_i)\,dt = -\Theta_i$ for `asymmDuffingSystem`.
- `Papers.arxiv_2306_05765.slowFastHamSystem_Fz_eq`: general two-DOF slow-fast identity
  $F_z = (-\partial_x E, \partial_y E)$.
- `Papers.arxiv_2306_05765.slowFastZeroOrbitPos_integral_fh`,
  `Papers.arxiv_2306_05765.slowFastZeroOrbitNeg_integral_fh`,
  `Papers.arxiv_2306_05765.slowFastZeroOrbitPos_integral_Fz`,
  `Papers.arxiv_2306_05765.slowFastZeroOrbitNeg_integral_Fz`: exact $\mathrm{sech}^2$ contour
  integrals matching $\{S_i, h_C\}(0)$ and $A_i(0)$ for `slowFastDuffingSystem`.

## Source correspondence

From `slow_jump.tex`:
- Section 2 (`\oint_{l_i} f_h dt = -\Theta_i`, `\oint_{l_i} F_z dt = A_i`):
  `asymmRightOrbit_integral_fh`, `asymmLeftOrbit_integral_fh`, `slowFastZeroOrbitPos_integral_fh`,
  `slowFastZeroOrbitNeg_integral_fh`, `slowFastZeroOrbitPos_integral_Fz`,
  `slowFastZeroOrbitNeg_integral_Fz`.
- Section 4.2 (`A_j = (-\oint \partial_x(H - h_C)\,dt, \oint \partial_y(H - h_C)\,dt)`):
  `slowFastHamSystem_Fz_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_05765

open Filter MeasureTheory Topology Set

section ContourIntegrals

private lemma hasDerivAt_tanh (u : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh u)⁻¹ ^ 2) u := by
  have hdef : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [hdef]
  have hd := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
  refine hd.congr_deriv ?_
  have hsq : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  field_simp [(Real.cosh_pos u).ne']
  exact hsq

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h_ev : ∀ᶠ t : ℝ in atTop,
      Real.tanh t = (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)) := by
    refine Eventually.of_forall fun t ↦ ?_
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have h2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have heinv : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    rw [h2, heinv]
    field_simp [he]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have hlim : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    ((tendsto_const_nhds.sub hexp).div (tendsto_const_nhds.add hexp) (by norm_num))
  rw [sub_zero, add_zero, div_one] at hlim
  exact hlim.congr' (h_ev.mono fun _ h ↦ h.symm)

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have hneg := tendsto_tanh_atTop.neg.comp tendsto_neg_atBot_atTop
  refine hneg.congr fun t ↦ ?_
  simp [Real.tanh_neg]

private lemma integrable_and_integral_of_even_nonneg {f f' : ℝ → ℝ} {m n : ℝ}
    (hderiv : ∀ t, HasDerivAt f (f' t) t) (hnonneg : ∀ t, 0 ≤ f' t)
    (heven : ∀ t, f' (-t) = f' t)
    (hbot : Tendsto f atBot (𝓝 m)) (htop : Tendsto f atTop (𝓝 n)) :
    Integrable f' ∧ ∫ t : ℝ, f' t = n - m := by
  have hint_pos : IntegrableOn f' (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hderiv x) (fun x _ ↦ hnonneg x) htop
  have hint_neg : IntegrableOn f' (Iio 0) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ)) (f := f')
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    have hcomp : (f' ∘ fun x : ℝ ↦ -x) = f' := funext heven
    rw [hpre, hcomp] at hmp
    exact hmp.mpr hint_pos
  have hIic : ({(0 : ℝ)} ∪ Iio (0 : ℝ)) = Iic (0 : ℝ) := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Iio, Set.mem_Iic, le_iff_lt_or_eq,
      or_comm]
  have hint_iic : IntegrableOn f' (Iic 0) :=
    hIic ▸ ((integrableOn_singleton (x := (0 : ℝ)) (hx := by simp)).union hint_neg)
  have hint : Integrable f' := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_iic.union hint_pos
  exact ⟨hint, integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop⟩

private lemma integrable_and_integral_sech_sq_scaled {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ (Real.cosh (α * t))⁻¹ ^ 2) ∧
      ∫ t : ℝ, (Real.cosh (α * t))⁻¹ ^ 2 = 2 / α := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.tanh (α * s))
      (α * (Real.cosh (α * t))⁻¹ ^ 2) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
    exact ((hasDerivAt_tanh (α * t)).comp t hlin).congr_deriv (by ring)
  have hmul_top : Tendsto (fun t : ℝ ↦ α * t) atTop atTop := tendsto_id.const_mul_atTop hα
  have hmul_bot : Tendsto (fun t : ℝ ↦ α * t) atBot atBot := tendsto_id.const_mul_atBot hα
  obtain ⟨hint, heval⟩ := integrable_and_integral_of_even_nonneg hd
    (fun t ↦ mul_nonneg hα.le (sq_nonneg _))
    (fun t ↦ by simp [mul_neg, Real.cosh_neg])
    (tendsto_tanh_atBot.comp hmul_bot) (tendsto_tanh_atTop.comp hmul_top)
  have hint1 : Integrable (fun t : ℝ ↦ (Real.cosh (α * t))⁻¹ ^ 2) := by
    simpa [inv_mul_cancel_left₀ hα.ne'] using hint.const_mul α⁻¹
  have heval1 : ∫ t : ℝ, (Real.cosh (α * t))⁻¹ ^ 2 = 2 / α := by
    have hm := congrArg (fun r ↦ α⁻¹ * r) heval
    rw [← integral_const_mul] at hm
    have hsimp : (fun t : ℝ ↦ α⁻¹ * (α * (Real.cosh (α * t))⁻¹ ^ 2)) =
        fun t ↦ (Real.cosh (α * t))⁻¹ ^ 2 := funext fun t ↦ by field_simp [hα.ne']
    rw [hsimp] at hm
    linarith [show α⁻¹ * (1 - -1) = 2 / α by ring]
  exact ⟨hint1, heval1⟩

private lemma integrable_and_integral_sech_four :
    Integrable (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ 4) ∧
      ∫ t : ℝ, (Real.cosh t)⁻¹ ^ 4 = 4 / 3 := by
  let g : ℝ → ℝ := fun t ↦ Real.tanh t - (Real.tanh t) ^ 3 / 3
  have hd : ∀ t : ℝ, HasDerivAt g ((Real.cosh t)⁻¹ ^ 4) t := fun t ↦ by
    have hg := (hasDerivAt_tanh t).sub
      ((((hasDerivAt_tanh t).pow 3).div_const 3))
    refine hg.congr_deriv ?_
    have h1 : 1 - (Real.tanh t) ^ 2 = (Real.cosh t)⁻¹ ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have hsq : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
      field_simp [(Real.cosh_pos t).ne']
      exact hsq
    calc (Real.cosh t)⁻¹ ^ 2 - 3 * (Real.tanh t) ^ 2 * (Real.cosh t)⁻¹ ^ 2 / 3
        = (Real.cosh t)⁻¹ ^ 2 * (1 - (Real.tanh t) ^ 2) := by ring
      _ = (Real.cosh t)⁻¹ ^ 2 * (Real.cosh t)⁻¹ ^ 2 := by rw [h1]
      _ = (Real.cosh t)⁻¹ ^ 4 := by ring
  have htop : Tendsto g atTop (𝓝 (1 - 1 ^ 3 / 3 : ℝ)) :=
    tendsto_tanh_atTop.sub ((tendsto_tanh_atTop.pow 3).div_const 3)
  have hbot : Tendsto g atBot (𝓝 (-1 - (-1) ^ 3 / 3 : ℝ)) :=
    tendsto_tanh_atBot.sub ((tendsto_tanh_atBot.pow 3).div_const 3)
  obtain ⟨hint, heval⟩ := integrable_and_integral_of_even_nonneg hd
    (fun t ↦ pow_nonneg (inv_nonneg.mpr (Real.cosh_pos t).le) 4)
    (fun t ↦ by simp [Real.cosh_neg]) hbot htop
  exact ⟨hint, by linarith⟩

private lemma differentiableAt_asymmDuffing_pos {x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)}
    (hq : 0 < x.2.1) : DifferentiableAt ℝ asymmDuffingSystem.H x := by
  let G : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦
    y.1 ^ 2 / 2 - y.2.1 ^ 2 / 2 + Real.exp (-y.2.2.ofLp 0) * y.2.1 ^ 4 / 4
  have hU_open : IsOpen {y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) | 0 < y.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hG_diff : DifferentiableAt ℝ G x := by
    have hp : DifferentiableAt ℝ (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.1) x :=
      differentiableAt_fst
    have hq' : DifferentiableAt ℝ (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.2.1) x :=
      differentiableAt_fst.comp x differentiableAt_snd
    have hz : DifferentiableAt ℝ (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.2.2.ofLp 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.comp x
        (differentiableAt_snd.comp x differentiableAt_snd)
    exact (((hp.pow 2).mul_const (1 / 2 : ℝ)).sub
      ((hq'.pow 2).mul_const (1 / 2 : ℝ))).add
      ((hz.neg.exp.mul (hq'.pow 4)).mul_const (1 / 4 : ℝ))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp only [G, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]; ring)
  refine hG_diff.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hq] with y hy
  have hy0 : 0 ≤ y.2.1 := le_of_lt hy
  simp only [asymmDuffingSystem_H, asymmDuffingPotential_of_nonneg _ _ hy0, G]
  ring

private lemma differentiableAt_asymmDuffing_neg {x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)}
    (hq : x.2.1 < 0) : DifferentiableAt ℝ asymmDuffingSystem.H x := by
  let G : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦
    y.1 ^ 2 / 2 - y.2.1 ^ 2 / 2 + Real.exp (-2 * y.2.2.ofLp 0) * y.2.1 ^ 4 / 4
  have hU_open : IsOpen {y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) | y.2.1 < 0} :=
    isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
  have hG_diff : DifferentiableAt ℝ G x := by
    have hp : DifferentiableAt ℝ (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.1) x :=
      differentiableAt_fst
    have hq' : DifferentiableAt ℝ (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.2.1) x :=
      differentiableAt_fst.comp x differentiableAt_snd
    have hz : DifferentiableAt ℝ (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.2.2.ofLp 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.comp x
        (differentiableAt_snd.comp x differentiableAt_snd)
    exact (((hp.pow 2).mul_const (1 / 2 : ℝ)).sub
      ((hq'.pow 2).mul_const (1 / 2 : ℝ))).add
      (((hz.const_mul (-2 : ℝ)).exp.mul (hq'.pow 4)).mul_const (1 / 4 : ℝ))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp only [G, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring)
  refine hG_diff.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hq] with y hy
  have hy0 : y.2.1 ≤ 0 := le_of_lt hy
  simp only [asymmDuffingSystem_H, asymmDuffingPotential_of_nonpos _ _ hy0, G]
  ring

private lemma partialZ_asymmDuffing_pos {p q : ℝ} (hq : 0 < q) (z : EuclideanSpace ℝ (Fin 1)) :
    partialZ asymmDuffingSystem.H (p, q, z) (WithLp.toLp 2 ![1]) =
      -Real.exp (-z.ofLp 0) * q ^ 4 / 4 := by
  have hH_diff : DifferentiableAt ℝ asymmDuffingSystem.H (p, q, z) :=
    differentiableAt_asymmDuffing_pos hq
  have hz_eq : (p, q, WithLp.toLp 2 ![z.ofLp 0]) = (p, q, z) := by
    ext i
    · rfl
    · rfl
    · fin_cases i; simp
  rw [← hz_eq] at hH_diff
  have hp_c : HasDerivAt (fun _ : ℝ ↦ p) 0 (z.ofLp 0) := hasDerivAt_const (z.ofLp 0) p
  have hq_c : HasDerivAt (fun _ : ℝ ↦ q) 0 (z.ofLp 0) := hasDerivAt_const (z.ofLp 0) q
  have hz_c : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 ![τ]) (WithLp.toLp 2 ![1]) (z.ofLp 0) := by
    refine (((hasDerivAt_id (z.ofLp 0)).smul_const (WithLp.toLp 2 ![(1 : ℝ)])).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ ?_)).congr_deriv (by simp)
    ext i; fin_cases i; simp
  have hpath : HasDerivAt (fun τ : ℝ ↦ (p, q, WithLp.toLp 2 ![τ]))
      (0, 0, WithLp.toLp 2 ![1]) (z.ofLp 0) :=
    hp_c.prodMk (hq_c.prodMk hz_c)
  have hc1 := hH_diff.hasFDerivAt.comp_hasDerivAt (z.ofLp 0) hpath
  rw [hz_eq] at hc1
  have hc2 : HasDerivAt (fun τ : ℝ ↦ asymmDuffingSystem.H (p, q, WithLp.toLp 2 ![τ]))
      (-Real.exp (-z.ofLp 0) * q ^ 4 / 4) (z.ofLp 0) := by
    have heq : (fun τ : ℝ ↦ asymmDuffingSystem.H (p, q, WithLp.toLp 2 ![τ])) =
        fun τ : ℝ ↦ p ^ 2 / 2 - q ^ 2 / 2 + Real.exp (-τ) * q ^ 4 / 4 := funext fun τ ↦ by
      rw [asymmDuffingSystem_H, asymmDuffingPotential_of_nonneg _ _ hq.le]
      simp only [Matrix.cons_val_zero]
      ring
    rw [heq]
    have hd := (hasDerivAt_const (z.ofLp 0) (p ^ 2 / 2 - q ^ 2 / 2)).add
      ((((Real.hasDerivAt_exp (-z.ofLp 0)).comp (z.ofLp 0)
        (hasDerivAt_neg (z.ofLp 0))).mul_const (q ^ 4)).div_const 4)
    exact hd.congr_deriv (by ring)
  rw [partialZ_apply]
  exact hc1.unique hc2

private lemma partialZ_asymmDuffing_neg {p q : ℝ} (hq : q < 0) (z : EuclideanSpace ℝ (Fin 1)) :
    partialZ asymmDuffingSystem.H (p, q, z) (WithLp.toLp 2 ![1]) =
      -Real.exp (-2 * z.ofLp 0) * q ^ 4 / 2 := by
  have hH_diff : DifferentiableAt ℝ asymmDuffingSystem.H (p, q, z) :=
    differentiableAt_asymmDuffing_neg hq
  have hz_eq : (p, q, WithLp.toLp 2 ![z.ofLp 0]) = (p, q, z) := by
    ext i
    · rfl
    · rfl
    · fin_cases i; simp
  rw [← hz_eq] at hH_diff
  have hp_c : HasDerivAt (fun _ : ℝ ↦ p) 0 (z.ofLp 0) := hasDerivAt_const (z.ofLp 0) p
  have hq_c : HasDerivAt (fun _ : ℝ ↦ q) 0 (z.ofLp 0) := hasDerivAt_const (z.ofLp 0) q
  have hz_c : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 ![τ]) (WithLp.toLp 2 ![1]) (z.ofLp 0) := by
    refine (((hasDerivAt_id (z.ofLp 0)).smul_const (WithLp.toLp 2 ![(1 : ℝ)])).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ ?_)).congr_deriv (by simp)
    ext i; fin_cases i; simp
  have hpath : HasDerivAt (fun τ : ℝ ↦ (p, q, WithLp.toLp 2 ![τ]))
      (0, 0, WithLp.toLp 2 ![1]) (z.ofLp 0) :=
    hp_c.prodMk (hq_c.prodMk hz_c)
  have hc1 := hH_diff.hasFDerivAt.comp_hasDerivAt (z.ofLp 0) hpath
  rw [hz_eq] at hc1
  have hc2 : HasDerivAt (fun τ : ℝ ↦ asymmDuffingSystem.H (p, q, WithLp.toLp 2 ![τ]))
      (-Real.exp (-2 * z.ofLp 0) * q ^ 4 / 2) (z.ofLp 0) := by
    have heq : (fun τ : ℝ ↦ asymmDuffingSystem.H (p, q, WithLp.toLp 2 ![τ])) =
        fun τ : ℝ ↦ p ^ 2 / 2 - q ^ 2 / 2 + Real.exp (-2 * τ) * q ^ 4 / 4 := funext fun τ ↦ by
      rw [asymmDuffingSystem_H, asymmDuffingPotential_of_nonpos _ _ hq.le]
      simp only [Matrix.cons_val_zero]
      ring
    rw [heq]
    have hlin : HasDerivAt (fun τ : ℝ ↦ -2 * τ) (-2) (z.ofLp 0) := by
      simpa using (hasDerivAt_id (z.ofLp 0)).const_mul (-2)
    have hd := (hasDerivAt_const (z.ofLp 0) (p ^ 2 / 2 - q ^ 2 / 2)).add
      ((((Real.hasDerivAt_exp (-2 * z.ofLp 0)).comp (z.ofLp 0) hlin).mul_const (q ^ 4)).div_const 4)
    exact hd.congr_deriv (by ring)
  rw [partialZ_apply]
  exact hc1.unique hc2

private lemma partialZ_asymmDuffing_saddle (z : EuclideanSpace ℝ (Fin 1)) :
    partialZ asymmDuffingSystem.H (asymmDuffingSystem.saddlePt z) (WithLp.toLp 2 ![1]) = 0 := by
  have hS := (asymmDuffingSystem_isSaddleAt z).1
  have hhC := asymmDuffingSystem.hasFDerivAt_saddleEnergy hS.differentiableAt hS.partialP_eq_zero
    hS.partialQ_eq_zero (differentiableAt_const 0) (differentiableAt_const 0)
  have h0 : asymmDuffingSystem.saddleEnergy = fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ) :=
    funext asymmDuffingSystem_saddleEnergy
  rw [h0] at hhC
  have hz : partialZ asymmDuffingSystem.H (asymmDuffingSystem.saddlePt z) =
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) z := hhC.fderiv.symm
  rw [hz]
  simp only [fderiv_const_apply, zero_apply]

private lemma asymmRightOrbit_fh_eq (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    asymmDuffingSystem.fh (asymmRightOrbit z t) = -Real.exp (z.ofLp 0) * (Real.cosh t)⁻¹ ^ 4 := by
  have hq : 0 < (asymmRightOrbit z t).2.1 := by
    simp only [asymmRightOrbit_apply]
    exact div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.cosh_pos t)
  have hH : DifferentiableAt ℝ asymmDuffingSystem.H (asymmRightOrbit z t) :=
    differentiableAt_asymmDuffing_pos hq
  obtain ⟨_, _, hzE⟩ := asymmDuffingSystem.partial_relEnergy hH
    (asymmDuffingSystem_isSaddleAt (asymmRightOrbit z t).2.2).1
    (differentiableAt_const 0) (differentiableAt_const 0)
  rw [PerturbedHamSystem.fh_apply, asymmDuffingSystem_fp, asymmDuffingSystem_fq,
    asymmDuffingSystem_fz, mul_zero, mul_zero, add_zero, zero_add, hzE]
  have h22 : (asymmRightOrbit z t).2.2 = z := rfl
  have hsplit : asymmRightOrbit z t =
      ((asymmRightOrbit z t).1, (asymmRightOrbit z t).2.1, z) := rfl
  rw [h22, partialZ_asymmDuffing_saddle z, sub_zero, hsplit, partialZ_asymmDuffing_pos hq z]
  simp only [asymmRightOrbit_apply]
  have hsq : (Real.sqrt (2 / Real.exp (-z.ofLp 0)) / Real.cosh t) ^ 4 =
      (2 / Real.exp (-z.ofLp 0)) ^ 2 * (Real.cosh t)⁻¹ ^ 4 := by
    rw [div_pow, div_eq_mul_inv, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
      Real.sq_sqrt (by positivity), inv_pow]
  rw [hsq, Real.exp_neg]
  field_simp [(Real.exp_pos (z.ofLp 0)).ne']
  ring

private lemma asymmLeftOrbit_fh_eq (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    asymmDuffingSystem.fh (asymmLeftOrbit z t) =
      -2 * Real.exp (2 * z.ofLp 0) * (Real.cosh t)⁻¹ ^ 4 := by
  have hq : (asymmLeftOrbit z t).2.1 < 0 := by
    simp only [asymmLeftOrbit_apply]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by positivity)))
      (Real.cosh_pos t)
  have hH : DifferentiableAt ℝ asymmDuffingSystem.H (asymmLeftOrbit z t) :=
    differentiableAt_asymmDuffing_neg hq
  obtain ⟨_, _, hzE⟩ := asymmDuffingSystem.partial_relEnergy hH
    (asymmDuffingSystem_isSaddleAt (asymmLeftOrbit z t).2.2).1
    (differentiableAt_const 0) (differentiableAt_const 0)
  rw [PerturbedHamSystem.fh_apply, asymmDuffingSystem_fp, asymmDuffingSystem_fq,
    asymmDuffingSystem_fz, mul_zero, mul_zero, add_zero, zero_add, hzE]
  have h22 : (asymmLeftOrbit z t).2.2 = z := rfl
  have hsplit : asymmLeftOrbit z t =
      ((asymmLeftOrbit z t).1, (asymmLeftOrbit z t).2.1, z) := rfl
  rw [h22, partialZ_asymmDuffing_saddle z, sub_zero, hsplit, partialZ_asymmDuffing_neg hq z]
  simp only [asymmLeftOrbit_apply]
  have hsq : (-Real.sqrt (2 / Real.exp (-2 * z.ofLp 0)) / Real.cosh t) ^ 4 =
      (2 / Real.exp (-2 * z.ofLp 0)) ^ 2 * (Real.cosh t)⁻¹ ^ 4 := by
    rw [div_pow, Even.neg_pow (by decide : Even 4), div_eq_mul_inv,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity), inv_pow]
  rw [hsq, show (-2 : ℝ) * z.ofLp 0 = -(2 * z.ofLp 0) by ring, Real.exp_neg]
  field_simp [(Real.exp_pos (2 * z.ofLp 0)).ne']

/-- Integrability and exact evaluation of the right-separatrix ($l_2$) contour integral
$\int_{-\infty}^{\infty} f_h(\gamma_2(t))\,dt = -\Theta_2(z_0)$ for `asymmDuffingSystem`. -/
theorem asymmRightOrbit_integral_fh (z : EuclideanSpace ℝ (Fin 1)) :
    Integrable (fun t : ℝ ↦ asymmDuffingSystem.fh (asymmRightOrbit z t)) ∧
      ∫ t : ℝ, asymmDuffingSystem.fh (asymmRightOrbit z t) = -deriv asymmArea₂ (z.ofLp 0) := by
  obtain ⟨hint, heval⟩ := integrable_and_integral_sech_four
  have hfun : (fun t : ℝ ↦ asymmDuffingSystem.fh (asymmRightOrbit z t)) =
      fun t ↦ -Real.exp (z.ofLp 0) * (Real.cosh t)⁻¹ ^ 4 :=
    funext (asymmRightOrbit_fh_eq z)
  rw [hfun, (hasDerivAt_asymmArea₂ (z.ofLp 0)).deriv, integral_const_mul, heval]
  exact ⟨hint.const_mul (-Real.exp (z.ofLp 0)), by ring⟩

/-- Integrability and exact evaluation of the left-separatrix ($l_1$) contour integral
$\int_{-\infty}^{\infty} f_h(\gamma_1(t))\,dt = -\Theta_1(z_0)$ for `asymmDuffingSystem`. -/
theorem asymmLeftOrbit_integral_fh (z : EuclideanSpace ℝ (Fin 1)) :
    Integrable (fun t : ℝ ↦ asymmDuffingSystem.fh (asymmLeftOrbit z t)) ∧
      ∫ t : ℝ, asymmDuffingSystem.fh (asymmLeftOrbit z t) = -deriv asymmArea₁ (z.ofLp 0) := by
  obtain ⟨hint, heval⟩ := integrable_and_integral_sech_four
  have hfun : (fun t : ℝ ↦ asymmDuffingSystem.fh (asymmLeftOrbit z t)) =
      fun t ↦ -2 * Real.exp (2 * z.ofLp 0) * (Real.cosh t)⁻¹ ^ 4 :=
    funext (asymmLeftOrbit_fh_eq z)
  rw [hfun, (hasDerivAt_asymmArea₁ (z.ofLp 0)).deriv, integral_const_mul, heval]
  exact ⟨hint.const_mul (-2 * Real.exp (2 * z.ofLp 0)), by ring⟩

/-- General identity expressing `(slowFastHamSystem H₀ pC qC).Fz x` in terms of the relative
energy $E = H_0 - h_C$: $F_z(x) = (-\partial_x E(x), \partial_y E(x))$. -/
theorem slowFastHamSystem_Fz_eq {H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {pC qC : EuclideanSpace ℝ (Fin 2) → ℝ} {x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)}
    (hHx : DifferentiableAt ℝ H₀ x)
    (hS : (slowFastHamSystem H₀ pC qC).IsSaddleAt x.2.2)
    (hp : DifferentiableAt ℝ pC x.2.2) (hq : DifferentiableAt ℝ qC x.2.2) :
    (slowFastHamSystem H₀ pC qC).Fz x =
      WithLp.toLp 2
        ![-partialZ (slowFastHamSystem H₀ pC qC).relEnergy x (WithLp.toLp 2 ![0, 1]),
          partialZ (slowFastHamSystem H₀ pC qC).relEnergy x (WithLp.toLp 2 ![1, 0])] := by
  set S := slowFastHamSystem H₀ pC qC
  obtain ⟨_, _, hzE⟩ := S.partial_relEnergy hHx hS hp hq
  rw [PerturbedHamSystem.Fz_apply, slowFastHamSystem_fz, slowFastHamSystem_fz,
    hzE (WithLp.toLp 2 ![0, 1]), hzE (WithLp.toLp 2 ![1, 0]),
    show S.H = H₀ from funext (slowFastHamSystem_H H₀ pC qC)]
  ext i
  fin_cases i <;> simp
  ring

private lemma slowFastDuffingSystem_fh_eq (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    slowFastDuffingSystem.fh x = -x.2.1 ^ 2 / 2 := by
  have hrel_eq : ∀ y : ℝ × ℝ × EuclideanSpace ℝ (Fin 2), slowFastDuffingSystem.relEnergy y =
      y.1 ^ 2 / 2 - (2 + y.2.2.ofLp 0 + y.2.2.ofLp 1) * y.2.1 ^ 2 / 2 + y.2.1 ^ 4 / 4 := by
    intro y
    rw [PerturbedHamSystem.relEnergy_apply, slowFastDuffingSystem_H, slowFastDuffingSystem_H,
      slowFastDuffingSystem_saddleP, slowFastDuffingSystem_saddleQ,
      slowFastDuffingH_apply, slowFastDuffingH_apply]
    ring
  have hrel_diff : DifferentiableAt ℝ slowFastDuffingSystem.relEnergy x := by
    have hp : DifferentiableAt ℝ (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ y.1) x :=
      differentiableAt_fst
    have hq : DifferentiableAt ℝ (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ y.2.1) x :=
      differentiableAt_fst.comp x differentiableAt_snd
    have hz : ∀ i : Fin 2, DifferentiableAt ℝ
        (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ y.2.2.ofLp i) x := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
        (differentiableAt_snd.comp x differentiableAt_snd)
    have heq : slowFastDuffingSystem.relEnergy = fun y ↦
        y.1 ^ 2 / 2 - (2 + y.2.2.ofLp 0 + y.2.2.ofLp 1) * y.2.1 ^ 2 / 2 + y.2.1 ^ 4 / 4 :=
      funext hrel_eq
    rw [heq]
    exact (((hp.pow 2).mul_const (1 / 2 : ℝ)).sub
      ((((differentiableAt_const (2 : ℝ)).add (hz 0)).add (hz 1)).mul
        ((hq.pow 2).mul_const (1 / 2 : ℝ)))).add ((hq.pow 4).mul_const (1 / 4 : ℝ))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring)
  let v : EuclideanSpace ℝ (Fin 2) := slowFastDuffingSystem.fz x 0
  have hx0 : (x.1, x.2.1, x.2.2 + (0 : ℝ) • v) = x := by simp
  have hp_c : HasDerivAt (fun _ : ℝ ↦ x.1) 0 0 := hasDerivAt_const (0 : ℝ) x.1
  have hq_c : HasDerivAt (fun _ : ℝ ↦ x.2.1) 0 0 := hasDerivAt_const (0 : ℝ) x.2.1
  have hz_c : HasDerivAt (fun t : ℝ ↦ x.2.2 + t • v) v 0 :=
    ((hasDerivAt_const (0 : ℝ) x.2.2).add ((hasDerivAt_id (0 : ℝ)).smul_const v)).congr_deriv
      (by simp)
  have hpath : HasDerivAt (fun t : ℝ ↦ (x.1, x.2.1, x.2.2 + t • v)) (0, 0, v) 0 :=
    hp_c.prodMk (hq_c.prodMk hz_c)
  have hc1 := (hx0.symm ▸ hrel_diff.hasFDerivAt).comp_hasDerivAt 0 hpath
  rw [hx0] at hc1
  have hc2 : HasDerivAt (fun t : ℝ ↦ slowFastDuffingSystem.relEnergy (x.1, x.2.1, x.2.2 + t • v))
      (-(v.ofLp 0 + v.ofLp 1) * x.2.1 ^ 2 / 2) 0 := by
    have heq : (fun t : ℝ ↦ slowFastDuffingSystem.relEnergy (x.1, x.2.1, x.2.2 + t • v)) =
        fun t : ℝ ↦ x.1 ^ 2 / 2 - (2 + x.2.2.ofLp 0 + x.2.2.ofLp 1) * x.2.1 ^ 2 / 2 +
          x.2.1 ^ 4 / 4 + (-(v.ofLp 0 + v.ofLp 1) * x.2.1 ^ 2 / 2) * t := funext fun t ↦ by
      rw [hrel_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact ((hasDerivAt_const (0 : ℝ) _).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (-(v.ofLp 0 + v.ofLp 1) * x.2.1 ^ 2 / 2))).congr_deriv
      (by ring)
  have hv_sum : v.ofLp 0 + v.ofLp 1 = 1 := by
    simp only [v, slowFastDuffingSystem_fz, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [PerturbedHamSystem.fh_apply, slowFastDuffingSystem_fp, slowFastDuffingSystem_fq,
    mul_zero, mul_zero, add_zero, zero_add, partialZ_apply]
  change fderiv ℝ slowFastDuffingSystem.relEnergy x (0, 0, v) = -x.2.1 ^ 2 / 2
  rw [hc1.unique hc2, hv_sum]
  ring

private lemma slowFastDuffingSystem_Fz_eq (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    slowFastDuffingSystem.Fz x = (x.2.1 ^ 2 / 2) • WithLp.toLp 2 ![(1 : ℝ), -1] := by
  rw [PerturbedHamSystem.Fz_apply, slowFastDuffingSystem_fz, slowFastDuffingSystem_fz]
  ext i
  fin_cases i
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PerturbedHamSystem.saddlePt_snd_fst,
      slowFastDuffingSystem_saddleQ]
    norm_num
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PerturbedHamSystem.saddlePt_snd_fst,
      slowFastDuffingSystem_saddleQ]
    norm_num
    ring

private lemma slowFastZeroOrbit_fh_eq {s : ℝ} (hs : s ^ 2 = 1) (t : ℝ) :
    slowFastDuffingSystem.fh
        ((-2 * s * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t) /
            (Real.cosh (Real.sqrt 2 * t)) ^ 2,
          2 * s / Real.cosh (Real.sqrt 2 * t), 0)) =
      -2 * (Real.cosh (Real.sqrt 2 * t))⁻¹ ^ 2 := by
  rw [slowFastDuffingSystem_fh_eq]
  simp only
  rw [div_pow, mul_pow, hs, mul_one, inv_pow]
  ring

private lemma slowFastZeroOrbit_Fz_eq {s : ℝ} (hs : s ^ 2 = 1) (t : ℝ) :
    slowFastDuffingSystem.Fz
        ((-2 * s * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t) /
            (Real.cosh (Real.sqrt 2 * t)) ^ 2,
          2 * s / Real.cosh (Real.sqrt 2 * t), 0)) =
      (2 * (Real.cosh (Real.sqrt 2 * t))⁻¹ ^ 2) • WithLp.toLp 2 ![(1 : ℝ), -1] := by
  rw [slowFastDuffingSystem_Fz_eq]
  simp only
  rw [div_pow, mul_pow, hs, mul_one, inv_pow]
  congr 1
  ring

/-- Integrability and exact contour integral evaluation
$\int_{-\infty}^{\infty} f_h(\gamma_+(t))\,dt = -\Theta_1(0) = -\{S_1, h_C\}(0)$ along the
positive homoclinic separatrix `slowFastZeroOrbitPos`. -/
theorem slowFastZeroOrbitPos_integral_fh :
    Integrable (fun t : ℝ ↦ slowFastDuffingSystem.fh (slowFastZeroOrbitPos t)) ∧
      ∫ t : ℝ, slowFastDuffingSystem.fh (slowFastZeroOrbitPos t) =
        -slowFastPoisson slowFastArea slowFastDuffingSystem.saddleEnergy 0 := by
  obtain ⟨hint, heval⟩ := integrable_and_integral_sech_sq_scaled (Real.sqrt_pos.mpr two_pos)
  have hfun : (fun t : ℝ ↦ slowFastDuffingSystem.fh (slowFastZeroOrbitPos t)) =
      fun t ↦ -2 * (Real.cosh (Real.sqrt 2 * t))⁻¹ ^ 2 := funext fun t ↦ by
    simpa [slowFastZeroOrbitPos_apply] using slowFastZeroOrbit_fh_eq (s := 1) (by norm_num) t
  obtain ⟨hP, _⟩ := slowFastPoisson_area_saddleEnergy (z := 0) (by simp)
  simp only [PiLp.zero_apply, add_zero] at hP
  rw [hfun, hP, integral_const_mul, heval]
  refine ⟨hint.const_mul (-2), ?_⟩
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [(Real.sqrt_pos.mpr two_pos).ne']
  linarith

/-- Integrability and exact contour integral evaluation
$\int_{-\infty}^{\infty} f_h(\gamma_-(t))\,dt = -\Theta_2(0) = -\{S_2, h_C\}(0)$ along the
negative homoclinic separatrix `slowFastZeroOrbitNeg`. -/
theorem slowFastZeroOrbitNeg_integral_fh :
    Integrable (fun t : ℝ ↦ slowFastDuffingSystem.fh (slowFastZeroOrbitNeg t)) ∧
      ∫ t : ℝ, slowFastDuffingSystem.fh (slowFastZeroOrbitNeg t) =
        -slowFastPoisson slowFastArea slowFastDuffingSystem.saddleEnergy 0 := by
  obtain ⟨hint, heval⟩ := integrable_and_integral_sech_sq_scaled (Real.sqrt_pos.mpr two_pos)
  have hfun : (fun t : ℝ ↦ slowFastDuffingSystem.fh (slowFastZeroOrbitNeg t)) =
      fun t ↦ -2 * (Real.cosh (Real.sqrt 2 * t))⁻¹ ^ 2 := funext fun t ↦ by
    simpa [slowFastZeroOrbitNeg_apply] using slowFastZeroOrbit_fh_eq (s := -1) (by norm_num) t
  obtain ⟨hP, _⟩ := slowFastPoisson_area_saddleEnergy (z := 0) (by simp)
  simp only [PiLp.zero_apply, add_zero] at hP
  rw [hfun, hP, integral_const_mul, heval]
  refine ⟨hint.const_mul (-2), ?_⟩
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [(Real.sqrt_pos.mpr two_pos).ne']
  linarith

private lemma slowFastAVec_slowFastArea_zero :
    slowFastAVec slowFastArea 0 = WithLp.toLp 2 ![2 * Real.sqrt 2, -(2 * Real.sqrt 2)] := by
  have hα : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 + z.ofLp 0 + z.ofLp 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
    ((((hasFDerivAt_const (2 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))).add
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).add
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hrpow0 : HasDerivAt (fun t : ℝ ↦ (4 / 3 : ℝ) * t ^ (3 / 2 : ℝ))
      (2 * Real.sqrt 2) (2 : ℝ) := by
    have hd := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (x := (2 : ℝ))
      (Or.inl (by norm_num))).const_mul (4 / 3 : ℝ)
    refine hd.congr_deriv ?_
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    ring
  have hz0 : (2 : ℝ) + (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 +
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 = (2 : ℝ) := by simp
  have hrpow : HasDerivAt (fun t : ℝ ↦ (4 / 3 : ℝ) * t ^ (3 / 2 : ℝ))
      (2 * Real.sqrt 2) (2 + (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 +
        (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1) := hz0.symm ▸ hrpow0
  have hS_deriv : HasFDerivAt slowFastArea
      ((2 * Real.sqrt 2) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
      0 :=
    (hrpow.comp_hasFDerivAt 0 hα).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp only [Function.comp_apply, slowFastArea_apply])
  rw [slowFastAVec_apply, hS_deriv.fderiv]
  ext i
  fin_cases i <;> simp

/-- Integrability and exact contour integral evaluation
$\int_{-\infty}^{\infty} F_z(\gamma_+(t))\,dt = A_1(0) = (\partial_x S_1(0), -\partial_y S_1(0))$
along the positive homoclinic separatrix `slowFastZeroOrbitPos`. -/
theorem slowFastZeroOrbitPos_integral_Fz :
    Integrable (fun t : ℝ ↦ slowFastDuffingSystem.Fz (slowFastZeroOrbitPos t)) ∧
      ∫ t : ℝ, slowFastDuffingSystem.Fz (slowFastZeroOrbitPos t) = slowFastAVec slowFastArea 0 := by
  obtain ⟨hint, heval⟩ := integrable_and_integral_sech_sq_scaled (Real.sqrt_pos.mpr two_pos)
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
  have hfun : (fun t : ℝ ↦ slowFastDuffingSystem.Fz (slowFastZeroOrbitPos t)) =
      fun t ↦ (2 * (Real.cosh (Real.sqrt 2 * t))⁻¹ ^ 2) • v := funext fun t ↦ by
    simpa [slowFastZeroOrbitPos_apply, v] using slowFastZeroOrbit_Fz_eq (s := 1) (by norm_num) t
  rw [hfun, integral_smul_const, integral_const_mul, heval, slowFastAVec_slowFastArea_zero]
  refine ⟨(hint.const_mul 2).smul_const v, ?_⟩
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : 2 * (2 / Real.sqrt 2) = 2 * Real.sqrt 2 := by
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    linarith
  rw [h2]
  ext i
  fin_cases i <;> simp [v, smul_eq_mul]

/-- Integrability and exact contour integral evaluation
$\int_{-\infty}^{\infty} F_z(\gamma_-(t))\,dt = A_2(0) = (\partial_x S_2(0), -\partial_y S_2(0))$
along the negative homoclinic separatrix `slowFastZeroOrbitNeg`. -/
theorem slowFastZeroOrbitNeg_integral_Fz :
    Integrable (fun t : ℝ ↦ slowFastDuffingSystem.Fz (slowFastZeroOrbitNeg t)) ∧
      ∫ t : ℝ, slowFastDuffingSystem.Fz (slowFastZeroOrbitNeg t) = slowFastAVec slowFastArea 0 := by
  obtain ⟨hint, heval⟩ := integrable_and_integral_sech_sq_scaled (Real.sqrt_pos.mpr two_pos)
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
  have hfun : (fun t : ℝ ↦ slowFastDuffingSystem.Fz (slowFastZeroOrbitNeg t)) =
      fun t ↦ (2 * (Real.cosh (Real.sqrt 2 * t))⁻¹ ^ 2) • v := funext fun t ↦ by
    simpa [slowFastZeroOrbitNeg_apply, v] using slowFastZeroOrbit_Fz_eq (s := -1) (by norm_num) t
  rw [hfun, integral_smul_const, integral_const_mul, heval, slowFastAVec_slowFastArea_zero]
  refine ⟨(hint.const_mul 2).smul_const v, ?_⟩
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : 2 * (2 / Real.sqrt 2) = 2 * Real.sqrt 2 := by
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    linarith
  rw [h2]
  ext i
  fin_cases i <;> simp [v, smul_eq_mul]

end ContourIntegrals

end Papers.arxiv_2306_05765
