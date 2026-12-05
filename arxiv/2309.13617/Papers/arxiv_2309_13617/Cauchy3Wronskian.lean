module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Problem 3a (Wronskian ODE): PDE Reduction, Elimination, and Weak Solver (`2309.13617`)

Formalizes the classical PDE reduction for `shapeImpedanceG`, Wronskian elimination identity
(`wronskian_elimination_identity`), classical integrating-factor representation, weak
`H¹(0, L) × L²(0, L)` Wronskian ODE uniqueness (`wronskian_ode_weak_unique`), and weak Wronskian
ODE existence with explicit `H¹` norm bound (`existsUnique_wronskian_ode_weak`) for Problem 3 of
Kaltenbacher and Rundell (`arXiv:2309.13617v1`, Section 3).

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Real Topology

/-! ### 1. Classical PDE Reduction and Wronskian Elimination -/

private lemma partialX_eq_fderiv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 1 u p) : partialX u p = fderiv ℝ u p (1, 0) := by
  have h_line : HasDerivAt (fun x : ℝ ↦ (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h : HasDerivAt (fun x : ℝ ↦ u (x, p.2)) (fderiv ℝ u p (1, 0)) p.1 :=
    (hu.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.1 h_line
  rw [partialX_def, h.deriv]

private lemma partialY_eq_fderiv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 1 u p) : partialY u p = fderiv ℝ u p (0, 1) := by
  have h_line : HasDerivAt (fun y : ℝ ↦ (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have h : HasDerivAt (fun y : ℝ ↦ u (p.1, y)) (fderiv ℝ u p (0, 1)) p.2 :=
    (hu.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.2 h_line
  rw [partialY_def, h.deriv]

private lemma fderiv_proj_contDiffAt {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (v : ℝ × ℝ) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ fderiv ℝ u q v) p :=
  (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const

private lemma hasDerivAt_partialX_comp_graph {u : ℝ × ℝ → ℝ} {ℓ : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u (x, ℓ x)) (hℓ : DifferentiableAt ℝ ℓ x) :
    HasDerivAt (fun s ↦ partialX u (s, ℓ s))
      (partialXX u (x, ℓ x) + deriv ℓ x * partialXY u (x, ℓ x)) x := by
  have hu_nhds : ∀ᶠ q in 𝓝 (x, ℓ x), ContDiffAt ℝ 1 u q := by
    filter_upwards [hu.eventually (by simp)] with q hq; exact hq.of_le (by norm_num)
  have h1 := fderiv_proj_contDiffAt hu (1, 0)
  have h2 := fderiv_proj_contDiffAt hu (0, 1)
  have hf_eq : (fun q : ℝ × ℝ ↦ partialX u q) =ᶠ[𝓝 (x, ℓ x)] fun q ↦ fderiv ℝ u q (1, 0) :=
    hu_nhds.mono fun _ ↦ partialX_eq_fderiv
  have h_graph : HasDerivAt (fun s ↦ (s, ℓ s)) (1, deriv ℓ x) x :=
    (hasDerivAt_id x).prodMk hℓ.hasDerivAt
  have h_line : HasDerivAt (fun s : ℝ ↦ (s, ℓ x)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x (ℓ x))
  have h_xx : partialXX u (x, ℓ x) = fderiv ℝ (fun q ↦ fderiv ℝ u q (1, 0)) (x, ℓ x) (1, 0) := by
    have hs := (h1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x h_line
    have hev : (fun s ↦ partialX u (s, ℓ x)) =ᶠ[𝓝 x] fun s ↦ fderiv ℝ u (s, ℓ x) (1, 0) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hf_eq
    exact (partialXX_def u (x, ℓ x)).trans (hev.deriv_eq.trans hs.deriv)
  have h_xy : partialXY u (x, ℓ x) = fderiv ℝ (fun q ↦ fderiv ℝ u q (1, 0)) (x, ℓ x) (0, 1) := by
    have hs := (h2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x h_line
    have hev : (fun s ↦ partialY u (s, ℓ x)) =ᶠ[𝓝 x] fun s ↦ fderiv ℝ u (s, ℓ x) (0, 1) :=
      ((continuousAt_id.prodMk continuousAt_const).eventually hu_nhds).mono fun _ ↦
        partialY_eq_fderiv
    have hfd_swap : ∀ a b : ℝ × ℝ,
        fderiv ℝ (fun q ↦ fderiv ℝ u q a) (x, ℓ x) b =
          fderiv ℝ (fderiv ℝ u) (x, ℓ x) b a := fun a b ↦ by
      have hhd := ((hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
        one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const a (x, ℓ x))
      rw [hhd.fderiv]; simp
    have hs_eq : deriv (fun s ↦ fderiv ℝ u (s, ℓ x) (0, 1)) x =
        fderiv ℝ (fun q ↦ fderiv ℝ u q (0, 1)) (x, ℓ x) (1, 0) := hs.deriv
    rw [partialXY_def, hev.deriv_eq, hs_eq, hfd_swap, hfd_swap]
    exact (hu.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq (1, 0) (0, 1)
  have hlin : fderiv ℝ (fun q ↦ fderiv ℝ u q (1, 0)) (x, ℓ x) (1, deriv ℓ x) =
      partialXX u (x, ℓ x) + deriv ℓ x * partialXY u (x, ℓ x) := by
    have hsp : (1, deriv ℓ x) = ((1 : ℝ), (0 : ℝ)) + deriv ℓ x • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsp, map_add, map_smul, smul_eq_mul, h_xx, h_xy]
  have h_comp := (h1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x h_graph
  exact (h_comp.congr_of_eventuallyEq (h_graph.continuousAt.eventually hf_eq)).congr_deriv hlin

private lemma hasDerivAt_comp_graph_real {u : ℝ × ℝ → ℝ} {ℓ : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 1 u (x, ℓ x)) (hℓ : DifferentiableAt ℝ ℓ x) :
    HasDerivAt (fun s ↦ u (s, ℓ s))
      (partialX u (x, ℓ x) + deriv ℓ x * partialY u (x, ℓ x)) x := by
  have h_line : HasDerivAt (fun s : ℝ ↦ (s, ℓ s)) ((1 : ℝ), deriv ℓ x) x :=
    (hasDerivAt_id x).prodMk hℓ.hasDerivAt
  have h_comp := (hu.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x h_line
  have hsp : (1, deriv ℓ x) = ((1 : ℝ), (0 : ℝ)) + deriv ℓ x • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rwa [hsp, map_add, map_smul, smul_eq_mul, ← partialX_eq_fderiv hu,
    ← partialY_eq_fderiv hu] at h_comp

/-- Classical PDE reduction (`fracCauchy.tex`, L851–854): for `C²` harmonic `u` at `(x, ℓ x)` and
differentiable `ℓ, dl` at `x`,
`G(u, ℓ, γ̃)(dl, dγ̃)(x) = d/dx[dl(x) u_x(x, ℓ(x))] - dl(x) γ̃(x) u_y(x, ℓ(x)) - dγ̃(x) u(x, ℓ(x))`.
-/
theorem shapeImpedanceG_eq_deriv_sub {u : ℝ × ℝ → ℝ} {ℓ gamtil dl dgam : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u (x, ℓ x)) (hlap : planarLaplacian u (x, ℓ x) = 0)
    (hℓ : DifferentiableAt ℝ ℓ x) (hdl : DifferentiableAt ℝ dl x) :
    shapeImpedanceG u ℓ gamtil dl dgam x =
      deriv (fun s ↦ dl s * partialX u (s, ℓ s)) x -
        dl x * gamtil x * partialY u (x, ℓ x) - dgam x * u (x, ℓ x) := by
  have hprod := hdl.hasDerivAt.fun_mul (hasDerivAt_partialX_comp_graph hu hℓ)
  rw [shapeImpedanceG_def, hprod.deriv]; rw [planarLaplacian_def] at hlap
  linear_combination -dl x * hlap

/-- Wronskian elimination identity (`fracCauchy.tex`, L893–901): for `C²` harmonic `u₁, u₂` at
`(x, ℓ x)` and differentiable `ℓ, dl` at `x`, eliminating `dγ̃` yields
`G(u₁, ℓ, γ̃)(dl, dγ̃)(x) u₂(x, ℓ(x)) - G(u₂, ℓ, γ̃)(dl, dγ̃)(x) u₁(x, ℓ(x)) =`
`d/dx[dl(x) α̃[ℓ, u](x)] - dl(x) β̃[ℓ, γ̃, u](x)`. -/
theorem wronskian_elimination_identity {u₁ u₂ : ℝ × ℝ → ℝ} {ℓ gamtil dl dgam : ℝ → ℝ} {x : ℝ}
    (hu₁ : ContDiffAt ℝ 2 u₁ (x, ℓ x)) (hu₂ : ContDiffAt ℝ 2 u₂ (x, ℓ x))
    (hlap₁ : planarLaplacian u₁ (x, ℓ x) = 0) (hlap₂ : planarLaplacian u₂ (x, ℓ x) = 0)
    (hℓ : DifferentiableAt ℝ ℓ x) (hdl : DifferentiableAt ℝ dl x) :
    shapeImpedanceG u₁ ℓ gamtil dl dgam x * u₂ (x, ℓ x) -
        shapeImpedanceG u₂ ℓ gamtil dl dgam x * u₁ (x, ℓ x) =
      deriv (fun s ↦ dl s * wronskianCoeffA u₁ u₂ ℓ s) x -
        dl x * wronskianCoeffB u₁ u₂ ℓ gamtil x := by
  have hu₁' := hu₁.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hu₂' := hu₂.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hW_der : HasDerivAt (fun s ↦ wronskianCoeffA u₁ u₂ ℓ s)
      ((partialXX u₁ (x, ℓ x) + deriv ℓ x * partialXY u₁ (x, ℓ x)) * u₂ (x, ℓ x) +
        partialX u₁ (x, ℓ x) * (partialX u₂ (x, ℓ x) + deriv ℓ x * partialY u₂ (x, ℓ x)) -
       ((partialXX u₂ (x, ℓ x) + deriv ℓ x * partialXY u₂ (x, ℓ x)) * u₁ (x, ℓ x) +
        partialX u₂ (x, ℓ x) * (partialX u₁ (x, ℓ x) + deriv ℓ x * partialY u₁ (x, ℓ x)))) x := by
    have ha := (hasDerivAt_partialX_comp_graph hu₁ hℓ).fun_mul (hasDerivAt_comp_graph_real hu₂' hℓ)
    have hb := (hasDerivAt_partialX_comp_graph hu₂ hℓ).fun_mul (hasDerivAt_comp_graph_real hu₁' hℓ)
    simpa only [← wronskianCoeffA_def] using ha.fun_sub hb
  have hprod := hdl.hasDerivAt.fun_mul hW_der
  have hd₁ := hdl.hasDerivAt.fun_mul (hasDerivAt_partialX_comp_graph hu₁ hℓ)
  have hd₂ := hdl.hasDerivAt.fun_mul (hasDerivAt_partialX_comp_graph hu₂ hℓ)
  rw [shapeImpedanceG_eq_deriv_sub hu₁ hlap₁ hℓ hdl,
    shapeImpedanceG_eq_deriv_sub hu₂ hlap₂ hℓ hdl,
    hd₁.deriv, hd₂.deriv, hprod.deriv, wronskianCoeffA_def, wronskianCoeffB_def]
  ring

/-- Classical integrating-factor representation for `dl` (`eqn:dl`, `fracCauchy.tex`, L910–914):
if `W` is `C¹` and nonvanishing on `[0, x]`, `B` and `rhs` are continuous on `[0, x]`, and
`dl` is `C¹` with `deriv (W * dl) - B * dl = rhs` on `[0, x]`, then `dl x` matches the explicit
integrating-factor formula. -/
theorem classical_wronskian_ode_integrating_factor {W B rhs dl : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hW : ∀ t ∈ Icc 0 x, DifferentiableAt ℝ W t ∧ W t ≠ 0)
    (hBc : ContinuousOn B (Icc 0 x)) (hrc : ContinuousOn rhs (Icc 0 x))
    (hdl : ∀ t ∈ Icc 0 x, DifferentiableAt ℝ dl t)
    (hode : ∀ t ∈ Icc 0 x, deriv (fun s ↦ W s * dl s) t - B t * dl t = rhs t) :
    dl x = (W x)⁻¹ *
      (Real.exp (∫ t in (0 : ℝ)..x, B t / W t) * (dl 0 * W 0) +
        ∫ s in (0 : ℝ)..x, rhs s * Real.exp (∫ t in s..x, B t / W t)) := by
  have hW_cont : ContinuousOn W (Icc 0 x) := fun t ht ↦ (hW t ht).1.continuousAt.continuousWithinAt
  have hdl_cont : ContinuousOn dl (Icc 0 x) := fun t ht ↦ (hdl t ht).continuousAt.continuousWithinAt
  have hBW_cont : ContinuousOn (fun t ↦ B t / W t) (Icc 0 x) :=
    hBc.div hW_cont fun t ht ↦ (hW t ht).2
  have hBW_int : IntervalIntegrable (fun t ↦ B t / W t) volume 0 x :=
    hBW_cont.intervalIntegrable_of_Icc hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [intervalIntegral.integral_same, Real.exp_zero, one_mul, add_zero]
    field_simp [(hW 0 ⟨le_rfl, le_rfl⟩).2]
  let P : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, B t / W t
  let q : ℝ → ℝ := fun s ↦ Real.exp (-P s) * (W s * dl s)
  have hP_cont : ContinuousOn P (Icc 0 x) := fun s hs ↦
    (intervalIntegral.continuousOn_primitive_interval (a := 0) (b := x)
      ((uIcc_of_le hx).symm ▸ hBW_cont.integrableOn_Icc)).mono (by rw [uIcc_of_le hx]) s hs
  have hq_cont : ContinuousOn q (Icc 0 x) :=
    ((Real.continuous_exp.comp continuous_neg).comp_continuousOn hP_cont).mul (hW_cont.mul hdl_cont)
  have hq_der : ∀ s ∈ Ioo 0 x, HasDerivAt q (rhs s * Real.exp (-P s)) s := fun s hs ↦ by
    have hs_Icc := Ioo_subset_Icc_self hs
    have hP_at : HasDerivAt P (B s / W s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hBW_int.mono_set (by
          rw [uIcc_of_le hx, uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le))
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
          (fun t ht ↦ hBW_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)) s hs)
        (hBW_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    refine ((hP_at.neg.exp).mul ((hW s hs_Icc).1.mul (hdl s hs_Icc)).hasDerivAt).congr_deriv ?_
    have hode_s : deriv (fun t ↦ W t * dl t) s = rhs s + B s * dl s :=
      eq_add_of_sub_eq (hode s hs_Icc)
    change Real.exp (-P s) * -(B s / W s) * (W s * dl s) +
      Real.exp (-P s) * deriv (fun t ↦ W t * dl t) s = rhs s * Real.exp (-P s)
    rw [hode_s]; field_simp [(hW s hs_Icc).2]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx_pos.le hq_cont hq_der
    ((hrc.mul ((Real.continuous_exp.comp continuous_neg).comp_continuousOn
      hP_cont)).intervalIntegrable_of_Icc hx_pos.le)
  have hq0 : q 0 = dl 0 * W 0 := by simp [q, P, mul_comm]
  have h_int_eq : ∫ s in (0 : ℝ)..x, rhs s * Real.exp (∫ t in s..x, B t / W t) =
      Real.exp (P x) * ∫ s in (0 : ℝ)..x, rhs s * Real.exp (-P s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hBW_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hs))
      (hBW_int.mono_set (uIcc_subset_uIcc hs right_mem_uIcc))
    rw [eq_sub_of_add_eq' hadd, sub_eq_add_neg, Real.exp_add]; ring
  rw [h_int_eq, hftc, hq0]
  have hqx_eq : Real.exp (P x) * q x = W x * dl x := by
    dsimp [q]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  change dl x = (W x)⁻¹ *
    (Real.exp (P x) * (dl 0 * W 0) + Real.exp (P x) * (q x - dl 0 * W 0))
  calc dl x = (W x)⁻¹ * (W x * dl x) := (inv_mul_cancel_left₀ (hW x ⟨hx_pos.le, le_rfl⟩).2 _).symm
    _ = (W x)⁻¹ * (Real.exp (P x) * q x) := by rw [hqx_eq]
    _ = (W x)⁻¹ * (Real.exp (P x) * (dl 0 * W 0) +
        Real.exp (P x) * (q x - dl 0 * W 0)) := by ring

/-! ### 2. Weak `H¹(0, L) × L²(0, L)` Wronskian ODE Solver, Norm Bound, and Uniqueness -/

private lemma intervalIoo_finiteMeasure {a b : ℝ} : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma acOnInterval_of_hasDerivAt {L : ℝ} (hL : 0 < L) {W W' : ℝ → ℝ}
    (hW_der : ∀ t ∈ Icc 0 L, HasDerivAt W (W' t) t) (hW'_cont : ContinuousOn W' (Icc 0 L)) :
    AbsolutelyContinuousOnInterval W 0 L := by
  have hW_cont : ContinuousOn W (Icc 0 L) :=
    fun t ht ↦ (hW_der t ht).continuousAt.continuousWithinAt
  have hW_int : IntervalIntegrable W' volume 0 L := hW'_cont.intervalIntegrable_of_Icc hL.le
  refine (((LipschitzWith.const (W 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
    (hW_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr fun t ht ↦ ?_
  rw [uIcc_of_le hL.le] at ht
  have hsub : Icc 0 t ⊆ Icc 0 L := Icc_subset_Icc_right ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hW_cont.mono hsub)
    (fun s hs ↦ hW_der s (hsub (Ioo_subset_Icc_self hs)))
    (hW_int.mono_set (by rw [uIcc_of_le hL.le, uIcc_of_le ht.1]; exact hsub))
  dsimp only [Pi.add_apply]; linarith

private lemma hasDerivAt_integral_div {L : ℝ} (hL : 0 < L) {W B : ℝ → ℝ}
    (hBW_cont : ContinuousOn (fun t ↦ B t / W t) (Icc 0 L))
    (hBW_int : IntervalIntegrable (fun t ↦ B t / W t) volume 0 L) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, B u / W u) (B t / W t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hBW_int.mono_set (by
      rw [uIcc_of_le hL.le, uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le))
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun s hs ↦ hBW_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)) t ht)
    (hBW_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))

private lemma norm_toLp_const_Ioo {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C) :
    ‖(memLp_const C (μ := volume.restrict (Ioo a b)) (p := 2)).toLp (fun _ ↦ C)‖ =
      √(b - a) * C := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := intervalIoo_finiteMeasure
  have hne0 : volume.restrict (Ioo a b) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]; linarith
  rw [MeasureTheory.Lp.norm_toLp, MeasureTheory.eLpNorm_const _ (by norm_num) hne0,
    Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg hC, ENNReal.toReal_ofReal hC, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sub_pos.mpr hab).le, Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, one_div]
  ring

private lemma norm_toLp_le_sqrt_mul_bound {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ t ∈ Ioo a b, |f t| ≤ C) :
    ‖hf.toLp f‖ ≤ √(b - a) * C := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := intervalIoo_finiteMeasure
  calc ‖hf.toLp f‖ ≤ ‖(memLp_const C (μ := volume.restrict (Ioo a b)) (p := 2)).toLp _‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [hf.coeFn_toLp,
          (memLp_const C (μ := volume.restrict (Ioo a b)) (p := 2)).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t ht hc ht_mem
        rw [ht, hc, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC]
        exact hle t ht_mem
    _ = √(b - a) * C := norm_toLp_const_Ioo hab hC

private lemma norm_toLp_mul_le {a b : ℝ} {g : ℝ → ℝ} (w : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hgw : MemLp (fun x ↦ g x * w x) 2 (volume.restrict (Ioo a b)))
    {M : ℝ} (hM : 0 ≤ M) (hle : ∀ x ∈ Ioo a b, |g x| ≤ M) :
    ‖hgw.toLp (fun x ↦ g x * w x)‖ ≤ M * ‖w‖ := by
  have h1 := Lp.norm_le_add_of_ae_norm_le (f := hgw.toLp _) (g := w)
    (h := (0 : Lp ℝ 2 (volume.restrict (Ioo a b)))) hM zero_le_one (by
      filter_upwards [hgw.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b)),
        ae_restrict_mem measurableSet_Ioo] with x hx hz hx_mem
      rw [hx, hz, Pi.zero_apply, norm_zero, mul_zero, add_zero, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hle x hx_mem) (abs_nonneg _))
  simpa only [norm_zero, mul_zero, add_zero] using h1

/-- Weak `H¹(0, L) × L²(0, L)` Wronskian ODE uniqueness: if `W` is `C¹` on `[0, L]` with
`W ≠ 0`, `B` is continuous on `[0, L]`, and `dl : IntervalH1 L` has `dl(0) = 0` and solves
`W'(t) dl(t) + W(t) dl'(t) - B(t) dl(t) = 0` a.e. on `(0, L)`, then `dl = 0`. -/
theorem wronskian_ode_weak_unique {L : ℝ} (hL : 0 < L) {W W' B : ℝ → ℝ}
    (hW_der : ∀ t ∈ Icc 0 L, HasDerivAt W (W' t) t)
    (hW'_cont : ContinuousOn W' (Icc 0 L)) (hW_ne : ∀ t ∈ Icc 0 L, W t ≠ 0)
    (hBc : ContinuousOn B (Icc 0 L)) {dl : IntervalH1 L}
    (hdl0 : TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩ = 0)
    (hode : ∀ᵐ t ∂volume.restrict (Ioo 0 L),
      W' t * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t) +
        W t * TauCeti.W1p.gradient dl t -
        B t * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t) = 0) :
    dl = 0 := by
  let dl_fn : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t)
  have hdl_ac := TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL dl
  have hW_cont : ContinuousOn W (Icc 0 L) :=
    fun t ht ↦ (hW_der t ht).continuousAt.continuousWithinAt
  have hBW_cont : ContinuousOn (fun t ↦ B t / W t) (Icc 0 L) := hBc.div hW_cont hW_ne
  have hBW_int : IntervalIntegrable (fun t ↦ B t / W t) volume 0 L :=
    hBW_cont.intervalIntegrable_of_Icc hL.le
  let P : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, B t / W t
  let q : ℝ → ℝ := fun s ↦ Real.exp (-P s) * (W s * dl_fn s)
  have hE_ac :=
    (hBW_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
      (φ := fun x : ℝ ↦ Real.exp (-x)) fun _ _ ↦ (Real.contDiff_exp.comp contDiff_neg).contDiffAt
  have hq_ac := hE_ac.mul ((acOnInterval_of_hasDerivAt hL hW_der hW'_cont).mul hdl_ac)
  have hq_ae_zero : ∀ᵐ t, t ∈ uIcc 0 L → HasDerivAt q 0 t := by
    have h_ode_ae : ∀ᵐ t, t ∈ Ioo 0 L →
        W' t * dl_fn t + W t * TauCeti.W1p.gradient dl t - B t * dl_fn t = 0 := by
      simpa only [ae_restrict_iff' measurableSet_Ioo] using hode
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL dl, h_ode_ae,
      volume.ae_ne 0, volume.ae_ne L] with t hdl_t hode_t ht0 htL ht_uIcc
    rw [uIcc_of_le hL.le] at ht_uIcc
    have ht_Ioo : t ∈ Ioo 0 L := ⟨lt_of_le_of_ne ht_uIcc.1 ht0.symm, lt_of_le_of_ne ht_uIcc.2 htL⟩
    have hE_at := (hasDerivAt_integral_div hL hBW_cont hBW_int ht_Ioo).neg.exp
    have hdl_at := hdl_t (uIoc_of_le hL.le ▸ Ioo_subset_Ioc_self ht_Ioo)
    refine (hE_at.fun_mul ((hW_der t ht_uIcc).fun_mul hdl_at)).congr_deriv ?_
    have hode' := sub_eq_zero.mp (hode_t ht_Ioo)
    have hWt := hW_ne t ht_uIcc
    calc Real.exp (-P t) * -(B t / W t) * (W t * dl_fn t) +
          Real.exp (-P t) * (W' t * dl_fn t + W t * TauCeti.W1p.gradient dl t)
        = Real.exp (-P t) * (-(B t / W t) * (W t * dl_fn t) + B t * dl_fn t) := by
            rw [hode']; ring
      _ = 0 := by field_simp [hWt]; ring
  obtain ⟨C, hC⟩ := hq_ac.const_of_ae_hasDerivAt_zero hq_ae_zero
  have hC0 : C = 0 := by
    have hdl_fn0 : dl_fn 0 = 0 := by simpa only [dl_fn, projIcc_left hL.le] using hdl0
    have h0 := (hC 0 left_mem_uIcc).symm
    change C = Real.exp (-P 0) * (W 0 * dl_fn 0) at h0
    simpa only [hdl_fn0, mul_zero] using h0
  have hrep0 : TauCeti.W1p.intervalRepresentativeL hL dl = 0 := by
    ext ⟨t, ht⟩
    have hqt := (hC t (uIcc_of_le hL.le ▸ ht)).trans hC0
    have hdl_t : dl_fn t = 0 :=
      ((mul_eq_zero.mp hqt).resolve_left (Real.exp_ne_zero _) |> mul_eq_zero.mp).resolve_left
        (hW_ne t ht)
    simpa only [ContinuousMap.coe_zero, Pi.zero_apply, dl_fn, projIcc_of_mem hL.le ht] using hdl_t
  exact TauCeti.W1p.intervalRepresentativeL_injective hL (hrep0.trans (map_zero _).symm)

/-- Weak `H¹(0, L) × L²(0, L)` Wronskian ODE existence and explicit `H¹` norm bound. -/
theorem existsUnique_wronskian_ode_weak {L c_W M_W M_W' M_B : ℝ} (hL : 0 < L) (hcW : 0 < c_W)
    (hMW' : 0 ≤ M_W') (hMB : 0 ≤ M_B) {W W' B : ℝ → ℝ}
    (hW_der : ∀ t ∈ Icc 0 L, HasDerivAt W (W' t) t) (hW'_cont : ContinuousOn W' (Icc 0 L))
    (hW_low : ∀ t ∈ Icc 0 L, c_W ≤ |W t|) (hW_top : ∀ t ∈ Icc 0 L, |W t| ≤ M_W)
    (hW'_top : ∀ t ∈ Icc 0 L, |W' t| ≤ M_W') (hBc : ContinuousOn B (Icc 0 L))
    (hB_top : ∀ t ∈ Icc 0 L, |B t| ≤ M_B) :
    ∃ C > 0, ∀ (dl₀ : ℝ) (rhs : IntervalL2 L),
      ∃! dl : IntervalH1 L,
        TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩ = dl₀ ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 L),
          W' t * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t) +
            W t * TauCeti.W1p.gradient dl t -
            B t * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t) = rhs t) ∧
        ‖dl‖ ≤ C * (|dl₀| + ‖rhs‖) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := intervalIoo_finiteMeasure
  have hW_ne : ∀ t ∈ Icc 0 L, W t ≠ 0 := fun t ht h0 ↦ by
    have := hW_low t ht; rw [h0, abs_zero] at this; linarith
  have hW_cont : ContinuousOn W (Icc 0 L) :=
    fun t ht ↦ (hW_der t ht).continuousAt.continuousWithinAt
  have hMW : 0 < M_W := lt_of_lt_of_le hcW ((hW_low 0 (left_mem_Icc.mpr hL.le)).trans
    (hW_top 0 (left_mem_Icc.mpr hL.le)))
  let M_E := Real.exp (L * (M_B / c_W))
  let C_sup := c_W⁻¹ * M_E * max M_W (M_E * √L)
  let C_grad := c_W⁻¹ * (1 + √L * (M_B + M_W') * C_sup)
  let C := 1 + √L * C_sup + C_grad
  have hME_pos : 0 < M_E := Real.exp_pos _
  have hCsup_pos : 0 < C_sup :=
    mul_pos (mul_pos (inv_pos.mpr hcW) hME_pos) (lt_of_lt_of_le hMW (le_max_left _ _))
  refine ⟨C, by positivity, fun dl₀ rhs ↦ ?_⟩
  have hBW_cont : ContinuousOn (fun t ↦ B t / W t) (Icc 0 L) := hBc.div hW_cont hW_ne
  have hBW_int : IntervalIntegrable (fun t ↦ B t / W t) volume 0 L :=
    hBW_cont.intervalIntegrable_of_Icc hL.le
  let P : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, B t / W t
  let E_pos : ℝ → ℝ := fun s ↦ Real.exp (P s)
  let E_neg : ℝ → ℝ := fun s ↦ Real.exp (-P s)
  have hP_ac := hBW_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hE_pos_ac := hP_ac.comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hE_neg_cont : ContinuousOn E_neg (Icc 0 L) :=
    (Real.continuous_exp.comp continuous_neg).comp_continuousOn
      (uIcc_of_le hL.le ▸ hP_ac.continuousOn')
  have hr_int : IntervalIntegrable (rhs : ℝ → ℝ) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le, IntegrableOn,
      ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    exact (Lp.memLp rhs).integrable one_le_two
  have h_prod_int := hr_int.mul_continuousOn (uIcc_of_le hL.le ▸ hE_neg_cont)
  let Q : ℝ → ℝ := fun s ↦ dl₀ * W 0 + ∫ t in (0 : ℝ)..s, rhs t * E_neg t
  have hQ_ac :=
    ((LipschitzWith.const (dl₀ * W 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (h_prod_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  let dl_raw : ℝ → ℝ := fun s ↦ (W s)⁻¹ * (E_pos s * Q s)
  let dl_fn : ℝ → ℝ := fun s ↦ dl_raw (projIcc 0 L hL.le s)
  have hdl_raw_ac := ((acOnInterval_of_hasDerivAt hL hW_der hW'_cont).inv
    fun t ht ↦ hW_ne t (uIcc_of_le hL.le ▸ ht)).mul (hE_pos_ac.mul hQ_ac)
  have hdl_ac : AbsolutelyContinuousOnInterval dl_fn 0 L :=
    hdl_raw_ac.congr fun t ht ↦ by
      rw [uIcc_of_le hL.le] at ht
      change (W t)⁻¹ * (E_pos t * Q t) = dl_fn t
      simp only [dl_fn, projIcc_of_mem hL.le ht, dl_raw]
  have hQ_ae : ∀ᵐ t, t ∈ uIcc 0 L → HasDerivAt Q (rhs t * E_neg t) t := by
    filter_upwards [h_prod_int.ae_hasDerivAt_integral] with t ht ht_mem
    exact (ht ht_mem 0 left_mem_uIcc).const_add _
  have hdl_ae_der : ∀ᵐ t, t ∈ Ioo 0 L →
      HasDerivAt dl_fn ((W t)⁻¹ * (rhs t + B t * dl_fn t - W' t * dl_fn t)) t := by
    filter_upwards [hQ_ae] with t hQ_t ht
    have ht_Icc := Ioo_subset_Icc_self ht
    have hev : dl_raw =ᶠ[𝓝 t] dl_fn :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
        simp only [dl_fn, projIcc_of_mem hL.le (Ioo_subset_Icc_self hs)]
    refine (((((hW_der t ht_Icc).inv (hW_ne t ht_Icc)).fun_mul
      ((hasDerivAt_integral_div hL hBW_cont hBW_int ht).exp.fun_mul
        (hQ_t (uIcc_of_le hL.le ▸ ht_Icc))))).congr_of_eventuallyEq hev.symm).congr_deriv ?_
    have hEprod : E_pos t * E_neg t = 1 := by
      dsimp only [E_pos, E_neg]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hdl_eq : dl_fn t = (W t)⁻¹ * (E_pos t * Q t) := by
      simp only [dl_fn, projIcc_of_mem hL.le ht_Icc, dl_raw]
    rw [hdl_eq]; have hWt := hW_ne t ht_Icc
    calc -(W' t) / W t ^ 2 * (E_pos t * Q t) +
          (W t)⁻¹ * (E_pos t * (B t / W t) * Q t + E_pos t * (rhs t * E_neg t))
        = (W t)⁻¹ * ((E_pos t * E_neg t) * rhs t +
            B t * ((W t)⁻¹ * (E_pos t * Q t)) - W' t * ((W t)⁻¹ * (E_pos t * Q t))) := by
          field_simp [hWt]; ring
      _ = (W t)⁻¹ * (rhs t + B t * ((W t)⁻¹ * (E_pos t * Q t)) -
            W' t * ((W t)⁻¹ * (E_pos t * Q t))) := by rw [hEprod, one_mul]
  have hP_abs : ∀ t ∈ Icc 0 L, |P t| ≤ L * (M_B / c_W) := fun t ht ↦ by
    have hint_norm := intervalIntegral.norm_integral_le_integral_norm ht.1 (f := fun s ↦ B s / W s)
      (μ := volume)
    rw [Real.norm_eq_abs] at hint_norm
    have h_mono : ∫ s in (0 : ℝ)..t, ‖B s / W s‖ ≤ ∫ _ in (0 : ℝ)..t, M_B / c_W :=
      intervalIntegral.integral_mono_on ht.1
        ((hBW_cont.mono (Icc_subset_Icc_right ht.2)).norm.intervalIntegrable_of_Icc ht.1)
        intervalIntegrable_const fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_div]
          exact div_le_div₀ hMB (hB_top s ⟨hs.1, hs.2.trans ht.2⟩) hcW
            (hW_low s ⟨hs.1, hs.2.trans ht.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h_mono
    exact hint_norm.trans (h_mono.trans
      (mul_le_mul_of_nonneg_right ht.2 (div_nonneg hMB hcW.le)))
  have hE_neg_le : ∀ t ∈ Icc 0 L, E_neg t ≤ M_E :=
    fun t ht ↦ Real.exp_le_exp.mpr ((neg_le_abs _).trans (hP_abs t ht))
  have hrhs_L1 : ∫ s in (0 : ℝ)..L, |rhs s| ≤ √L * ‖rhs‖ := by
    have hL1 := MeasureTheory.Lp.integral_norm_le_mul_norm rhs
    have hpow : ((ENNReal.ofReal (L - 0)) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = √L := by
      rw [sub_zero, show (1 : ℝ) - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num,
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le, Real.sqrt_eq_rpow]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, hpow] at hL1
    rw [intervalIntegral.integral_of_le hL.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    simpa only [Real.norm_eq_abs] using hL1
  have hdl_sup : ∀ t ∈ Icc 0 L, |dl_fn t| ≤ C_sup * (|dl₀| + ‖rhs‖) := fun t ht ↦ by
    have hint_abs : |∫ s in (0 : ℝ)..t, rhs s * E_neg s| ≤ M_E * (√L * ‖rhs‖) := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm ht.1
        (f := fun s ↦ rhs s * E_neg s) (μ := volume)
      rw [Real.norm_eq_abs] at h1
      have hsub : uIcc 0 t ⊆ uIcc 0 L := by
        rw [uIcc_of_le hL.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
      have h2 := intervalIntegral.integral_mono_on ht.1 (h_prod_int.mono_set hsub).norm
        ((hr_int.mono_set hsub).abs.const_mul _) fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hE_neg_le s ⟨hs.1, hs.2.trans ht.2⟩) (abs_nonneg _)
      have h3 := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hME_pos.le (abs_nonneg _))
        (hr_int.abs.const_mul _)
      rw [intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := L)] at h3
      exact h1.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_left hrhs_L1 hME_pos.le)))
    have hQ_t : |Q t| ≤ |dl₀| * M_W + M_E * (√L * ‖rhs‖) := (abs_add_le _ _).trans (by
      rw [abs_mul]; exact add_le_add
        (mul_le_mul_of_nonneg_left (hW_top 0 (left_mem_Icc.mpr hL.le)) (abs_nonneg _)) hint_abs)
    have hQ_le : |Q t| ≤ max M_W (M_E * √L) * (|dl₀| + ‖rhs‖) := hQ_t.trans (by
      have h1 : |dl₀| * M_W ≤ max M_W (M_E * √L) * |dl₀| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      have h2 : M_E * (√L * ‖rhs‖) ≤ max M_W (M_E * √L) * ‖rhs‖ := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      linarith)
    have hdl_eq : dl_fn t = (W t)⁻¹ * (E_pos t * Q t) := by
      simp only [dl_fn, projIcc_of_mem hL.le ht, dl_raw]
    rw [hdl_eq, abs_mul, abs_mul, abs_inv, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (inv_anti₀ hcW (hW_low t ht))
      (mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hP_abs t ht))) hQ_le
        (abs_nonneg _) hME_pos.le) (by positivity) (by positivity)).trans_eq
      (by dsimp only [C_sup]; ring)
  have hdl_fn_cont : Continuous dl_fn :=
    (uIcc_of_le hL.le ▸ hdl_raw_ac.continuousOn').comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (projIcc 0 L hL.le t).property
  let S := C_sup * (|dl₀| + ‖rhs‖)
  have hS_nn : 0 ≤ S := mul_nonneg hCsup_pos.le (by positivity)
  have hdl_deriv_ae : deriv dl_fn =ᵐ[volume.restrict (Ioo 0 L)]
      fun t ↦ (W t)⁻¹ * (rhs t + B t * dl_fn t - W' t * dl_fn t) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact hdl_ae_der.mono fun _ ht hm ↦ (ht hm).deriv
  have hrhs_mem : MemLp (rhs : ℝ → ℝ) 2 (volume.restrict (Ioo 0 L)) := Lp.memLp rhs
  have h_pt_bound : ∀ t ∈ Ioo 0 L,
      ‖(W t)⁻¹ * (rhs t + B t * dl_fn t - W' t * dl_fn t)‖ ≤
        c_W⁻¹ * |rhs t| + c_W⁻¹ * (M_B + M_W') * S := fun t ht ↦ by
    have ht_Icc := Ioo_subset_Icc_self ht
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    have hBdl : |B t * dl_fn t| ≤ M_B * S := by
      rw [abs_mul]; exact mul_le_mul (hB_top t ht_Icc) (hdl_sup t ht_Icc) (abs_nonneg _) hMB
    have hWdl : |W' t * dl_fn t| ≤ M_W' * S := by
      rw [abs_mul]; exact mul_le_mul (hW'_top t ht_Icc) (hdl_sup t ht_Icc) (abs_nonneg _) hMW'
    have htri : |rhs t + B t * dl_fn t - W' t * dl_fn t| ≤ |rhs t| + (M_B + M_W') * S := by
      linarith [abs_sub (rhs t + B t * dl_fn t) (W' t * dl_fn t),
        abs_add_le (rhs t) (B t * dl_fn t)]
    exact (mul_le_mul (inv_anti₀ hcW (hW_low t ht_Icc)) htri (abs_nonneg _)
      (inv_nonneg.mpr hcW.le)).trans_eq (by ring)
  have h_deriv_mem : MemLp (deriv dl_fn) 2 (volume.restrict (Ioo 0 L)) := by
    have hW_inv_cont : ContinuousOn (fun t ↦ (W t)⁻¹) (Ioo 0 L) :=
      (hW_cont.mono Ioo_subset_Icc_self).inv₀ fun t ht ↦ hW_ne t (Ioo_subset_Icc_self ht)
    have haes : AEStronglyMeasurable
        (fun t ↦ (W t)⁻¹ * (rhs t + B t * dl_fn t - W' t * dl_fn t))
        (volume.restrict (Ioo 0 L)) :=
      (hW_inv_cont.aestronglyMeasurable measurableSet_Ioo).mul
        ((hrhs_mem.aestronglyMeasurable.add
          (((hBc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
            hdl_fn_cont.aestronglyMeasurable)).sub
          (((hW'_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
            hdl_fn_cont.aestronglyMeasurable))
    exact (((hrhs_mem.norm.const_mul c_W⁻¹).add
      (memLp_const (c_W⁻¹ * (M_B + M_W') * S))).of_le_mul haes (c := 1) (by
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun t ht ↦ by
          rw [one_mul]
          exact (h_pt_bound t ht).trans_eq (Real.norm_of_nonneg (by positivity)).symm)).ae_eq
      hdl_deriv_ae.symm
  obtain ⟨dl, hdl_val, hdl_grad⟩ := hdl_ac.exists_w1p_value_gradient_ae_eq h_deriv_mem
  have hdl_rep : TauCeti.W1p.intervalRepresentativeL hL dl =
      ⟨fun t : Icc (0 : ℝ) L ↦ dl_fn t.val, hdl_fn_cont.comp continuous_subtype_val⟩ := by
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff hL dl _).mpr ?_
    filter_upwards [hdl_val, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
    have hproj : (projIcc 0 L hL.le t).val = t :=
      congrArg Subtype.val (projIcc_of_mem hL.le (Ioo_subset_Icc_self ht_mem))
    simpa only [ContinuousMap.coe_mk, hproj] using ht
  have hdl_0 : TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩ = dl₀ := by
    rw [hdl_rep]
    simp only [ContinuousMap.coe_mk, dl_fn, projIcc_of_mem hL.le (left_mem_Icc.mpr hL.le),
      dl_raw, P, Q, E_pos, intervalIntegral.integral_same, Real.exp_zero, one_mul, add_zero]
    field_simp [hW_ne 0 (left_mem_Icc.mpr hL.le)]
  have hdl_ode : ∀ᵐ t ∂volume.restrict (Ioo 0 L),
      W' t * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t) +
        W t * TauCeti.W1p.gradient dl t -
        B t * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t) = rhs t := by
    filter_upwards [hdl_grad, hdl_deriv_ae, ae_restrict_mem measurableSet_Ioo] with
      t hgr hder ht_mem
    rw [hdl_rep]
    have hproj : (projIcc 0 L hL.le t).val = t :=
      congrArg Subtype.val (projIcc_of_mem hL.le (Ioo_subset_Icc_self ht_mem))
    simp only [ContinuousMap.coe_mk, hproj]; rw [hgr, hder]
    field_simp [hW_ne t (Ioo_subset_Icc_self ht_mem)]; ring
  have h_val_norm : ‖TauCeti.W1p.value dl‖ ≤ √L * S := by
    have hdl_fn_mem : MemLp dl_fn 2 (volume.restrict (Ioo 0 L)) :=
      MemLp.of_bound hdl_fn_cont.aestronglyMeasurable S (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; simpa only [dl_fn, projIcc_val] using
          hdl_sup (projIcc 0 L hL.le t).val (projIcc 0 L hL.le t).property)
    calc ‖TauCeti.W1p.value dl‖ ≤ ‖hdl_fn_mem.toLp dl_fn‖ := Lp.norm_le_norm_of_ae_le (by
          filter_upwards [hdl_val, hdl_fn_mem.coeFn_toLp] with t htv htl; rw [htv, htl])
      _ ≤ √(L - 0) * S := norm_toLp_le_sqrt_mul_bound hL hdl_fn_mem hS_nn fun t _ ↦ by
          simpa only [dl_fn, projIcc_val] using
            hdl_sup (projIcc 0 L hL.le t).val (projIcc 0 L hL.le t).property
      _ = √L * S := by rw [sub_zero]
  have h_grad_norm : ‖TauCeti.W1p.gradient dl‖ ≤ C_grad * (|dl₀| + ‖rhs‖) := by
    have h_const_mem : MemLp (fun _ : ℝ ↦ c_W⁻¹ * (M_B + M_W') * S) 2
        (volume.restrict (Ioo 0 L)) := memLp_const _
    have h_dom := Lp.norm_le_add_of_ae_norm_le (f := TauCeti.W1p.gradient dl) (g := rhs)
      (h := h_const_mem.toLp _) (a := c_W⁻¹) (b := 1) (inv_nonneg.mpr hcW.le) zero_le_one (by
        filter_upwards [hdl_grad, hdl_deriv_ae, h_const_mem.coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t hgr hder hc ht_mem
        rw [hgr, hder, hc, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg
          (by positivity : 0 ≤ c_W⁻¹ * (M_B + M_W') * S)]
        exact h_pt_bound t ht_mem)
    rw [norm_toLp_const_Ioo hL (by positivity), sub_zero, one_mul] at h_dom
    have h_rhs_le : c_W⁻¹ * ‖rhs‖ ≤ c_W⁻¹ * (|dl₀| + ‖rhs‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (inv_nonneg.mpr hcW.le)
    calc ‖TauCeti.W1p.gradient dl‖ ≤ c_W⁻¹ * ‖rhs‖ + √L * (c_W⁻¹ * (M_B + M_W') * S) := h_dom
      _ ≤ c_W⁻¹ * (|dl₀| + ‖rhs‖) + √L * (c_W⁻¹ * (M_B + M_W') * S) := by linarith
      _ = C_grad * (|dl₀| + ‖rhs‖) := by dsimp only [C_grad, S]; ring
  have hdl_norm : ‖dl‖ ≤ C * (|dl₀| + ‖rhs‖) := by
    have hsq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq dl
    have hsum : ‖dl‖ ≤ ‖TauCeti.W1p.value dl‖ + ‖TauCeti.W1p.gradient dl‖ := by
      nlinarith [norm_nonneg dl, norm_nonneg (TauCeti.W1p.value dl),
        norm_nonneg (TauCeti.W1p.gradient dl)]
    have hnn : 0 ≤ |dl₀| + ‖rhs‖ := by positivity
    calc ‖dl‖ ≤ √L * (C_sup * (|dl₀| + ‖rhs‖)) + C_grad * (|dl₀| + ‖rhs‖) :=
          hsum.trans (add_le_add h_val_norm h_grad_norm)
      _ ≤ (1 + √L * C_sup + C_grad) * (|dl₀| + ‖rhs‖) := by nlinarith
  refine ⟨dl, ⟨hdl_0, hdl_ode, hdl_norm⟩, fun dl' ⟨hdl'0, hdl'ode, _⟩ ↦ sub_eq_zero.mp ?_⟩
  refine wronskian_ode_weak_unique hL hW_der hW'_cont hW_ne hBc ?_ ?_
  · rw [map_sub, ContinuousMap.coe_sub, Pi.sub_apply, hdl'0, hdl_0, sub_self]
  · filter_upwards [hdl'ode, hdl_ode,
      Lp.coeFn_sub (TauCeti.W1p.gradient dl') (TauCeti.W1p.gradient dl)] with t h1 h2 hgrad
    rw [map_sub, TauCeti.W1p.gradient_sub, hgrad]
    simp only [ContinuousMap.coe_sub, Pi.sub_apply]; linear_combination h1 - h2

end Papers.arxiv_2309_13617
