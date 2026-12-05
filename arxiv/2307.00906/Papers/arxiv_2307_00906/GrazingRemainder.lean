module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, Giacomo
   Dimarco, "A data-driven kinetic model for opinion dynamics with social network contacts",
   arXiv:2307.00906 (v1), https://arxiv.org/abs/2307.00906, DOI:
   https://doi.org/10.1017/S0956792524000068. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00906.CoupledMoments
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Grazing-Collision Remainder Bound and Asymptotic Fokker–Planck Limit

Formalization of the rigorous bivariate Taylor remainder bound $R_\epsilon = O(\epsilon^{3/2})$
and the quasi-invariant grazing limit $\epsilon \to 0^+$ in Section 3.2 of Giacomo Albi, Elisa
Calzola, and Giacomo Dimarco, *"A data-driven kinetic model for opinion dynamics with social network
contacts"*, `arXiv:2307.00906v1` (*Eur. J. Appl. Math.* 36 (2025), 264–290), proved under standard
Lean axioms.

## Main results

* `Papers.«arxiv-2307.00906».abs_taylorRemainder_le`: rigorous $O(\epsilon^{3/2})$ third-order
  bivariate Taylor remainder bound for $\varphi \in C^3(\mathbb{R}^2)$ with bounded third
  derivative.
* `Papers.«arxiv-2307.00906».tendsto_taylorRemainder_div_eps`: proof that $R_\epsilon / \epsilon
  \to 0$ as $\epsilon \to 0^+$.
* `Papers.«arxiv-2307.00906».tendsto_expected_increment_div_eps`: grazing-collision limit of
  $\frac{1}{\epsilon}\mathbb{E}[\varphi(v', c') - \varphi(v, c)]$ to the coupled Fokker–Planck
  generator integrand.

## Source correspondence

* Section 3.2 (`\label{FPdes}`): `\label{eq:Tayex}`, `\label{eq:Tayrem}`, `\label{eq:weakfp}`,
  `\label{eq:remind}`, `\label{eq:phi}`.
-/

public section

namespace Papers.arxiv_2307_00906

open Filter MeasureTheory ProbabilityTheory Set Topology

private lemma integrable_of_memLp_three' {Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω}
    [IsProbabilityMeasure Pprob] {X : Ω → ℝ} (hX : MemLp X 3 Pprob) : Integrable X Pprob :=
  (hX.mono_exponent (by norm_num)).integrable le_rfl

private lemma integrable_sq_of_memLp_three' {Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω}
    [IsProbabilityMeasure Pprob] {X : Ω → ℝ} (hX : MemLp X 3 Pprob) :
    Integrable (fun ω ↦ X ω ^ 2) Pprob :=
  (hX.mono_exponent (by norm_num)).integrable_sq

private lemma integrable_abs_cube_of_memLp_three' {Ω : Type*} [MeasurableSpace Ω]
    {Pprob : Measure Ω} {X : Ω → ℝ} (hX : MemLp X 3 Pprob) :
    Integrable (fun ω ↦ |X ω| ^ 3) Pprob :=
  (hX.integrable_norm_rpow (by norm_num) (by norm_num)).congr
    (Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs])

private lemma iteratedDeriv_line_two {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) (v c Δv Δc : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ φ (v + t * Δv, c + t * Δc)) 0 =
      iteratedDeriv 2 (fun w ↦ φ (w, c)) v * Δv ^ 2 +
        2 * deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) c) v * (Δv * Δc) +
        iteratedDeriv 2 (fun y ↦ φ (v, y)) c * Δc ^ 2 := by
  let g : ℝ → ℝ × ℝ := fun t ↦ (v + t * Δv, c + t * Δc)
  have hg : ∀ t, HasDerivAt g (Δv, Δc) t := fun t ↦ by
    simpa [g] using (((hasDerivAt_id t).mul_const Δv).const_add v).prodMk
      (((hasDerivAt_id t).mul_const Δc).const_add c)
  have hfirst : deriv (φ ∘ g) = fun t ↦ fderiv ℝ φ (g t) (Δv, Δc) := by
    ext t
    exact ((hφ.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (hg t)).deriv
  have hdf : ∀ z, DifferentiableAt ℝ (fderiv ℝ φ) z := fun z ↦
    ((hφ.fderiv_right (m := 2) (by norm_num)).contDiffAt (x := z)).differentiableAt (by norm_num)
  have h2 : iteratedDeriv 2 (φ ∘ g) 0 = fderiv ℝ (fderiv ℝ φ) (v, c) (Δv, Δc) (Δv, Δc) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfirst]
    have hcomp := (((hdf (g 0)).hasFDerivAt).clm_apply
      (hasFDerivAt_const (Δv, Δc) (g 0))).comp_hasDerivAt 0 (hg 0)
    have heq : (fun t ↦ (fderiv ℝ φ (g t)) (Δv, Δc)) =
        (fun y ↦ fderiv ℝ φ y (Δv, Δc)) ∘ g := rfl
    rw [heq, hcomp.deriv]; simp [g]
  have hxx : iteratedDeriv 2 (fun w ↦ φ (w, c)) v =
      fderiv ℝ (fderiv ℝ φ) (v, c) (1, 0) (1, 0) := by
    have h1 : deriv (fun u ↦ φ (u, c)) = fun w ↦ fderiv ℝ φ (w, c) (1, 0) := by
      ext w
      exact (TauCeti.hasDerivAt_slice_left
        (hφ.contDiffAt.differentiableAt (x := (w, c)) (by norm_num))).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    exact (TauCeti.hasDerivAt_fderiv_apply_fst (hdf (v, c)) (1, 0)).deriv
  have hyy : iteratedDeriv 2 (fun y ↦ φ (v, y)) c =
      fderiv ℝ (fderiv ℝ φ) (v, c) (0, 1) (0, 1) := by
    have h1 : deriv (fun z ↦ φ (v, z)) = fun y ↦ fderiv ℝ φ (v, y) (0, 1) := by
      ext y
      exact (TauCeti.hasDerivAt_slice_right
        (hφ.contDiffAt.differentiableAt (x := (v, y)) (by norm_num))).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    exact (TauCeti.hasDerivAt_fderiv_apply_snd (hdf (v, c)) (0, 1)).deriv
  have hxy : deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) c) v =
      fderiv ℝ (fderiv ℝ φ) (v, c) (1, 0) (0, 1) := by
    have h1 : (fun w ↦ deriv (fun y ↦ φ (w, y)) c) = fun w ↦ fderiv ℝ φ (w, c) (0, 1) := by
      ext w
      exact (TauCeti.hasDerivAt_slice_right
        (hφ.contDiffAt.differentiableAt (x := (w, c)) (by norm_num))).deriv
    rw [h1]
    exact (TauCeti.hasDerivAt_fderiv_apply_fst (hdf (v, c)) (0, 1)).deriv
  have hsymm : fderiv ℝ (fderiv ℝ φ) (v, c) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ φ) (v, c) (1, 0) (0, 1) :=
    ((hφ.contDiffAt (x := (v, c))).isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)
  have hdecomp : (Δv, Δc) = Δv • ((1 : ℝ), (0 : ℝ)) + Δc • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  change iteratedDeriv 2 (φ ∘ g) 0 = _
  rw [h2, hxx, hyy, hxy]
  set B := fderiv ℝ (fderiv ℝ φ) (v, c)
  rw [hdecomp, map_add, map_smul, map_smul]
  simp only [add_apply, smul_apply, smul_eq_mul, map_add, map_smul]
  rw [hsymm]; ring

private lemma bivariate_taylor_pointwise_bound {φ : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hφ : ContDiff ℝ 3 φ) (hB : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M) (v c Δv Δc : ℝ) :
    |φ (v + Δv, c + Δc) - φ (v, c) - bivariateSecondOrderTaylor φ v c Δv Δc| ≤
      (M / 2) * ‖(Δv, Δc)‖ ^ 3 := by
  let L : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Δv, Δc)
  let g : ℝ → ℝ := fun t ↦ φ (v + t * Δv, c + t * Δc)
  have hL : g = (fun z ↦ φ ((v, c) + z)) ∘ L := by ext t; simp [g, L, Prod.smul_mk]
  have hLnorm : ‖L‖ ≤ ‖(Δv, Δc)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun t ↦ ?_
    simp only [L, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      norm_smul, Real.norm_eq_abs, Prod.norm_def, mul_comm]
    exact le_rfl
  have hgCd : ContDiff ℝ 3 g := by
    rw [hL]; exact (hφ.comp (contDiff_const.add contDiff_id)).comp L.contDiff
  have hg3 : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 3 g (Icc 0 1) t‖ ≤
      M * ‖(Δv, Δc)‖ ^ 3 := by
    intro t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hgCd.contDiffAt (x := t)) ht,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hL]
    have hcd_shift : ContDiff ℝ 3 (fun z ↦ φ ((v, c) + z)) :=
      hφ.comp (contDiff_const (c := (v, c)) |>.add contDiff_id)
    have hle := L.norm_iteratedFDeriv_comp_right_le hcd_shift t (i := 3) (by norm_num)
    rw [iteratedFDeriv_comp_add_left] at hle
    exact hle.trans (mul_le_mul (hB _) (pow_le_pow_left₀ (norm_nonneg _) hLnorm 3)
      (by positivity) hM)
  have hrem := taylor_mean_remainder_bound hgCd.contDiffOn
    (right_mem_Icc.mpr zero_le_one) hg3
  have hg0 : taylorWithinEval g 2 (Icc 0 1) 0 1 =
      φ (v, c) + bivariateSecondOrderTaylor φ v c Δv Δc := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    have h1 : iteratedDeriv 1 g 0 =
        deriv (fun w ↦ φ (w, c)) v * Δv + deriv (fun y ↦ φ (v, y)) c * Δc := by
      rw [iteratedDeriv_one]
      have hdg : HasDerivAt (fun t ↦ (v + t * Δv, c + t * Δc)) (Δv, Δc) 0 := by
        simpa using (((hasDerivAt_id 0).mul_const Δv).const_add v).prodMk
          (((hasDerivAt_id 0).mul_const Δc).const_add c)
      have hφ0 := (hφ.contDiffAt (x := (v, c))).differentiableAt (by norm_num)
      have hφ0' : DifferentiableAt ℝ φ (v + 0 * Δv, c + 0 * Δc) := by simpa using hφ0
      have hcomp := (hφ0'.hasFDerivAt.comp_hasDerivAt 0 hdg).deriv
      have hg_deriv : deriv g 0 = fderiv ℝ φ (v, c) (Δv, Δc) := by
        simpa [g, Function.comp_def] using hcomp
      have hf1 : deriv (fun w ↦ φ (w, c)) v = fderiv ℝ φ (v, c) (1, 0) :=
        (TauCeti.hasDerivAt_slice_left hφ0).deriv
      have hf2 : deriv (fun y ↦ φ (v, y)) c = fderiv ℝ φ (v, c) (0, 1) :=
        (TauCeti.hasDerivAt_slice_right hφ0).deriv
      have hdec : (Δv, Δc) = Δv • ((1 : ℝ), (0 : ℝ)) + Δc • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hg_deriv, hdec, map_add, map_smul, map_smul, hf1, hf2]
      simp [smul_eq_mul]; ring
    have h2 : iteratedDeriv 2 g 0 =
        iteratedDeriv 2 (fun w ↦ φ (w, c)) v * Δv ^ 2 +
          2 * deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) c) v * (Δv * Δc) +
          iteratedDeriv 2 (fun y ↦ φ (v, y)) c * Δc ^ 2 :=
      iteratedDeriv_line_two hφ v c Δv Δc
    have hw1 := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hgCd.of_le (m := 1) (by norm_num)).contDiffAt (x := 0)) (left_mem_Icc.mpr zero_le_one)
    have hw2 := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hgCd.of_le (m := 2) (by norm_num)).contDiffAt (x := 0)) (left_mem_Icc.mpr zero_le_one)
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, Nat.factorial_one, one_pow, sub_zero, Nat.factorial_two,
      Nat.cast_ofNat, smul_eq_mul]
    rw [hw1, hw2, h1, h2]
    simp only [g, zero_mul, add_zero, bivariateSecondOrderTaylor_def]; ring
  rw [hg0] at hrem
  rw [show g 1 = φ (v + Δv, c + Δc) by simp [g], Real.norm_eq_abs, sub_add_eq_sub_sub] at hrem
  refine hrem.trans_eq ?_; norm_num [Nat.factorial]; ring

private lemma expectation_bivariateSecondOrderTaylor {Ω : Type*} [MeasurableSpace Ω]
    (Pprob : Measure Ω) [IsProbabilityMeasure Pprob] {ξ η : Ω → ℝ}
    (ε α μ δ cBar σ ν : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (v vStar c cStar : ℝ) (φ : ℝ × ℝ → ℝ) (hε : ε ≠ 0)
    (hIndep : IndepFun ξ η Pprob) (hξLp : MemLp ξ 3 Pprob) (hηLp : MemLp η 3 Pprob)
    (hξ1 : ∫ ω, ξ ω ∂Pprob = 0) (hξ2 : ∫ ω, ξ ω ^ 2 ∂Pprob = ε * σ ^ 2)
    (hη1 : ∫ ω, η ω ∂Pprob = 0) (hη2 : ∫ ω, η ω ^ 2 ∂Pprob = ε * ν ^ 2) :
    ∫ ω, bivariateSecondOrderTaylor φ v c
        (opinionIncrement ε α P D v vStar c cStar (ξ ω))
        (contactIncrement ε μ δ cBar c (η ω)) ∂Pprob =
      expectedTaylorMain ε α μ δ cBar σ ν P D v vStar c cStar φ := by
  set dv : Ω → ℝ := fun ω ↦ opinionIncrement ε α P D v vStar c cStar (ξ ω)
  set dc : Ω → ℝ := fun ω ↦ contactIncrement ε μ δ cBar c (η ω)
  have hdv_int : Integrable dv Pprob := by
    have hpt : dv = fun ω ↦ ε * α * opinionDriftKernel P v vStar c cStar + ξ ω * D v c :=
      funext fun _ ↦ opinionIncrement_apply _ _ _ _ _ _ _ _ _
    rw [hpt]; exact (integrable_const _).add ((integrable_of_memLp_three' hξLp).mul_const _)
  have hdc_int : Integrable dc Pprob := by
    have hpt : dc = fun ω ↦ -μ * contactLossFun ε μ δ cBar c + η ω * c :=
      funext fun _ ↦ contactIncrement_apply _ _ _ _ _ _
    rw [hpt]; exact (integrable_const _).add ((integrable_of_memLp_three' hηLp).mul_const _)
  have hdv2_int : Integrable (fun ω ↦ dv ω ^ 2) Pprob := by
    have hpt : (fun ω ↦ dv ω ^ 2) = fun ω ↦
        ((ε * α * opinionDriftKernel P v vStar c cStar) ^ 2 +
          2 * (ε * α * opinionDriftKernel P v vStar c cStar) * D v c * ξ ω) +
          D v c ^ 2 * ξ ω ^ 2 := funext fun ω ↦ by simp only [dv, opinionIncrement_apply]; ring
    rw [hpt]; exact ((integrable_const _).add ((integrable_of_memLp_three' hξLp).const_mul _)).add
      ((integrable_sq_of_memLp_three' hξLp).const_mul _)
  have hdc2_int : Integrable (fun ω ↦ dc ω ^ 2) Pprob := by
    have hpt : (fun ω ↦ dc ω ^ 2) = fun ω ↦
        ((-μ * contactLossFun ε μ δ cBar c) ^ 2 +
          2 * (-μ * contactLossFun ε μ δ cBar c) * c * η ω) +
          c ^ 2 * η ω ^ 2 := funext fun ω ↦ by simp only [dc, contactIncrement_apply]; ring
    rw [hpt]; exact ((integrable_const _).add ((integrable_of_memLp_three' hηLp).const_mul _)).add
      ((integrable_sq_of_memLp_three' hηLp).const_mul _)
  have hdvc_int : Integrable (fun ω ↦ dv ω * dc ω) Pprob := by
    refine ((hdv2_int.add hdc2_int).div_const 2).mono'
      (hdv_int.aestronglyMeasurable.mul hdc_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hle : |dv ω * dc ω| ≤ (dv ω ^ 2 + dc ω ^ 2) / 2 := abs_le.mpr
      ⟨by nlinarith [sq_nonneg (dv ω + dc ω)], by nlinarith [sq_nonneg (dv ω - dc ω)]⟩
    rw [Real.norm_eq_abs]; exact hle
  set c1 := deriv (fun w ↦ φ (w, c)) v
  set c2 := deriv (fun y ↦ φ (v, y)) c
  set c3 := (1 / 2 : ℝ) * iteratedDeriv 2 (fun w ↦ φ (w, c)) v
  set c4 := (1 / 2 : ℝ) * iteratedDeriv 2 (fun y ↦ φ (v, y)) c
  set c5 := deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) c) v
  have hbiv : (fun ω ↦ bivariateSecondOrderTaylor φ v c (dv ω) (dc ω)) =
      fun ω ↦ (((c1 * dv ω + c2 * dc ω) + c3 * dv ω ^ 2) + c4 * dc ω ^ 2) +
        c5 * (dv ω * dc ω) := by
    ext ω; rw [bivariateSecondOrderTaylor_def]
  rw [hbiv,
    integral_add (f := fun ω ↦ ((c1 * dv ω + c2 * dc ω) + c3 * dv ω ^ 2) + c4 * dc ω ^ 2)
      (g := fun ω ↦ c5 * (dv ω * dc ω))
      ((((hdv_int.const_mul c1).add (hdc_int.const_mul c2)).add
        (hdv2_int.const_mul c3)).add (hdc2_int.const_mul c4)) (hdvc_int.const_mul c5),
    integral_add (f := fun ω ↦ (c1 * dv ω + c2 * dc ω) + c3 * dv ω ^ 2)
      (g := fun ω ↦ c4 * dc ω ^ 2)
      (((hdv_int.const_mul c1).add (hdc_int.const_mul c2)).add (hdv2_int.const_mul c3))
      (hdc2_int.const_mul c4),
    integral_add (f := fun ω ↦ c1 * dv ω + c2 * dc ω) (g := fun ω ↦ c3 * dv ω ^ 2)
      ((hdv_int.const_mul c1).add (hdc_int.const_mul c2)) (hdv2_int.const_mul c3),
    integral_add (f := fun ω ↦ c1 * dv ω) (g := fun ω ↦ c2 * dc ω)
      (hdv_int.const_mul c1) (hdc_int.const_mul c2),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  have hm1 := integral_opinionIncrement Pprob ε α P D v vStar c cStar hξLp hξ1
  have hm2 := integral_contactIncrement Pprob ε μ δ cBar c hηLp hη1
  have hm3 := integral_opinionIncrement_sq Pprob ε α σ P D v vStar c cStar hξLp hξ1 hξ2
  have hm4 := integral_contactIncrement_sq Pprob ε μ δ cBar c ν hηLp hη1 hη2
  have hm5 := integral_contactIncrement_mul_opinionIncrement Pprob ε α μ δ cBar P D v vStar c cStar
    hIndep hξLp hηLp hξ1 hη1
  rw [show (∫ ω, dv ω * dc ω ∂Pprob) = ∫ ω, dc ω * dv ω ∂Pprob from
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)]
  change c1 * ∫ ω, dv ω ∂Pprob + c2 * ∫ ω, dc ω ∂Pprob + c3 * ∫ ω, dv ω ^ 2 ∂Pprob +
      c4 * ∫ ω, dc ω ^ 2 ∂Pprob + c5 * ∫ ω, dc ω * dv ω ∂Pprob = _
  rw [hm1, hm2, hm3, hm4, hm5, expectedTaylorMain_def]
  dsimp only [c1, c2, c3, c4, c5]; field_simp [hε]; ring

private lemma abs_contactLossFun_le {ε μ δ cBar c : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    let a : ℝ := ((c / cBar) ^ (-δ) - 1) / δ
    |contactLossFun ε μ δ cBar c| ≤
      (|c| * (2 * |a| * Real.exp (|a|))) * ε := by
  intro a
  rw [contactLossFun_def]
  set x : ℝ := ε * ((c / cBar) ^ (-δ) - 1) / δ
  have hx_eq : x = ε * a := by dsimp only [x, a]; ring
  have hexp_bound : |Real.exp x - 1| ≤ 2 * |a| * Real.exp (|a|) * ε := by
    by_cases ha : |a| ≤ 1
    · have hx1 : |x| ≤ 1 := by
        rw [hx_eq, abs_mul, abs_of_pos hε0]
        exact (mul_le_mul_of_nonneg_left ha hε0.le).trans (by linarith)
      calc |Real.exp x - 1| ≤ 2 * |x| := Real.abs_exp_sub_one_le hx1
        _ = 2 * |a| * 1 * ε := by rw [hx_eq, abs_mul, abs_of_pos hε0]; ring
        _ ≤ 2 * |a| * Real.exp (|a|) * ε := by
          gcongr; exact Real.one_le_exp (abs_nonneg a)
    · push Not at ha
      have habs_le : |Real.exp x - 1| ≤ |x| * Real.exp (|x|) := by
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
          have h1 : Real.exp x - 1 ≤ x * Real.exp x := by
            have := Real.one_sub_le_exp_neg x
            have hexp_inv : Real.exp x * Real.exp (-x) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            nlinarith [Real.exp_pos x]
          exact h1
        · rw [abs_of_nonpos hx, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx))]
          have h2 : 1 - Real.exp x ≤ -x := by linarith [Real.add_one_le_exp x]
          have h3 : -x ≤ -x * Real.exp (-x) :=
            le_mul_of_one_le_right (neg_nonneg.mpr hx) (Real.one_le_exp (neg_nonneg.mpr hx))
          linarith
      have hx_le_a : |x| ≤ |a| := by
        rw [hx_eq, abs_mul, abs_of_pos hε0]
        exact mul_le_of_le_one_left (abs_nonneg a) hε1
      calc |Real.exp x - 1| ≤ |x| * Real.exp (|x|) := habs_le
        _ ≤ (ε * |a|) * Real.exp (|a|) := by
          gcongr; rw [hx_eq, abs_mul, abs_of_pos hε0]
        _ ≤ 2 * |a| * Real.exp (|a|) * ε := by
          have : 0 ≤ |a| * Real.exp (|a|) * ε := by positivity
          linarith
  have hden : 1 ≤ (1 - μ) * Real.exp x + 1 + μ := by
    have : 0 ≤ (1 - μ) * Real.exp x := mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  rw [abs_div, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < (1 - μ) * Real.exp x + 1 + μ)]
  refine (div_le_self (by positivity) hden).trans ?_
  calc |c| * |Real.exp x - 1| ≤ |c| * (2 * |a| * Real.exp (|a|) * ε) :=
      mul_le_mul_of_nonneg_left hexp_bound (abs_nonneg c)
    _ = |c| * (2 * |a| * Real.exp (|a|)) * ε := by ring

/-- Rigorous $O(\epsilon^{3/2})$ bound on the third-order bivariate Taylor remainder
$R_\epsilon = \mathbb{E}[\varphi(v', c') - \varphi(v, c)] - \text{expectedTaylorMain}$
for $\varphi \in C^3(\mathbb{R}^2)$ with uniformly bounded third Fr\'echet derivative. -/
theorem abs_taylorRemainder_le {Ω : Type*} [MeasurableSpace Ω] (Pprob : Measure Ω)
    [IsProbabilityMeasure Pprob] {ξ η : Ω → ℝ} {ε α μ δ cBar σ ν M Cξ Cη : ℝ}
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ} {v vStar c cStar : ℝ} {φ : ℝ × ℝ → ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 0 ≤ M)
    (hφ : ContDiff ℝ 3 φ) (hB : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M)
    (hIntφ : Integrable (fun ω ↦ φ (opinionPost (ε * α) P D v vStar c cStar (ξ ω),
      rescaledContactPost ε μ δ cBar c (η ω)) - φ (v, c)) Pprob)
    (hIndep : IndepFun ξ η Pprob) (hξLp : MemLp ξ 3 Pprob) (hηLp : MemLp η 3 Pprob)
    (hξ1 : ∫ ω, ξ ω ∂Pprob = 0) (hξ2 : ∫ ω, ξ ω ^ 2 ∂Pprob = ε * σ ^ 2)
    (hξ3 : ∫ ω, |ξ ω| ^ 3 ∂Pprob ≤ Cξ * ε ^ (3 / 2 : ℝ))
    (hη1 : ∫ ω, η ω ∂Pprob = 0) (hη2 : ∫ ω, η ω ^ 2 ∂Pprob = ε * ν ^ 2)
    (hη3 : ∫ ω, |η ω| ^ 3 ∂Pprob ≤ Cη * ε ^ (3 / 2 : ℝ)) :
    let K : ℝ := 8 * M * ((|α * opinionDriftKernel P v vStar c cStar| +
      μ * (|c| * (2 * |((c / cBar) ^ (-δ) - 1) / δ| *
        Real.exp (|((c / cBar) ^ (-δ) - 1) / δ|)))) ^ 3 +
      |D v c| ^ 3 * Cξ + |c| ^ 3 * Cη)
    |taylorRemainder Pprob ξ η ε α μ δ cBar σ ν P D v vStar c cStar φ| ≤
      K * ε ^ (3 / 2 : ℝ) := by
  intro K
  set dv : Ω → ℝ := fun ω ↦ opinionIncrement ε α P D v vStar c cStar (ξ ω)
  set dc : Ω → ℝ := fun ω ↦ contactIncrement ε μ δ cBar c (η ω)
  set T : Ω → ℝ := fun ω ↦ bivariateSecondOrderTaylor φ v c (dv ω) (dc ω)
  set F : Ω → ℝ := fun ω ↦
    φ (opinionPost (ε * α) P D v vStar c cStar (ξ ω), rescaledContactPost ε μ δ cBar c (η ω)) -
      φ (v, c)
  have hT_int : Integrable T Pprob := by
    have hdv_int : Integrable dv Pprob := by
      rw [show dv = fun ω ↦ ε * α * opinionDriftKernel P v vStar c cStar + ξ ω * D v c from
        funext fun _ ↦ opinionIncrement_apply _ _ _ _ _ _ _ _ _]
      exact (integrable_const _).add ((integrable_of_memLp_three' hξLp).mul_const _)
    have hdc_int : Integrable dc Pprob := by
      rw [show dc = fun ω ↦ -μ * contactLossFun ε μ δ cBar c + η ω * c from
        funext fun _ ↦ contactIncrement_apply _ _ _ _ _ _]
      exact (integrable_const _).add ((integrable_of_memLp_three' hηLp).mul_const _)
    have hdv2_int : Integrable (fun ω ↦ dv ω ^ 2) Pprob := by
      rw [show (fun ω ↦ dv ω ^ 2) = fun ω ↦
          ((ε * α * opinionDriftKernel P v vStar c cStar) ^ 2 +
            2 * (ε * α * opinionDriftKernel P v vStar c cStar) * D v c * ξ ω) +
            D v c ^ 2 * ξ ω ^ 2 from funext fun ω ↦ by simp only [dv, opinionIncrement_apply]; ring]
      exact ((integrable_const _).add ((integrable_of_memLp_three' hξLp).const_mul _)).add
        ((integrable_sq_of_memLp_three' hξLp).const_mul _)
    have hdc2_int : Integrable (fun ω ↦ dc ω ^ 2) Pprob := by
      rw [show (fun ω ↦ dc ω ^ 2) = fun ω ↦
          ((-μ * contactLossFun ε μ δ cBar c) ^ 2 +
            2 * (-μ * contactLossFun ε μ δ cBar c) * c * η ω) +
            c ^ 2 * η ω ^ 2 from funext fun ω ↦ by simp only [dc, contactIncrement_apply]; ring]
      exact ((integrable_const _).add ((integrable_of_memLp_three' hηLp).const_mul _)).add
        ((integrable_sq_of_memLp_three' hηLp).const_mul _)
    have hdvc_int : Integrable (fun ω ↦ dv ω * dc ω) Pprob := by
      refine ((hdv2_int.add hdc2_int).div_const 2).mono'
        (hdv_int.aestronglyMeasurable.mul hdc_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hle : |dv ω * dc ω| ≤ (dv ω ^ 2 + dc ω ^ 2) / 2 := abs_le.mpr
        ⟨by nlinarith [sq_nonneg (dv ω + dc ω)], by nlinarith [sq_nonneg (dv ω - dc ω)]⟩
      rw [Real.norm_eq_abs]; exact hle
    simp only [T, bivariateSecondOrderTaylor_def]
    exact ((((hdv_int.const_mul _).add (hdc_int.const_mul _)).add
      (hdv2_int.const_mul _)).add (hdc2_int.const_mul _)).add (hdvc_int.const_mul _)
  have hET := expectation_bivariateSecondOrderTaylor Pprob ε α μ δ cBar σ ν P D v vStar c cStar
    φ hε0.ne' hIndep hξLp hηLp hξ1 hξ2 hη1 hη2
  have hrem_eq : taylorRemainder Pprob ξ η ε α μ δ cBar σ ν P D v vStar c cStar φ =
      ∫ ω, (F ω - T ω) ∂Pprob := by
    rw [taylorRemainder_def, ← hET, ← integral_sub hIntφ hT_int]
  set a : ℝ := ((c / cBar) ^ (-δ) - 1) / δ
  set A0 : ℝ := |α * opinionDriftKernel P v vStar c cStar| +
    μ * (|c| * (2 * |a| * Real.exp (|a|)))
  have hL : |contactLossFun ε μ δ cBar c| ≤ |c| * (2 * |a| * Real.exp (|a|)) * ε :=
    abs_contactLossFun_le hε0 hε1 hμ0 hμ1
  have hnorm3 : ∀ ω, ‖(dv ω, dc ω)‖ ^ 3 ≤
      16 * (A0 ^ 3 * ε ^ 3 + |D v c| ^ 3 * |ξ ω| ^ 3 + |c| ^ 3 * |η ω| ^ 3) := by
    intro ω
    have hdv_le : |dv ω| ≤ |α * opinionDriftKernel P v vStar c cStar| * ε + |D v c| * |ξ ω| := by
      dsimp only [dv]; rw [opinionIncrement_apply]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [mul_assoc, abs_mul, abs_of_pos hε0, mul_comm ε]
      · rw [abs_mul, mul_comm]
    have hdc_le : |dc ω| ≤ μ * (|c| * (2 * |a| * Real.exp (|a|))) * ε + |c| * |η ω| := by
      dsimp only [dc]; rw [contactIncrement_apply]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg, abs_of_nonneg hμ0]
        exact (mul_le_mul_of_nonneg_left hL hμ0).trans_eq (by ring)
      · rw [abs_mul, mul_comm]
    have hmax_le : ‖(dv ω, dc ω)‖ ≤ A0 * ε + (|D v c| * |ξ ω| + |c| * |η ω|) := by
      rw [Prod.norm_def, max_le_iff]
      constructor
      · refine hdv_le.trans ?_
        have : 0 ≤ μ * (|c| * (2 * |a| * Real.exp (|a|))) * ε := by positivity
        have : 0 ≤ |c| * |η ω| := by positivity
        dsimp only [A0]; linarith
      · refine hdc_le.trans ?_
        have : 0 ≤ |α * opinionDriftKernel P v vStar c cStar| * ε := by positivity
        have : 0 ≤ |D v c| * |ξ ω| := by positivity
        dsimp only [A0]; linarith
    have hsum3 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := fun x y hx hy ↦ by
      nlinarith [sq_nonneg (x - y), mul_nonneg hx hy]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hmax_le 3
    have h2 := hsum3 (A0 * ε) (|D v c| * |ξ ω| + |c| * |η ω|) (by positivity) (by positivity)
    have h3 := hsum3 (|D v c| * |ξ ω|) (|c| * |η ω|) (by positivity) (by positivity)
    calc ‖(dv ω, dc ω)‖ ^ 3 ≤ (A0 * ε + (|D v c| * |ξ ω| + |c| * |η ω|)) ^ 3 := h1
      _ ≤ 4 * ((A0 * ε) ^ 3 + (|D v c| * |ξ ω| + |c| * |η ω|) ^ 3) := h2
      _ ≤ 4 * ((A0 * ε) ^ 3 + 4 * ((|D v c| * |ξ ω|) ^ 3 + (|c| * |η ω|) ^ 3)) := by linarith
      _ ≤ 16 * (A0 ^ 3 * ε ^ 3 + |D v c| ^ 3 * |ξ ω| ^ 3 + |c| ^ 3 * |η ω| ^ 3) := by
        have hsqA : 0 ≤ (A0 * ε) ^ 3 := by positivity
        ring_nf; linarith
  have hpt : ∀ ω, |F ω - T ω| ≤
      (8 * M) * (A0 ^ 3 * ε ^ 3 + |D v c| ^ 3 * |ξ ω| ^ 3 + |c| ^ 3 * |η ω| ^ 3) := by
    intro ω
    have hbd := bivariate_taylor_pointwise_bound hM hφ hB v c (dv ω) (dc ω)
    have hdv_eq : v + dv ω = opinionPost (ε * α) P D v vStar c cStar (ξ ω) := by
      dsimp only [dv]; rw [opinionIncrement_def]; ring
    have hdc_eq : c + dc ω = rescaledContactPost ε μ δ cBar c (η ω) := by
      dsimp only [dc]; rw [contactIncrement_def]; ring
    rw [hdv_eq, hdc_eq] at hbd
    refine hbd.trans ?_
    calc (M / 2) * ‖(dv ω, dc ω)‖ ^ 3 ≤
        (M / 2) * (16 * (A0 ^ 3 * ε ^ 3 + |D v c| ^ 3 * |ξ ω| ^ 3 + |c| ^ 3 * |η ω| ^ 3)) :=
          mul_le_mul_of_nonneg_left (hnorm3 ω) (by positivity)
      _ = (8 * M) * (A0 ^ 3 * ε ^ 3 + |D v c| ^ 3 * |ξ ω| ^ 3 + |c| ^ 3 * |η ω| ^ 3) := by ring
  have hMaj_int : Integrable (fun ω ↦
      (8 * M) * (A0 ^ 3 * ε ^ 3 + |D v c| ^ 3 * |ξ ω| ^ 3 + |c| ^ 3 * |η ω| ^ 3)) Pprob :=
    (((integrable_const _).add ((integrable_abs_cube_of_memLp_three' hξLp).const_mul _)).add
      ((integrable_abs_cube_of_memLp_three' hηLp).const_mul _)).const_mul _
  rw [hrem_eq]
  have hnorm_le := (norm_integral_le_integral_norm _).trans
    (integral_mono (hIntφ.sub hT_int).norm hMaj_int fun ω ↦ by
      simpa [Real.norm_eq_abs] using hpt ω)
  rw [Real.norm_eq_abs] at hnorm_le
  refine hnorm_le.trans ?_
  rw [integral_const_mul,
    integral_add (f := fun ω ↦ A0 ^ 3 * ε ^ 3 + |D v c| ^ 3 * |ξ ω| ^ 3)
      (g := fun ω ↦ |c| ^ 3 * |η ω| ^ 3)
      ((integrable_const _).add ((integrable_abs_cube_of_memLp_three' hξLp).const_mul _))
      ((integrable_abs_cube_of_memLp_three' hηLp).const_mul _),
    integral_add (f := fun _ : Ω ↦ A0 ^ 3 * ε ^ 3) (g := fun ω ↦ |D v c| ^ 3 * |ξ ω| ^ 3)
      (integrable_const _) ((integrable_abs_cube_of_memLp_three' hξLp).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  have hε3_le : ε ^ (3 : ℕ) ≤ ε ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast ε 3]
    calc ε ^ ((3 : ℕ) : ℝ) = ε ^ (3 / 2 : ℝ) * ε ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add hε0]; norm_num
      _ ≤ ε ^ (3 / 2 : ℝ) * 1 := by
          gcongr; exact Real.rpow_le_one hε0.le hε1 (by norm_num)
      _ = ε ^ (3 / 2 : ℝ) := mul_one _
  have h1 : A0 ^ 3 * ε ^ 3 ≤ A0 ^ 3 * ε ^ (3 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left hε3_le (pow_nonneg (by positivity) 3)
  have h2 : |D v c| ^ 3 * ∫ ω, |ξ ω| ^ 3 ∂Pprob ≤ |D v c| ^ 3 * (Cξ * ε ^ (3 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hξ3 (by positivity)
  have h3 : |c| ^ 3 * ∫ ω, |η ω| ^ 3 ∂Pprob ≤ |c| ^ 3 * (Cη * ε ^ (3 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hη3 (by positivity)
  calc (8 * M) * (A0 ^ 3 * ε ^ 3 + |D v c| ^ 3 * ∫ ω, |ξ ω| ^ 3 ∂Pprob +
        |c| ^ 3 * ∫ ω, |η ω| ^ 3 ∂Pprob)
      ≤ (8 * M) * (A0 ^ 3 * ε ^ (3 / 2 : ℝ) + |D v c| ^ 3 * (Cξ * ε ^ (3 / 2 : ℝ)) +
          |c| ^ 3 * (Cη * ε ^ (3 / 2 : ℝ))) := by gcongr
    _ = K * ε ^ (3 / 2 : ℝ) := by dsimp only [K, A0, a]; ring

/-- Grazing-collision remainder asymptotic $\lim_{\epsilon \to 0^+} R_\epsilon / \epsilon = 0$. -/
theorem tendsto_taylorRemainder_div_eps {Ω : Type*} [MeasurableSpace Ω] (Pprob : Measure Ω)
    [IsProbabilityMeasure Pprob] {ξ η : ℝ → Ω → ℝ} {α μ δ cBar σ ν M Cξ Cη : ℝ}
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ} {v vStar c cStar : ℝ} {φ : ℝ × ℝ → ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 0 ≤ M)
    (hφ : ContDiff ℝ 3 φ) (hB : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M)
    (hIntφ : ∀ ε ∈ Ioc (0 : ℝ) 1, Integrable (fun ω ↦
      φ (opinionPost (ε * α) P D v vStar c cStar (ξ ε ω),
         rescaledContactPost ε μ δ cBar c (η ε ω)) - φ (v, c)) Pprob)
    (hIndep : ∀ ε ∈ Ioc (0 : ℝ) 1, IndepFun (ξ ε) (η ε) Pprob)
    (hξLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp (ξ ε) 3 Pprob)
    (hηLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp (η ε) 3 Pprob)
    (hξ1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ξ ε ω ∂Pprob = 0)
    (hξ2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ξ ε ω ^ 2 ∂Pprob = ε * σ ^ 2)
    (hξ3 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, |ξ ε ω| ^ 3 ∂Pprob ≤ Cξ * ε ^ (3 / 2 : ℝ))
    (hη1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, η ε ω ∂Pprob = 0)
    (hη2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, η ε ω ^ 2 ∂Pprob = ε * ν ^ 2)
    (hη3 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, |η ε ω| ^ 3 ∂Pprob ≤ Cη * ε ^ (3 / 2 : ℝ)) :
    Tendsto (fun ε ↦ taylorRemainder Pprob (ξ ε) (η ε) ε α μ δ cBar σ ν P D v vStar c cStar φ / ε)
      (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ := 8 * M * ((|α * opinionDriftKernel P v vStar c cStar| +
    μ * (|c| * (2 * |((c / cBar) ^ (-δ) - 1) / δ| *
      Real.exp (|((c / cBar) ^ (-δ) - 1) / δ|)))) ^ 3 + |D v c| ^ 3 * Cξ + |c| ^ 3 * Cη)
  have hK_lim : Tendsto (fun ε : ℝ ↦ K * ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero (by norm_num)
    simpa using tendsto_const_nhds.mul h0
  have hK_neg : Tendsto (fun ε : ℝ ↦ -(K * ε ^ (1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hK_lim.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hK_neg hK_lim ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    have hbd : |taylorRemainder Pprob (ξ ε) (η ε) ε α μ δ cBar σ ν P D v vStar c cStar φ| ≤
        K * ε ^ (3 / 2 : ℝ) :=
      abs_taylorRemainder_le Pprob hε.1 hε.2 hμ0 hμ1 hM hφ hB
        (hIntφ ε hε) (hIndep ε hε) (hξLp ε hε) (hηLp ε hε) (hξ1 ε hε) (hξ2 ε hε) (hξ3 ε hε)
        (hη1 ε hε) (hη2 ε hε) (hη3 ε hε)
    have hdiv : |taylorRemainder Pprob (ξ ε) (η ε) ε α μ δ cBar σ ν P D v vStar c cStar φ / ε| ≤
        K * ε ^ (1 / 2 : ℝ) := by
      rw [abs_div, abs_of_pos hε.1, div_le_iff₀ hε.1]
      refine hbd.trans_eq ?_
      rw [mul_assoc K (ε ^ (1 / 2 : ℝ)) ε, ← Real.rpow_add_one hε.1.ne',
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
    exact (abs_le.mp hdiv).1
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    have hbd : |taylorRemainder Pprob (ξ ε) (η ε) ε α μ δ cBar σ ν P D v vStar c cStar φ| ≤
        K * ε ^ (3 / 2 : ℝ) :=
      abs_taylorRemainder_le Pprob hε.1 hε.2 hμ0 hμ1 hM hφ hB
        (hIntφ ε hε) (hIndep ε hε) (hξLp ε hε) (hηLp ε hε) (hξ1 ε hε) (hξ2 ε hε) (hξ3 ε hε)
        (hη1 ε hε) (hη2 ε hε) (hη3 ε hε)
    rw [abs_le] at hbd
    rw [div_le_iff₀ hε.1]
    refine hbd.2.trans_eq ?_
    rw [mul_assoc K (ε ^ (1 / 2 : ℝ)) ε, ← Real.rpow_add_one hε.1.ne',
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]

private lemma tendsto_contactLossFun_div_eps {μ δ cBar c : ℝ} (hδ : δ ≠ 0) :
    Tendsto (fun ε ↦ μ * (contactLossFun ε μ δ cBar c / ε)) (𝓝[>] 0)
      (𝓝 (asymptoticContactDrift μ δ cBar c)) := by
  rw [asymptoticContactDrift_of_ne_zero hδ]
  set a : ℝ := ((c / cBar) ^ (-δ) - 1) / δ
  have hexp_deriv : HasDerivAt (fun ε : ℝ ↦ Real.exp (ε * ((c / cBar) ^ (-δ) - 1) / δ)) a 0 := by
    have hlin : HasDerivAt (fun ε : ℝ ↦ ε * ((c / cBar) ^ (-δ) - 1) / δ) a 0 := by
      simpa [a] using (((hasDerivAt_id (0 : ℝ)).mul_const ((c / cBar) ^ (-δ) - 1)).div_const δ)
    simpa using hlin.exp
  have hslope : Tendsto (fun ε ↦ (Real.exp (ε * ((c / cBar) ^ (-δ) - 1) / δ) - 1) / ε)
      (𝓝[>] 0) (𝓝 a) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hexp_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ mem_compl_singleton_iff.mpr
        (ne_of_gt hx))
    refine h0.congr fun ε ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hden : Tendsto (fun ε ↦ (1 - μ) * Real.exp (ε * ((c / cBar) ^ (-δ) - 1) / δ) + 1 + μ)
      (𝓝[>] 0) (𝓝 2) := by
    have hcont : Continuous (fun ε ↦ (1 - μ) * Real.exp (ε * ((c / cBar) ^ (-δ) - 1) / δ) +
        1 + μ) := by fun_prop
    have h0 : Tendsto (fun ε ↦ (1 - μ) * Real.exp (ε * ((c / cBar) ^ (-δ) - 1) / δ) + 1 + μ)
        (𝓝 0) (𝓝 ((1 - μ) * Real.exp (0 * ((c / cBar) ^ (-δ) - 1) / δ) + 1 + μ)) :=
      hcont.continuousAt.tendsto
    rw [show (1 - μ) * Real.exp (0 * ((c / cBar) ^ (-δ) - 1) / δ) + 1 + μ = 2 by simp; ring] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim := ((hslope.const_mul (-μ * c)).div hden (by norm_num))
  refine hlim.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [Pi.div_apply]
    rw [contactLossFun_def]
    field_simp [hε.ne']) |>.trans_eq ?_
  dsimp only [a]; congr 1
  have : (c / cBar) ^ (-δ) - 1 = -(1 - (c / cBar) ^ (-δ)) := by ring
  rw [this]; ring

/-- Grazing-collision limit $\epsilon \to 0^+$ of the scaled expected increment
$\frac{1}{\epsilon}\mathbb{E}[\varphi(v', c') - \varphi(v, c)]$ to the pointwise Fokker–Planck
generator integrand. -/
theorem tendsto_expected_increment_div_eps {Ω : Type*} [MeasurableSpace Ω] (Pprob : Measure Ω)
    [IsProbabilityMeasure Pprob] {ξ η : ℝ → Ω → ℝ} {α μ δ cBar σ ν M Cξ Cη : ℝ}
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ} {v vStar c cStar : ℝ} {φ : ℝ × ℝ → ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hδ : δ ≠ 0) (hM : 0 ≤ M)
    (hφ : ContDiff ℝ 3 φ) (hB : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M)
    (hIntφ : ∀ ε ∈ Ioc (0 : ℝ) 1, Integrable (fun ω ↦
      φ (opinionPost (ε * α) P D v vStar c cStar (ξ ε ω),
         rescaledContactPost ε μ δ cBar c (η ε ω)) - φ (v, c)) Pprob)
    (hIndep : ∀ ε ∈ Ioc (0 : ℝ) 1, IndepFun (ξ ε) (η ε) Pprob)
    (hξLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp (ξ ε) 3 Pprob)
    (hηLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp (η ε) 3 Pprob)
    (hξ1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ξ ε ω ∂Pprob = 0)
    (hξ2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, ξ ε ω ^ 2 ∂Pprob = ε * σ ^ 2)
    (hξ3 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, |ξ ε ω| ^ 3 ∂Pprob ≤ Cξ * ε ^ (3 / 2 : ℝ))
    (hη1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, η ε ω ∂Pprob = 0)
    (hη2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, η ε ω ^ 2 ∂Pprob = ε * ν ^ 2)
    (hη3 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ ω, |η ε ω| ^ 3 ∂Pprob ≤ Cη * ε ^ (3 / 2 : ℝ)) :
    Tendsto (fun ε ↦ (∫ ω, (φ (opinionPost (ε * α) P D v vStar c cStar (ξ ε ω),
        rescaledContactPost ε μ δ cBar c (η ε ω)) - φ (v, c)) ∂Pprob) / ε) (𝓝[>] 0)
      (𝓝 (α * opinionDriftKernel P v vStar c cStar * deriv (fun w ↦ φ (w, c)) v -
        asymptoticContactDrift μ δ cBar c * deriv (fun y ↦ φ (v, y)) c +
        (1 / 2) * σ ^ 2 * D v c ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, c)) v +
        (1 / 2) * ν ^ 2 * c ^ 2 * iteratedDeriv 2 (fun y ↦ φ (v, y)) c)) := by
  have hL : Tendsto (fun ε ↦ μ * (contactLossFun ε μ δ cBar c / ε)) (𝓝[>] 0)
      (𝓝 (asymptoticContactDrift μ δ cBar c)) := tendsto_contactLossFun_div_eps hδ
  have hμL : Tendsto (fun ε ↦ μ ^ 2 * (contactLossFun ε μ δ cBar c / ε) ^ 2) (𝓝[>] 0)
      (𝓝 (asymptoticContactDrift μ δ cBar c ^ 2)) := by
    have heq : (fun ε ↦ μ ^ 2 * (contactLossFun ε μ δ cBar c / ε) ^ 2) =
        fun ε ↦ (μ * (contactLossFun ε μ δ cBar c / ε)) ^ 2 := funext fun _ ↦ by ring
    rw [heq]; exact hL.pow 2
  have hmain : Tendsto (fun ε ↦ expectedTaylorMain ε α μ δ cBar σ ν P D v vStar c cStar φ / ε)
      (𝓝[>] 0)
      (𝓝 (α * opinionDriftKernel P v vStar c cStar * deriv (fun w ↦ φ (w, c)) v -
        asymptoticContactDrift μ δ cBar c * deriv (fun y ↦ φ (v, y)) c +
        (1 / 2) * σ ^ 2 * D v c ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, c)) v +
        (1 / 2) * ν ^ 2 * c ^ 2 * iteratedDeriv 2 (fun y ↦ φ (v, y)) c)) := by
    let g1 : ℝ → ℝ := fun ε ↦ α * opinionDriftKernel P v vStar c cStar *
        deriv (fun w ↦ φ (w, c)) v -
      μ * (contactLossFun ε μ δ cBar c / ε) * deriv (fun y ↦ φ (v, y)) c +
      (1 / 2) * σ ^ 2 * D v c ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, c)) v +
      (1 / 2) * ν ^ 2 * c ^ 2 * iteratedDeriv 2 (fun y ↦ φ (v, y)) c
    let g2 : ℝ → ℝ := fun ε ↦ (ε / 2) *
      (α ^ 2 * opinionDriftKernel P v vStar c cStar ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, c)) v +
       μ ^ 2 * (contactLossFun ε μ δ cBar c / ε) ^ 2 * iteratedDeriv 2 (fun y ↦ φ (v, y)) c -
       2 * α * (μ * (contactLossFun ε μ δ cBar c / ε)) * opinionDriftKernel P v vStar c cStar *
         deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) c) v)
    have hg1 : Tendsto g1 (𝓝[>] 0) (𝓝 _) :=
      (((tendsto_const_nhds.sub (hL.mul tendsto_const_nhds)).add tendsto_const_nhds).add
        tendsto_const_nhds)
    have hg2 : Tendsto g2 (𝓝[>] 0) (𝓝 0) := by
      have hhalf : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).div_const 2
      have hfac : Tendsto (fun ε ↦
          α ^ 2 * opinionDriftKernel P v vStar c cStar ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, c)) v +
          μ ^ 2 * (contactLossFun ε μ δ cBar c / ε) ^ 2 * iteratedDeriv 2 (fun y ↦ φ (v, y)) c -
          2 * α * (μ * (contactLossFun ε μ δ cBar c / ε)) * opinionDriftKernel P v vStar c cStar *
            deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) c) v) (𝓝[>] 0) (𝓝 _) :=
        (tendsto_const_nhds.add (hμL.mul tendsto_const_nhds)).sub
          (((tendsto_const_nhds.mul hL).mul tendsto_const_nhds).mul tendsto_const_nhds)
      simpa [g2] using hhalf.mul hfac
    have hadd := hg1.add hg2
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [expectedTaylorMain_def]; dsimp only [g1, g2]; field_simp [hε.ne']
  have hrem := tendsto_taylorRemainder_div_eps Pprob hμ0 hμ1 hM hφ hB
    hIntφ hIndep hξLp hηLp hξ1 hξ2 hξ3 hη1 hη2 hη3
  have htot := hmain.add hrem
  rw [add_zero] at htot
  refine htot.congr fun ε ↦ ?_
  rw [taylorRemainder_def]; ring

end Papers.arxiv_2307_00906
