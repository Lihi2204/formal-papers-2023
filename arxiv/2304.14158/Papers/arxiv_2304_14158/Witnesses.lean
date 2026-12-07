module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Dissipation and the
   information content of the deviation from hamiltonian dynamics", arXiv:2304.14158,
   https://arxiv.org/abs/2304.14158, DOI: https://doi.org/10.56082/annalsarscimath.2023.1-2.366.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14158.Applications
public import Papers.arxiv_2304_14158.SpecialSystems
public import Papers.arxiv_2304_14158.RateIndependent

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Physical Witnesses and Non-Autonomous Counterexample

Concrete intended-domain witnesses on `ℝ × ℝ` and the verified counterexample to the autonomous
form of Eq. (16) (Theorem 3.4(b), `main.tex:454`) for Marius Buliga, *Dissipation and the
information content of the deviation from hamiltonian dynamics* (`arXiv:2304.14158v2`, Version:
27.04.2023):

* `isTopDualPair_realMul`: scalar multiplication `(q, p) ↦ q * p` forms a topological dual pair.
* `dryFriction_rateIndependent_witness`, `dryFriction_dynamic_solution_witness`: Coulomb dry
  friction `f(q', p') = ‖q'‖` yields `C = {(0, p'') | ‖p''‖ ≤ 1}` and a dynamic sliding solution
  on `[0, 1]` with `q'(t) = 1 + t > 0` and `η(t) = (0, -1) ≠ 0`.
* `dampedHarmonicOscillator_witness`: Rayleigh oscillator `H((q, p), t) = (q² + p²) / 2`,
  `φ(q) = q²` has solution `c(t) = (e^{-t}, -e^{-t})` with `η(t) = (0, 2 e^{-t}) ≠ 0`.
* `mindiss_nonautonomous_counterexample`, `mindiss_nonautonomous_refuted`: for
  `H((q, p), t) = t q` and `π = π_max`, all standing hypotheses hold yet
  `Diss^π(c', 0, 1) + H(c'(1), 1) < Diss^π(c, 0, 1) + H(c(1), 1)` in both `EReal` and `ℝ`.

## Main declarations

* `Papers.arxiv_2304_14158.isTopDualPair_realMul`
* `Papers.arxiv_2304_14158.dryFriction_rateIndependent_witness`
* `Papers.arxiv_2304_14158.dryFriction_dynamic_solution_witness`
* `Papers.arxiv_2304_14158.dampedHarmonicOscillator_witness`
* `Papers.arxiv_2304_14158.mindiss_nonautonomous_counterexample`
* `Papers.arxiv_2304_14158.mindiss_nonautonomous_refuted`

## Source correspondence

* Section 4 (Eq. (20), `main.tex:581-611`):
  `dryFriction_rateIndependent_witness`, `dryFriction_dynamic_solution_witness`.
* Section 4 (`main.tex:569-576`): `dampedHarmonicOscillator_witness`.
* Section 3 (Theorem 3.4(b), Eq. (16), `main.tex:454, 479, 488`):
  `mindiss_nonautonomous_counterexample`, `mindiss_nonautonomous_refuted`.

## Formalization notes

* In Theorem 3.4(b) (Eq. (16), `main.tex:454`) and its proof (`main.tex:479, 488`), the term
  `-∫_0^t ∂H/∂t(c(τ), τ) dτ` from Eq. (15) (`main.tex:448`) is omitted. When `∂H/∂t ≠ 0`, this
  integral depends on the curve and need not cancel between `c` and `c'`, as verified by
  `mindiss_nonautonomous_counterexample` and `mindiss_nonautonomous_refuted`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_14158

open MeasureTheory TauCeti

/-- Standard scalar multiplication on `ℝ` is a topological dual pair. -/
theorem isTopDualPair_realMul : IsTopDualPair (LinearMap.mul ℝ ℝ) where
  continuous_left p := continuous_id.mul continuous_const
  continuous_right q := continuous_const.mul continuous_id
  existsUnique_right A := by
    refine ⟨A 1, fun q ↦ ?_, fun p hp ↦ ?_⟩
    · have hq : A q = q * A 1 := by
        simpa [smul_eq_mul, mul_comm] using A.map_smul q (1 : ℝ)
      simp [hq]
    · simpa using hp 1
  existsUnique_left C := by
    refine ⟨C 1, fun p ↦ ?_, fun q hq ↦ ?_⟩
    · have hp : C p = C 1 * p := by
        simpa [smul_eq_mul, mul_comm] using C.map_smul p (1 : ℝ)
      simp [hp]
    · simpa using hq 1

section Helpers

private lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by
  convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
  · ext s; simp [sq]
  · simp [id_eq]; ring

private lemma integral_partialT_const_time (f : (ℝ × ℝ) → ℝ) (c : ℝ → ℝ × ℝ) :
    (∫ τ in (0 : ℝ)..1, partialT (fun z _ ↦ f z) (c τ).1 (c τ).2 τ) = 0 := by
  have h0 : ∀ τ : ℝ, partialT (fun z _ ↦ f z) (c τ).1 (c τ).2 τ = 0 :=
    fun τ ↦ (hasDerivAt_const τ (f (c τ))).deriv
  simp_rw [h0, intervalIntegral.integral_zero]

private lemma convexOn_norm_fst : ConvexOn ℝ Set.univ (fun z : ℝ × ℝ ↦ ‖z.1‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc
    ‖(a • x + b • y).1‖ = ‖a • x.1 + b • y.1‖ := rfl
    _ ≤ ‖a • x.1‖ + ‖b • y.1‖ := norm_add_le _ _
    _ = a • ‖x.1‖ + b • ‖y.1‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        smul_eq_mul, smul_eq_mul]

private lemma partialP_realMul_eq {H : (ℝ × ℝ) → ℝ → ℝ} {q p t dp : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ H (q, s) t) dp p) :
    partialP (LinearMap.mul ℝ ℝ) H q p t = dp := by
  refine partialP_eq_of_hasPartialP isTopDualPair_realMul.separatingLeft fun p' ↦ ?_
  have hline : HasDerivAt (fun ε : ℝ ↦ p + ε * p') p' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const p').const_add p
  have hd0 : HasDerivAt (fun s : ℝ ↦ H (q, s) t) dp (p + 0 * p') := by
    simpa only [zero_mul, add_zero] using hd
  simpa only [Function.comp_def, smul_eq_mul, LinearMap.mul_apply'] using hd0.comp 0 hline

private lemma partialQ_realMul_eq {H : (ℝ × ℝ) → ℝ → ℝ} {q p t dq : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ H (s, p) t) dq q) :
    partialQ (LinearMap.mul ℝ ℝ) H q p t = dq := by
  refine partialQ_eq_of_hasPartialQ isTopDualPair_realMul.separatingRight fun q' ↦ ?_
  have hline : HasDerivAt (fun ε : ℝ ↦ q + ε * q') q' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q').const_add q
  have hd0 : HasDerivAt (fun s : ℝ ↦ H (s, p) t) dq (q + 0 * q') := by
    simpa only [zero_mul, add_zero] using hd
  simpa only [Function.comp_def, smul_eq_mul, LinearMap.mul_apply', mul_comm q' dq] using
    hd0.comp 0 hline

private lemma mem_rateIndependentSupportSet_iff {B : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (f : (ℝ × ℝ) → ℝ) (z'' : ℝ × ℝ) :
    z'' ∈ rateIndependentSupportSet hB f ↔ ∀ z : ℝ × ℝ, dualitySymplecticForm hB z z'' ≤ f z :=
  Iff.rfl

private lemma rayleighPotential_two_eq : (rayleighPotential 2 : ℝ → ℝ) = fun q : ℝ ↦ q ^ 2 := by
  funext q
  have h : rayleighPotential 2 q = (2 / 2 : ℝ) * ‖q‖ ^ 2 := rfl
  rw [h, Real.norm_eq_abs, sq_abs]; norm_num

private lemma dissipationFunctional_maxLikelihood_eq_real
    {H : (ℝ × ℝ) → ℝ → ℝ} {γ dγ : ℝ → ℝ × ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (hcont : ContinuousOn (fun τ : ℝ ↦
      minSympBipotential isTopDualPair_realMul.nondegenerate (dγ τ)
        (dγ τ - symplecticGradient (LinearMap.mul ℝ ℝ) H (γ τ) τ)) (Set.Icc (0 : ℝ) t)) :
    dissipationFunctional isTopDualPair_realMul.nondegenerate H
        (fun _ ↦ maxLikelihood isTopDualPair_realMul.nondegenerate) γ dγ t =
      (realDissipationFunctional isTopDualPair_realMul.nondegenerate H
        (fun _ ↦ maxLikelihood isTopDualPair_realMul.nondegenerate) γ dγ t : EReal) := by
  let π := fun _ : ℝ × ℝ ↦ maxLikelihood isTopDualPair_realMul.nondegenerate
  let ωb : ℝ → ℝ := fun τ ↦ minSympBipotential isTopDualPair_realMul.nondegenerate (dγ τ)
    (dγ τ - symplecticGradient (LinearMap.mul ℝ ℝ) H (γ τ) τ)
  have hω_nn : ∀ τ : ℝ, 0 ≤ ωb τ := fun τ ↦ by
    dsimp [ωb]; rw [minSympBipotential_def]; exact le_max_left _ _
  have hb_eq : ∀ τ : ℝ, sympBipotential isTopDualPair_realMul.nondegenerate π (γ τ) (dγ τ)
      (dγ τ - symplecticGradient (LinearMap.mul ℝ ℝ) H (γ τ) τ) = (ωb τ : EReal) :=
    fun τ ↦ pureDissipative_sympBipotential isTopDualPair_realMul.nondegenerate _ _ _
  have hofReal := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht0).1
      (hcont.intervalIntegrable_of_Icc ht0))
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun τ _ ↦ hω_nn τ))
  have hlint_eq : (∫⁻ τ in Set.Ioc (0 : ℝ) t, (sympBipotential isTopDualPair_realMul.nondegenerate
      π (γ τ) (dγ τ) (dγ τ - symplecticGradient (LinearMap.mul ℝ ℝ) H (γ τ) τ)).toENNReal) =
      ∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (ωb τ) :=
    setLIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by
      rw [hb_eq τ]; simp [EReal.toENNReal, ENNReal.ofReal]
  have hreal_eq : realDissipationFunctional isTopDualPair_realMul.nondegenerate H π γ dγ t =
      ∫ τ in Set.Ioc 0 t, ωb τ := by
    rw [realDissipationFunctional_def, ← intervalIntegral.integral_of_le ht0]
    exact intervalIntegral.integral_congr fun τ _ ↦ by rw [hb_eq τ, EReal.toReal_coe]
  rw [dissipationFunctional_def, hlint_eq, ← hofReal, hreal_eq, EReal.coe_ennreal_ofReal]
  congr 1
  exact max_eq_left (setIntegral_nonneg measurableSet_Ioc fun τ _ ↦ hω_nn τ)

end Helpers

/-! ### Concrete physical witnesses -/

section PhysicalWitnesses

/-- **Concrete rate-independent Coulomb dry-friction witness on `ℝ × ℝ`**: for `f(q', p') = ‖q'‖`
and `B(q, p) = q * p`, the elastic support set is the strip `C = {(0, p'') | ‖p''‖ ≤ 1}` and the
associated separable likelihood is tempered. -/
theorem dryFriction_rateIndependent_witness :
    rateIndependentSupportSet isTopDualPair_realMul.nondegenerate (fun z : ℝ × ℝ ↦ ‖z.1‖) =
      {z'' : ℝ × ℝ | z''.1 = 0 ∧ ‖z''.2‖ ≤ 1} ∧
    IsTemperedLikelihood isTopDualPair_realMul.nondegenerate
      (sepRightLikelihood (dualitySymplecticForm isTopDualPair_realMul.nondegenerate).toBilinForm
        (fun z : ℝ × ℝ ↦ (‖z.1‖ : EReal))) := by
  refine ⟨?_, ?_⟩
  · ext ⟨q'', p''⟩
    rw [mem_rateIndependentSupportSet_iff]
    simp only [dualitySymplecticForm_apply, LinearMap.mul_apply', Real.norm_eq_abs]
    constructor
    · intro h
      have hq0 : q'' = 0 := by
        by_contra hne
        have h1 := h (0, (|q''| + 1) / q'')
        simp only [zero_mul, mul_div_cancel₀ _ hne, abs_zero] at h1
        linarith [abs_pos.2 hne]
      subst hq0
      refine ⟨rfl, abs_le.2 ⟨?_, ?_⟩⟩
      · have hpos := h (1, 0)
        simp only [zero_mul, one_mul, zero_sub, abs_one] at hpos; linarith
      · have hneg := h (-1, 0)
        simpa only [zero_mul, neg_mul, one_mul, zero_sub, neg_neg, abs_neg, abs_one] using hneg
    · rintro ⟨rfl, hp''⟩ ⟨q, p⟩
      calc
        0 * p - q * p'' ≤ |-(q * p'')| := by simpa using le_abs_self (-(q * p''))
        _ ≤ |q| := by
          rw [abs_neg, abs_mul]; simpa using mul_le_mul_of_nonneg_left hp'' (abs_nonneg q)
  · exact isTemperedLikelihood_rateIndependent isTopDualPair_realMul convexOn_norm_fst
      (continuous_norm.comp continuous_fst).lowerSemicontinuous
      (fun z ↦ norm_nonneg z.1) (fun a ha w ↦ by simp [Real.norm_of_nonneg ha.le])

/-- **Concrete non-degenerate dynamic dry-friction solution witness on `ℝ × ℝ`**: for
`H((q, p), t) = -2 q + p² / 2` and `f(q', p') = ‖q'‖`, `H` is Bastiani smooth on `Set.univ`,
`π` is tempered, and `c(t) = (t + t² / 2, 1 + t)` solves the dissipative system from `(0, 1)` on
`[0, 1]` with `q'(t) = 1 + t > 0`, `η(t) = (0, -1) ≠ 0`, and real dissipation `3 / 2`. -/
theorem dryFriction_dynamic_solution_witness :
    let H : (ℝ × ℝ) → ℝ → ℝ := fun z _ ↦ -2 * z.1 + z.2 ^ 2 / 2
    let f : (ℝ × ℝ) → ℝ := fun z ↦ ‖z.1‖
    let hd := (dualitySymplecticForm isTopDualPair_realMul.nondegenerate).toBilinForm
    let π := sepRightLikelihood hd (fun w ↦ (f w : EReal))
    let c : ℝ → ℝ × ℝ := fun t ↦ (t + t ^ 2 / 2, 1 + t)
    let dc : ℝ → ℝ × ℝ := fun t ↦ (1 + t, 1)
    let η : ℝ → ℝ × ℝ := fun _ ↦ (0, -1)
    IsTemperedLikelihood isTopDualPair_realMul.nondegenerate π ∧
      LocallyConvex.ContDiffBastianiSmoothOn (fun w : (ℝ × ℝ) × ℝ ↦ H w.1 w.2) Set.univ ∧
      IsDissipativeSolution (LinearMap.mul ℝ ℝ) H π (0, 1) 1 c η ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt c (dc t) t ∧ 0 < (dc t).1 ∧ η t ≠ 0) ∧
      realDissipationFunctional isTopDualPair_realMul.nondegenerate H π c dc 1 = 3 / 2 := by
  intro H f hd π c dc η
  have hH_smooth :
      LocallyConvex.ContDiffBastianiSmoothOn (fun w : (ℝ × ℝ) × ℝ ↦ H w.1 w.2) Set.univ :=
    (by dsimp [H]; fun_prop : ContDiff ℝ ⊤ (fun w : (ℝ × ℝ) × ℝ ↦ H w.1 w.2)).contDiffOn
      |>.contDiffBastianiSmoothOn_top isOpen_univ
  have hdc : ∀ t : ℝ, HasDerivAt c (dc t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2) (1 + t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert (hasDerivAt_sq t).div_const 2 using 1; ring
      exact (hasDerivAt_id t).add hsq
    exact hasDerivAt_prod_iff.mpr ⟨h1, (hasDerivAt_id t).const_add 1⟩
  have hgrad : ∀ (z : ℝ × ℝ) (t : ℝ),
      symplecticGradient (LinearMap.mul ℝ ℝ) H z t = (z.2, 2) := fun z t ↦ by
    have hp : partialP (LinearMap.mul ℝ ℝ) H z.1 z.2 t = z.2 := partialP_realMul_eq (by
      convert ((hasDerivAt_sq z.2).div_const 2).const_add (-2 * z.1) using 1; ring)
    have hq : partialQ (LinearMap.mul ℝ ℝ) H z.1 z.2 t = -2 := partialQ_realMul_eq (by
      simpa [H, mul_one] using ((hasDerivAt_id z.1).const_mul (-2 : ℝ)).add_const (z.2 ^ 2 / 2))
    simp [symplecticGradient_apply, hp, hq]
  have hsol : IsDissipativeSolution (LinearMap.mul ℝ ℝ) H π (0, 1) 1 c η := by
    rw [isDissipativeSolution_rateIndependent_iff isTopDualPair_realMul convexOn_norm_fst
      (continuous_norm.comp continuous_fst).lowerSemicontinuous
      (fun a ha w ↦ by simp [Real.norm_of_nonneg ha.le]) (fun t _ ↦ hdc t)]
    refine ⟨by simp [c], fun t _ ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hgrad]; exact Prod.ext (by simp [c, dc, η]) (by simp [dc, η]; ring)
    · have hdiff : dc t - symplecticGradient (LinearMap.mul ℝ ℝ) H (c t) t = (0, -1) := by
        rw [hgrad]; exact Prod.ext (by simp [c, dc]) (by simp [dc]; ring)
      refine ⟨?_, ?_⟩
      · rw [hdiff, dryFriction_rateIndependent_witness.1]; simp
      · rw [hdiff, hgrad]
        simp only [dc, c, dualitySymplecticForm_apply, LinearMap.mul_apply', Real.norm_eq_abs,
          zero_mul, zero_sub, mul_neg, mul_one, neg_neg]
        exact abs_of_nonneg (by linarith [ht.1])
  have hbal := energy_balance_real isTopDualPair_realMul (hH_smooth.contDiffBastianiOn 1)
    isOpen_univ (fun τ _ ↦ hdc τ) hsol zero_le_one le_rfl
    (by dsimp [dc]; fun_prop : Continuous dc).continuousOn (fun _ _ ↦ Set.mem_univ _)
  have hpt := integral_partialT_const_time (fun z : ℝ × ℝ ↦ -2 * z.1 + z.2 ^ 2 / 2) c
  have hc0_val : H (0, 1) 0 = 1 / 2 := by simp [H]
  have hc1_val : H (c 1) 1 = -1 := by simp [H, c]; norm_num
  refine ⟨dryFriction_rateIndependent_witness.2, hH_smooth, hsol, ?_, ?_⟩
  · intro t ht; exact ⟨hdc t, by simp only [dc]; linarith [ht.1], by simp [η]⟩
  · rw [hpt, add_zero, hc0_val, hc1_val] at hbal; linarith

/-- **Concrete Rayleigh-damped harmonic oscillator witness on `ℝ × ℝ`**: for
`H((q, p), t) = (1 / 2)(q² + p²)` and Rayleigh damping `φ(q) = q²` (`a = 2`), `H` is Bastiani
smooth on `Set.univ`, `π` is tempered, and `c(t) = (e^{-t}, -e^{-t})` solves `q' = p`,
`p' = -q - 2 q'` from `(1, -1)` on `[0, 1]` with `η(t) = (0, 2 e^{-t}) ≠ 0` and real
dissipation `1 - e^{-2}`. -/
theorem dampedHarmonicOscillator_witness :
    let H : (ℝ × ℝ) → ℝ → ℝ := fun z _ ↦ (1 / 2 : ℝ) * (z.1 ^ 2 + z.2 ^ 2)
    let f : (ℝ × ℝ) → ℝ := fun z ↦ rayleighPotential 2 z.1
    let hd := (dualitySymplecticForm isTopDualPair_realMul.nondegenerate).toBilinForm
    let π := sepRightLikelihood hd (fun w ↦ (f w : EReal))
    let c : ℝ → ℝ × ℝ := fun t ↦ (Real.exp (-t), -Real.exp (-t))
    let dc : ℝ → ℝ × ℝ := fun t ↦ (-Real.exp (-t), Real.exp (-t))
    let η : ℝ → ℝ × ℝ := fun t ↦ (0, 2 * Real.exp (-t))
    IsTemperedLikelihood isTopDualPair_realMul.nondegenerate π ∧
      LocallyConvex.ContDiffBastianiSmoothOn (fun w : (ℝ × ℝ) × ℝ ↦ H w.1 w.2) Set.univ ∧
      IsDissipativeSolution (LinearMap.mul ℝ ℝ) H π (1, -1) 1 c η ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, η t ≠ 0) ∧
      realDissipationFunctional isTopDualPair_realMul.nondegenerate H π c dc 1 =
        1 - Real.exp (-2) := by
  intro H f hd π c dc η
  have hB_eq : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) = LinearMap.mul ℝ ℝ :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp [innerₗ_apply_apply, mul_comm]
  have hH_smooth :
      LocallyConvex.ContDiffBastianiSmoothOn (fun w : (ℝ × ℝ) × ℝ ↦ H w.1 w.2) Set.univ :=
    (by dsimp [H]; fun_prop : ContDiff ℝ ⊤ (fun w : (ℝ × ℝ) × ℝ ↦ H w.1 w.2)).contDiffOn
      |>.contDiffBastianiSmoothOn_top isOpen_univ
  have hφ_conv : ConvexOn ℝ Set.univ (rayleighPotential 2 : ℝ → ℝ) :=
    convexOn_rayleighPotential zero_le_two
  have htemp : IsTemperedLikelihood isTopDualPair_realMul.nondegenerate π := by
    dsimp only [π, f, hd]
    have hφ_cont : Continuous (rayleighPotential 2 : ℝ → ℝ) :=
      rayleighPotential_two_eq ▸ by fun_prop
    rw [isTemperedLikelihood_sepRightLikelihood_fst_iff isTopDualPair_realMul hφ_conv
      hφ_cont.lowerSemicontinuous]
    intro q p
    have hfc := fenchelConjugate_rayleighPotential (G := ℝ) zero_lt_two (-p)
    rw [hB_eq, neg_neg, norm_neg] at hfc
    rw [hfc, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff, rayleighPotential_two_eq]
    positivity
  have hdc : ∀ t : ℝ, HasDerivAt c (dc t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact hasDerivAt_prod_iff.mpr
      ⟨h1, by simpa [Function.comp_def] using (hasDerivAt_neg (Real.exp (-t))).comp t h1⟩
  have hp_eq : ∀ z : ℝ × ℝ, ∀ t : ℝ, partialP (LinearMap.mul ℝ ℝ) H z.1 z.2 t = z.2 := fun z _ ↦
    partialP_realMul_eq (by
      convert (((hasDerivAt_sq z.2).const_add (z.1 ^ 2)).const_mul (1 / 2 : ℝ)) using 1; ring)
  have hq_eq : ∀ z : ℝ × ℝ, ∀ t : ℝ, partialQ (LinearMap.mul ℝ ℝ) H z.1 z.2 t = z.1 := fun z _ ↦
    partialQ_realMul_eq (by
      convert (((hasDerivAt_sq z.1).add_const (z.2 ^ 2)).const_mul (1 / 2 : ℝ)) using 1; ring)
  have hray_q : ∀ q' p' : ℝ,
      partialQ (LinearMap.mul ℝ ℝ) (fun z _ ↦ rayleighPotential 2 z.1) q' p' 0 = 2 * q' :=
    fun q' p' ↦ by
      have h := partialQ_rayleighPotential (G := ℝ) 2 q' p'; rwa [hB_eq, smul_eq_mul] at h
  have hsol : IsDissipativeSolution (LinearMap.mul ℝ ℝ) H π (1, -1) 1 c η := by
    have hφ_smooth : LocallyConvex.ContDiffBastianiOn 1 (rayleighPotential 2 : ℝ → ℝ) Set.univ :=
      rayleighPotential_two_eq ▸
        (by fun_prop : ContDiff ℝ 1 (fun q : ℝ ↦ q ^ 2)).contDiffOn.contDiffBastianiOn
          isOpen_univ
    rw [isDissipativeSolution_rayleigh_general_iff isTopDualPair_realMul hφ_conv hφ_smooth
      (fun t _ ↦ hdc t)]
    refine ⟨by simp [c], fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · rw [symplecticGradient_apply, hp_eq, hq_eq]
      exact Prod.ext (by simp [c, dc, η]) (by simp [c, dc, η]; ring)
    · rw [hp_eq, hq_eq, hray_q]; refine ⟨by simp [c, dc], ?_⟩; simp [c, dc]; ring
  have hbal := energy_balance_real isTopDualPair_realMul (hH_smooth.contDiffBastianiOn 1)
    isOpen_univ (fun τ _ ↦ hdc τ) hsol zero_le_one le_rfl
    (by dsimp [dc]; fun_prop : Continuous dc).continuousOn (fun _ _ ↦ Set.mem_univ _)
  have hpt := integral_partialT_const_time (fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * (z.1 ^ 2 + z.2 ^ 2)) c
  have hc0_val : H (1, -1) 0 = 1 := by simp [H]; norm_num
  have hc1_val : H (c 1) 1 = Real.exp (-2) := by
    simp only [H, c, neg_sq]
    have hexp : Real.exp (-1) ^ 2 = Real.exp (-2) := by rw [sq, ← Real.exp_add]; norm_num
    rw [hexp]; ring
  refine ⟨htemp, hH_smooth, hsol, fun t _ h0 ↦ ?_, ?_⟩
  · have h2 := congrArg Prod.snd h0; simp only [η] at h2
    exact absurd h2 (mul_ne_zero two_ne_zero (Real.exp_pos (-t)).ne')
  · rw [hpt, add_zero, hc0_val, hc1_val] at hbal; linarith

end PhysicalWitnesses

/-! ### Non-autonomous minimal dissipation counterexample -/

section NonAutonomousCounterexample

/-- **Counterexample to the autonomous form of Eq. (16) (Theorem 3.4(b), `main.tex:454`) for
non-autonomous Hamiltonians**: under all standing topological dual pair, global Bastiani smooth,
tempered likelihood, and global `C¹` curve hypotheses on `ℝ × ℝ` with `B(q, p) = q * p`,
`H((q, p), t) = t * q`, and `π = π_max`, the Hamiltonian solution `c(τ) = (1, -τ² / 2)` from
`z₀ = (1, 0)` on `[0, 1]` and comparison curve `c'(τ) = (1 - τ, -τ² / 2)` with `c'(0) = c(0)`
strictly violate Eq. (16) in both `EReal` and `ℝ`. -/
theorem mindiss_nonautonomous_counterexample :
    let H : (ℝ × ℝ) → ℝ → ℝ := fun z t ↦ t * z.1
    let π := fun _ : ℝ × ℝ ↦ maxLikelihood isTopDualPair_realMul.nondegenerate
    let c : ℝ → ℝ × ℝ := fun τ ↦ (1, -(τ ^ 2) / 2)
    let dc : ℝ → ℝ × ℝ := fun τ ↦ (0, -τ)
    let c' : ℝ → ℝ × ℝ := fun τ ↦ (1 - τ, -(τ ^ 2) / 2)
    let dc' : ℝ → ℝ × ℝ := fun τ ↦ (-1, -τ)
    IsTopDualPair (LinearMap.mul ℝ ℝ) ∧
      LocallyConvex.ContDiffBastianiSmoothOn (fun w : (ℝ × ℝ) × ℝ ↦ H w.1 w.2) Set.univ ∧
      IsTemperedLikelihood isTopDualPair_realMul.nondegenerate π ∧
      IsDissipativeSolution (LinearMap.mul ℝ ℝ) H π (1, 0) 1 c (fun _ ↦ (0, 0)) ∧
      (∀ τ : ℝ, HasDerivAt c (dc τ) τ) ∧ Continuous dc ∧
      (∀ τ : ℝ, HasDerivAt c' (dc' τ) τ) ∧ Continuous dc' ∧
      c' 0 = c 0 ∧
      dissipationFunctional isTopDualPair_realMul.nondegenerate H π c' dc' 1 +
        (H (c' 1) 1 : EReal) <
      dissipationFunctional isTopDualPair_realMul.nondegenerate H π c dc 1 +
        (H (c 1) 1 : EReal) ∧
      realDissipationFunctional isTopDualPair_realMul.nondegenerate H π c' dc' 1 +
        H (c' 1) 1 <
      realDissipationFunctional isTopDualPair_realMul.nondegenerate H π c dc 1 +
        H (c 1) 1 := by
  intro H π c dc c' dc'
  have hH_smooth :
      LocallyConvex.ContDiffBastianiSmoothOn (fun w : (ℝ × ℝ) × ℝ ↦ H w.1 w.2) Set.univ :=
    (by dsimp [H]; fun_prop : ContDiff ℝ ⊤ (fun w : (ℝ × ℝ) × ℝ ↦ H w.1 w.2)).contDiffOn
      |>.contDiffBastianiSmoothOn_top isOpen_univ
  have hgrad : ∀ (z : ℝ × ℝ) (t : ℝ),
      symplecticGradient (LinearMap.mul ℝ ℝ) H z t = (0, -t) := fun z t ↦ by
    have hp : partialP (LinearMap.mul ℝ ℝ) H z.1 z.2 t = 0 :=
      partialP_realMul_eq (by simpa [H] using hasDerivAt_const z.2 (t * z.1))
    have hq : partialQ (LinearMap.mul ℝ ℝ) H z.1 z.2 t = t :=
      partialQ_realMul_eq (by simpa [H] using (hasDerivAt_id z.1).const_mul t)
    simp [symplecticGradient_apply, hp, hq]
  have h2_deriv : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / 2) (-τ) τ := fun τ ↦ by
    convert (hasDerivAt_sq τ).neg.div_const 2 using 1; ring
  have hdc : ∀ τ : ℝ, HasDerivAt c (dc τ) τ :=
    fun τ ↦ hasDerivAt_prod_iff.mpr ⟨hasDerivAt_const τ 1, h2_deriv τ⟩
  have hdc' : ∀ τ : ℝ, HasDerivAt c' (dc' τ) τ := fun τ ↦
    hasDerivAt_prod_iff.mpr ⟨by simpa using (hasDerivAt_id τ).const_sub (1 : ℝ), h2_deriv τ⟩
  have hsol : IsDissipativeSolution (LinearMap.mul ℝ ℝ) H π (1, 0) 1 c (fun _ ↦ (0, 0)) := by
    refine ⟨by simp [c], fun τ _ ↦ ?_, fun τ _ ↦ ?_⟩
    · rw [hgrad]; simpa only [Prod.mk_add_mk, add_zero] using hdc τ
    · rw [hgrad]; simp [π, maxLikelihood_def, dualitySymplecticForm_apply]
  have hmin_c : (fun τ : ℝ ↦ minSympBipotential isTopDualPair_realMul.nondegenerate (dc τ)
      (dc τ - symplecticGradient (LinearMap.mul ℝ ℝ) H (c τ) τ)) = fun _ ↦ (0 : ℝ) := by
    funext τ; rw [hgrad, minSympBipotential_def]; simp [dc, dualitySymplecticForm_apply]
  have hmin_c' : (fun τ : ℝ ↦ minSympBipotential isTopDualPair_realMul.nondegenerate (dc' τ)
      (dc' τ - symplecticGradient (LinearMap.mul ℝ ℝ) H (c' τ) τ)) = fun τ ↦ max 0 τ := by
    funext τ; rw [hgrad, minSympBipotential_def]
    simp only [dc', dualitySymplecticForm_apply, LinearMap.mul_apply', Prod.fst_sub,
      Prod.snd_sub, sub_zero, sub_self]; congr 1; ring
  have hdiss_c_real :
      realDissipationFunctional isTopDualPair_realMul.nondegenerate H π c dc 1 = 0 := by
    rw [realDissipationFunctional_def]; dsimp only [π]
    simp_rw [pureDissipative_sympBipotential, EReal.toReal_coe, hmin_c]
    exact intervalIntegral.integral_zero
  have hdiss_c'_real :
      realDissipationFunctional isTopDualPair_realMul.nondegenerate H π c' dc' 1 = 1 / 2 := by
    rw [realDissipationFunctional_def]; dsimp only [π]
    simp_rw [pureDissipative_sympBipotential, EReal.toReal_coe, hmin_c']
    have hcongr : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, max 0 τ = τ := fun τ hτ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hτ; exact max_eq_right hτ.1
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ : ℝ ↦ τ ^ 2 / 2) (f' := fun τ : ℝ ↦ τ) (a := 0) (b := 1)
      (fun τ _ ↦ by convert (hasDerivAt_sq τ).div_const 2 using 1; ring)
      (continuous_id.intervalIntegrable 0 1)
    linarith
  have hc_ereal : dissipationFunctional isTopDualPair_realMul.nondegenerate H π c dc 1 =
      (realDissipationFunctional isTopDualPair_realMul.nondegenerate H π c dc 1 : EReal) :=
    dissipationFunctional_maxLikelihood_eq_real zero_le_one
      (by rw [hmin_c]; exact continuousOn_const)
  have hc'_ereal : dissipationFunctional isTopDualPair_realMul.nondegenerate H π c' dc' 1 =
      (realDissipationFunctional isTopDualPair_realMul.nondegenerate H π c' dc' 1 : EReal) :=
    dissipationFunctional_maxLikelihood_eq_real zero_le_one
      (by rw [hmin_c']; exact (continuous_const.max continuous_id).continuousOn)
  have hreal_lt :
      realDissipationFunctional isTopDualPair_realMul.nondegenerate H π c' dc' 1 + H (c' 1) 1 <
      realDissipationFunctional isTopDualPair_realMul.nondegenerate H π c dc 1 + H (c 1) 1 := by
    rw [hdiss_c'_real, hdiss_c_real]; simp [H, c, c']; norm_num
  have hereal_lt :
      dissipationFunctional isTopDualPair_realMul.nondegenerate H π c' dc' 1 +
        (H (c' 1) 1 : EReal) <
      dissipationFunctional isTopDualPair_realMul.nondegenerate H π c dc 1 +
        (H (c 1) 1 : EReal) := by
    rw [hc'_ereal, hc_ereal, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    exact hreal_lt
  exact ⟨isTopDualPair_realMul, hH_smooth, isTemperedLikelihood_maxLikelihood isTopDualPair_realMul,
    hsol, hdc, by dsimp [dc]; fun_prop, hdc', by dsimp [dc']; fun_prop, by simp [c', c],
    hereal_lt, hreal_lt⟩

/-- **Refutation of the autonomous minimal dissipation inequality (Theorem 3.4(b), Eq. (16),
`main.tex:454`) for non-autonomous Hamiltonians**: `Diss^π(c, 0, t) + H(c(t), t) ≤
Diss^π(c', 0, t) + H(c'(t), t)` fails when `∂H/∂t ≠ 0`, even under all standing topological dual
pair, Bastiani `C¹`, tempered likelihood, and `C¹` curve hypotheses. -/
theorem mindiss_nonautonomous_refuted :
    ¬ (∀ {Q P : Type}
        [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
        [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q]
        [AddCommGroup P] [Module ℝ P] [TopologicalSpace P] [IsTopologicalAddGroup P]
        [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
        {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
        {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)},
        LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U →
        IsOpen U →
        ∀ {π : (Q × P) → (Q × P) → (Q × P) → ℝ},
        IsTemperedLikelihood hPair.nondegenerate π →
        ∀ {z₀ : Q × P} {T : ℝ} {c dc η c' dc' : ℝ → Q × P} {t : ℝ},
        (∀ τ ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc τ) τ) →
        ContinuousOn dc (Set.Icc (0 : ℝ) t) →
        IsDissipativeSolution B H π z₀ T c η →
        (∀ τ ∈ Set.Icc (0 : ℝ) t, HasDerivAt c' (dc' τ) τ) →
        ContinuousOn dc' (Set.Icc (0 : ℝ) t) →
        c' 0 = c 0 → 0 ≤ t → t ≤ T →
        (∀ τ ∈ Set.Icc (0 : ℝ) t, (c τ, τ) ∈ U) →
        (∀ τ ∈ Set.Icc (0 : ℝ) t, (c' τ, τ) ∈ U) →
        dissipationFunctional hPair.nondegenerate H π c dc t + (H (c t) t : EReal) ≤
          dissipationFunctional hPair.nondegenerate H π c' dc' t + (H (c' t) t : EReal)) := by
  intro hforall
  obtain ⟨hPair, hH, hπ, hsol, hdc, hdc_cont, hdc', hdc'_cont, hc0, hlt_ereal, _⟩ :=
    mindiss_nonautonomous_counterexample
  exact not_le_of_gt hlt_ereal (hforall hPair (hH.contDiffBastianiOn 1) isOpen_univ hπ
    (fun τ _ ↦ hdc τ) hdc_cont.continuousOn hsol (fun τ _ ↦ hdc' τ) hdc'_cont.continuousOn
    hc0 zero_le_one le_rfl (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _))

end NonAutonomousCounterexample

end Papers.arxiv_2304_14158

end
