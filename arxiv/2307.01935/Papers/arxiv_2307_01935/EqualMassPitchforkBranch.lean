module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jodin Morey, "Relative Equilibria of
   Dumbbells Orbiting in a Planar Newtonian Gravitational System", arXiv:2307.01935v1,
   https://arxiv.org/abs/2307.01935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01935.EqualMassBifurcation
public import Papers.arxiv_2307_01935.EqualMassTrapezoid

import Papers.arxiv_2307_01935.EqualMassPitchforkBounds
import Papers.arxiv_2307_01935.EqualMassPitchforkJets
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pairwise Equal-Mass Two-Dumbbell Problem: Asymmetric `ℬ_{TP}(r₂)` Pitchfork Branch

Formalization of the `ℬ_{TP}(r₂)` asymmetric pitchfork branch at `ℓ₁ = 3 / 4` in Chapter 5,
Section 5.3.3 of Jodin Morey, *Relative Equilibria of Dumbbells Orbiting in a Planar Newtonian
Gravitational System* (`arXiv:2307.01935v1`, lines 1551–1683), proved under standard Lean axioms
by instantiating `involutiveOrthMatrix`, `involutiveOrthMatrix_transform_decomp`,
`involutiveOrthMatrix_deriv_three_eq`, `exists_pitchfork_bifurcation_branch`, and
`pitchforkQuadApprox_coeff_and_jet` directly on `S.amendedPotential2DB`. Also documents
Erratum 9 (`arXiv:2307.01935v1`, line 1677), where both signs printed in the `G(θ₁)` quadratic
graph for `ℬ_{TP}(r₂)` are negated (`-6.44012` for `+6.44012` and `-0.0253042` for
`+0.0253042`, contradicting `r = 0.362 > 0.360032` at line 1436).
-/

@[expose] public section

namespace Papers.arxiv_2307_01935

open Filter Matrix MeasureTheory Set
open scoped Topology ContDiff Interval

/-! ### 1. Hadamard Factorization & Global Parity of Shifted Equal-Mass Gradient -/

private lemma hasDerivAt_trap_line_integral {ρ δ : ℝ} {ψ : (Fin 2 → ℝ) × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Metric.ball (0 : Fin 2 → ℝ) ρ ×ˢ Metric.ball (0 : ℝ) δ))
    (z : Fin 2 → ℝ) (hz : z ∈ Metric.ball (0 : Fin 2 → ℝ) ρ)
    (dr : ℝ) (hdr : dr ∈ Metric.ball (0 : ℝ) δ) :
    HasDerivAt (fun t : ℝ ↦ ψ (t • z, dr)) (fderiv ℝ ψ (0, dr) (z, 0)) 0 →
      ψ (z, dr) - ψ (0, dr) =
        z 0 * (∫ t in (0 : ℝ)..1, fderiv ℝ ψ (t • z, dr) (![1, 0], 0)) +
          z 1 * (∫ t in (0 : ℝ)..1, fderiv ℝ ψ (t • z, dr) (![0, 1], 0)) := by
  intro _
  have hB : IsOpen (Metric.ball (0 : Fin 2 → ℝ) ρ ×ˢ Metric.ball (0 : ℝ) δ) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1, (t • z, dr) ∈ Metric.ball (0 : Fin 2 → ℝ) ρ ×ˢ
      Metric.ball (0 : ℝ) δ := fun t ht ↦ by
    refine ⟨Metric.mem_ball.mpr ?_, hdr⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = dist z 0 := by simp [dist_zero_right]
      _ < ρ := Metric.mem_ball.mp hz
  have hcont_fd : ContinuousOn (fun q ↦ fderiv ℝ ψ q)
      (Metric.ball (0 : Fin 2 → ℝ) ρ ×ˢ Metric.ball (0 : ℝ) δ) :=
    hψ.continuousOn_fderiv_of_isOpen hB le_rfl
  have hz_dec : (z, (0 : ℝ)) = z 0 • (![1, 0], (0 : ℝ)) + z 1 • (![0, 1], (0 : ℝ)) := by
    ext i <;> [fin_cases i <;> simp; simp]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ ψ (s • z, dr))
      (fderiv ℝ ψ (t • z, dr) (z, 0)) t := fun t ht ↦ by
    have hpt := (hψ.contDiffAt (hB.mem_nhds (hsub t ht))).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun s : ℝ ↦ (s • z, dr)) (z, 0) t := by
      have hl := ((hasDerivAt_id' t).smul_const z).prodMk (hasDerivAt_const t dr)
      simpa using hl
    exact hpt.hasFDerivAt.comp_hasDerivAt t hline
  have hint : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ ψ (t • z, dr) (z, 0)) volume 0 1 :=
    (((hcont_fd.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦
      hsub t (by simpa [uIcc_of_le zero_le_one] using ht)).clm_apply
        continuousOn_const)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hderiv t (by simpa [uIcc_of_le zero_le_one] using ht)) hint
  have hint0 : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ ψ (t • z, dr) (![1, 0], 0))
      volume 0 1 :=
    (((hcont_fd.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦
      hsub t (by simpa [uIcc_of_le zero_le_one] using ht)).clm_apply
        continuousOn_const)).intervalIntegrable
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ ψ (t • z, dr) (![0, 1], 0))
      volume 0 1 :=
    (((hcont_fd.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦
      hsub t (by simpa [uIcc_of_le zero_le_one] using ht)).clm_apply
        continuousOn_const)).intervalIntegrable
  simp only [one_smul, zero_smul] at hftc
  rw [← hftc]
  have hlin : (fun t : ℝ ↦ fderiv ℝ ψ (t • z, dr) (z, 0)) = fun t ↦
      z 0 * fderiv ℝ ψ (t • z, dr) (![1, 0], 0) +
        z 1 * fderiv ℝ ψ (t • z, dr) (![0, 1], 0) := funext fun t ↦ by
    rw [hz_dec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin, intervalIntegral.integral_add (hint0.const_mul _) (hint1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma fderiv_even_or_odd_cle {ψ : (Fin 2 → ℝ) × ℝ → ℝ} (ε : ℝ)
    (hparity : ∀ z dr, ψ (-z, dr) = ε * ψ (z, dr)) (z : Fin 2 → ℝ) (dr : ℝ)
    (e : Fin 2 → ℝ) : fderiv ℝ ψ (-z, dr) (e, 0) = -ε * fderiv ℝ ψ (z, dr) (e, 0) := by
  let T : ((Fin 2 → ℝ) × ℝ) ≃L[ℝ] ((Fin 2 → ℝ) × ℝ) :=
    (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hT (q : (Fin 2 → ℝ) × ℝ) : T q = (-q.1, q.2) := rfl
  have hTT (q : (Fin 2 → ℝ) × ℝ) : T (T q) = q := by ext <;> simp [hT]
  have hcomp : ψ ∘ T = fun q ↦ ε * ψ q := funext fun q ↦ hparity q.1 q.2
  have heq_f : fderiv ℝ (ψ ∘ T) (z, dr) =
      (fderiv ℝ ψ (-z, dr)).comp (T : ((Fin 2 → ℝ) × ℝ) →L[ℝ] ((Fin 2 → ℝ) × ℝ)) := by
    by_cases hd : DifferentiableAt ℝ ψ (-z, dr)
    · exact (hd.hasFDerivAt.comp (z, dr) T.hasFDerivAt).fderiv
    · have hnd : ¬ DifferentiableAt ℝ (ψ ∘ T) (z, dr) := fun hc ↦ hd <| by
        have hcomp2 : ψ = (ψ ∘ T) ∘ T := funext fun q ↦ by simp [hTT]
        rw [hcomp2]
        exact (by simpa [hT] using hc : DifferentiableAt ℝ (ψ ∘ T) (T (-z, dr))).comp
          (-z, dr) T.differentiableAt
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]; simp
  have hsmul : fderiv ℝ (fun q ↦ ε * ψ q) (z, dr) = ε • fderiv ℝ ψ (z, dr) := by
    by_cases hε : ε = 0
    · simp [hε]
    · by_cases hd : DifferentiableAt ℝ ψ (z, dr)
      · exact (hd.hasFDerivAt.const_mul ε).fderiv
      · have hnd : ¬ DifferentiableAt ℝ (fun q ↦ ε * ψ q) (z, dr) := fun hc ↦ hd <| by
          simpa [hε] using hc.const_mul ε⁻¹
        rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd,
          smul_zero]
  have h0 := DFunLike.congr_fun heq_f (-e, 0)
  rw [hcomp, hsmul] at h0
  have hTe : T (-e, (0 : ℝ)) = (e, (0 : ℝ)) := by ext <;> simp [hT]
  have hneg : ((-e, (0 : ℝ)) : (Fin 2 → ℝ) × ℝ) = -(e, (0 : ℝ)) := by ext <;> simp
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    hTe, smul_apply, smul_eq_mul] at h0
  rw [hneg, map_neg] at h0
  linarith

/-! ### 2. Asymmetric `ℬ_{TP}(r₂)` Pitchfork Curve on `S.amendedPotential2DB` -/

private lemma trap_hadamard_factorization {S : TwoDumbbells} (hS : S.IsPairwiseEqualMass)
    (hℓ₁ : S.ℓ₁ = 3 / 4) (hℓ₂ : S.ℓ₂ = 1 / 4) {rStar : ℝ} (hr_pos : 0 < rStar) :
    ∃ (ρ δ : ℝ) (grad1 grad2 : (Fin 2 → ℝ) × ℝ → ℝ)
      (ft₁ ft₂ gt₁ gt₂ : (Fin 2 → ℝ) → ℝ → ℝ),
      ρ > 0 ∧ δ > 0 ∧
      (∀ z ∈ Metric.ball (0 : Fin 2 → ℝ) ρ, ∀ dr ∈ Metric.ball (0 : ℝ) δ,
        (![rStar + dr, Real.pi / 2 + z 0, Real.pi / 2 + z 1] : Fin 3 → ℝ) ∈
          S.collisionFreeSet2DB) ∧
      (∀ z ∈ Metric.ball (0 : Fin 2 → ℝ) ρ, ∀ dr ∈ Metric.ball (0 : ℝ) δ, ∀ L : ℝ,
        grad1 (z, dr) = deriv (fun θ₁' ↦ S.amendedPotential2DB L (rStar + dr) θ₁'
          (Real.pi / 2 + z 1)) (Real.pi / 2 + z 0)) ∧
      (∀ z ∈ Metric.ball (0 : Fin 2 → ℝ) ρ, ∀ dr ∈ Metric.ball (0 : ℝ) δ, ∀ L : ℝ,
        grad2 (z, dr) = deriv (fun θ₂' ↦ S.amendedPotential2DB L (rStar + dr) (Real.pi / 2 + z 0)
          θ₂') (Real.pi / 2 + z 1)) ∧
      ContDiffOn ℝ 3 (fun q : (Fin 2 → ℝ) × ℝ ↦ ft₁ q.1 q.2)
        (Metric.ball (0 : Fin 2 → ℝ) ρ ×ˢ Metric.ball (0 : ℝ) δ) ∧
      ContDiffOn ℝ 3 (fun q : (Fin 2 → ℝ) × ℝ ↦ ft₂ q.1 q.2)
        (Metric.ball (0 : Fin 2 → ℝ) ρ ×ˢ Metric.ball (0 : ℝ) δ) ∧
      ContDiffOn ℝ 3 (fun q : (Fin 2 → ℝ) × ℝ ↦ gt₁ q.1 q.2)
        (Metric.ball (0 : Fin 2 → ℝ) ρ ×ˢ Metric.ball (0 : ℝ) δ) ∧
      ContDiffOn ℝ 3 (fun q : (Fin 2 → ℝ) × ℝ ↦ gt₂ q.1 q.2)
        (Metric.ball (0 : Fin 2 → ℝ) ρ ×ˢ Metric.ball (0 : ℝ) δ) ∧
      (∀ z dr, ft₁ (-z) dr = ft₁ z dr) ∧ (∀ z dr, ft₂ (-z) dr = ft₂ z dr) ∧
      (∀ z dr, gt₁ (-z) dr = gt₁ z dr) ∧ (∀ z dr, gt₂ (-z) dr = gt₂ z dr) ∧
      (∀ z ∈ Metric.ball (0 : Fin 2 → ℝ) ρ, ∀ dr ∈ Metric.ball (0 : ℝ) δ,
        grad1 (z, dr) = z 0 * ft₁ z dr + z 1 * ft₂ z dr ∧
        grad2 (z, dr) = z 0 * gt₁ z dr + z 1 * gt₂ z dr) ∧
      (∀ dr ∈ Metric.ball (0 : ℝ) δ,
        ft₁ 0 dr = trapH11 (rStar + dr) ∧ ft₂ 0 dr = trapH12 (rStar + dr) ∧
        gt₁ 0 dr = trapH12 (rStar + dr) ∧ gt₂ 0 dr = trapH22 (rStar + dr)) := by
  let shift : (Fin 2 → ℝ) × ℝ → Fin 3 → ℝ :=
    fun q ↦ ![rStar + q.2, Real.pi / 2 + q.1 0, Real.pi / 2 + q.1 1]
  have hshift_cd : ContDiff ℝ (⊤ : ℕ∞) shift := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_const.add contDiff_snd
    · exact contDiff_const.add ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst)
    · exact contDiff_const.add ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_fst)
  let Ω₀ : Set ((Fin 2 → ℝ) × ℝ) := shift ⁻¹' S.collisionFreeSet2DB
  have hΩ₀ : IsOpen Ω₀ := S.isOpen_collisionFreeSet2DB.preimage hshift_cd.continuous
  have h0Ω₀ : ((0 : Fin 2 → ℝ), (0 : ℝ)) ∈ Ω₀ := by
    change ![rStar + 0, Real.pi / 2 + (0 : Fin 2 → ℝ) 0, Real.pi / 2 + (0 : Fin 2 → ℝ) 1] ∈
      S.collisionFreeSet2DB
    simpa using hS.trapezoid_mem_collisionFreeSet2DB hr_pos
  let Φ₀ : (Fin 2 → ℝ) × ℝ → ℝ :=
    fun q ↦ S.potential2DB (rStar + q.2) (Real.pi / 2 + q.1 0) (Real.pi / 2 + q.1 1)
  have hΦ₀_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ₀ Ω₀ :=
    (S.contDiffOn_potential2DB.comp hshift_cd.contDiffOn fun _ h ↦ h).congr fun _ _ ↦ rfl
  have hΦ₀_even : ∀ z dr, Φ₀ (-z, dr) = Φ₀ (z, dr) := fun z dr ↦ by
    have h0 := hS.amendedPotential2DB_symmetric_even (θ₁Star := Real.pi / 2)
      (θ₂Star := Real.pi / 2) (by simp) 0 (rStar + dr) (z 0) (z 1)
    simpa [Φ₀, TwoDumbbells.amendedPotential2DB_def, sub_eq_add_neg] using h0
  let grad1 : (Fin 2 → ℝ) × ℝ → ℝ := fun q ↦ fderiv ℝ Φ₀ q (![1, 0], 0)
  let grad2 : (Fin 2 → ℝ) × ℝ → ℝ := fun q ↦ fderiv ℝ Φ₀ q (![0, 1], 0)
  have hgrad1_cd : ContDiffOn ℝ 4 grad1 Ω₀ :=
    (hΦ₀_cd.fderiv_of_isOpen hΩ₀ (by simp)).clm_apply contDiffOn_const
  have hgrad2_cd : ContDiffOn ℝ 4 grad2 Ω₀ :=
    (hΦ₀_cd.fderiv_of_isOpen hΩ₀ (by simp)).clm_apply contDiffOn_const
  have hgrad1_odd : ∀ z dr, grad1 (-z, dr) = -grad1 (z, dr) := fun z dr ↦ by
    simpa using fderiv_even_or_odd_cle (ψ := Φ₀) 1 (by simpa using hΦ₀_even) z dr ![1, 0]
  have hgrad2_odd : ∀ z dr, grad2 (-z, dr) = -grad2 (z, dr) := fun z dr ↦ by
    simpa using fderiv_even_or_odd_cle (ψ := Φ₀) 1 (by simpa using hΦ₀_even) z dr ![0, 1]
  have hgrad1_deriv (q : (Fin 2 → ℝ) × ℝ) (hq : q ∈ Ω₀) (L : ℝ) :
      grad1 q = deriv (fun θ₁' ↦ S.amendedPotential2DB L (rStar + q.2) θ₁'
        (Real.pi / 2 + q.1 1)) (Real.pi / 2 + q.1 0) := by
    let ι : ℝ → (Fin 2 → ℝ) × ℝ := fun t ↦ (![t - Real.pi / 2, q.1 1], q.2)
    have hι0 : ι (Real.pi / 2 + q.1 0) = q := by
      ext i
      · fin_cases i <;> simp [ι]
      · simp [ι]
    have hιd : HasDerivAt ι (![1, 0], 0) (Real.pi / 2 + q.1 0) := by
      have h1 : HasDerivAt (fun t ↦ (![t - Real.pi / 2, q.1 1] : Fin 2 → ℝ)) ![1, 0]
          (Real.pi / 2 + q.1 0) := hasDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · simpa using ((hasDerivAt_id' (Real.pi / 2 + q.1 0)).sub_const (Real.pi / 2))
        · exact hasDerivAt_const _ _
      exact h1.prodMk (hasDerivAt_const _ _)
    have hΦd := ((hΦ₀_cd.contDiffAt (hΩ₀.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have hd := (hι0 ▸ hΦd).comp_hasDerivAt (Real.pi / 2 + q.1 0) hιd
    have hd' : HasDerivAt (Φ₀ ∘ ι) (grad1 q) (Real.pi / 2 + q.1 0) := by
      simpa [grad1, hι0] using hd
    have hconst := congr_arg (fun f ↦ deriv f (Real.pi / 2 + q.1 0))
      (funext fun t ↦ S.amendedPotential2DB_def L (rStar + q.2) t (Real.pi / 2 + q.1 1))
    rw [hconst, deriv_const_add, ← hd'.deriv]
    congr 1; ext t; simp [Φ₀, ι]
  have hgrad2_deriv (q : (Fin 2 → ℝ) × ℝ) (hq : q ∈ Ω₀) (L : ℝ) :
      grad2 q = deriv (fun θ₂' ↦ S.amendedPotential2DB L (rStar + q.2) (Real.pi / 2 + q.1 0)
        θ₂') (Real.pi / 2 + q.1 1) := by
    let ι : ℝ → (Fin 2 → ℝ) × ℝ := fun t ↦ (![q.1 0, t - Real.pi / 2], q.2)
    have hι0 : ι (Real.pi / 2 + q.1 1) = q := by
      ext i
      · fin_cases i <;> simp [ι]
      · simp [ι]
    have hιd : HasDerivAt ι (![0, 1], 0) (Real.pi / 2 + q.1 1) := by
      have h1 : HasDerivAt (fun t ↦ (![q.1 0, t - Real.pi / 2] : Fin 2 → ℝ)) ![0, 1]
          (Real.pi / 2 + q.1 1) := hasDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact hasDerivAt_const _ _
        · simpa using ((hasDerivAt_id' (Real.pi / 2 + q.1 1)).sub_const (Real.pi / 2))
      exact h1.prodMk (hasDerivAt_const _ _)
    have hΦd := ((hΦ₀_cd.contDiffAt (hΩ₀.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have hd := (hι0 ▸ hΦd).comp_hasDerivAt (Real.pi / 2 + q.1 1) hιd
    have hd' : HasDerivAt (Φ₀ ∘ ι) (grad2 q) (Real.pi / 2 + q.1 1) := by
      simpa [grad2, hι0] using hd
    have hconst := congr_arg (fun f ↦ deriv f (Real.pi / 2 + q.1 1))
      (funext fun t ↦ S.amendedPotential2DB_def L (rStar + q.2) (Real.pi / 2 + q.1 0) t)
    rw [hconst, deriv_const_add, ← hd'.deriv]
    congr 1; ext t; simp [Φ₀, ι]
  obtain ⟨uB, huB, vB, hvB, hB_sub⟩ := mem_nhds_prod_iff.mp (hΩ₀.mem_nhds h0Ω₀)
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp huB
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hvB
  let B : Set ((Fin 2 → ℝ) × ℝ) := Metric.ball (0 : Fin 2 → ℝ) ρ ×ˢ Metric.ball (0 : ℝ) δ
  have hB_open : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hB_Ω₀ : B ⊆ Ω₀ := fun q hq ↦ hB_sub ⟨hρ_sub hq.1, hδ_sub hq.2⟩
  let ft₁ : (Fin 2 → ℝ) → ℝ → ℝ :=
    fun z dr ↦ ∫ t in (0 : ℝ)..1, fderiv ℝ grad1 (t • z, dr) (![1, 0], 0)
  let ft₂ : (Fin 2 → ℝ) → ℝ → ℝ :=
    fun z dr ↦ ∫ t in (0 : ℝ)..1, fderiv ℝ grad1 (t • z, dr) (![0, 1], 0)
  let gt₁ : (Fin 2 → ℝ) → ℝ → ℝ :=
    fun z dr ↦ ∫ t in (0 : ℝ)..1, fderiv ℝ grad2 (t • z, dr) (![1, 0], 0)
  let gt₂ : (Fin 2 → ℝ) → ℝ → ℝ :=
    fun z dr ↦ ∫ t in (0 : ℝ)..1, fderiv ℝ grad2 (t • z, dr) (![0, 1], 0)
  have h_par_cd (g : (Fin 2 → ℝ) × ℝ → ℝ) (hg : ContDiffOn ℝ 4 g Ω₀) (e : Fin 2 → ℝ) :
      ContDiffOn ℝ 3 (fun q : (Fin 2 → ℝ) × ℝ ↦
        ∫ t in (0 : ℝ)..1, fderiv ℝ g (t • q.1, q.2) (e, 0)) B := by
    have hfd : ContDiffOn ℝ 3 (fun q ↦ fderiv ℝ g q (e, 0)) Ω₀ :=
      (hg.fderiv_of_isOpen hΩ₀ (by norm_num)).clm_apply contDiffOn_const
    refine ContDiffOn.parametric_intervalIntegral hB_open ?_
    have hmap : ContDiff ℝ 3 (fun p : ((Fin 2 → ℝ) × ℝ) × ℝ ↦ (p.2 • p.1.1, p.1.2)) := by
      fun_prop
    refine hfd.comp hmap.contDiffOn fun p hp ↦ hB_Ω₀ ?_
    rcases hp with ⟨⟨hp1, hp2⟩, ht⟩
    rw [uIcc_of_le zero_le_one] at ht
    refine ⟨Metric.mem_ball.mpr ?_, hp2⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      (by simpa [dist_zero_right] using hp1)
  have hft₁_cd := h_par_cd grad1 hgrad1_cd ![1, 0]
  have hft₂_cd := h_par_cd grad1 hgrad1_cd ![0, 1]
  have hgt₁_cd := h_par_cd grad2 hgrad2_cd ![1, 0]
  have hgt₂_cd := h_par_cd grad2 hgrad2_cd ![0, 1]
  have hft₁_even : ∀ z dr, ft₁ (-z) dr = ft₁ z dr := fun z dr ↦ by
    dsimp [ft₁]; congr 1; ext t; rw [smul_neg]
    simpa using fderiv_even_or_odd_cle (ψ := grad1) (-1)
      (by simpa using hgrad1_odd) (t • z) dr ![1, 0]
  have hft₂_even : ∀ z dr, ft₂ (-z) dr = ft₂ z dr := fun z dr ↦ by
    dsimp [ft₂]; congr 1; ext t; rw [smul_neg]
    simpa using fderiv_even_or_odd_cle (ψ := grad1) (-1)
      (by simpa using hgrad1_odd) (t • z) dr ![0, 1]
  have hgt₁_even : ∀ z dr, gt₁ (-z) dr = gt₁ z dr := fun z dr ↦ by
    dsimp [gt₁]; congr 1; ext t; rw [smul_neg]
    simpa using fderiv_even_or_odd_cle (ψ := grad2) (-1)
      (by simpa using hgrad2_odd) (t • z) dr ![1, 0]
  have hgt₂_even : ∀ z dr, gt₂ (-z) dr = gt₂ z dr := fun z dr ↦ by
    dsimp [gt₂]; congr 1; ext t; rw [smul_neg]
    simpa using fderiv_even_or_odd_cle (ψ := grad2) (-1)
      (by simpa using hgrad2_odd) (t • z) dr ![0, 1]
  have hgrad_decomp (z : Fin 2 → ℝ) (hz : z ∈ Metric.ball (0 : Fin 2 → ℝ) ρ)
      (dr : ℝ) (hdr : dr ∈ Metric.ball (0 : ℝ) δ) :
      grad1 (z, dr) = z 0 * ft₁ z dr + z 1 * ft₂ z dr ∧
        grad2 (z, dr) = z 0 * gt₁ z dr + z 1 * gt₂ z dr := by
    have h10 : grad1 (0, dr) = 0 := by
      have h0 := hgrad1_odd 0 dr; rw [neg_zero] at h0; linarith
    have h20 : grad2 (0, dr) = 0 := by
      have h0 := hgrad2_odd 0 dr; rw [neg_zero] at h0; linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ grad1 (t • z, dr)) (fderiv ℝ grad1 (0, dr) (z, 0)) 0 := by
      have h0B : ((0 : Fin 2 → ℝ), dr) ∈ B := ⟨Metric.mem_ball_self hρ, hdr⟩
      have hpt : HasFDerivAt grad1 (fderiv ℝ grad1 (0, dr)) ((0 : ℝ) • z, dr) := by
        rw [zero_smul]
        exact (((hgrad1_cd.mono hB_Ω₀).contDiffAt
          (hB_open.mem_nhds h0B)).differentiableAt (by norm_num)).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ (t • z, dr)) (z, 0) 0 := by
        have h := ((hasDerivAt_id' (0 : ℝ)).smul_const z).prodMk (hasDerivAt_const (0 : ℝ) dr)
        simpa [one_smul] using h
      exact hpt.comp_hasDerivAt (0 : ℝ) hline
    have hd2 : HasDerivAt (fun t : ℝ ↦ grad2 (t • z, dr)) (fderiv ℝ grad2 (0, dr) (z, 0)) 0 := by
      have h0B : ((0 : Fin 2 → ℝ), dr) ∈ B := ⟨Metric.mem_ball_self hρ, hdr⟩
      have hpt : HasFDerivAt grad2 (fderiv ℝ grad2 (0, dr)) ((0 : ℝ) • z, dr) := by
        rw [zero_smul]
        exact (((hgrad2_cd.mono hB_Ω₀).contDiffAt
          (hB_open.mem_nhds h0B)).differentiableAt (by norm_num)).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ (t • z, dr)) (z, 0) 0 := by
        have h := ((hasDerivAt_id' (0 : ℝ)).smul_const z).prodMk (hasDerivAt_const (0 : ℝ) dr)
        simpa [one_smul] using h
      exact hpt.comp_hasDerivAt (0 : ℝ) hline
    refine ⟨?_, ?_⟩
    · simpa [h10, ft₁, ft₂] using hasDerivAt_trap_line_integral
        ((hgrad1_cd.mono hB_Ω₀).of_le (by norm_num)) z hz dr hdr hd1
    · simpa [h20, gt₁, gt₂] using hasDerivAt_trap_line_integral
        ((hgrad2_cd.mono hB_Ω₀).of_le (by norm_num)) z hz dr hdr hd2
  have hzero_entries (dr : ℝ) (hdr : dr ∈ Metric.ball (0 : ℝ) δ) :
      ft₁ 0 dr = trapH11 (rStar + dr) ∧ ft₂ 0 dr = trapH12 (rStar + dr) ∧
        gt₁ 0 dr = trapH12 (rStar + dr) ∧ gt₂ 0 dr = trapH22 (rStar + dr) := by
    have h0mem : ((0 : Fin 2 → ℝ), dr) ∈ Ω₀ := hB_Ω₀ ⟨Metric.mem_ball_self hρ, hdr⟩
    have hr_dr_pos : 0 < rStar + dr := h0mem.1
    obtain ⟨hSymm, _, _, _, _, h11, h22, h12⟩ := hS.coordHessian_trapezoid_entries 0 hr_dr_pos
    have ham0 : ∀ q : Fin 3 → ℝ, S.cyclicLagrangian2DB.amendedPotential 0 q =
        S.amendedPotential2DB 0 (q 0) (q 1) (q 2) := S.cyclicLagrangian2DB_amendedPotential 0
    have hVcd : ContDiffAt ℝ 2 (S.cyclicLagrangian2DB.amendedPotential 0)
        ![rStar + dr, Real.pi / 2, Real.pi / 2] := by
      rw [show S.cyclicLagrangian2DB.amendedPotential 0 =
        fun q : Fin 3 → ℝ ↦ S.amendedPotential2DB 0 (q 0) (q 1) (q 2) from funext ham0]
      exact ((S.contDiffOn_amendedPotential2DB 0).contDiffAt
        (S.isOpen_collisionFreeSet2DB.mem_nhds (hS.trapezoid_mem_collisionFreeSet2DB
          hr_dr_pos))).of_le (by simp)
    have h11_eq : trapH11 (rStar + dr) = coordHessian (S.cyclicLagrangian2DB.amendedPotential 0)
        ![rStar + dr, Real.pi / 2, Real.pi / 2] 1 1 := by
      rw [h11, hℓ₁, hℓ₂, trapH11_def]; ring
    have h22_eq : trapH22 (rStar + dr) = coordHessian (S.cyclicLagrangian2DB.amendedPotential 0)
        ![rStar + dr, Real.pi / 2, Real.pi / 2] 2 2 := by
      rw [h22, hℓ₁, hℓ₂, trapH22_def]; ring
    have h12_eq : trapH12 (rStar + dr) = coordHessian (S.cyclicLagrangian2DB.amendedPotential 0)
        ![rStar + dr, Real.pi / 2, Real.pi / 2] 1 2 := by
      rw [h12, hℓ₁, hℓ₂, trapH12_def]; ring
    have hconst (g : (Fin 2 → ℝ) × ℝ → ℝ) (e : Fin 2 → ℝ) :
        (∫ _ : ℝ in (0 : ℝ)..1, fderiv ℝ g (0, dr) (e, 0)) = fderiv ℝ g (0, dr) (e, 0) := by
      simp
    have hfd_eval (g : (Fin 2 → ℝ) × ℝ → ℝ) (hg : ContDiffOn ℝ 4 g Ω₀) (e : Fin 2 → ℝ) :
        fderiv ℝ g (0, dr) (e, 0) = deriv (fun s : ℝ ↦ g (s • e, dr)) 0 := by
      have hpt : HasFDerivAt g (fderiv ℝ g (0, dr)) ((0 : ℝ) • e, dr) := by
        rw [zero_smul]
        exact ((hg.contDiffAt (hΩ₀.mem_nhds h0mem)).differentiableAt (by norm_num)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ (s • e, dr)) (e, 0) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).prodMk (hasDerivAt_const (0 : ℝ) dr)
      exact (hpt.comp_hasDerivAt (0 : ℝ) hline).deriv.symm
    have hball0 : (![0, 0] : Fin 2 → ℝ) ∈ Metric.ball (0 : Fin 2 → ℝ) ρ := by
      rw [show (![0, 0] : Fin 2 → ℝ) = 0 by ext i; fin_cases i <;> rfl]
      exact Metric.mem_ball_self hρ
    have hev1 : ∀ᶠ s in 𝓝 (0 : ℝ), (![s, 0] : Fin 2 → ℝ) ∈ Metric.ball (0 : Fin 2 → ℝ) ρ :=
      (by fun_prop : ContinuousAt (fun s : ℝ ↦ (![s, 0] : Fin 2 → ℝ)) 0).eventually
        (Metric.isOpen_ball.mem_nhds hball0)
    have hev2 : ∀ᶠ s in 𝓝 (0 : ℝ), (![0, s] : Fin 2 → ℝ) ∈ Metric.ball (0 : Fin 2 → ℝ) ρ :=
      (by fun_prop : ContinuousAt (fun s : ℝ ↦ (![0, s] : Fin 2 → ℝ)) 0).eventually
        (Metric.isOpen_ball.mem_nhds hball0)
    have hupd1 (u : ℝ) : Function.update ![rStar + dr, Real.pi / 2, Real.pi / 2] 1 u =
        ![rStar + dr, u, Real.pi / 2] := by ext i; fin_cases i <;> simp
    have hupd2 (u : ℝ) : Function.update ![rStar + dr, Real.pi / 2, Real.pi / 2] 2 u =
        ![rStar + dr, Real.pi / 2, u] := by ext i; fin_cases i <;> simp
    have hupd21 (t u : ℝ) : Function.update ![rStar + dr, Real.pi / 2, t] 1 u =
        ![rStar + dr, u, t] := by ext i; fin_cases i <;> simp
    have hupd12 (t u : ℝ) : Function.update ![rStar + dr, t, Real.pi / 2] 2 u =
        ![rStar + dr, t, u] := by ext i; fin_cases i <;> simp
    have hq1 : (![rStar + dr, Real.pi / 2, Real.pi / 2] : Fin 3 → ℝ) 1 = Real.pi / 2 := rfl
    have hq2 : (![rStar + dr, Real.pi / 2, Real.pi / 2] : Fin 3 → ℝ) 2 = Real.pi / 2 := rfl
    have hupd1' (u : ℝ) : S.cyclicLagrangian2DB.amendedPotential 0
        (Function.update ![rStar + dr, Real.pi / 2, Real.pi / 2] 1 u) =
        S.amendedPotential2DB 0 (rStar + dr) u (Real.pi / 2) := by rw [ham0, hupd1]; rfl
    have hupd2' (u : ℝ) : S.cyclicLagrangian2DB.amendedPotential 0
        (Function.update ![rStar + dr, Real.pi / 2, Real.pi / 2] 2 u) =
        S.amendedPotential2DB 0 (rStar + dr) (Real.pi / 2) u := by rw [ham0, hupd2]; rfl
    have hupd21' (t u : ℝ) : S.cyclicLagrangian2DB.amendedPotential 0
        (Function.update (Function.update ![rStar + dr, Real.pi / 2, Real.pi / 2] 2 t) 1 u) =
        S.amendedPotential2DB 0 (rStar + dr) u t := by rw [ham0, hupd2, hupd21]; rfl
    have hupd2_1 (t : ℝ) : Function.update ![rStar + dr, Real.pi / 2, Real.pi / 2] 2 t 1 =
        Real.pi / 2 := by rw [hupd2]; rfl
    have hupd12' (t u : ℝ) : S.cyclicLagrangian2DB.amendedPotential 0
        (Function.update (Function.update ![rStar + dr, Real.pi / 2, Real.pi / 2] 1 t) 2 u) =
        S.amendedPotential2DB 0 (rStar + dr) t u := by rw [ham0, hupd1, hupd12]; rfl
    have hupd1_2 (t : ℝ) : Function.update ![rStar + dr, Real.pi / 2, Real.pi / 2] 1 t 2 =
        Real.pi / 2 := by rw [hupd1]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [ft₁, smul_zero]; rw [hconst, hfd_eval grad1 hgrad1_cd (![1, 0])]
      have hev : (fun s : ℝ ↦ grad1 (s • ![1, 0], dr)) =ᶠ[𝓝 0] fun s ↦
          deriv (fun u ↦ S.amendedPotential2DB 0 (rStar + dr) u (Real.pi / 2))
            (Real.pi / 2 + s) := by
        filter_upwards [hev1] with s hs
        rw [show s • (![1, 0] : Fin 2 → ℝ) = ![s, 0] by ext i; fin_cases i <;> simp,
          hgrad1_deriv (![s, 0], dr) (hB_Ω₀ ⟨hs, hdr⟩) 0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
      rw [hev.deriv_eq, deriv_comp_const_add (fun u ↦ deriv (fun t ↦
        S.amendedPotential2DB 0 (rStar + dr) t (Real.pi / 2)) u) (Real.pi / 2), add_zero,
        h11_eq, coordHessian_diag_eq_deriv_deriv hVcd 1]
      simp_rw [hupd1', hq1]
    · simp only [ft₂, smul_zero]; rw [hconst, hfd_eval grad1 hgrad1_cd (![0, 1])]
      have hev : (fun s : ℝ ↦ grad1 (s • ![0, 1], dr)) =ᶠ[𝓝 0] fun s ↦
          deriv (fun u ↦ S.amendedPotential2DB 0 (rStar + dr) u (Real.pi / 2 + s))
            (Real.pi / 2) := by
        filter_upwards [hev2] with s hs
        rw [show s • (![0, 1] : Fin 2 → ℝ) = ![0, s] by ext i; fin_cases i <;> simp,
          hgrad1_deriv (![0, s], dr) (hB_Ω₀ ⟨hs, hdr⟩) 0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
      rw [hev.deriv_eq, deriv_comp_const_add (fun t ↦ deriv (fun u ↦
        S.amendedPotential2DB 0 (rStar + dr) u t) (Real.pi / 2)) (Real.pi / 2), add_zero,
        h12_eq, (hSymm.apply 1 2).symm, coordHessian_eq_iterated_partial hVcd 2 1]
      simp_rw [hupd21', hupd2_1, hq2]
    · simp only [gt₁, smul_zero]; rw [hconst, hfd_eval grad2 hgrad2_cd (![1, 0])]
      have hev : (fun s : ℝ ↦ grad2 (s • ![1, 0], dr)) =ᶠ[𝓝 0] fun s ↦
          deriv (fun u ↦ S.amendedPotential2DB 0 (rStar + dr) (Real.pi / 2 + s) u)
            (Real.pi / 2) := by
        filter_upwards [hev1] with s hs
        rw [show s • (![1, 0] : Fin 2 → ℝ) = ![s, 0] by ext i; fin_cases i <;> simp,
          hgrad2_deriv (![s, 0], dr) (hB_Ω₀ ⟨hs, hdr⟩) 0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
      rw [hev.deriv_eq, deriv_comp_const_add (fun t ↦ deriv (fun u ↦
        S.amendedPotential2DB 0 (rStar + dr) t u) (Real.pi / 2)) (Real.pi / 2), add_zero,
        h12_eq, coordHessian_eq_iterated_partial hVcd 1 2]
      simp_rw [hupd12', hupd1_2, hq1]
    · simp only [gt₂, smul_zero]; rw [hconst, hfd_eval grad2 hgrad2_cd (![0, 1])]
      have hev : (fun s : ℝ ↦ grad2 (s • ![0, 1], dr)) =ᶠ[𝓝 0] fun s ↦
          deriv (fun u ↦ S.amendedPotential2DB 0 (rStar + dr) (Real.pi / 2) u)
            (Real.pi / 2 + s) := by
        filter_upwards [hev2] with s hs
        rw [show s • (![0, 1] : Fin 2 → ℝ) = ![0, s] by ext i; fin_cases i <;> simp,
          hgrad2_deriv (![0, s], dr) (hB_Ω₀ ⟨hs, hdr⟩) 0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
      rw [hev.deriv_eq, deriv_comp_const_add (fun u ↦ deriv (fun t ↦
        S.amendedPotential2DB 0 (rStar + dr) (Real.pi / 2) t) u) (Real.pi / 2), add_zero,
        h22_eq, coordHessian_diag_eq_deriv_deriv hVcd 2]
      simp_rw [hupd2', hq2]
  refine ⟨ρ, δ, grad1, grad2, ft₁, ft₂, gt₁, gt₂, hρ, hδ,
    fun z hz dr hdr ↦ hB_Ω₀ (show (z, dr) ∈ B from ⟨hz, hdr⟩),
    fun z hz dr hdr L ↦ hgrad1_deriv (z, dr) (hB_Ω₀ ⟨hz, hdr⟩) L,
    fun z hz dr hdr L ↦ hgrad2_deriv (z, dr) (hB_Ω₀ ⟨hz, hdr⟩) L,
    hft₁_cd, hft₂_cd, hgt₁_cd, hgt₂_cd, hft₁_even, hft₂_even, hgt₁_even, hgt₂_even,
    hgrad_decomp, hzero_entries⟩

/-- **Asymmetric `ℬ_{TP}(r₂)` Pitchfork Branch at `ℓ₁ = 3 / 4`** (Section 5.3.3, lines 1675–1683):
for every pairwise equal-mass two-dumbbell system `S = TwoDumbbells.equalMass M₁ (3 / 4)`
(`0 < M₁ < 1`), instantiating `involutiveOrthMatrix`, `involutiveOrthMatrix_transform_decomp`,
`involutiveOrthMatrix_deriv_three_eq`, `exists_pitchfork_bifurcation_branch`, and
`pitchforkQuadApprox_coeff_and_jet` at `θ* = (π / 2, π / 2)` yields a bifurcation radius
`rStar ∈ (0.36, 0.3601)` and a `C²` asymmetric relative-equilibrium curve
`u₀ ↦ (r u₀, θ₁ u₀, θ₂ u₀)` in `(0, π)²` satisfying `S.cyclicLagrangian2DB.IsRelativeEquilibrium`
with quadratic jet matching `pitchforkQuadApprox (π / 2) (π / 2) rStar P₁₁ P₁₂ l k` and
`θ₁ u₀ ≠ π / 2 ∧ θ₂ u₀ ≠ π / 2` for all `u₀ ∈ U \ {0}` (`0 < deriv (deriv r) 0`, `r > rStar`). -/
theorem exists_equalMass_trapezoid_pitchfork_branch {M₁ : ℝ} (hM₁ : 0 < M₁) (hM₁_lt : M₁ < 1) :
    let S := TwoDumbbells.equalMass M₁ (3 / 4) hM₁ hM₁_lt (by norm_num) (by norm_num)
    ∃ (rStar P₁₁ P₁₂ μ k l : ℝ) (U : Set ℝ) (θ₁ θ₂ r L : ℝ → ℝ),
      rStar ∈ Ioo (36 / 100 : ℝ) (3601 / 10000 : ℝ) ∧
      P₁₁ ^ 2 + P₁₂ ^ 2 = 1 ∧ 0 < P₁₁ ∧ 0 < P₁₂ ∧
      P₁₁ ∈ Icc (152 / 1000 : ℝ) (155 / 1000 : ℝ) ∧
      P₁₂ ∈ Icc (985 / 1000 : ℝ) (991 / 1000 : ℝ) ∧
      μ < 0 ∧ k < 0 ∧ 0 < l ∧
      k ∈ Icc (-78 / 100 : ℝ) (-72 / 100 : ℝ) ∧
      l ∈ Icc (1 / 100 : ℝ) (7 / 100 : ℝ) ∧
      IsOpen U ∧ (0 : ℝ) ∈ U ∧ ContDiffOn ℝ 2 θ₁ U ∧ ContDiffOn ℝ 2 θ₂ U ∧ ContDiffOn ℝ 2 r U ∧
      θ₁ 0 = Real.pi / 2 ∧ θ₂ 0 = Real.pi / 2 ∧ r 0 = rStar ∧
      deriv θ₁ 0 = P₁₁ ∧ deriv θ₂ 0 = P₁₂ ∧ deriv r 0 = 0 ∧
      0 < deriv (deriv r) 0 ∧ deriv (deriv r) 0 = -l / k ∧
      deriv (deriv (fun u₀ ↦ θ₂ u₀ -
        (pitchforkQuadApprox (Real.pi / 2) (Real.pi / 2) rStar P₁₁ P₁₂ l k (θ₁ u₀)).2.1))
        0 = 0 ∧
      deriv (deriv (fun u₀ ↦ r u₀ -
        (pitchforkQuadApprox (Real.pi / 2) (Real.pi / 2) rStar P₁₁ P₁₂ l k (θ₁ u₀)).2.2))
        0 = 0 ∧
      (∀ u₀ ∈ U, 0 < L u₀ ∧ θ₁ u₀ ∈ Ioo 0 Real.pi ∧ θ₂ u₀ ∈ Ioo 0 Real.pi ∧
        (![r u₀, θ₁ u₀, θ₂ u₀] : Fin 3 → ℝ) ∈ S.collisionFreeSet2DB ∧
        S.cyclicLagrangian2DB.IsRelativeEquilibrium S.collisionFreeSet2DB (L u₀)
          ![r u₀, θ₁ u₀, θ₂ u₀] (L u₀ / ((r u₀) ^ 2 + S.moiSum))) ∧
      (∀ u₀ ∈ U, u₀ ≠ 0 → θ₁ u₀ ≠ Real.pi / 2 ∧ θ₂ u₀ ≠ Real.pi / 2) := by
  intro S
  have hS := TwoDumbbells.isPairwiseEqualMass_equalMass hM₁ hM₁_lt
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  have hℓ₁ : S.ℓ₁ = 3 / 4 := rfl
  have hℓ₂ : S.ℓ₂ = 1 / 4 := by rw [TwoDumbbells.equalMass_ℓ₂]; norm_num
  obtain ⟨rStar, hrStar_Ioo, hrStar_det⟩ := exists_trap_bifRadius_det_zero
  have hr_pos : 0 < rStar := by linarith [hrStar_Ioo.1]
  have hr_iv : rStar ∈ Icc (36 / 100) (3601 / 10000) := ⟨hrStar_Ioo.1.le, hrStar_Ioo.2.le⟩
  let a := trapH11 rStar; let b := trapH22 rStar; let c := trapH12 rStar
  let R := Real.sqrt (a ^ 2 + c ^ 2); let P₁₁ := c / R; let P₁₂ := -a / R
  obtain ⟨ha_iv, hb_iv, hc_iv, hR_iv, hp1_iv, hp2_iv⟩ := trap_eigen_bounds rStar hr_iv
  have hR_pos : 0 < R := by linarith [hR_iv.1]
  have hP_unit : P₁₁ ^ 2 + P₁₂ ^ 2 = 1 := by
    dsimp [P₁₁, P₁₂, R]; rw [div_pow, div_pow, Real.sq_sqrt (by positivity), neg_sq]
    rw [← add_div, add_comm (c ^ 2) (a ^ 2), div_self (by nlinarith [hc_iv.1] : a ^ 2 + c ^ 2 ≠ 0)]
  have hP₁₁_pos : 0 < P₁₁ := by linarith [hp1_iv.1]
  have hP₁₂_pos : 0 < P₁₂ := by linarith [hp2_iv.1]
  let P := involutiveOrthMatrix P₁₁ P₁₂
  have hP_mul : P * P = 1 := involutiveOrthMatrix_mul_self hP_unit
  let μ := a + b
  have hμ_neg : μ < 0 := by dsimp [μ]; linarith [ha_iv.2, hb_iv.2]
  obtain ⟨ρ, δ, grad1, grad2, ft₁, ft₂, gt₁, gt₂, hρ, hδ, hB_cf, hgrad1_deriv, hgrad2_deriv,
    hft₁_cd, hft₂_cd, hgt₁_cd, hgt₂_cd, hft₁_even, hft₂_even, hgt₁_even, hgt₂_even,
    hgrad_decomp, hzero_entries⟩ := trap_hadamard_factorization hS hℓ₁ hℓ₂ hr_pos
  let B : Set ((Fin 2 → ℝ) × ℝ) := Metric.ball (0 : Fin 2 → ℝ) ρ ×ˢ Metric.ball (0 : ℝ) δ
  have hB_open : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  let f₁ : (Fin 2 → ℝ) → ℝ → ℝ := fun u dr ↦ let z := P *ᵥ u
    P₁₁ * (P₁₁ * ft₁ z dr + P₁₂ * ft₂ z dr) + P₁₂ * (P₁₁ * gt₁ z dr + P₁₂ * gt₂ z dr)
  let f₂ : (Fin 2 → ℝ) → ℝ → ℝ := fun u dr ↦ let z := P *ᵥ u
    P₁₁ * (P₁₂ * ft₁ z dr - P₁₁ * ft₂ z dr) + P₁₂ * (P₁₂ * gt₁ z dr - P₁₁ * gt₂ z dr)
  let g₁ : (Fin 2 → ℝ) → ℝ → ℝ := fun u dr ↦ let z := P *ᵥ u
    P₁₂ * (P₁₁ * ft₁ z dr + P₁₂ * ft₂ z dr) - P₁₁ * (P₁₁ * gt₁ z dr + P₁₂ * gt₂ z dr)
  let g₂ : (Fin 2 → ℝ) → ℝ → ℝ := fun u dr ↦ let z := P *ᵥ u
    P₁₂ * (P₁₂ * ft₁ z dr - P₁₁ * ft₂ z dr) - P₁₁ * (P₁₂ * gt₁ z dr - P₁₁ * gt₂ z dr)
  let Ω : Set ((Fin 2 → ℝ) × ℝ) := (fun q : (Fin 2 → ℝ) × ℝ ↦ (P *ᵥ q.1, q.2)) ⁻¹' B
  have hP_cont : Continuous (fun q : (Fin 2 → ℝ) × ℝ ↦ (P *ᵥ q.1, q.2)) :=
    (P.mulVecLin.toContinuousLinearMap.continuous.comp continuous_fst).prodMk continuous_snd
  have hP_cd : ContDiff ℝ 3 (fun q : (Fin 2 → ℝ) × ℝ ↦ (P *ᵥ q.1, q.2)) :=
    ((P.mulVecLin.toContinuousLinearMap.contDiff : ContDiff ℝ 3 _).comp contDiff_fst).prodMk
      contDiff_snd
  have hΩ : IsOpen Ω := hB_open.preimage hP_cont
  have h0Ω : ((0 : Fin 2 → ℝ), (0 : ℝ)) ∈ Ω := by
    change (P *ᵥ 0, 0) ∈ B; simpa [Matrix.mulVec_zero] using ⟨Metric.mem_ball_self hρ,
      Metric.mem_ball_self hδ⟩
  have hft₁_u : ContDiffOn ℝ 3 (fun q : (Fin 2 → ℝ) × ℝ ↦ ft₁ (P *ᵥ q.1) q.2) Ω :=
    hft₁_cd.comp hP_cd.contDiffOn fun _ h ↦ h
  have hft₂_u : ContDiffOn ℝ 3 (fun q : (Fin 2 → ℝ) × ℝ ↦ ft₂ (P *ᵥ q.1) q.2) Ω :=
    hft₂_cd.comp hP_cd.contDiffOn fun _ h ↦ h
  have hgt₁_u : ContDiffOn ℝ 3 (fun q : (Fin 2 → ℝ) × ℝ ↦ gt₁ (P *ᵥ q.1) q.2) Ω :=
    hgt₁_cd.comp hP_cd.contDiffOn fun _ h ↦ h
  have hgt₂_u : ContDiffOn ℝ 3 (fun q : (Fin 2 → ℝ) × ℝ ↦ gt₂ (P *ᵥ q.1) q.2) Ω :=
    hgt₂_cd.comp hP_cd.contDiffOn fun _ h ↦ h
  have hf₁_cd3 : ContDiffOn ℝ 3 (fun q : (Fin 2 → ℝ) × ℝ ↦ f₁ q.1 q.2) Ω :=
    (contDiffOn_const.mul ((contDiffOn_const.mul hft₁_u).add
      (contDiffOn_const.mul hft₂_u))).add (contDiffOn_const.mul ((contDiffOn_const.mul hgt₁_u).add
        (contDiffOn_const.mul hgt₂_u)))
  have hf₂_cd : ContDiffOn ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ f₂ q.1 q.2) Ω :=
    ((contDiffOn_const.mul ((contDiffOn_const.mul hft₁_u).sub
      (contDiffOn_const.mul hft₂_u))).add (contDiffOn_const.mul ((contDiffOn_const.mul hgt₁_u).sub
        (contDiffOn_const.mul hgt₂_u)))).of_le (by norm_num)
  have hg₁_cd : ContDiffOn ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ g₁ q.1 q.2) Ω :=
    ((contDiffOn_const.mul ((contDiffOn_const.mul hft₁_u).add
      (contDiffOn_const.mul hft₂_u))).sub (contDiffOn_const.mul ((contDiffOn_const.mul hgt₁_u).add
        (contDiffOn_const.mul hgt₂_u)))).of_le (by norm_num)
  have hg₂_cd : ContDiffOn ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ g₂ q.1 q.2) Ω :=
    ((contDiffOn_const.mul ((contDiffOn_const.mul hft₁_u).sub
      (contDiffOn_const.mul hft₂_u))).sub (contDiffOn_const.mul ((contDiffOn_const.mul hgt₁_u).sub
        (contDiffOn_const.mul hgt₂_u)))).of_le (by norm_num)
  have hf₁_even : ∀ u, f₁ (-u) 0 = f₁ u 0 := fun u ↦ by
    simp only [f₁, Matrix.mulVec_neg, hft₁_even, hft₂_even, hgt₁_even, hgt₂_even]
  have hg₁_even : ∀ u, g₁ (-u) 0 = g₁ u 0 := fun u ↦ by
    simp only [g₁, Matrix.mulVec_neg, hft₁_even, hft₂_even, hgt₁_even, hgt₂_even]
  have habc_eq : a * b = c ^ 2 := by
    have : a * b - c ^ 2 = 0 := hrStar_det
    linarith
  have h00_vals : f₁ 0 0 = 0 ∧ f₂ 0 0 = 0 ∧ g₁ 0 0 = 0 ∧ g₂ 0 0 = μ := by
    obtain ⟨e1, e2, e3, e4⟩ := hzero_entries 0 (Metric.mem_ball_self hδ)
    simp only [f₁, f₂, g₁, g₂, Matrix.mulVec_zero, e1, e2, e3, e4, add_zero]
    have habc' : trapH11 rStar * trapH22 rStar = trapH12 rStar ^ 2 := habc_eq
    dsimp [μ, P₁₁, P₁₂, a, b, c]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hR_pos.ne']
    · linear_combination trapH11 rStar * habc'
    · linear_combination trapH12 rStar * habc'
    · linear_combination trapH12 rStar * habc'
    · have hR2 : R ^ 2 = trapH11 rStar ^ 2 + trapH12 rStar ^ 2 := Real.sq_sqrt (by positivity)
      rw [hR2]; linear_combination (-trapH11 rStar) * habc'
  obtain ⟨hd11, hd22, hd12⟩ := hasDerivAt_trapH rStar hr_pos
  let k : ℝ := deriv (f₁ 0) 0
  have hk_eq : k = P₁₁ ^ 2 * (-(9 / 128) * rStar * (1 / trapezoidDistSame (3 / 4) rStar ^ 5 -
      1 / trapezoidDistOpp rStar ^ 5) - (27 / 64) * rStar *
        (1 / trapezoidDistSame (3 / 4) rStar ^ 5 + 1 / trapezoidDistOpp rStar ^ 5) +
      (135 / 128) * rStar ^ 3 * (1 / trapezoidDistSame (3 / 4) rStar ^ 7 +
        1 / trapezoidDistOpp rStar ^ 7)) + 2 * P₁₁ * P₁₂ * ((9 / 128) * rStar *
        (1 / trapezoidDistSame (3 / 4) rStar ^ 5 - 1 / trapezoidDistOpp rStar ^ 5) +
        (9 / 64) * rStar * (1 / trapezoidDistSame (3 / 4) rStar ^ 5 -
          1 / trapezoidDistOpp rStar ^ 5) - (45 / 128) * rStar ^ 3 *
        (1 / trapezoidDistSame (3 / 4) rStar ^ 7 - 1 / trapezoidDistOpp rStar ^ 7)) +
      P₁₂ ^ 2 * (-(9 / 128) * rStar * (1 / trapezoidDistSame (3 / 4) rStar ^ 5 -
        1 / trapezoidDistOpp rStar ^ 5) - (3 / 64) * rStar *
        (1 / trapezoidDistSame (3 / 4) rStar ^ 5 + 1 / trapezoidDistOpp rStar ^ 5) +
        (15 / 128) * rStar ^ 3 * (1 / trapezoidDistSame (3 / 4) rStar ^ 7 +
          1 / trapezoidDistOpp rStar ^ 7)) := by
    have hev : f₁ 0 =ᶠ[𝓝 0] fun dr ↦ P₁₁ ^ 2 * trapH11 (rStar + dr) +
        2 * P₁₁ * P₁₂ * trapH12 (rStar + dr) + P₁₂ ^ 2 * trapH22 (rStar + dr) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with dr hdr
      obtain ⟨e1, e2, e3, e4⟩ := hzero_entries dr hdr
      simp only [f₁, Matrix.mulVec_zero, e1, e2, e3, e4]; ring
    rw [show k = deriv (f₁ 0) 0 from rfl, hev.deriv_eq]
    have hrz : rStar = rStar + (0 : ℝ) := (add_zero rStar).symm
    have hs1 := (hrz ▸ hd11).comp 0 ((hasDerivAt_id' 0).const_add rStar)
    have hs2 := (hrz ▸ hd22).comp 0 ((hasDerivAt_id' 0).const_add rStar)
    have hs12 := (hrz ▸ hd12).comp 0 ((hasDerivAt_id' 0).const_add rStar)
    exact ((((hs1.const_mul (P₁₁ ^ 2)).fun_add (hs12.const_mul (2 * P₁₁ * P₁₂))).fun_add
      (hs2.const_mul (P₁₂ ^ 2))).congr_deriv (by simp)).deriv
  have hk_iv : k ∈ Icc (-78 / 100) (-72 / 100) := by
    rw [hk_eq]; exact trap_k_bounds rStar P₁₁ P₁₂ hr_iv hp1_iv hp2_iv
  have hk_neg : k < 0 := by linarith [hk_iv.2]
  let l : ℝ := deriv (deriv (fun s ↦ f₁ ![s, 0] 0)) 0
  have hl_iv : l ∈ Icc (1 / 100) (7 / 100) := by
    have hcd3 : ContDiffAt ℝ 3 (fun u₀ ↦
        let z := involutiveOrthMatrix P₁₁ P₁₂ *ᵥ ![u₀, 0]
        P₁₁ * (P₁₁ * ft₁ z 0 + P₁₂ * ft₂ z 0) +
          P₁₂ * (P₁₁ * gt₁ z 0 + P₁₂ * gt₂ z 0)) 0 := by
      have hm : ContDiffAt ℝ 3 (fun u₀ : ℝ ↦ ((![u₀, 0] : Fin 2 → ℝ), (0 : ℝ))) 0 :=
        (contDiffAt_pi.mpr fun i ↦ by fin_cases i <;> [exact contDiffAt_id;
          exact contDiffAt_const]).prodMk contDiffAt_const
      have h0_eq : ((0 : Fin 2 → ℝ), (0 : ℝ)) = ((![0, 0] : Fin 2 → ℝ), (0 : ℝ)) := by
        ext i <;> [fin_cases i <;> rfl; rfl]
      have hcd_comp := ContDiffAt.comp (0 : ℝ)
        (h0_eq ▸ (hf₁_cd3.contDiffAt (hΩ.mem_nhds h0Ω))) hm
      dsimp only [Function.comp_def] at hcd_comp
      exact hcd_comp
    have heq_3l := (involutiveOrthMatrix_deriv_three_eq P₁₁ P₁₂ hcd3).symm
    have hinv_eq : (fun u₀ : ℝ ↦
        let z := P *ᵥ ![u₀, 0]
        (P *ᵥ ![z 0 * ft₁ z 0 + z 1 * ft₂ z 0, z 0 * gt₁ z 0 + z 1 * gt₂ z 0]) 0) =ᶠ[𝓝 0]
        fun s ↦ P₁₁ * (S.x₁₁ * S.x₁₂ * S.ℓ₁ * (S.x₂₁ * (S.x₂₂ * S.ℓ₂ *
          Real.sin ((Real.pi / 2 + P₁₁ * s) - (Real.pi / 2 + P₁₂ * s)) -
          rStar * Real.sin (Real.pi / 2 + P₁₁ * s)) *
        (1 / (S.dist2DB 0 0 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3 -
         1 / (S.dist2DB 1 0 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3) +
        S.x₂₂ * (S.x₂₁ * S.ℓ₂ *
          Real.sin ((Real.pi / 2 + P₁₁ * s) - (Real.pi / 2 + P₁₂ * s)) +
          rStar * Real.sin (Real.pi / 2 + P₁₁ * s)) *
        (1 / (S.dist2DB 1 1 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3 -
         1 / (S.dist2DB 0 1 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3))) +
      P₁₂ * (S.x₂₁ * S.x₂₂ * S.ℓ₂ * (S.x₁₁ * (S.x₁₂ * S.ℓ₁ *
          Real.sin ((Real.pi / 2 + P₁₁ * s) - (Real.pi / 2 + P₁₂ * s)) -
          rStar * Real.sin (Real.pi / 2 + P₁₂ * s)) *
        (1 / (S.dist2DB 0 1 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3 -
         1 / (S.dist2DB 0 0 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3) +
        S.x₁₂ * (S.x₁₁ * S.ℓ₁ *
          Real.sin ((Real.pi / 2 + P₁₁ * s) - (Real.pi / 2 + P₁₂ * s)) +
          rStar * Real.sin (Real.pi / 2 + P₁₂ * s)) *
        (1 / (S.dist2DB 1 0 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3 -
         1 / (S.dist2DB 1 1 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3))) := by
      have hcont_s : ContinuousAt (fun s : ℝ ↦ (P *ᵥ ![s, 0], (0 : ℝ))) 0 := by fun_prop
      have h0B' : (P *ᵥ ![0, 0], (0 : ℝ)) ∈ B := by
        simpa [show (![0, 0] : Fin 2 → ℝ) = 0 by ext i; fin_cases i <;> rfl,
          Matrix.mulVec_zero] using show ((0 : Fin 2 → ℝ), (0 : ℝ)) ∈ B from
            ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hδ⟩
      filter_upwards [hcont_s.eventually (hB_open.mem_nhds h0B')] with s hs
      have hsB : P *ᵥ ![s, 0] ∈ Metric.ball (0 : Fin 2 → ℝ) ρ := hs.1
      have hd_pos_s := (hB_cf (P *ᵥ ![s, 0]) hsB 0 (Metric.mem_ball_self hδ)).2
      obtain ⟨hd1, hd2⟩ := hgrad_decomp (P *ᵥ ![s, 0]) hsB 0 (Metric.mem_ball_self hδ)
      have hPz : P *ᵥ ![s, 0] = ![P₁₁ * s, P₁₂ * s] := by
        ext i; fin_cases i
        · change (P *ᵥ ![s, 0]) 0 = P₁₁ * s
          simp only [P, involutiveOrthMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
        · change (P *ᵥ ![s, 0]) 1 = P₁₂ * s
          simp only [P, involutiveOrthMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      dsimp only
      rw [← hd1, ← hd2, hgrad1_deriv (P *ᵥ ![s, 0]) hsB 0 (Metric.mem_ball_self hδ) 0,
        hgrad2_deriv (P *ᵥ ![s, 0]) hsB 0 (Metric.mem_ball_self hδ) 0, hPz,
        (S.hasDerivAt_amendedPotential2DB_θ₁ 0 (by simpa [hPz] using hd_pos_s)).deriv,
        (S.hasDerivAt_amendedPotential2DB_θ₂ 0 (by simpa [hPz] using hd_pos_s)).deriv]
      simp only [P, involutiveOrthMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    have h3j := trap_l_jet hS hℓ₁ hr_pos (P₁₁ := P₁₁) (P₁₂ := P₁₂)
    have hcomb := (heq_3l.trans hinv_eq.deriv.deriv.deriv_eq).trans h3j
    have hF3 := trap_F3_bounds rStar P₁₁ P₁₂ hr_iv hp1_iv hp2_iv
    dsimp only at hcomb hF3
    rw [← hcomb] at hF3
    have h3l : 3 * l ∈ Icc (3 / 100 : ℝ) (21 / 100 : ℝ) := hF3
    exact ⟨by linarith [h3l.1], by linarith [h3l.2]⟩
  have hl_pos : 0 < l := by linarith [hl_iv.1]
  obtain ⟨U₀, γ, β, hU₀, h0U₀, hγ_cd, hβ_cd, hα_cd, hmem_U₀, _, h_sys, _, hγ0, hα0, hβ0,
    hdγ0, hdα0, hdβ0, hddα0, hddβ0, _⟩ :=
    exists_pitchfork_bifurcation_branch hΩ h0Ω (hf₁_cd3.of_le (by norm_num)) hf₂_cd hg₁_cd hg₂_cd
      hf₁_even hg₁_even h00_vals.1 h00_vals.2.1 h00_vals.2.2.1 h00_vals.2.2.2 hμ_neg.ne
      rfl hk_neg.ne rfl hl_pos.ne'
  let α : ℝ → ℝ := fun u₀ ↦ u₀ * γ u₀
  let θ₁ : ℝ → ℝ := fun u₀ ↦ Real.pi / 2 + P₁₁ * u₀ + P₁₂ * α u₀
  let θ₂ : ℝ → ℝ := fun u₀ ↦ Real.pi / 2 + P₁₂ * u₀ - P₁₁ * α u₀
  let r : ℝ → ℝ := fun u₀ ↦ rStar + β u₀
  let L : ℝ → ℝ := fun u₀ ↦ Real.sqrt (S.angMomSq2DB (r u₀) (θ₁ u₀) (θ₂ u₀))
  obtain ⟨_, _, hdθ₁0, hdθ₂0, hdr0, hjθ₂, hjr⟩ := pitchforkQuadApprox_coeff_and_jet hP_unit
    hP₁₁_pos.ne' (Real.pi / 2) (Real.pi / 2) rStar l k hk_neg.ne
    (hα_cd.contDiffAt (hU₀.mem_nhds h0U₀)) (hβ_cd.contDiffAt (hU₀.mem_nhds h0U₀))
    hα0 hβ0 hdα0 hdβ0 hddα0 hddβ0
  have hθ₁_cd : ContDiffOn ℝ 2 θ₁ U₀ :=
    (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).add
      (contDiffOn_const.mul hα_cd)
  have hθ₂_cd : ContDiffOn ℝ 2 θ₂ U₀ :=
    (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).sub
      (contDiffOn_const.mul hα_cd)
  have hr_cd : ContDiffOn ℝ 2 r U₀ := contDiffOn_const.add hβ_cd
  have hL0_pos : 0 < S.angMomSq2DB rStar (Real.pi / 2) (Real.pi / 2) := by
    rw [hS.angMomSq2DB_trapezoid_eq hr_pos.ne', TwoDumbbells.trapezoidAngMomSq_def]
    have hI := S.rotInertia_pos rStar
    have hds := trapezoidDistSame_pos_of_pos (ℓ₁ := S.ℓ₁) hr_pos
    have hdo := trapezoidDistOpp_pos rStar
    positivity
  have hang_cont : ContinuousAt (fun u₀ ↦ S.angMomSq2DB (r u₀) (θ₁ u₀) (θ₂ u₀)) 0 := by
    have hr0_cont : ContinuousAt r 0 := (hr_cd.contDiffAt (hU₀.mem_nhds h0U₀)).continuousAt
    have ht1_cont : ContinuousAt θ₁ 0 := (hθ₁_cd.contDiffAt (hU₀.mem_nhds h0U₀)).continuousAt
    have ht2_cont : ContinuousAt θ₂ 0 := (hθ₂_cd.contDiffAt (hU₀.mem_nhds h0U₀)).continuousAt
    have h0_cf := hS.trapezoid_mem_collisionFreeSet2DB hr_pos
    have h0_d : ∀ u v : Fin 2, S.dist2DB u v (r 0) (θ₁ 0) (θ₂ 0) ≠ 0 := fun u v ↦ by
      simpa [r, θ₁, θ₂, α, hβ0] using (h0_cf.2 u v).ne'
    have hr0_ne : r 0 ≠ 0 := by simpa [r, hβ0] using hr_pos.ne'
    have hd_cont (u v : Fin 2) : ContinuousAt
        (fun u₀ ↦ S.dist2DB u v (r u₀) (θ₁ u₀) (θ₂ u₀)) 0 := by
      simp only [TwoDumbbells.dist2DB_def, TwoDumbbells.distSq2DB_def]
      exact (ContinuousAt.sqrt ((((hr0_cont.pow 2).sub
        ((continuousAt_const.mul hr0_cont).mul
          (Real.continuous_cos.continuousAt.comp ht1_cont))).add
        ((continuousAt_const.mul hr0_cont).mul
          (Real.continuous_cos.continuousAt.comp ht2_cont))).sub
        (continuousAt_const.mul (Real.continuous_cos.continuousAt.comp (ht1_cont.sub ht2_cont)))
          |>.add continuousAt_const |>.add continuousAt_const))
    have hterm (u v : Fin 2) : ContinuousAt (fun u₀ ↦ S.massRatio₁ u * S.massRatio₂ v *
        (r u₀ - S.rodOffset₁ u * Real.cos (θ₁ u₀) + S.rodOffset₂ v * Real.cos (θ₂ u₀)) /
          (S.dist2DB u v (r u₀) (θ₁ u₀) (θ₂ u₀)) ^ 3) 0 :=
      ((continuousAt_const.mul ((hr0_cont.sub
        (continuousAt_const.mul (Real.continuous_cos.continuousAt.comp ht1_cont))).add
        (continuousAt_const.mul (Real.continuous_cos.continuousAt.comp ht2_cont)))).div
        ((hd_cont u v).pow 3) (pow_ne_zero 3 (h0_d u v)))
    simp only [TwoDumbbells.angMomSq2DB_def, Fin.sum_univ_two]
    exact ((((hr0_cont.pow 2).add continuousAt_const).pow 2).div hr0_cont hr0_ne).mul
      (((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1)))
  have hU_ev : ∀ᶠ u₀ in 𝓝 (0 : ℝ), 0 < S.angMomSq2DB (r u₀) (θ₁ u₀) (θ₂ u₀) ∧
      θ₁ u₀ ∈ Ioo 0 Real.pi ∧ θ₂ u₀ ∈ Ioo 0 Real.pi ∧
      P₁₁ + P₁₂ * γ u₀ ≠ 0 ∧ P₁₂ - P₁₁ * γ u₀ ≠ 0 := by
    have hγ_c : ContinuousAt γ 0 := (hγ_cd.contDiffAt (hU₀.mem_nhds h0U₀)).continuousAt
    have ht1_c : ContinuousAt θ₁ 0 := (hθ₁_cd.contDiffAt (hU₀.mem_nhds h0U₀)).continuousAt
    have ht2_c : ContinuousAt θ₂ 0 := (hθ₂_cd.contDiffAt (hU₀.mem_nhds h0U₀)).continuousAt
    have hθ1_0 : θ₁ 0 ∈ Ioo 0 Real.pi := by
      simp only [θ₁, α, zero_mul, mul_zero, add_zero, mem_Ioo]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hθ2_0 : θ₂ 0 ∈ Ioo 0 Real.pi := by
      simp only [θ₂, α, zero_mul, mul_zero, add_zero, sub_zero, mem_Ioo]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h11_0 : P₁₁ + P₁₂ * γ 0 ≠ 0 := by rw [hγ0, mul_zero, add_zero]; exact hP₁₁_pos.ne'
    have h12_0 : P₁₂ - P₁₁ * γ 0 ≠ 0 := by rw [hγ0, mul_zero, sub_zero]; exact hP₁₂_pos.ne'
    exact (hang_cont.eventually (Ioi_mem_nhds
        (by simpa [r, θ₁, θ₂, α, hβ0] using hL0_pos))).and
      ((ht1_c.eventually (Ioo_mem_nhds hθ1_0.1 hθ1_0.2)).and
        ((ht2_c.eventually (Ioo_mem_nhds hθ2_0.1 hθ2_0.2)).and
          (((continuousAt_const.add (continuousAt_const.mul hγ_c)).eventually_ne h11_0).and
            ((continuousAt_const.sub (continuousAt_const.mul hγ_c)).eventually_ne h12_0))))
  obtain ⟨U₁, hU₁_sub, hU₁_open, h0U₁⟩ := mem_nhds_iff.mp hU_ev
  let U := U₀ ∩ U₁
  have hU : IsOpen U := hU₀.inter hU₁_open
  have h0U : (0 : ℝ) ∈ U := ⟨h0U₀, h0U₁⟩
  have hddr0 : deriv (deriv r) 0 = -l / k := by
    have hev : deriv r =ᶠ[𝓝 0] deriv β := by
      filter_upwards [(hβ_cd.contDiffAt (hU₀.mem_nhds h0U₀)).eventually (by norm_num)] with u₀ hbu
      exact (((hasDerivAt_const u₀ rStar).fun_add
        (hbu.differentiableAt (by norm_num)).hasDerivAt).congr_deriv (zero_add _)).deriv
    rw [show deriv (deriv r) 0 = deriv (deriv β) 0 from by rw [hev.deriv_eq], hddβ0]
  have hddr0_pos : 0 < deriv (deriv r) 0 := by
    rw [hddr0, neg_div, neg_pos]; exact div_neg_of_pos_of_neg hl_pos hk_neg
  refine ⟨rStar, P₁₁, P₁₂, μ, k, l, U, θ₁, θ₂, r, L, hrStar_Ioo, hP_unit, hP₁₁_pos, hP₁₂_pos,
    ⟨by linarith [hp1_iv.1], by linarith [hp1_iv.2]⟩,
    ⟨by linarith [hp2_iv.1], by linarith [hp2_iv.2]⟩, hμ_neg, hk_neg, hl_pos,
    ⟨by linarith [hk_iv.1], by linarith [hk_iv.2]⟩, ⟨by linarith [hl_iv.1], by linarith [hl_iv.2]⟩,
    hU, h0U, hθ₁_cd.mono inter_subset_left, hθ₂_cd.mono inter_subset_left,
    hr_cd.mono inter_subset_left, by simp only [θ₁, α, zero_mul, mul_zero, add_zero],
    by simp only [θ₂, α, zero_mul, mul_zero, add_zero, sub_zero],
    by simp only [r, hβ0, add_zero],
    hdθ₁0, hdθ₂0, hdr0, hddr0_pos, hddr0, hjθ₂, hjr, fun u₀ hu₀ ↦ ?_, fun u₀ hu₀ hne ↦ ?_⟩
  · obtain ⟨hLsq_pos, hθ1_ioo, hθ2_ioo, _, _⟩ := hU₁_sub hu₀.2
    have hP_z : (P *ᵥ ![u₀, α u₀], β u₀) ∈ B := hmem_U₀ u₀ hu₀.1
    have hmem_cf₀ := hB_cf (P *ᵥ ![u₀, α u₀]) hP_z.1 (β u₀) hP_z.2
    have hP_shift : rStar + β u₀ = r u₀ ∧ Real.pi / 2 + (P *ᵥ ![u₀, α u₀]) 0 = θ₁ u₀ ∧
        Real.pi / 2 + (P *ᵥ ![u₀, α u₀]) 1 = θ₂ u₀ := by
      refine ⟨rfl, ?_, ?_⟩ <;> simp only [θ₁, θ₂, P, involutiveOrthMatrix_def, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
    have hmem_cf : (![r u₀, θ₁ u₀, θ₂ u₀] : Fin 3 → ℝ) ∈ S.collisionFreeSet2DB := by
      simpa only [hP_shift.1, hP_shift.2.1, hP_shift.2.2] using hmem_cf₀
    have hL_pos : 0 < L u₀ := Real.sqrt_pos.mpr hLsq_pos
    have hL_sq : (L u₀) ^ 2 = S.angMomSq2DB (r u₀) (θ₁ u₀) (θ₂ u₀) :=
      Real.sq_sqrt hLsq_pos.le
    obtain ⟨hs0, hs1⟩ := h_sys u₀ hu₀.1
    obtain ⟨hd1, hd2⟩ := hgrad_decomp (P *ᵥ ![u₀, α u₀]) hP_z.1 (β u₀) hP_z.2
    have hPv : P *ᵥ ![grad1 (P *ᵥ ![u₀, α u₀], β u₀), grad2 (P *ᵥ ![u₀, α u₀], β u₀)] = 0 := by
      ext i; fin_cases i
      · dsimp; have h0 := (involutiveOrthMatrix_transform_decomp P₁₁ P₁₂ ft₁ ft₂ gt₁ gt₂
          ![u₀, α u₀] (β u₀)).2
        rw [hd1, hd2, h0]; exact hs0
      · dsimp; have h1 : (P *ᵥ ![(P *ᵥ ![u₀, α u₀]) 0 * ft₁ (P *ᵥ ![u₀, α u₀]) (β u₀) +
            (P *ᵥ ![u₀, α u₀]) 1 * ft₂ (P *ᵥ ![u₀, α u₀]) (β u₀),
            (P *ᵥ ![u₀, α u₀]) 0 * gt₁ (P *ᵥ ![u₀, α u₀]) (β u₀) +
            (P *ᵥ ![u₀, α u₀]) 1 * gt₂ (P *ᵥ ![u₀, α u₀]) (β u₀)]) 1 =
            u₀ * g₁ ![u₀, α u₀] (β u₀) + α u₀ * g₂ ![u₀, α u₀] (β u₀) := by
          simp only [P, involutiveOrthMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, g₁, g₂]; ring
        rw [hd1, hd2, h1]; exact hs1
    have hgrads0 := congr_arg (P *ᵥ ·) hPv
    rw [Matrix.mulVec_mulVec, hP_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hgrads0
    have hg1_0 : grad1 (P *ᵥ ![u₀, α u₀], β u₀) = 0 := congr_fun hgrads0 0
    have hg2_0 : grad2 (P *ᵥ ![u₀, α u₀], β u₀) = 0 := congr_fun hgrads0 1
    have hd1_re : deriv (fun θ₁' ↦ S.amendedPotential2DB (L u₀) (r u₀) θ₁' (θ₂ u₀))
        (θ₁ u₀) = 0 := by
      rw [← hP_shift.1, ← hP_shift.2.1, ← hP_shift.2.2,
        ← hgrad1_deriv (P *ᵥ ![u₀, α u₀]) hP_z.1 (β u₀) hP_z.2 (L u₀), hg1_0]
    have hd2_re : deriv (fun θ₂' ↦ S.amendedPotential2DB (L u₀) (r u₀) (θ₁ u₀) θ₂')
        (θ₂ u₀) = 0 := by
      rw [← hP_shift.1, ← hP_shift.2.1, ← hP_shift.2.2,
        ← hgrad2_deriv (P *ᵥ ![u₀, α u₀]) hP_z.1 (β u₀) hP_z.2 (L u₀), hg2_0]
    exact ⟨hL_pos, hθ1_ioo, hθ2_ioo, hmem_cf,
      (S.isRelativeEquilibrium_iff_angMomSq (L u₀) hmem_cf).mpr ⟨rfl, hL_sq, hd1_re, hd2_re⟩⟩
  · obtain ⟨_, _, _, hc1, hc2⟩ := hU₁_sub hu₀.2
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have hsub : u₀ * (P₁₁ + P₁₂ * γ u₀) = 0 := by dsimp [θ₁, α] at h1; linarith
      exact (mul_eq_zero.mp hsub).elim hne hc1
    · have hsub : u₀ * (P₁₂ - P₁₁ * γ u₀) = 0 := by dsimp [θ₂, α] at h2; linarith
      exact (mul_eq_zero.mp hsub).elim hne hc2

/-- **Erratum 9 Counterexample (`ℬ_{TP}(r₂)` Pitchfork Signs, Section 5.3.3, line 1677)**:
the printed `G(θ₁)` curve at `ℓ₁ = 3 / 4` gives negative slope `-6.44012` and downward radial
curvature `-0.0253042(42.4752)`, whereas the true `C²` asymmetric `ℬ_{TP}(r₂)` pitchfork branch
`(θ₁, θ₂, r, L)` through `(rStar, π / 2, π / 2)` with unit null eigenvector `(P₁₁, P₁₂)` and
derivatives `(k, l)` has positive slope `P₁₂ / P₁₁ ∈ (6.3, 6.6)` and upward radial curvature
`-(l / (2 * k)) * (P₁₁ + P₁₂ ^ 2 / P₁₁) ^ 2 > 0`, with `rStar < r u₀` (matching
`r = 0.362 > 0.360032` at line 1436) and `0 < (θ₁ u₀ - π / 2) * (θ₂ u₀ - π / 2)` near `0`. -/
theorem trapezoid_pitchfork_paper_signs_counterexample :
    let S := TwoDumbbells.equalMass (1 / 2) (3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ∃ (rStar P₁₁ P₁₂ μ k l : ℝ) (U : Set ℝ) (θ₁ θ₂ r L : ℝ → ℝ),
      rStar ∈ Ioo (36 / 100 : ℝ) (3601 / 10000 : ℝ) ∧
      P₁₁ ^ 2 + P₁₂ ^ 2 = 1 ∧ 0 < P₁₁ ∧ 0 < P₁₂ ∧
      P₁₁ ∈ Icc (152 / 1000 : ℝ) (155 / 1000 : ℝ) ∧
      P₁₂ ∈ Icc (985 / 1000 : ℝ) (991 / 1000 : ℝ) ∧
      μ < 0 ∧ k < 0 ∧ 0 < l ∧
      k ∈ Icc (-78 / 100 : ℝ) (-72 / 100 : ℝ) ∧
      l ∈ Icc (1 / 100 : ℝ) (7 / 100 : ℝ) ∧
      IsOpen U ∧ (0 : ℝ) ∈ U ∧ ContDiffOn ℝ 2 θ₁ U ∧ ContDiffOn ℝ 2 θ₂ U ∧ ContDiffOn ℝ 2 r U ∧
      θ₁ 0 = Real.pi / 2 ∧ θ₂ 0 = Real.pi / 2 ∧ r 0 = rStar ∧
      deriv θ₁ 0 = P₁₁ ∧ deriv θ₂ 0 = P₁₂ ∧ deriv r 0 = 0 ∧
      0 < deriv (deriv r) 0 ∧ deriv (deriv r) 0 = -l / k ∧
      deriv (deriv (fun u₀ ↦ θ₂ u₀ -
        (pitchforkQuadApprox (Real.pi / 2) (Real.pi / 2) rStar P₁₁ P₁₂ l k (θ₁ u₀)).2.1))
        0 = 0 ∧
      deriv (deriv (fun u₀ ↦ r u₀ -
        (pitchforkQuadApprox (Real.pi / 2) (Real.pi / 2) rStar P₁₁ P₁₂ l k (θ₁ u₀)).2.2))
        0 = 0 ∧
      (∀ u₀ ∈ U, 0 < L u₀ ∧ θ₁ u₀ ∈ Ioo 0 Real.pi ∧ θ₂ u₀ ∈ Ioo 0 Real.pi ∧
        (![r u₀, θ₁ u₀, θ₂ u₀] : Fin 3 → ℝ) ∈ S.collisionFreeSet2DB ∧
        S.cyclicLagrangian2DB.IsRelativeEquilibrium S.collisionFreeSet2DB (L u₀)
          ![r u₀, θ₁ u₀, θ₂ u₀] (L u₀ / ((r u₀) ^ 2 + S.moiSum))) ∧
      (∀ u₀ ∈ U, u₀ ≠ 0 → θ₁ u₀ ≠ Real.pi / 2 ∧ θ₂ u₀ ≠ Real.pi / 2) ∧
      0 < P₁₂ / P₁₁ ∧ (P₁₂ / P₁₁) ∈ Ioo (63 / 10 : ℝ) (66 / 10 : ℝ) ∧
      0 < -(l / (2 * k)) ∧
      0 < -(l / (2 * k)) * (P₁₁ + P₁₂ ^ 2 / P₁₁) ^ 2 ∧
      (∃ δ > 0, ∀ u₀ ∈ Ioo (-δ) δ, u₀ ≠ 0 →
        u₀ ∈ U ∧ rStar < r u₀ ∧ 0 < (θ₁ u₀ - Real.pi / 2) * (θ₂ u₀ - Real.pi / 2) ∧
        S.cyclicLagrangian2DB.IsRelativeEquilibrium S.collisionFreeSet2DB (L u₀)
          ![r u₀, θ₁ u₀, θ₂ u₀] (L u₀ / ((r u₀) ^ 2 + S.moiSum))) := by
  intro S
  obtain ⟨rStar, P₁₁, P₁₂, μ, k, l, U, θ₁, θ₂, r, L, hrStar, hP_unit, hP₁₁, hP₁₂, hp1, hp2,
    hμ, hk, hl, hk_iv, hl_iv, hU, h0U, hθ₁_cd, hθ₂_cd, hr_cd, hθ₁0, hθ₂0, hr0, hdθ₁0, hdθ₂0,
    hdr0, hddr0, hddr_eq, hjθ₂, hjr, hre, hasym⟩ := exists_equalMass_trapezoid_pitchfork_branch
      (M₁ := 1 / 2) (by norm_num) (by norm_num)
  have hslope : (P₁₂ / P₁₁) ∈ Ioo (63 / 10 : ℝ) (66 / 10 : ℝ) :=
    ⟨(lt_div_iff₀ hP₁₁).mpr (by linarith [hp1.2, hp2.1]),
      (div_lt_iff₀ hP₁₁).mpr (by linarith [hp1.1, hp2.2])⟩
  have hcurv : 0 < -(l / (2 * k)) := neg_pos.mpr (div_neg_of_pos_of_neg hl (by linarith))
  have hcoeff : 0 < -(l / (2 * k)) * (P₁₁ + P₁₂ ^ 2 / P₁₁) ^ 2 := by
    have hne : P₁₁ + P₁₂ ^ 2 / P₁₁ ≠ 0 := by
      intro h; have := congr_arg (· * P₁₁) h
      field_simp [hP₁₁.ne'] at this; linarith [hP_unit]
    exact mul_pos hcurv (sq_pos_of_pos (lt_of_le_of_ne (by positivity) hne.symm))
  refine ⟨rStar, P₁₁, P₁₂, μ, k, l, U, θ₁, θ₂, r, L, hrStar, hP_unit, hP₁₁, hP₁₂, hp1, hp2, hμ,
    hk, hl, hk_iv, hl_iv, hU, h0U, hθ₁_cd, hθ₂_cd, hr_cd, hθ₁0, hθ₂0, hr0, hdθ₁0, hdθ₂0, hdr0,
    hddr0, hddr_eq, hjθ₂, hjr, hre, hasym, div_pos hP₁₂ hP₁₁, hslope, hcurv, hcoeff, ?_⟩
  have hd1 : HasDerivAt θ₁ P₁₁ 0 := by
    rw [← hdθ₁0]; exact ((hθ₁_cd.contDiffAt (hU.mem_nhds h0U)).differentiableAt
      (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt θ₂ P₁₂ 0 := by
    rw [← hdθ₂0]; exact ((hθ₂_cd.contDiffAt (hU.mem_nhds h0U)).differentiableAt
      (by norm_num)).hasDerivAt
  have hdr_at : HasDerivAt (deriv r) (deriv (deriv r) 0) 0 := by
    have hrAt := hr_cd.contDiffAt (hU.mem_nhds h0U)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp 0
      ((hrAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)).hasDerivAt
  have hpos_r_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv r t := by
    filter_upwards [self_mem_nhdsWithin, hdr_at.tendsto_slope_zero_right.eventually
      (Ioi_mem_nhds hddr0)] with t ht0 ht
    rw [hdr0, sub_zero, zero_add, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ ht0] at ht; linarith
  have hneg_r_neg : ∀ᶠ t in 𝓝[<] (0 : ℝ), deriv r t < 0 := by
    filter_upwards [self_mem_nhdsWithin, hdr_at.tendsto_slope_zero_left.eventually
      (Ioi_mem_nhds hddr0)] with t ht0 ht
    rw [hdr0, sub_zero, zero_add, smul_eq_mul, inv_mul_eq_div, lt_div_iff_of_neg ht0] at ht
    linarith
  have hpos_t1_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.pi / 2 < θ₁ t := by
    filter_upwards [self_mem_nhdsWithin, hd1.tendsto_slope_zero_right.eventually
      (Ioi_mem_nhds hP₁₁)] with t ht0 ht
    rw [hθ₁0, zero_add, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ ht0] at ht; linarith
  have hneg_t1_neg : ∀ᶠ t in 𝓝[<] (0 : ℝ), θ₁ t < Real.pi / 2 := by
    filter_upwards [self_mem_nhdsWithin, hd1.tendsto_slope_zero_left.eventually
      (Ioi_mem_nhds hP₁₁)] with t ht0 ht
    rw [hθ₁0, zero_add, smul_eq_mul, inv_mul_eq_div, lt_div_iff_of_neg ht0] at ht; linarith
  have hpos_t2_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.pi / 2 < θ₂ t := by
    filter_upwards [self_mem_nhdsWithin, hd2.tendsto_slope_zero_right.eventually
      (Ioi_mem_nhds (by linarith [hp2.1] : 0 < P₁₂))] with t ht0 ht
    rw [hθ₂0, zero_add, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ ht0] at ht; linarith
  have hneg_t2_neg : ∀ᶠ t in 𝓝[<] (0 : ℝ), θ₂ t < Real.pi / 2 := by
    filter_upwards [self_mem_nhdsWithin, hd2.tendsto_slope_zero_left.eventually
      (Ioi_mem_nhds (by linarith [hp2.1] : 0 < P₁₂))] with t ht0 ht
    rw [hθ₂0, zero_add, smul_eq_mul, inv_mul_eq_div, lt_div_iff_of_neg ht0] at ht; linarith
  have hev : ∀ᶠ u₀ in 𝓝 (0 : ℝ), u₀ ∈ U ∧
      (u₀ ∈ Ioi 0 → 0 < deriv r u₀ ∧ Real.pi / 2 < θ₁ u₀ ∧ Real.pi / 2 < θ₂ u₀) ∧
      (u₀ ∈ Iio 0 → deriv r u₀ < 0 ∧ θ₁ u₀ < Real.pi / 2 ∧ θ₂ u₀ < Real.pi / 2) := by
    have hp : ∀ᶠ u₀ in 𝓝 (0 : ℝ), u₀ ∈ Ioi (0 : ℝ) →
        0 < deriv r u₀ ∧ Real.pi / 2 < θ₁ u₀ ∧ Real.pi / 2 < θ₂ u₀ :=
      eventually_nhdsWithin_iff.mp (hpos_r_pos.and (hpos_t1_pos.and hpos_t2_pos))
    have hn : ∀ᶠ u₀ in 𝓝 (0 : ℝ), u₀ ∈ Iio (0 : ℝ) →
        deriv r u₀ < 0 ∧ θ₁ u₀ < Real.pi / 2 ∧ θ₂ u₀ < Real.pi / 2 :=
      eventually_nhdsWithin_iff.mp (hneg_r_neg.and (hneg_t1_neg.and hneg_t2_neg))
    exact Filter.Eventually.and (hU.mem_nhds h0U) (hp.and hn)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hev
  have hIoo (u₀ : ℝ) (hu : u₀ ∈ Ioo (-δ) δ) : u₀ ∈ Metric.ball (0 : ℝ) δ :=
    Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hu)
  refine ⟨δ, hδ, fun u₀ hu₀ hne ↦ ?_⟩
  have huU := (hsub (hIoo u₀ hu₀)).1
  have hr_diff : ∀ t ∈ Ioo (-δ) δ, DifferentiableAt ℝ r t := fun t ht ↦
    (hr_cd.contDiffAt (hU.mem_nhds (hsub (hIoo t ht)).1)).differentiableAt (by norm_num)
  rcases hne.lt_or_gt with hneg | hpos
  · have hm : ∃ ξ ∈ Ioo u₀ 0, deriv r ξ = (r 0 - r u₀) / (0 - u₀) := exists_deriv_eq_slope r hneg
      (fun t ht ↦ (hr_diff t ⟨by linarith [hu₀.1, ht.1], by linarith [ht.2, hδ]⟩).continuousAt
        |>.continuousWithinAt)
      (fun t ht ↦ (hr_diff t ⟨by linarith [hu₀.1, ht.1], by linarith [ht.2, hδ]⟩)
        |>.differentiableWithinAt)
    obtain ⟨ξ, hξ, hslope_ξ⟩ := hm
    have hξIoo : ξ ∈ Ioo (-δ) δ := ⟨by linarith [hu₀.1, hξ.1], by linarith [hξ.2, hδ]⟩
    have hderiv_neg : deriv r ξ < 0 := ((hsub (hIoo ξ hξIoo)).2.2 hξ.2).1
    rw [hslope_ξ, div_lt_iff₀ (by linarith)] at hderiv_neg
    have hneg_t := ((hsub (hIoo u₀ hu₀)).2.2 hneg).2
    exact ⟨huU, by linarith [hr0], mul_pos_of_neg_of_neg (by linarith [hneg_t.1])
      (by linarith [hneg_t.2]), (hre u₀ huU).2.2.2.2⟩
  · have hm : ∃ ξ ∈ Ioo 0 u₀, deriv r ξ = (r u₀ - r 0) / (u₀ - 0) := exists_deriv_eq_slope r hpos
      (fun t ht ↦ (hr_diff t ⟨by linarith [ht.1, hδ], by linarith [hu₀.2, ht.2]⟩).continuousAt
        |>.continuousWithinAt)
      (fun t ht ↦ (hr_diff t ⟨by linarith [ht.1, hδ], by linarith [hu₀.2, ht.2]⟩)
        |>.differentiableWithinAt)
    obtain ⟨ξ, hξ, hslope_ξ⟩ := hm
    have hξIoo : ξ ∈ Ioo (-δ) δ := ⟨by linarith [hξ.1, hδ], by linarith [hu₀.2, hξ.2]⟩
    have hderiv_pos : 0 < deriv r ξ := ((hsub (hIoo ξ hξIoo)).2.1 hξ.1).1
    rw [hslope_ξ, lt_div_iff₀ (by linarith)] at hderiv_pos
    have hpos_t := ((hsub (hIoo u₀ hu₀)).2.1 hpos).2
    exact ⟨huU, by linarith [hr0], mul_pos (by linarith [hpos_t.1]) (by linarith [hpos_t.2]),
      (hre u₀ huU).2.2.2.2⟩

end Papers.arxiv_2307_01935
