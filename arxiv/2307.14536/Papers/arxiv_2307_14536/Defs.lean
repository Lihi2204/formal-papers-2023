module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Dashti, Duc-Lam Duong, "Stability
   of particle trajectories of scalar conservation laws and applications in Bayesian inverse
   problems", arXiv:2307.14536 (v1), https://arxiv.org/abs/2307.14536. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.ODE.FilippovInclusion1D
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.OleinikRegularity
public import PaperLib.Statistics.Bayesian.HilbertInverse
public import TauCeti.Analysis.BoundedVariation.Space
import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
/-!
# Canonical Carriers and Core Definitions for Particle Trajectories and Bayesian Inverse Problems
Shared definitions, carriers, and API for 1D scalar conservation laws, Filippov trajectories,
LWR traffic speed classes, and finite-data Gaussian Bayesian inverse problems.
## Main declarations
* `Papers.«arxiv-2307.14536».IsScalarWeakSol1D`, `Papers.«arxiv-2307.14536».rankineHugoniotSpeed`
* `Papers.«arxiv-2307.14536».IsConvexEntropyPair1D`,
  `Papers.«arxiv-2307.14536».IsConvexEntropySol1D`
* `Papers.«arxiv-2307.14536».essRightTrace`, `Papers.«arxiv-2307.14536».essLeftTrace`,
  `Papers.«arxiv-2307.14536».filippovVelSet`, `Papers.«arxiv-2307.14536».SatisfiesShockSpeedStrict`
* `Papers.«arxiv-2307.14536».IsFilippovTrajectoryOn`,
  `Papers.«arxiv-2307.14536».IsFilippovTrajectoryFrom`,
  `Papers.«arxiv-2307.14536».IsDeltaFilippovTrajectoryOn`
* `Papers.«arxiv-2307.14536».trafficFlux`, `Papers.«arxiv-2307.14536».IsTrafficSpeed`,
  `Papers.«arxiv-2307.14536».AnchoredLipUnit`, `Papers.«arxiv-2307.14536».TrafficLambdaSet`
* `Papers.«arxiv-2307.14536».paperHellingerDist`, `Papers.«arxiv-2307.14536».covMisfitPotential`,
  `Papers.«arxiv-2307.14536».largeShockSet`, `Papers.«arxiv-2307.14536».ballEvalObs`
## Source correspondence
* Formalizes definitions from `arXiv:2307.14536v1` (`main.tex`):
  `\label{def:weak_sol}`, `\label{Rankine-Hugoniot}`, `\label{def:entropy}`, `\label{as:genw}`,
  `\label{d:FilS}`, `\label{Filippov_incl}`, `\label{Ass:shockspeed}`, `\label{Ass:carspeed}`,
  `\label{Lip_space}`, `\label{t:wpBay}`, `\label{eq:Phi_PhiN}`, `\label{t:fLwpBay}`,
  `\label{thm:p_rate_flux}`.
## Statement notes
* In `\label{d:FilS}` (`\label{Filippov_incl}`), for strictly concave `f` and antitone `w`, Lax
  shocks obey `w(v(x+, t)) ≤ w(v(x-, t))`; `filippovVelSet` uses `ODE.filippovInterval`, while
  `literalConcaveFilippovSet` records the literal display `[w(v(x-, t)), w(v(x+, t))]`.
-/
public section
namespace Papers.arxiv_2307_14536
open Bornology ENNReal Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal InnerProductSpace
/-! ### Section 1: Weak Solutions, Rankine–Hugoniot Speed, and Convex-Entropy Solutions -/
/-- Distributional weak solution `v ∈ L^∞((0, ∞) × ℝ)` of `∂ₜ v + ∂ₓ(f(v)) = 0` on `(0, ∞) × ℝ`. -/
def IsScalarWeakSol1D (f : ℝ → ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  MemLp (uncurry v) ∞ (volume.restrict (Ioi 0 ×ˢ univ)) ∧
    LocallyIntegrableOn (uncurry v) (Ioi 0 ×ˢ univ) volume ∧
    LocallyIntegrableOn (f ∘ uncurry v) (Ioi 0 ×ˢ univ) volume ∧
    ∀ φ, IsSmoothCompactTestOn (Ioi 0 ×ˢ univ) φ → ∫ p in Ioi 0 ×ˢ univ, (v p.1 p.2 *
      deriv (fun t ↦ φ (t, p.2)) p.1 + f (v p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) = 0
lemma isScalarWeakSol1D_def (f v) : IsScalarWeakSol1D f v = (MemLp (uncurry v) ∞
    (volume.restrict (Ioi 0 ×ˢ univ)) ∧ LocallyIntegrableOn (uncurry v) (Ioi 0 ×ˢ univ) volume ∧
    LocallyIntegrableOn (f ∘ uncurry v) (Ioi 0 ×ˢ univ) volume ∧ ∀ φ, IsSmoothCompactTestOn
      (Ioi 0 ×ˢ univ) φ → ∫ p in Ioi 0 ×ˢ univ, (v p.1 p.2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
        f (v p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) := by rfl
@[simp, grind =] lemma isScalarWeakSol1D_iff {f v} : IsScalarWeakSol1D f v ↔ MemLp (uncurry v) ∞
    (volume.restrict (Ioi 0 ×ˢ univ)) ∧ LocallyIntegrableOn (uncurry v) (Ioi 0 ×ˢ univ) volume ∧
    LocallyIntegrableOn (f ∘ uncurry v) (Ioi 0 ×ˢ univ) volume ∧ ∀ φ, IsSmoothCompactTestOn
      (Ioi 0 ×ˢ univ) φ → ∫ p in Ioi 0 ×ˢ univ, (v p.1 p.2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
        f (v p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) = 0 := by rfl
private lemma exists_dominating_nonnegTest {φ : ℝ × ℝ → ℝ}
    (hφ : IsSmoothCompactTestOn (Ioi 0 ×ˢ univ) φ) : ∃ χ, IsNonnegSmoothCompactTestOn
      (Ioi 0 ×ˢ univ) χ ∧ IsNonnegSmoothCompactTestOn (Ioi 0 ×ˢ univ) (χ + φ) := by
  obtain ⟨ψ, hcd, hrg, hone, hcs, hsub⟩ := hφ.hasCompactSupport.exists_contDiff_cutoff
    (isOpen_Ioi.prod isOpen_univ) hφ.tsupport_subset
  obtain ⟨M, hM⟩ := hφ.hasCompactSupport.exists_bound_of_continuousOn
    hφ.contDiff.continuous.continuousOn
  let χ : ℝ × ℝ → ℝ := (fun _ ↦ max M 0 + 1) * ψ
  have hχ_nn : ∀ p, 0 ≤ χ p := fun p ↦ mul_nonneg (by positivity) (hrg ⟨p, rfl⟩).1
  have hχ : IsNonnegSmoothCompactTestOn (Ioi 0 ×ˢ univ) χ := ⟨⟨contDiff_const.mul hcd,
    hcs.mul_left, fun _ h ↦ hsub (tsupport_mul_subset_right h)⟩, hχ_nn⟩
  refine ⟨χ, hχ, ⟨hχ.1.contDiff.add hφ.contDiff, hχ.1.hasCompactSupport.add hφ.hasCompactSupport,
    (tsupport_add χ φ).trans (union_subset hχ.1.tsupport_subset hφ.tsupport_subset)⟩, fun p ↦ ?_⟩
  by_cases hp : p ∈ tsupport φ
  · dsimp [χ, Pi.add_apply, Pi.mul_apply]; rw [mem_preimage.mp (interior_subset (hone hp)), mul_one]
    linarith [neg_abs_le (φ p), show |φ p| ≤ M by simpa using hM p hp, le_max_left M 0]
  · simp [Pi.add_apply, image_eq_zero_of_notMem_tsupport hp, hχ_nn p]
/-- Every 1D Kružkov entropy solution for continuous `f` satisfies `IsScalarWeakSol1D f v`. -/
theorem IsKruzkovEntropySolution1D.isScalarWeakSol1D {f : ℝ → ℝ} (hf : Continuous f)
    {v₀ : ℝ → ℝ} {v : ℝ → ℝ → ℝ} (hv : TauCeti.PDE.IsKruzkovEntropySolution1D f v₀ v) :
    IsScalarWeakSol1D f v := by
  let D : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ; have hkr := hv.satisfiesKruzkovEntropy1DOn
  let dt : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun ψ p ↦ deriv (fun t ↦ ψ (t, p.2)) p.1
  let dx : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun ψ p ↦ deriv (fun x ↦ ψ (p.1, x)) p.2
  refine ⟨hv.memLp_top, hkr.locallyIntegrableOn, hkr.locallyIntegrableOn_flux, ?_⟩
  let B : ℝ := (eLpNorm (uncurry v) ∞ (volume.restrict D)).toReal
  have hae_v : ∀ᵐ p ∂volume.restrict D, ‖uncurry v p‖ ≤ B := by
    filter_upwards [ae_le_eLpNormEssSup (f := uncurry v) (μ := volume.restrict D)] with p hp
    rw [← eLpNorm_exponent_top hv.memLp_top.aestronglyMeasurable, Real.eNorm_eq_ofReal_abs, ←
      Real.norm_eq_abs] at hp; exact (ofReal_le_iff_le_toReal hv.memLp_top.eLpNorm_lt_top.ne).mp hp
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc (-B) B))
  have hint_sum : ∀ ψ, IsSmoothCompactTestOn D ψ →
      IntegrableOn (fun p ↦ v p.1 p.2 * dt ψ p + f (v p.1 p.2) * dx ψ p) D volume := fun ψ hψ ↦
    ((integrable_deriv_t_smoothCompactTest hψ).integrableOn.bdd_mul
      hv.memLp_top.aestronglyMeasurable hae_v).add ((integrable_deriv_x_smoothCompactTest
        hψ).integrableOn.bdd_mul (hf.comp_aestronglyMeasurable hv.memLp_top.aestronglyMeasurable)
          (hae_v.mono fun p hp ↦ hCf _ (abs_le.mp (Real.norm_eq_abs _ ▸ hp))))
  have hnn : ∀ ψ, IsNonnegSmoothCompactTestOn D ψ →
      ∫ p in D, (v p.1 p.2 * dt ψ p + f (v p.1 p.2) * dx ψ p) = 0 := fun ψ hψ ↦ by
    have hs := hψ.isSmoothCompactTestOn; have hvf := hint_sum ψ hs
    have hdt := (integrable_deriv_t_smoothCompactTest hs).integrableOn (s := D)
    have hdx := (integrable_deriv_x_smoothCompactTest hs).integrableOn (s := D)
    have hsign : ∀ s k : ℝ, (∀ᵐ p ∂volume.restrict D, |uncurry v p - k| = s * (v p.1 p.2 - k) ∧
        TauCeti.PDE.kruzkovFlux f k (uncurry v p) = s * (f (v p.1 p.2) - f k)) →
        ∫ p in D, (|uncurry v p - k| * dt ψ p + TauCeti.PDE.kruzkovFlux f k (uncurry v p) * dx ψ p)
          = s * ∫ p in D, (v p.1 p.2 * dt ψ p + f (v p.1 p.2) * dx ψ p) := fun s k hsk ↦ by
      have hc : IntegrableOn (fun p ↦ (-s * k) * dt ψ p + (-s * f k) * dx ψ p) D volume :=
        (hdt.const_mul _).add (hdx.const_mul _)
      have hae : (fun p ↦ |uncurry v p - k| * dt ψ p +
          TauCeti.PDE.kruzkovFlux f k (uncurry v p) * dx ψ p) =ᵐ[volume.restrict D] fun p ↦
          s * (v p.1 p.2 * dt ψ p + f (v p.1 p.2) * dx ψ p) + (-s * k * dt ψ p + -s * f k * dx ψ p)
        := hsk.mono fun p ⟨h1, h2⟩ ↦ by dsimp only []; rw [h1, h2]; ring
      rw [integral_congr_ae hae, integral_add (hvf.const_mul s) hc, integral_const_mul,
        integral_add (hdt.const_mul _) (hdx.const_mul _), integral_const_mul, integral_const_mul,
        integral_deriv_t_smoothCompactTest_eq_zero hs,
        integral_deriv_x_smoothCompactTest_eq_zero hs]; ring
    have hup := hsign (-1) (B + 1) <| hae_v.mono fun p hp ↦ by
      have hlt : v p.1 p.2 < B + 1 := by linarith [(abs_le.mp (by simpa [uncurry] using hp)).2]
      refine ⟨by dsimp [uncurry]; rw [abs_of_neg (sub_neg.mpr hlt)]; ring, ?_⟩
      dsimp [uncurry]; rw [TauCeti.PDE.kruzkovFlux_apply]; split_ifs <;> linarith
    have hlo := hsign 1 (-(B + 1)) <| hae_v.mono fun p hp ↦ by
      have hgt : -(B + 1) ≤ v p.1 p.2 := by linarith [(abs_le.mp (by simpa [uncurry] using hp)).1]
      exact ⟨by dsimp [uncurry]; rw [abs_of_nonneg (sub_nonneg.mpr hgt)]; ring,
        by dsimp [uncurry]; rw [TauCeti.PDE.kruzkovFlux_apply]; split_ifs; ring⟩
    linarith [hkr.entropy_ineq (B + 1) hψ, hkr.entropy_ineq (-(B + 1)) hψ]
  intro φ hφ; obtain ⟨χ, hχ, hχφ⟩ := exists_dominating_nonnegTest hφ
  have dχ := hχ.1.contDiff.differentiable (by simp); have dφ := hφ.contDiff.differentiable (by simp)
  have hadd : ∀ p, v p.1 p.2 * dt (χ + φ) p + f (v p.1 p.2) * dx (χ + φ) p = (v p.1 p.2 * dt χ p +
      f (v p.1 p.2) * dx χ p) + (v p.1 p.2 * dt φ p + f (v p.1 p.2) * dx φ p) := fun p ↦ by
    have ht : dt (χ + φ) p = dt χ p + dt φ p := deriv_add
      (dχ.comp (differentiable_id.prodMk (differentiable_const p.2)) p.1)
      (dφ.comp (differentiable_id.prodMk (differentiable_const p.2)) p.1)
    have hx : dx (χ + φ) p = dx χ p + dx φ p := deriv_add
      (dχ.comp ((differentiable_const p.1).prodMk differentiable_id) p.2)
      (dφ.comp ((differentiable_const p.1).prodMk differentiable_id) p.2)
    change v p.1 p.2 * dt (χ + φ) p + f (v p.1 p.2) * dx (χ + φ) p = _; rw [ht, hx]; ring
  linarith [hnn χ hχ, hnn (χ + φ) hχφ, (integral_congr_ae (ae_of_all _ hadd)).trans
    (integral_add (hint_sum χ hχ.isSmoothCompactTestOn) (hint_sum φ hφ))]
/-- Rankine–Hugoniot shock speed `s = (f(vL) - f(vR)) / (vL - vR)` across states `vL` and `vR`. -/
noncomputable def rankineHugoniotSpeed (f : ℝ → ℝ) (vL vR : ℝ) : ℝ := (f vL - f vR) / (vL - vR)
lemma rankineHugoniotSpeed_def :
    rankineHugoniotSpeed = fun f vL vR ↦ (f vL - f vR) / (vL - vR) := by rfl
@[simp, grind =] lemma rankineHugoniotSpeed_apply (f vL vR) :
    rankineHugoniotSpeed f vL vR = (f vL - f vR) / (vL - vR) := by rfl
lemma rankineHugoniotSpeed_comm (f : ℝ → ℝ) (vL vR : ℝ) :
    rankineHugoniotSpeed f vL vR = rankineHugoniotSpeed f vR vL := by
  simp only [rankineHugoniotSpeed_apply, ← neg_sub (f vR) (f vL), ← neg_sub vR vL, neg_div_neg_eq]
/-- Equivalence of `SatisfiesRankineHugoniot f s vL vR` and `s = rankineHugoniotSpeed f vL vR`. -/
theorem satisfiesRankineHugoniot_iff_rankineHugoniotSpeed {f : ℝ → ℝ} {s vL vR : ℝ} (hne : vL ≠ vR)
    : SatisfiesRankineHugoniot f s vL vR ↔ s = rankineHugoniotSpeed f vL vR := by
  rw [satisfiesRankineHugoniot_iff, smul_eq_mul, rankineHugoniotSpeed_apply]
  have hsub := sub_ne_zero.mpr hne; exact ⟨fun h ↦ (eq_div_iff hsub).mpr (by linarith),
    fun hs ↦ by have := hs ▸ div_mul_cancel₀ (f vL - f vR) hsub; linarith⟩
/-- Convex entropy / entropy-flux pair `(η, q)` for a differentiable scalar flux `f`. -/
def IsConvexEntropyPair1D (f η q : ℝ → ℝ) : Prop := ConvexOn ℝ univ η ∧
  ContDiff ℝ 1 η ∧ ContDiff ℝ 1 q ∧ Differentiable ℝ f ∧ ∀ s, deriv q s = deriv η s * deriv f s
lemma isConvexEntropyPair1D_def (f η q) : IsConvexEntropyPair1D f η q = (ConvexOn ℝ univ η ∧
    ContDiff ℝ 1 η ∧ ContDiff ℝ 1 q ∧ Differentiable ℝ f ∧
      ∀ s, deriv q s = deriv η s * deriv f s) := by rfl
@[simp, grind =] lemma isConvexEntropyPair1D_iff {f η q} : IsConvexEntropyPair1D f η q ↔ ConvexOn ℝ
  univ η ∧ ContDiff ℝ 1 η ∧ ContDiff ℝ 1 q ∧ Differentiable ℝ f ∧
    ∀ s, deriv q s = deriv η s * deriv f s := by rfl
/-- Distributional convex-entropy solution `v ∈ L^∞((0, ∞) × ℝ)` for all convex pairs `(η, q)`. -/
def IsConvexEntropySol1D (f : ℝ → ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  MemLp (uncurry v) ∞ (volume.restrict (Ioi 0 ×ˢ univ)) ∧ ∀ η q,
    IsConvexEntropyPair1D f η q → SatisfiesLaxEntropyIneqOn (Ioi 0 ×ˢ univ) η q (uncurry v)
lemma isConvexEntropySol1D_def (f v) : IsConvexEntropySol1D f v = (MemLp (uncurry v) ∞
    (volume.restrict (Ioi 0 ×ˢ univ)) ∧ ∀ η q, IsConvexEntropyPair1D f η q →
      SatisfiesLaxEntropyIneqOn (Ioi 0 ×ˢ univ) η q (uncurry v)) := by rfl
@[simp, grind =] lemma isConvexEntropySol1D_iff {f v} : IsConvexEntropySol1D f v ↔ MemLp (uncurry v)
    ∞ (volume.restrict (Ioi 0 ×ˢ univ)) ∧ ∀ η q, IsConvexEntropyPair1D f η q →
      SatisfiesLaxEntropyIneqOn (Ioi 0 ×ˢ univ) η q (uncurry v) := by rfl
/-- Every convex-entropy solution `IsConvexEntropySol1D f v` for `ContDiff ℝ 1 f` is a weak
solution `IsScalarWeakSol1D f v` (by testing against `(id, f)` and `(-id, -f)`). -/
theorem IsConvexEntropySol1D.isScalarWeakSol1D {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {v : ℝ → ℝ → ℝ} (hv : IsConvexEntropySol1D f v) : IsScalarWeakSol1D f v := by
  let D : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hp_pos : IsConvexEntropyPair1D f id f :=
    ⟨convexOn_id convex_univ, contDiff_id, hf, hf_diff, fun s ↦ by simp⟩
  have hp_neg : IsConvexEntropyPair1D f (-id) (-f) :=
    ⟨(concaveOn_id convex_univ).neg, contDiff_id.neg, hf.neg, hf_diff, fun s ↦ by
      have h1 : deriv (-f) s = -deriv f s := (hf_diff s).hasDerivAt.neg.deriv
      have h2 : deriv (-id : ℝ → ℝ) s = -1 := (hasDerivAt_id s).neg.deriv
      rw [h1, h2]; ring⟩
  have hl_pos := hv.2 id f hp_pos
  have hl_neg := hv.2 (-id) (-f) hp_neg
  let dt : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun ψ p ↦ deriv (fun t ↦ ψ (t, p.2)) p.1
  let dx : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun ψ p ↦ deriv (fun x ↦ ψ (p.1, x)) p.2
  refine ⟨hv.1, hl_pos.1, hl_pos.2.1, ?_⟩
  let B : ℝ := (eLpNorm (uncurry v) ∞ (volume.restrict D)).toReal
  have hae_v : ∀ᵐ p ∂volume.restrict D, ‖uncurry v p‖ ≤ B := by
    filter_upwards [ae_le_eLpNormEssSup (f := uncurry v) (μ := volume.restrict D)] with p hp
    rw [← eLpNorm_exponent_top hv.1.aestronglyMeasurable, Real.eNorm_eq_ofReal_abs, ←
      Real.norm_eq_abs] at hp; exact (ofReal_le_iff_le_toReal hv.1.eLpNorm_lt_top.ne).mp hp
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous.continuousOn (s := Icc (-B) B))
  have hint_sum : ∀ ψ, IsSmoothCompactTestOn D ψ →
      IntegrableOn (fun p ↦ v p.1 p.2 * dt ψ p + f (v p.1 p.2) * dx ψ p) D volume := fun ψ hψ ↦
    ((integrable_deriv_t_smoothCompactTest hψ).integrableOn.bdd_mul hv.1.aestronglyMeasurable
      hae_v).add ((integrable_deriv_x_smoothCompactTest hψ).integrableOn.bdd_mul
        (hf.continuous.comp_aestronglyMeasurable hv.1.aestronglyMeasurable)
          (hae_v.mono fun p hp ↦ hCf _ (abs_le.mp (Real.norm_eq_abs _ ▸ hp))))
  have hnn : ∀ ψ, IsNonnegSmoothCompactTestOn D ψ →
      ∫ p in D, (v p.1 p.2 * dt ψ p + f (v p.1 p.2) * dx ψ p) = 0 := fun ψ hψ ↦ by
    have h1 : 0 ≤ ∫ p in D, (v p.1 p.2 * dt ψ p + f (v p.1 p.2) * dx ψ p) := hl_pos.entropy_ineq hψ
    have h2 : 0 ≤ -∫ p in D, (v p.1 p.2 * dt ψ p + f (v p.1 p.2) * dx ψ p) := by
      have hn : 0 ≤ ∫ p in D, ((-id) (uncurry v p) * dt ψ p + (-f) (uncurry v p) * dx ψ p) :=
        hl_neg.entropy_ineq hψ
      rwa [show (fun p : ℝ × ℝ ↦ (-id) (uncurry v p) * dt ψ p + (-f) (uncurry v p) * dx ψ p) =
        fun p ↦ -(v p.1 p.2 * dt ψ p + f (v p.1 p.2) * dx ψ p) from funext fun _ ↦ by
          dsimp [uncurry]; ring, integral_neg] at hn
    linarith
  intro φ hφ; obtain ⟨χ, hχ, hχφ⟩ := exists_dominating_nonnegTest hφ
  have dχ := hχ.1.contDiff.differentiable (by simp); have dφ := hφ.contDiff.differentiable (by simp)
  have hadd : ∀ p, v p.1 p.2 * dt (χ + φ) p + f (v p.1 p.2) * dx (χ + φ) p = (v p.1 p.2 * dt χ p +
      f (v p.1 p.2) * dx χ p) + (v p.1 p.2 * dt φ p + f (v p.1 p.2) * dx φ p) := fun p ↦ by
    have ht : dt (χ + φ) p = dt χ p + dt φ p := deriv_add
      (dχ.comp (differentiable_id.prodMk (differentiable_const p.2)) p.1)
      (dφ.comp (differentiable_id.prodMk (differentiable_const p.2)) p.1)
    have hx : dx (χ + φ) p = dx χ p + dx φ p := deriv_add
      (dχ.comp ((differentiable_const p.1).prodMk differentiable_id) p.2)
      (dφ.comp ((differentiable_const p.1).prodMk differentiable_id) p.2)
    change v p.1 p.2 * dt (χ + φ) p + f (v p.1 p.2) * dx (χ + φ) p = _; rw [ht, hx]; ring
  linarith [hnn χ hχ, hnn (χ + φ) hχφ, (integral_congr_ae (ae_of_all _ hadd)).trans
    (integral_add (hint_sum χ hχ.isSmoothCompactTestOn) (hint_sum φ hφ))]
private lemma hingeTelescope_eq (F : ℝ → ℝ) (x s : ℕ → ℝ) (m : ℕ) (u : ℝ) :
    s 0 * (F u - F (x 0)) + (Finset.range m).sum (fun i ↦ (s (i + 1) - s i) * (F u - F (x (i + 1))))
      = (Finset.range m).sum (fun j ↦ s j * (F (x (j + 1)) - F (x j))) + s m * (F u - F (x m)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ]; ring
private lemma secantApprox_sub_le {F G : ℝ → ℝ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    {x s : ℕ → ℝ} (hx_mono : Monotone x) {K : ℝ} {m : ℕ} {u : ℝ}
    (hu : u ∈ Icc (x m) (x (m + 1)))
    (hderiv : ∀ j ≤ m, ∀ z ∈ Icc (x j) (x (j + 1)), |deriv G z - s j * deriv F z| ≤ K) :
    |(G u - G (x 0)) - ((Finset.range m).sum (fun j ↦ s j * (F (x (j + 1)) - F (x j))) +
      s m * (F u - F (x m)))| ≤ K * (u - x 0) := by
  have hstep : ∀ j ≤ m, ∀ a b, x j ≤ a → a ≤ b → b ≤ x (j + 1) →
      |(G b - G a) - s j * (F b - F a)| ≤ K * (b - a) := fun j hj a b hja hab hbj ↦ by
    let g : ℝ → ℝ := fun z ↦ G z - s j * F z
    have hgd : ∀ z, deriv g z = deriv G z - s j * deriv F z := fun z ↦
      ((hG z).hasDerivAt.sub ((hF z).hasDerivAt.const_mul (s j))).deriv
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := g) (s := Icc a b)
      (fun z _ ↦ hG z |>.sub ((hF z).const_mul _)) (fun z hz ↦ by
        rw [Real.norm_eq_abs, hgd z]; exact hderiv j hj z ⟨hja.trans hz.1, hz.2.trans hbj⟩)
      (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hmvt
    rwa [show g b - g a = (G b - G a) - s j * (F b - F a) by dsimp [g]; ring] at hmvt
  have hsum : ∀ k ≤ m, |(G (x k) - G (x 0)) -
      (Finset.range k).sum (fun j ↦ s j * (F (x (j + 1)) - F (x j)))| ≤ K * (x k - x 0) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      have h1 := ih hk_le
      have h2 := hstep k hk_le (x k) (x (k + 1)) le_rfl (hx_mono (Nat.le_succ k)) le_rfl
      rw [Finset.sum_range_succ, show (G (x (k + 1)) - G (x 0)) -
        ((Finset.range k).sum (fun j ↦ s j * (F (x (j + 1)) - F (x j))) +
          s k * (F (x (k + 1)) - F (x k))) =
        ((G (x k) - G (x 0)) - (Finset.range k).sum (fun j ↦ s j * (F (x (j + 1)) - F (x j)))) +
          ((G (x (k + 1)) - G (x k)) - s k * (F (x (k + 1)) - F (x k))) by ring]
      exact (abs_add_le _ _).trans (by linarith)
  have hm := hsum m le_rfl
  have htail := hstep m le_rfl (x m) u le_rfl hu.1 hu.2
  rw [show (G u - G (x 0)) - ((Finset.range m).sum (fun j ↦ s j * (F (x (j + 1)) - F (x j))) +
      s m * (F u - F (x m))) = ((G (x m) - G (x 0)) -
        (Finset.range m).sum (fun j ↦ s j * (F (x (j + 1)) - F (x j)))) +
          ((G u - G (x m)) - s m * (F u - F (x m))) by ring]
  exact (abs_add_le _ _).trans (by linarith)
/-- Every 1D Kružkov entropy solution for `ContDiff ℝ 1 f` is a convex-entropy solution
`IsConvexEntropySol1D f v` for all `C¹` convex entropy pairs `(η, q)`. -/
theorem IsKruzkovEntropySolution1D.isConvexEntropySol1D {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {v₀ : ℝ → ℝ} {v : ℝ → ℝ → ℝ} (hv : TauCeti.PDE.IsKruzkovEntropySolution1D f v₀ v) :
    IsConvexEntropySol1D f v := by
  let D : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ
  have hweak := IsKruzkovEntropySolution1D.isScalarWeakSol1D hf.continuous hv
  have hkr := hv.satisfiesKruzkovEntropy1DOn
  let B₀ : ℝ := (eLpNorm (uncurry v) ∞ (volume.restrict D)).toReal
  have hae_v0 : ∀ᵐ p ∂volume.restrict D, |uncurry v p| ≤ B₀ := by
    filter_upwards [ae_le_eLpNormEssSup (f := uncurry v) (μ := volume.restrict D)] with p hp
    rw [← eLpNorm_exponent_top hv.memLp_top.aestronglyMeasurable, Real.eNorm_eq_ofReal_abs] at hp
    exact (ofReal_le_iff_le_toReal hv.memLp_top.eLpNorm_lt_top.ne).mp hp
  have hB₀_nn : 0 ≤ B₀ := ENNReal.toReal_nonneg
  let B : ℝ := B₀ + 1
  have hB_pos : 0 < B := by positivity
  have hae_v : ∀ᵐ p ∂volume.restrict D, v p.1 p.2 ∈ Icc (-B) B :=
    hae_v0.mono fun p hp ↦ abs_le.mp (hp.trans (by dsimp [B]; linarith))
  have hloc_of_cont : ∀ g : ℝ → ℝ, Continuous g → LocallyIntegrableOn (g ∘ uncurry v) D volume :=
    fun g hg p _ ↦ by
      obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hg.continuousOn (s := Icc (-B) B))
      let K : Set (ℝ × ℝ) := Icc (p.1 - 1) (p.1 + 1) ×ˢ Icc (p.2 - 1) (p.2 + 1)
      have hK_nhds : K ∈ 𝓝 p := prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
        (Icc_mem_nhds (by linarith) (by linarith))
      refine ⟨D ∩ K, inter_mem_nhdsWithin D hK_nhds, ?_⟩
      have hfin : volume (D ∩ K) ≠ ⊤ :=
        ((measure_mono inter_subset_right).trans_lt
          (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
      have hasm : AEStronglyMeasurable (g ∘ uncurry v) (volume.restrict (D ∩ K)) := by
        rw [inter_comm, ← Measure.restrict_restrict (measurableSet_Icc.prod measurableSet_Icc)]
        exact (hg.comp_aestronglyMeasurable hv.memLp_top.aestronglyMeasurable).restrict
      refine (integrableOn_const (C := Cg) hfin).mono' hasm ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_v] with q hq
      exact hCg _ hq
  refine ⟨hv.memLp_top, fun η q ⟨hη_conv, hη_cd, hq_cd, hf_diff, hq'⟩ ↦ ?_⟩
  rw [satisfiesLaxEntropyIneqOn_iff]
  refine ⟨hloc_of_cont η hη_cd.continuous, hloc_of_cont q hq_cd.continuous, fun φ hφ ↦ ?_⟩
  let dt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun t ↦ φ (t, p.2)) p.1
  let dx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun x ↦ φ (p.1, x)) p.2
  have hs := hφ.isSmoothCompactTestOn
  have hdt := (integrable_deriv_t_smoothCompactTest hs).integrableOn (s := D)
  have hdx := (integrable_deriv_x_smoothCompactTest hs).integrableOn (s := D)
  have hint_cont : ∀ g₁ g₂ : ℝ → ℝ, Continuous g₁ → Continuous g₂ →
      IntegrableOn (fun p ↦ g₁ (v p.1 p.2) * dt p + g₂ (v p.1 p.2) * dx p) D volume :=
    fun g₁ g₂ hg₁ hg₂ ↦ by
      obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hg₁.continuousOn (s := Icc (-B) B))
      obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hg₂.continuousOn (s := Icc (-B) B))
      exact (hdt.bdd_mul (hg₁.comp_aestronglyMeasurable hv.memLp_top.aestronglyMeasurable)
        (hae_v.mono fun _ hp ↦ hC₁ _ hp)).add
          (hdx.bdd_mul (hg₂.comp_aestronglyMeasurable hv.memLp_top.aestronglyMeasurable)
            (hae_v.mono fun _ hp ↦ hC₂ _ hp))
  have hhinge_ineq : ∀ c : ℝ, 0 ≤ ∫ p in D,
      ((if c ≤ v p.1 p.2 then v p.1 p.2 - c else 0) * dt p +
        (if c ≤ v p.1 p.2 then f (v p.1 p.2) - f c else 0) * dx p) := fun c ↦ by
    have h1 := hkr.entropy_ineq c hφ
    have h2 := hweak.2.2.2 φ hs
    have hc0 : ∫ p in D, ((-c) * dt p + (-f c) * dx p) = 0 := by
      rw [integral_add (hdt.const_mul _) (hdx.const_mul _), integral_const_mul, integral_const_mul,
        integral_deriv_t_smoothCompactTest_eq_zero hs,
        integral_deriv_x_smoothCompactTest_eq_zero hs]; ring
    have hg1 : Continuous (fun u : ℝ ↦ if c ≤ u then u - c else 0) :=
      Continuous.if_le (continuous_id.sub continuous_const) continuous_const continuous_const
        continuous_id fun u hu ↦ by linarith
    have hg2 : Continuous (fun u : ℝ ↦ if c ≤ u then f u - f c else 0) :=
      Continuous.if_le (hf.continuous.sub continuous_const) continuous_const continuous_const
        continuous_id fun u hu ↦ by rw [hu, sub_self]
    have hpt : ∀ p : ℝ × ℝ, 2 * ((if c ≤ v p.1 p.2 then v p.1 p.2 - c else 0) * dt p +
        (if c ≤ v p.1 p.2 then f (v p.1 p.2) - f c else 0) * dx p) =
        (|uncurry v p - c| * dt p + TauCeti.PDE.kruzkovFlux f c (uncurry v p) * dx p) +
          (v p.1 p.2 * dt p + f (v p.1 p.2) * dx p) + ((-c) * dt p + (-f c) * dx p) := fun p ↦ by
      dsimp [uncurry]; rw [TauCeti.PDE.kruzkovFlux_apply]
      by_cases hc_le : c ≤ v p.1 p.2
      · simp only [hc_le, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hc_le)]; ring
      · simp only [hc_le, ↓reduceIte, abs_of_neg (sub_neg.mpr (lt_of_not_ge hc_le))]; ring
    have hsum1 : IntegrableOn (fun p ↦ |uncurry v p - c| * dt p +
        TauCeti.PDE.kruzkovFlux f c (uncurry v p) * dx p) D volume :=
      hint_cont (fun u ↦ |u - c|) (TauCeti.PDE.kruzkovFlux f c) (by fun_prop) (by
        have heq : TauCeti.PDE.kruzkovFlux f c =
            fun u ↦ if c ≤ u then f u - f c else f c - f u :=
          funext (TauCeti.PDE.kruzkovFlux_apply f c)
        rw [heq]; exact Continuous.if_le (hf.continuous.sub continuous_const)
          (continuous_const.sub hf.continuous) continuous_const continuous_id
          fun u hu ↦ by rw [hu, sub_self])
    have hsum2 : IntegrableOn (fun p ↦ v p.1 p.2 * dt p + f (v p.1 p.2) * dx p) D volume :=
      hint_cont (fun u ↦ u) f continuous_id hf.continuous
    have hsum3 : IntegrableOn (fun p ↦ (-c) * dt p + (-f c) * dx p) D volume :=
      (hdt.const_mul _).add (hdx.const_mul _)
    have heq_int : ∫ p in D, 2 * ((if c ≤ v p.1 p.2 then v p.1 p.2 - c else 0) * dt p +
        (if c ≤ v p.1 p.2 then f (v p.1 p.2) - f c else 0) * dx p) =
        (∫ p in D, (|uncurry v p - c| * dt p + TauCeti.PDE.kruzkovFlux f c (uncurry v p) * dx p)) +
          (∫ p in D, (v p.1 p.2 * dt p + f (v p.1 p.2) * dx p)) +
          ∫ p in D, ((-c) * dt p + (-f c) * dx p) := by
      have h12 := integral_add hsum1 hsum2
      have h123 := integral_add (hsum1.add hsum2) hsum3
      dsimp only [Pi.add_apply] at h12 h123
      rw [integral_congr_ae (ae_of_all _ hpt), h123, h12]
    rw [integral_const_mul] at heq_int; linarith
  obtain ⟨Mf0, hMf0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.continuous_deriv le_rfl).continuousOn (s := Icc (-B) B))
  let Mf : ℝ := max Mf0 0 + 1
  have hMf_pos : 0 < Mf := by positivity
  have hMf : ∀ z ∈ Icc (-B) B, |deriv f z| ≤ Mf := fun z hz ↦
    (hMf0 z hz).trans ((le_max_left _ _).trans (by dsimp [Mf]; linarith))
  have hη_diff : Differentiable ℝ η := hη_cd.differentiable one_ne_zero
  have hq_diff : Differentiable ℝ q := hq_cd.differentiable one_ne_zero
  have hη'_mono : Monotone (deriv η) := fun a b hab ↦
    hη_conv.monotoneOn_deriv (fun x _ ↦ hη_diff x) trivial trivial hab
  have hη'_uc := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      ((hη_cd.continuous_deriv le_rfl).continuousOn (s := Icc (-B) B)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let Cφ : ℝ := (∫ p in D, |dt p|) + Mf * (∫ p in D, |dx p|) + 1
  have hCφ_pos : 0 < Cφ := by
    have h1 : 0 ≤ ∫ p in D, |dt p| := integral_nonneg fun _ ↦ abs_nonneg _
    have h2 : 0 ≤ ∫ p in D, |dx p| := integral_nonneg fun _ ↦ abs_nonneg _
    dsimp [Cφ]; positivity
  let δ : ℝ := ε / (2 * B * Cφ)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨r, hr_pos, hr_uc⟩ := hη'_uc δ hδ_pos
  obtain ⟨n0, hn0⟩ := exists_nat_gt (2 * B / r)
  let N : ℕ := n0 + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let h : ℝ := 2 * B / N
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  have hh_lt_r : h < r := by
    rw [div_lt_iff₀ hN_pos, mul_comm r (N : ℝ), ← div_lt_iff₀ hr_pos]
    exact hn0.trans (by dsimp [N]; push_cast; linarith)
  let x : ℕ → ℝ := fun k ↦ -B + (k : ℝ) * h
  have hx_mono : Monotone x := fun a b hab ↦
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hh_pos.le) (-B)
  have hx0 : x 0 = -B := by simp [x]
  have hxN : x N = B := by dsimp [x, h]; field_simp [hN_pos.ne']; ring
  let s : ℕ → ℝ := fun k ↦ (η (x (k + 1)) - η (x k)) / h
  have hξ_ex : ∀ k, ∃ ξ ∈ Ioo (x k) (x (k + 1)), deriv η ξ = s k := fun k ↦ by
    have hlt : x k < x (k + 1) := by dsimp [x]; push_cast; linarith
    have hmvt := exists_deriv_eq_slope η hlt hη_diff.continuous.continuousOn
      hη_diff.differentiableOn
    simpa [s, x, add_sub_add_left_eq_sub, ← sub_mul, Nat.cast_add, Nat.cast_one] using hmvt
  choose ξ hξ_mem hξ_eq using hξ_ex
  have hs_mono : ∀ i, 0 ≤ s (i + 1) - s i := fun i ↦ sub_nonneg.mpr <| by
    rw [← hξ_eq i, ← hξ_eq (i + 1)]
    exact hη'_mono ((hξ_mem i).2.le.trans (hξ_mem (i + 1)).1.le)
  let ηN : ℝ → ℝ := fun u ↦ η (x 0) + s 0 * (u - x 0) +
    (Finset.range (N - 1)).sum (fun i ↦ (s (i + 1) - s i) * (if x (i + 1) ≤ u then u - x (i + 1)
      else 0))
  let qN : ℝ → ℝ := fun u ↦ q (x 0) + s 0 * (f u - f (x 0)) +
    (Finset.range (N - 1)).sum (fun i ↦ (s (i + 1) - s i) * (if x (i + 1) ≤ u then
      f u - f (x (i + 1)) else 0))
  have happrox : ∀ u ∈ Icc (-B) B, |η u - ηN u| ≤ 2 * B * δ ∧ |q u - qN u| ≤ 2 * B * (δ * Mf) := by
    intro u hu
    let m : ℕ := min (N - 1) ⌊(u + B) / h⌋₊
    have hm_lt : m < N := Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) zero_lt_one)
    have huB_nn : 0 ≤ (u + B) / h := div_nonneg (by linarith [hu.1]) hh_pos.le
    have hu_mem : u ∈ Icc (x m) (x (m + 1)) := by
      refine ⟨?_, ?_⟩
      · rcases le_total (N - 1) ⌊(u + B) / h⌋₊ with htop | hbot
        · have hm_eq : m = N - 1 := min_eq_left htop
          have hge : ((N - 1 : ℕ) : ℝ) ≤ (u + B) / h := (Nat.le_floor_iff huB_nn).mp htop
          rw [le_div_iff₀ hh_pos] at hge; dsimp [x]; rw [hm_eq]; linarith
        · have hm_eq : m = ⌊(u + B) / h⌋₊ := min_eq_right hbot
          have hle : (⌊(u + B) / h⌋₊ : ℝ) ≤ (u + B) / h := Nat.floor_le huB_nn
          rw [le_div_iff₀ hh_pos] at hle; dsimp [x]; rw [hm_eq]; linarith
      · by_cases htop : m = N - 1
        · have h1 : m + 1 = N := by omega
          rw [h1, hxN]; exact hu.2
        · have hm_lt' : ⌊(u + B) / h⌋₊ < N - 1 := by
            by_contra hge; push Not at hge
            exact htop (min_eq_left hge)
          have hm_eq : m = ⌊(u + B) / h⌋₊ := min_eq_right hm_lt'.le
          have hlt : (u + B) / h < (⌊(u + B) / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one ((u + B) / h)
          rw [div_lt_iff₀ hh_pos] at hlt; dsimp [x]; rw [hm_eq]; push_cast; linarith
    have hsum_split : ∀ F : ℝ → ℝ, (Finset.range (N - 1)).sum (fun i ↦ (s (i + 1) - s i) *
        (if x (i + 1) ≤ u then F u - F (x (i + 1)) else 0)) =
        (Finset.range m).sum (fun i ↦ (s (i + 1) - s i) * (F u - F (x (i + 1)))) := fun F ↦ by
      have hm_le : m ≤ N - 1 := min_le_left _ _
      rw [← Finset.sum_range_add_sum_Ico _ hm_le]
      have htail0 : (Finset.Ico m (N - 1)).sum (fun i ↦ (s (i + 1) - s i) *
          (if x (i + 1) ≤ u then F u - F (x (i + 1)) else 0)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hmi : m + 1 ≤ i + 1 := Nat.succ_le_succ (Finset.mem_Ico.mp hi).1
          rcases eq_or_lt_of_le (hx_mono hmi) with heq | hlt
          · by_cases hle : x (i + 1) ≤ u
            · have hueq : u = x (i + 1) := le_antisymm (hu_mem.2.trans_eq heq) hle
              simp [hueq]
            · simp [hle]
          · simp [not_le_of_gt (hu_mem.2.trans_lt hlt)]
      rw [htail0, add_zero]
      exact Finset.sum_congr rfl fun i hi ↦ by
        have hle : x (i + 1) ≤ u :=
          (hx_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans hu_mem.1
        simp only [hle, ↓reduceIte]
    have hηN_eq : ηN u - η (x 0) = (Finset.range m).sum
        (fun j ↦ s j * (x (j + 1) - x j)) + s m * (u - x m) := by
      calc (η (x 0) + s 0 * (u - x 0) + (Finset.range (N - 1)).sum (fun i ↦ (s (i + 1) - s i) *
              (if x (i + 1) ≤ u then u - x (i + 1) else 0))) - η (x 0)
          = s 0 * (u - x 0) + (Finset.range m).sum (fun i ↦ (s (i + 1) - s i) *
              (u - x (i + 1))) := by rw [hsum_split (fun z ↦ z)]; ring
        _ = _ := hingeTelescope_eq (fun z ↦ z) x s m u
    have hqN_eq : qN u - q (x 0) = (Finset.range m).sum
        (fun j ↦ s j * (f (x (j + 1)) - f (x j))) + s m * (f u - f (x m)) := by
      calc (q (x 0) + s 0 * (f u - f (x 0)) + (Finset.range (N - 1)).sum (fun i ↦
              (s (i + 1) - s i) * (if x (i + 1) ≤ u then f u - f (x (i + 1)) else 0))) - q (x 0)
          = s 0 * (f u - f (x 0)) + (Finset.range m).sum (fun i ↦ (s (i + 1) - s i) *
              (f u - f (x (i + 1)))) := by rw [hsum_split f]; ring
        _ = _ := hingeTelescope_eq f x s m u
    have hderiv_η : ∀ j ≤ m, ∀ z ∈ Icc (x j) (x (j + 1)),
        |deriv η z - s j * deriv (fun w : ℝ ↦ w) z| ≤ δ :=
      fun j hj z hz ↦ by
        simp only [deriv_id'', mul_one, ← hξ_eq j]
        have hj1 : j + 1 ≤ N := Nat.succ_le_of_lt (lt_of_le_of_lt hj hm_lt)
        have hzB : z ∈ Icc (-B) B := ⟨hx0 ▸ (hx_mono (Nat.zero_le j)).trans hz.1,
          hz.2.trans (hxN ▸ hx_mono hj1)⟩
        have hξB : ξ j ∈ Icc (-B) B := ⟨hx0 ▸ (hx_mono (Nat.zero_le j)).trans (hξ_mem j).1.le,
          (hξ_mem j).2.le.trans (hxN ▸ hx_mono hj1)⟩
        have hdist : dist z (ξ j) < r := by
          rw [Real.dist_eq]
          have h1 : |z - ξ j| ≤ x (j + 1) - x j := abs_le.mpr
            ⟨by linarith [hz.1, (hξ_mem j).2], by linarith [hz.2, (hξ_mem j).1]⟩
          exact h1.trans_lt (by simpa [x, add_sub_add_left_eq_sub, ← sub_mul] using hh_lt_r)
        exact (by simpa [Real.dist_eq] using hr_uc z hzB (ξ j) hξB hdist : _ < δ).le
    have hderiv_q : ∀ j ≤ m, ∀ z ∈ Icc (x j) (x (j + 1)),
        |deriv q z - s j * deriv f z| ≤ δ * Mf := fun j hj z hz ↦ by
      have hj1 : j + 1 ≤ N := Nat.succ_le_of_lt (lt_of_le_of_lt hj hm_lt)
      have hzB : z ∈ Icc (-B) B := ⟨hx0 ▸ (hx_mono (Nat.zero_le j)).trans hz.1,
        hz.2.trans (hxN ▸ hx_mono hj1)⟩
      have h1 := hderiv_η j hj z hz; simp only [deriv_id'', mul_one] at h1
      rw [hq' z, ← sub_mul, abs_mul]
      exact mul_le_mul h1 (hMf z hzB) (abs_nonneg _) hδ_pos.le
    have hu_x0 : u - x 0 ≤ 2 * B := by rw [hx0]; linarith [hu.2]
    have hb1 := (secantApprox_sub_le differentiable_id hη_diff hx_mono hu_mem
      hderiv_η).trans (mul_le_mul_of_nonneg_left hu_x0 hδ_pos.le)
    have hb2 := (secantApprox_sub_le hf_diff hq_diff hx_mono
      hu_mem hderiv_q).trans (mul_le_mul_of_nonneg_left hu_x0 (mul_nonneg hδ_pos.le hMf_pos.le))
    dsimp only [id_eq] at hb1
    rw [← hηN_eq, show (η u - η (x 0)) - (ηN u - η (x 0)) = η u - ηN u by ring] at hb1
    rw [← hqN_eq, show (q u - q (x 0)) - (qN u - q (x 0)) = q u - qN u by ring] at hb2
    exact ⟨hb1.trans_eq (mul_comm _ _), hb2.trans_eq (mul_comm _ _)⟩
  have hsum_cont : ∀ (k : ℕ) (g : ℕ → ℝ → ℝ), (∀ i, Continuous (g i)) →
      Continuous (fun u ↦ (Finset.range k).sum (fun i ↦ g i u)) := fun k g hg ↦ by
    induction k with
    | zero => simpa using continuous_const
    | succ k ih => simp only [Finset.sum_range_succ]; exact ih.add (hg k)
  have hηN_cont : Continuous ηN :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).add
      (hsum_cont (N - 1) _ fun i ↦ continuous_const.mul <|
        Continuous.if_le (continuous_id.sub continuous_const) continuous_const continuous_const
          continuous_id fun u hu ↦ by linarith)
  have hqN_cont : Continuous qN :=
    (continuous_const.add (continuous_const.mul (hf.continuous.sub continuous_const))).add
      (hsum_cont (N - 1) _ fun i ↦ continuous_const.mul <|
        Continuous.if_le (hf.continuous.sub continuous_const) continuous_const continuous_const
          continuous_id fun u hu ↦ by rw [hu, sub_self])
  have hN_nonneg : 0 ≤ ∫ p in D, (ηN (v p.1 p.2) * dt p + qN (v p.1 p.2) * dx p) := by
    have hbase0 : ∫ p in D, ((η (x 0) + s 0 * (v p.1 p.2 - x 0)) * dt p +
        (q (x 0) + s 0 * (f (v p.1 p.2) - f (x 0))) * dx p) = 0 := by
      have hc_int : IntegrableOn (fun p ↦ (η (x 0) - s 0 * x 0) * dt p +
          (q (x 0) - s 0 * f (x 0)) * dx p) D volume := (hdt.const_mul _).add (hdx.const_mul _)
      have hl_int := (hint_cont (fun u ↦ u) f continuous_id hf.continuous).const_mul (s 0)
      have heq_p : (fun p : ℝ × ℝ ↦ (η (x 0) + s 0 * (v p.1 p.2 - x 0)) * dt p +
          (q (x 0) + s 0 * (f (v p.1 p.2) - f (x 0))) * dx p) = fun p ↦
          ((η (x 0) - s 0 * x 0) * dt p + (q (x 0) - s 0 * f (x 0)) * dx p) +
            s 0 * (v p.1 p.2 * dt p + f (v p.1 p.2) * dx p) := funext fun p ↦ by ring
      rw [heq_p, integral_add hc_int hl_int, integral_add (hdt.const_mul _) (hdx.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_deriv_t_smoothCompactTest_eq_zero hs,
        integral_deriv_x_smoothCompactTest_eq_zero hs, hweak.2.2.2 φ hs]; ring
    have hterm_int : ∀ i, IntegrableOn (fun p ↦ (s (i + 1) - s i) *
        ((if x (i + 1) ≤ v p.1 p.2 then v p.1 p.2 - x (i + 1) else 0) * dt p +
          (if x (i + 1) ≤ v p.1 p.2 then f (v p.1 p.2) - f (x (i + 1)) else 0) * dx p))
        D volume := fun i ↦ (hint_cont
      (fun u ↦ if x (i + 1) ≤ u then u - x (i + 1) else 0)
      (fun u ↦ if x (i + 1) ≤ u then f u - f (x (i + 1)) else 0)
      (Continuous.if_le (continuous_id.sub continuous_const) continuous_const continuous_const
        continuous_id fun u hu ↦ by linarith)
      (Continuous.if_le (hf.continuous.sub continuous_const) continuous_const continuous_const
        continuous_id fun u hu ↦ by rw [hu, sub_self])).const_mul _
    have hsum_int_nonneg : ∀ k : ℕ, IntegrableOn (fun p ↦ (Finset.range k).sum (fun i ↦
        (s (i + 1) - s i) * ((if x (i + 1) ≤ v p.1 p.2 then v p.1 p.2 - x (i + 1) else 0) * dt p +
          (if x (i + 1) ≤ v p.1 p.2 then f (v p.1 p.2) - f (x (i + 1)) else 0) * dx p))) D volume ∧
        0 ≤ ∫ p in D, (Finset.range k).sum (fun i ↦ (s (i + 1) - s i) *
          ((if x (i + 1) ≤ v p.1 p.2 then v p.1 p.2 - x (i + 1) else 0) * dt p +
            (if x (i + 1) ≤ v p.1 p.2 then f (v p.1 p.2) - f (x (i + 1)) else 0) * dx p)) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hfn : (fun p : ℝ × ℝ ↦ (Finset.range (k + 1)).sum (fun i ↦ (s (i + 1) - s i) *
            ((if x (i + 1) ≤ v p.1 p.2 then v p.1 p.2 - x (i + 1) else 0) * dt p +
              (if x (i + 1) ≤ v p.1 p.2 then f (v p.1 p.2) - f (x (i + 1)) else 0) * dx p))) =
            fun p ↦ (Finset.range k).sum (fun i ↦ (s (i + 1) - s i) *
              ((if x (i + 1) ≤ v p.1 p.2 then v p.1 p.2 - x (i + 1) else 0) * dt p +
                (if x (i + 1) ≤ v p.1 p.2 then f (v p.1 p.2) - f (x (i + 1)) else 0) * dx p)) +
              (s (k + 1) - s k) *
                ((if x (k + 1) ≤ v p.1 p.2 then v p.1 p.2 - x (k + 1) else 0) * dt p +
                  (if x (k + 1) ≤ v p.1 p.2 then f (v p.1 p.2) - f (x (k + 1)) else 0) * dx p) :=
          funext fun _ ↦ Finset.sum_range_succ _ k
        rw [hfn]; refine ⟨ih.1.add (hterm_int k), ?_⟩
        rw [integral_add ih.1 (hterm_int k), integral_const_mul]
        exact add_nonneg ih.2 (mul_nonneg (hs_mono k) (hhinge_ineq (x (k + 1))))
    have hbase_int := hint_cont (fun u ↦ η (x 0) + s 0 * (u - x 0))
      (fun u ↦ q (x 0) + s 0 * (f u - f (x 0))) (by fun_prop)
      (continuous_const.add (continuous_const.mul (hf.continuous.sub continuous_const)))
    have hsplit : (fun p : ℝ × ℝ ↦ ηN (v p.1 p.2) * dt p + qN (v p.1 p.2) * dx p) = fun p ↦
        ((η (x 0) + s 0 * (v p.1 p.2 - x 0)) * dt p +
          (q (x 0) + s 0 * (f (v p.1 p.2) - f (x 0))) * dx p) +
        (Finset.range (N - 1)).sum (fun i ↦ (s (i + 1) - s i) *
          ((if x (i + 1) ≤ v p.1 p.2 then v p.1 p.2 - x (i + 1) else 0) * dt p +
            (if x (i + 1) ≤ v p.1 p.2 then f (v p.1 p.2) - f (x (i + 1)) else 0) * dx p)) :=
      funext fun p ↦ by
        have hsum_eq : ((Finset.range (N - 1)).sum (fun i ↦ (s (i + 1) - s i) *
            (if x (i + 1) ≤ v p.1 p.2 then v p.1 p.2 - x (i + 1) else 0))) * dt p +
          ((Finset.range (N - 1)).sum (fun i ↦ (s (i + 1) - s i) *
            (if x (i + 1) ≤ v p.1 p.2 then f (v p.1 p.2) - f (x (i + 1)) else 0))) * dx p =
          (Finset.range (N - 1)).sum (fun i ↦ (s (i + 1) - s i) *
            ((if x (i + 1) ≤ v p.1 p.2 then v p.1 p.2 - x (i + 1) else 0) * dt p +
              (if x (i + 1) ≤ v p.1 p.2 then f (v p.1 p.2) - f (x (i + 1)) else 0) * dx p)) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        dsimp [ηN, qN]; linarith
    obtain ⟨hsum_i, hsum_nn⟩ := hsum_int_nonneg (N - 1)
    rw [hsplit, integral_add hbase_int hsum_i, hbase0, zero_add]
    exact hsum_nn
  have herr : ∫ p in D, ((ηN (v p.1 p.2) - η (v p.1 p.2)) * dt p +
      (qN (v p.1 p.2) - q (v p.1 p.2)) * dx p) ≤ ε := by
    have hdiff_int : IntegrableOn (fun p ↦ (ηN (v p.1 p.2) - η (v p.1 p.2)) * dt p +
        (qN (v p.1 p.2) - q (v p.1 p.2)) * dx p) D volume :=
      hint_cont (fun u ↦ ηN u - η u) (fun u ↦ qN u - q u)
        (hηN_cont.sub hη_cd.continuous) (hqN_cont.sub hq_cd.continuous)
    have hdom_int : IntegrableOn (fun p ↦ (2 * B * δ) * |dt p| + (2 * B * (δ * Mf)) * |dx p|)
        D volume := (hdt.abs.const_mul _).add (hdx.abs.const_mul _)
    have hle := integral_mono_ae hdiff_int hdom_int (hae_v.mono fun p hp ↦ by
      obtain ⟨hbη, hbq⟩ := happrox (v p.1 p.2) hp
      rw [abs_sub_comm] at hbη hbq
      calc (ηN (v p.1 p.2) - η (v p.1 p.2)) * dt p + (qN (v p.1 p.2) - q (v p.1 p.2)) * dx p
          ≤ |(ηN (v p.1 p.2) - η (v p.1 p.2)) * dt p| +
              |(qN (v p.1 p.2) - q (v p.1 p.2)) * dx p| :=
            (le_abs_self _).trans (abs_add_le _ _)
        _ = |ηN (v p.1 p.2) - η (v p.1 p.2)| * |dt p| +
              |qN (v p.1 p.2) - q (v p.1 p.2)| * |dx p| := by rw [abs_mul, abs_mul]
        _ ≤ (2 * B * δ) * |dt p| + (2 * B * (δ * Mf)) * |dx p| :=
            add_le_add (mul_le_mul_of_nonneg_right hbη (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hbq (abs_nonneg _)))
    refine hle.trans ?_
    rw [integral_add (hdt.abs.const_mul _) (hdx.abs.const_mul _), integral_const_mul,
      integral_const_mul]
    have h1 : (2 * B * δ) * (∫ p in D, |dt p|) + (2 * B * (δ * Mf)) * (∫ p in D, |dx p|) ≤
        2 * B * δ * Cφ := by dsimp [Cφ]; nlinarith [hB_pos, hδ_pos]
    exact h1.trans_eq (by dsimp [δ]; field_simp [hB_pos.ne', hCφ_pos.ne'])
  have hsub_eq : ∫ p in D, ((ηN (v p.1 p.2) - η (v p.1 p.2)) * dt p +
      (qN (v p.1 p.2) - q (v p.1 p.2)) * dx p) =
      (∫ p in D, (ηN (v p.1 p.2) * dt p + qN (v p.1 p.2) * dx p)) -
        ∫ p in D, (η (v p.1 p.2) * dt p + q (v p.1 p.2) * dx p) := by
    rw [← integral_sub (hint_cont ηN qN hηN_cont hqN_cont)
      (hint_cont η q hη_cd.continuous hq_cd.continuous)]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp; ring)
  dsimp only [uncurry, D, dt, dx] at hN_nonneg herr hsub_eq ⊢
  linarith
/-! ### Section 2: Essential One-Sided Spatial Traces and Filippov Velocity Inclusion -/
/-- Essential right spatial trace `g(x+) = lim_{h → 0⁺} h⁻¹ ∫_x^{x+h} g(y) dy`. -/
noncomputable def essRightTrace (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) (fun h ↦ h⁻¹ * ∫ y in x..(x + h), g y)
/-- Essential left spatial trace `g(x-) = lim_{h → 0⁺} h⁻¹ ∫_{x-h}^x g(y) dy`. -/
noncomputable def essLeftTrace (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) (fun h ↦ h⁻¹ * ∫ y in (x - h)..x, g y)
lemma essRightTrace_def :
    essRightTrace = fun g x ↦ limUnder (𝓝[>] 0) (fun h ↦ h⁻¹ * ∫ y in x..(x + h), g y) := by rfl
lemma essLeftTrace_def :
    essLeftTrace = fun g x ↦ limUnder (𝓝[>] 0) (fun h ↦ h⁻¹ * ∫ y in (x - h)..x, g y) := by rfl
lemma essRightTrace_apply (g x) :
    essRightTrace g x = limUnder (𝓝[>] 0) (fun h ↦ h⁻¹ * ∫ y in x..(x + h), g y) := by rfl
lemma essLeftTrace_apply (g x) :
    essLeftTrace g x = limUnder (𝓝[>] 0) (fun h ↦ h⁻¹ * ∫ y in (x - h)..x, g y) := by rfl
lemma essRightTrace_eq_of_tendsto {g x l}
    (h : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ y in x..(x + h), g y) (𝓝[>] 0) (𝓝 l)) :
    essRightTrace g x = l := h.limUnder_eq
lemma essLeftTrace_eq_of_tendsto {g x l}
    (h : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ y in (x - h)..x, g y) (𝓝[>] 0) (𝓝 l)) :
    essLeftTrace g x = l := h.limUnder_eq
lemma essLeftTrace_eq_essRightTrace_comp_neg (g : ℝ → ℝ) (x : ℝ) :
    essLeftTrace g x = essRightTrace (fun y ↦ g (-y)) (-x) := by
  rw [essLeftTrace_apply, essRightTrace_apply]; congr 1; ext h
  rw [intervalIntegral.integral_comp_neg, neg_add_rev, neg_neg, add_comm (-h) x, ← sub_eq_add_neg]
/-- Almost-everywhere congruence invariance of `essRightTrace` at every spatial point `x`. -/
theorem essRightTrace_congr_ae {g₁ g₂ : ℝ → ℝ} (h : g₁ =ᵐ[volume] g₂) (x : ℝ) :
    essRightTrace g₁ x = essRightTrace g₂ x := by
  simp_rw [essRightTrace_apply, intervalIntegral.integral_congr_ae (h.mono fun _ hy _ ↦ hy)]
/-- Almost-everywhere congruence invariance of `essLeftTrace` at every spatial point `x`. -/
theorem essLeftTrace_congr_ae {g₁ g₂ : ℝ → ℝ} (h : g₁ =ᵐ[volume] g₂) (x : ℝ) :
    essLeftTrace g₁ x = essLeftTrace g₂ x := by
  simp_rw [essLeftTrace_apply, intervalIntegral.integral_congr_ae (h.mono fun _ hy _ ↦ hy)]
@[simp] lemma essRightTrace_eq_rightLimit {g} (hg : ConservationLaw.IsJumpContinuous g) (x : ℝ) :
    essRightTrace g x = ConservationLaw.rightLimit g x :=
  essRightTrace_eq_of_tendsto (by simpa using ConservationLaw.tendsto_avg_right_sub_nhdsGT 0 x hg)
@[simp] lemma essLeftTrace_eq_leftLimit {g} (hg : ConservationLaw.IsJumpContinuous g) (x : ℝ) :
    essLeftTrace g x = ConservationLaw.leftLimit g x :=
  essLeftTrace_eq_of_tendsto (by simpa using ConservationLaw.tendsto_avg_left_add_nhdsGT 0 x hg)
@[simp] lemma essRightTrace_const (c x : ℝ) : essRightTrace (fun _ ↦ c) x = c :=
  essRightTrace_eq_of_tendsto <| tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ) < h); simp [hh.ne']
@[simp] lemma essLeftTrace_const (c x : ℝ) : essLeftTrace (fun _ ↦ c) x = c := by
  rw [essLeftTrace_eq_essRightTrace_comp_neg, essRightTrace_const]
lemma essRightTrace_of_continuousAt {g x} (hg : LocallyIntegrable g volume) (hc : ContinuousAt g x)
    : essRightTrace g x = g x := essRightTrace_eq_of_tendsto
  (ConservationLaw.tendsto_inv_mul_intervalIntegral_add_nhdsGT hg (hc.tendsto.mono_left
    nhdsWithin_le_nhds))
lemma essLeftTrace_of_continuousAt {g x} (hg : LocallyIntegrable g volume) (hc : ContinuousAt g x) :
    essLeftTrace g x = g x := essLeftTrace_eq_of_tendsto
  (ConservationLaw.tendsto_inv_mul_intervalIntegral_sub_nhdsGT hg (hc.tendsto.mono_left
    nhdsWithin_le_nhds))
private lemma intervalAvg_mem_Icc {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) {a b m M : ℝ}
    (hab : 0 < b - a) (hbd : ∀ᵐ y ∂volume, g y ∈ Icc m M) :
    (b - a)⁻¹ * (∫ y in a..b, g y) ∈ Icc m M := by
  have hi : IntervalIntegrable g volume a b :=
    (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hlo := intervalIntegral.integral_mono_ae_restrict (by linarith) intervalIntegrable_const hi
    (ae_restrict_of_ae (hbd.mono fun _ hy ↦ hy.1))
  have hhi := intervalIntegral.integral_mono_ae_restrict (by linarith) hi intervalIntegrable_const
    (ae_restrict_of_ae (hbd.mono fun _ hy ↦ hy.2))
  exact ⟨(by simp [hab.ne'] : m = (b - a)⁻¹ * ∫ _ in a..b, m).trans_le (mul_le_mul_of_nonneg_left
    hlo (inv_nonneg.mpr hab.le)), (mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hab.le)).trans_eq
      (by simp [hab.ne'])⟩
/-- Every locally integrable `g` with `TauCeti.totalVariationOn volume ⊤ g < ⊤` has convergent left
and right integral-average traces at every `x : ℝ`, preserving a.e. `Icc m M` bounds. -/
theorem exists_tendsto_essTraces_of_totalVariationOn_lt_top {g : ℝ → ℝ}
    (hg_loc : LocallyIntegrable g volume) (hg_tv : TauCeti.totalVariationOn volume ⊤ g < ⊤)
    (x : ℝ) : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ y in x..(x + h), g y) (𝓝[>] 0) (𝓝 (essRightTrace g x)) ∧
      Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ y in (x - h)..x, g y) (𝓝[>] 0) (𝓝 (essLeftTrace g x)) ∧
      ∀ m M : ℝ, (∀ᵐ y ∂volume, g y ∈ Icc m M) →
        essRightTrace g x ∈ Icc m M ∧ essLeftTrace g x ∈ Icc m M := by
  let U : Set ℝ := Ioo (x - 1) (x + 1)
  have hUn : U ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hfinU := (TauCeti.totalVariationOn_mono
    (le_top : (⟨U, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤ ⊤)).trans_lt hg_tv
  obtain ⟨gR, hgR_ae, -, hgR_ev⟩ := TauCeti.exists_ae_eq_rightContinuous_eVariationOn_Ioo
    (by linarith : x - 1 < x + 1) (hg_loc.locallyIntegrableOn U) hfinU
  have hbv : BoundedVariationOn gR U := (hgR_ev.trans_lt hfinU).ne
  obtain ⟨lR, hlR⟩ := hbv.exists_tendsto_right x; obtain ⟨lL, hlL⟩ := hbv.exists_tendsto_left x
  rw [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hUn)] at hlR hlL
  let gCut := U.indicator gR; have heq : gR =ᶠ[𝓝 x] gCut :=
    Filter.eventually_of_mem hUn fun _ h ↦ (indicator_of_mem h _).symm
  have hgCut : LocallyIntegrable gCut volume := ((integrable_indicator_iff
    isOpen_Ioo.measurableSet).mpr <| ((hg_loc.integrableOn_isCompact isCompact_Icc).mono_set
      Ioo_subset_Icc_self).congr_fun_ae hgR_ae.symm).locallyIntegrable
  have hint : ∀ a b, uIoc a b ⊆ U → ∫ y in a..b, gCut y = ∫ y in a..b, g y := fun a b hsub ↦
    intervalIntegral.integral_congr_ae <| ae_imp_of_ae_restrict <| by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hgR_ae,
        ae_restrict_mem measurableSet_uIoc] with y hy hm
      exact (indicator_of_mem (hsub hm) _).trans hy
  have hR := (ConservationLaw.tendsto_inv_mul_intervalIntegral_add_nhdsGT hgCut
    (hlR.congr' (eventually_nhdsWithin_of_eventually_nhds heq))).congr' <| by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h ⟨_, _⟩; rw [hint x (x + h)
        (by rw [uIoc_of_le (by linarith)]; exact fun _ ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩)]
  have hL := (ConservationLaw.tendsto_inv_mul_intervalIntegral_sub_nhdsGT hgCut
    (hlL.congr' (eventually_nhdsWithin_of_eventually_nhds heq))).congr' <| by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h ⟨_, _⟩; rw [hint (x - h) x
        (by rw [uIoc_of_le (by linarith)]; exact fun _ ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩)]
  rw [← essRightTrace_eq_of_tendsto hR] at hR; rw [← essLeftTrace_eq_of_tendsto hL] at hL
  refine ⟨hR, hL, fun m M hbd ↦ ⟨isClosed_Icc.mem_of_tendsto hR ?_,
    isClosed_Icc.mem_of_tendsto hL ?_⟩⟩ <;>
      filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ) < h)
  · simpa using intervalAvg_mem_Icc hg_loc (a := x) (b := x + h) (by simpa using hh) hbd
  · simpa using intervalAvg_mem_Icc hg_loc (a := x - h) (b := x) (by simpa using hh) hbd
lemma essRightTrace_neg {g : ℝ → ℝ} (hg_loc : LocallyIntegrable g volume)
    (hg_tv : TauCeti.totalVariationOn volume ⊤ g < ⊤) (x : ℝ) :
    essRightTrace (-g) x = -essRightTrace g x :=
  essRightTrace_eq_of_tendsto <| by simpa [Pi.neg_apply, intervalIntegral.integral_neg, mul_neg]
    using (exists_tendsto_essTraces_of_totalVariationOn_lt_top hg_loc hg_tv x).1.neg
lemma essLeftTrace_neg {g : ℝ → ℝ} (hg_loc : LocallyIntegrable g volume)
    (hg_tv : TauCeti.totalVariationOn volume ⊤ g < ⊤) (x : ℝ) :
    essLeftTrace (-g) x = -essLeftTrace g x :=
  essLeftTrace_eq_of_tendsto <| by simpa [Pi.neg_apply, intervalIntegral.integral_neg, mul_neg]
    using (exists_tendsto_essTraces_of_totalVariationOn_lt_top hg_loc hg_tv x).2.1.neg
/-- Velocity-field assumption in the strictly convex flux regime: continuous, bounded, monotone. -/
def SatisfiesVelocityConvexAssump (w : ℝ → ℝ) : Prop :=
  Continuous w ∧ IsBounded (range w) ∧ Monotone w
/-- Velocity-field assumption in the strictly concave flux regime: continuous, bounded, antitone. -/
def SatisfiesVelocityConcaveAssump (w : ℝ → ℝ) : Prop :=
  Continuous w ∧ IsBounded (range w) ∧ Antitone w
/-- Unified velocity-field assumption parameterized by flux convexity (`isConvex : Bool`). -/
def SatisfiesGenVelocityAssump (isConvex : Bool) (w : ℝ → ℝ) : Prop :=
  if isConvex then SatisfiesVelocityConvexAssump w else SatisfiesVelocityConcaveAssump w
lemma satisfiesVelocityConvexAssump_def (w) :
    SatisfiesVelocityConvexAssump w = (Continuous w ∧ IsBounded (range w) ∧ Monotone w) := by rfl
lemma satisfiesVelocityConcaveAssump_def (w) :
    SatisfiesVelocityConcaveAssump w = (Continuous w ∧ IsBounded (range w) ∧ Antitone w) := by rfl
lemma satisfiesGenVelocityAssump_def (b w) : SatisfiesGenVelocityAssump b w =
    (if b then SatisfiesVelocityConvexAssump w else SatisfiesVelocityConcaveAssump w) := by rfl
@[simp, grind =] lemma satisfiesVelocityConvexAssump_iff {w} :
    SatisfiesVelocityConvexAssump w ↔ Continuous w ∧ IsBounded (range w) ∧ Monotone w := by rfl
@[simp, grind =] lemma satisfiesVelocityConcaveAssump_iff {w} :
    SatisfiesVelocityConcaveAssump w ↔ Continuous w ∧ IsBounded (range w) ∧ Antitone w := by rfl
@[simp, grind =] lemma satisfiesGenVelocityAssump_true_iff {w} :
    SatisfiesGenVelocityAssump true w ↔ Continuous w ∧ IsBounded (range w) ∧ Monotone w := by rfl
@[simp, grind =] lemma satisfiesGenVelocityAssump_false_iff {w} :
    SatisfiesGenVelocityAssump false w ↔ Continuous w ∧ IsBounded (range w) ∧ Antitone w := by rfl
/-- Filippov velocity interval `ODE.filippovInterval (w (v(x+, t))) (w (v(x-, t)))`. -/
noncomputable def filippovVelSet (w : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) : Set ℝ :=
  ODE.filippovInterval (w (essRightTrace (v t) x)) (w (essLeftTrace (v t) x))
lemma filippovVelSet_def : filippovVelSet = fun w v t x ↦
    ODE.filippovInterval (w (essRightTrace (v t) x)) (w (essLeftTrace (v t) x)) := by rfl
@[simp, grind =] lemma filippovVelSet_apply (w v t x) : filippovVelSet w v t x =
    ODE.filippovInterval (w (essRightTrace (v t) x)) (w (essLeftTrace (v t) x)) := by rfl
lemma filippovVelSet_eq_Icc_of_le {w v t x}
    (hle : w (essRightTrace (v t) x) ≤ w (essLeftTrace (v t) x)) : filippovVelSet w v t x =
      Icc (w (essRightTrace (v t) x)) (w (essLeftTrace (v t) x)) := by
  rw [filippovVelSet_apply, ODE.filippovInterval_of_le hle]
/-- Flipped-endpoint interval `[w(v(x-, t)), w(v(x+, t))]` on essential spatial traces. -/
noncomputable def literalConcaveFilippovSet (w : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) : Set ℝ :=
  Icc (w (essLeftTrace (v t) x)) (w (essRightTrace (v t) x))
lemma literalConcaveFilippovSet_def : literalConcaveFilippovSet = fun w v t x ↦
    Icc (w (essLeftTrace (v t) x)) (w (essRightTrace (v t) x)) := by rfl
@[simp, grind =] lemma literalConcaveFilippovSet_apply (w v t x) : literalConcaveFilippovSet w v t x
    = Icc (w (essLeftTrace (v t) x)) (w (essRightTrace (v t) x)) := by rfl
/-- Finite-horizon Filippov particle trajectory on `[t₀, T]` starting at `z t₀ = x₀`. -/
def IsFilippovTrajectoryOn (w : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (t₀ T x₀ : ℝ) (z : ℝ → ℝ) : Prop :=
  z t₀ = x₀ ∧ ODE.IsNonautDiffInclusionSolOn (filippovVelSet w v) t₀ T z
/-- Global forward Filippov particle trajectory on `[t₀, ∞)` starting at `z t₀ = x₀`. -/
def IsFilippovTrajectoryFrom (w : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (t₀ x₀ : ℝ) (z : ℝ → ℝ) : Prop :=
  z t₀ = x₀ ∧ ODE.IsNonautDiffInclusionSolFrom (filippovVelSet w v) t₀ z
lemma isFilippovTrajectoryOn_def (w v t₀ T x₀ z) : IsFilippovTrajectoryOn w v t₀ T x₀ z =
    (z t₀ = x₀ ∧ ODE.IsNonautDiffInclusionSolOn (filippovVelSet w v) t₀ T z) := by rfl
lemma isFilippovTrajectoryFrom_def (w v t₀ x₀ z) : IsFilippovTrajectoryFrom w v t₀ x₀ z =
    (z t₀ = x₀ ∧ ODE.IsNonautDiffInclusionSolFrom (filippovVelSet w v) t₀ z) := by rfl
@[simp, grind =] lemma isFilippovTrajectoryOn_iff {w v t₀ T x₀ z} : IsFilippovTrajectoryOn w v t₀ T
    x₀ z ↔ z t₀ = x₀ ∧ ODE.IsNonautDiffInclusionSolOn (filippovVelSet w v) t₀ T z := by rfl
@[simp, grind =] lemma isFilippovTrajectoryFrom_iff {w v t₀ x₀ z} : IsFilippovTrajectoryFrom w v t₀
    x₀ z ↔ z t₀ = x₀ ∧ ODE.IsNonautDiffInclusionSolFrom (filippovVelSet w v) t₀ z := by rfl
lemma IsFilippovTrajectoryFrom.on_Icc {w v t₀ T x₀ z}
    (hz : IsFilippovTrajectoryFrom w v t₀ x₀ z) (hT : t₀ < T) :
    IsFilippovTrajectoryOn w v t₀ T x₀ z := ⟨hz.1, hz.2.2 T hT⟩
/-- Closed `δ`-neighborhood `K^δ = {x ∈ ℝ | ∃ y ∈ K, |y - x| ≤ δ}` of `K ⊆ ℝ`. -/
def closedDeltaNeighborhood (δ : ℝ) (K : Set ℝ) : Set ℝ := {x : ℝ | ∃ y ∈ K, |y - x| ≤ δ}
lemma closedDeltaNeighborhood_def (δ K) :
    closedDeltaNeighborhood δ K = {x : ℝ | ∃ y ∈ K, |y - x| ≤ δ} := by rfl
@[simp, grind =] lemma mem_closedDeltaNeighborhood_iff {δ K x} :
    x ∈ closedDeltaNeighborhood δ K ↔ ∃ y ∈ K, |y - x| ≤ δ := by rfl
/-- For nonempty closed `K ⊆ ℝ`, `closedDeltaNeighborhood δ K` equals `{x | infDist x K ≤ δ}`. -/
theorem closedDeltaNeighborhood_eq_infDist (δ : ℝ) {K : Set ℝ} (hKne : K.Nonempty)
    (hKcl : IsClosed K) : closedDeltaNeighborhood δ K = {x : ℝ | infDist x K ≤ δ} := by
  ext x; simp only [mem_closedDeltaNeighborhood_iff, mem_ofPred_eq]
  refine ⟨fun ⟨y, hyK, hyx⟩ ↦ (infDist_le_dist_of_mem hyK).trans
    (by rwa [Real.dist_eq, abs_sub_comm]), fun hinf ↦ ?_⟩
  obtain ⟨y, hyK, heq⟩ := hKcl.exists_infDist_eq_dist hKne x
  exact ⟨y, hyK, by rwa [← abs_sub_comm, ← Real.dist_eq, ← heq]⟩
/-- Finite-horizon `δ`-approximate Filippov trajectory on `[t₀, T]`. -/
def IsDeltaFilippovTrajectoryOn (δ : ℝ) (w : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (t₀ T : ℝ) (y : ℝ → ℝ) : Prop
  := ODE.IsAbsolutelyContinuousOn y t₀ T ∧ ∀ᵐ t ∂(volume.restrict (Icc t₀ T)), deriv y t ∈
    closedDeltaNeighborhood δ (⋃ x ∈ closedDeltaNeighborhood δ {y t}, filippovVelSet w v t x)
lemma isDeltaFilippovTrajectoryOn_def (δ w v t₀ T y) : IsDeltaFilippovTrajectoryOn δ w v t₀ T y =
    (ODE.IsAbsolutelyContinuousOn y t₀ T ∧ ∀ᵐ t ∂(volume.restrict (Icc t₀ T)), deriv y t ∈
      closedDeltaNeighborhood δ (⋃ x ∈ closedDeltaNeighborhood δ {y t},
        filippovVelSet w v t x)) := by rfl
@[simp, grind =] lemma isDeltaFilippovTrajectoryOn_iff {δ w v t₀ T y} :
    IsDeltaFilippovTrajectoryOn δ w v t₀ T y ↔ ODE.IsAbsolutelyContinuousOn y t₀ T ∧
      ∀ᵐ t ∂(volume.restrict (Icc t₀ T)), deriv y t ∈ closedDeltaNeighborhood δ
        (⋃ x ∈ closedDeltaNeighborhood δ {y t}, filippovVelSet w v t x) := by rfl
/-- Equivalence between `IsDeltaFilippovTrajectoryOn` and `ODE.IsDeltaNonautDiffInclusionSolOn`. -/
theorem isDeltaFilippovTrajectoryOn_iff_isDeltaNonautDiffInclusionSolOn {δ w v t₀ T} (hT : t₀ ≤ T)
    {y} : IsDeltaFilippovTrajectoryOn δ w v t₀ T y ↔
      ODE.IsDeltaNonautDiffInclusionSolOn (filippovVelSet w v) δ t₀ T y := by
  rw [isDeltaFilippovTrajectoryOn_iff, ODE.isDeltaNonautDiffInclusionSolOn_iff]
  have hpt : ∀ t u_t : ℝ, u_t ∈ closedDeltaNeighborhood δ
      (⋃ x ∈ closedDeltaNeighborhood δ {y t}, filippovVelSet w v t x) ↔
      ∃ x ∈ closedBall (y t) δ, ∃ ξ ∈ filippovVelSet w v t x, ‖u_t - ξ‖ ≤ δ := fun t u_t ↦ by
    simp only [mem_closedDeltaNeighborhood_iff, mem_iUnion, mem_singleton_iff, exists_eq_left,
      mem_closedBall, Real.dist_eq, Real.norm_eq_abs, abs_sub_comm (y t), abs_sub_comm u_t]
    exact ⟨fun ⟨ξ, ⟨x, hx, hξ⟩, hu⟩ ↦ ⟨x, hx, ξ, hξ, hu⟩,
      fun ⟨x, hx, ξ, hξ, hu⟩ ↦ ⟨ξ, ⟨x, hx, hξ⟩, hu⟩⟩
  refine ⟨fun ⟨⟨u, hi, hr⟩, hae⟩ ↦ ⟨⟨u, hi, hr⟩, u, hi, hr, ?_⟩,
    fun ⟨hy, u, hi, hr, hae⟩ ↦ ⟨hy, ?_⟩⟩ <;>
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT hi hr, hae] with t hd hm
  · exact (hpt t (u t)).mp (hd.deriv ▸ hm)
  · exact hd.deriv.symm ▸ (hpt t (u t)).mpr hm
/-- Strict shock-speed separation (`s < min (w vL) (w vR)` or `max (w vL) (w vR) < s`). -/
def SatisfiesShockSpeedStrict (f w : ℝ → ℝ) (u v : ℝ) : Prop :=
  rankineHugoniotSpeed f u v < min (w u) (w v) ∨ max (w u) (w v) < rankineHugoniotSpeed f u v
lemma satisfiesShockSpeedStrict_def (f w vL vR) : SatisfiesShockSpeedStrict f w vL vR =
    (rankineHugoniotSpeed f vL vR < min (w vL) (w vR) ∨
      max (w vL) (w vR) < rankineHugoniotSpeed f vL vR) := by rfl
@[simp, grind =] lemma satisfiesShockSpeedStrict_iff {f w vL vR} :
    SatisfiesShockSpeedStrict f w vL vR ↔ rankineHugoniotSpeed f vL vR < min (w vL) (w vR) ∨
      max (w vL) (w vR) < rankineHugoniotSpeed f vL vR := by rfl
lemma satisfiesShockSpeedStrict_comm (f w : ℝ → ℝ) (vL vR : ℝ) :
    SatisfiesShockSpeedStrict f w vL vR ↔ SatisfiesShockSpeedStrict f w vR vL := by
  simp only [satisfiesShockSpeedStrict_iff, rankineHugoniotSpeed_comm f vL vR, min_comm, max_comm]
/-! ### Section 3: Traffic Flow Speed Class `Λ` and Anchored Lipschitz Normed Space -/
/-- Lighthill–Whitham–Richards (LWR) traffic flux `f(ρ) = ρ * w(ρ)`. -/
def trafficFlux (w : ℝ → ℝ) (ρ : ℝ) : ℝ := ρ * w ρ
lemma trafficFlux_def : trafficFlux = fun w ρ ↦ ρ * w ρ := by rfl
@[simp, grind =] lemma trafficFlux_apply (w ρ) : trafficFlux w ρ = ρ * w ρ := by rfl
/-- Nonnegativity and `L`-upper bound on `[0, 1]` for antitone `L`-Lipschitz `w` with `w 1 = 0`. -/
theorem nonneg_and_le_of_antitoneOn_lipschitzOnWith {w : ℝ → ℝ} {L : ℝ≥0}
    (hw_anti : AntitoneOn w (Icc 0 1)) (hw1 : w 1 = 0) (hw_lip : LipschitzOnWith L w (Icc 0 1))
    {ρ : ℝ} (hρ : ρ ∈ Icc 0 1) : 0 ≤ w ρ ∧ w ρ ≤ (L : ℝ) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hnn : 0 ≤ w ρ := hw1 ▸ hw_anti hρ h1 hρ.2; have hd := hw_lip.dist_le_mul ρ hρ 1 h1
  rw [hw1, Real.dist_eq, sub_zero, abs_of_nonneg hnn, Real.dist_eq,
    abs_of_nonpos (by linarith [hρ.2])] at hd
  exact ⟨hnn, hd.trans (mul_le_of_le_one_right L.coe_nonneg (by linarith [hρ.1]))⟩
/-- Exact `L`-Lipschitz bound on `[0, 1]` for `trafficFlux w`. -/
theorem lipschitzOnWith_trafficFlux {w : ℝ → ℝ} {L : ℝ≥0}
    (hw_anti : AntitoneOn w (Icc 0 1)) (hw1 : w 1 = 0) (hw_lip : LipschitzOnWith L w (Icc 0 1)) :
    LipschitzOnWith L (trafficFlux w) (Icc 0 1) := by
  have hbd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ≤ v →
      |trafficFlux w u - trafficFlux w v| ≤ (L : ℝ) * (v - u) := fun u hu v hv huv ↦ by
    have hwv := nonneg_and_le_of_antitoneOn_lipschitzOnWith hw_anti hw1 hw_lip hv
    have hw_uv : w v ≤ w u := hw_anti hu hv huv; have hd := hw_lip.dist_le_mul u hu v hv
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw_uv), Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] at hd; rw [trafficFlux_apply, trafficFlux_apply]
    exact abs_le.mpr ⟨by linarith [mul_nonneg hu.1 (sub_nonneg.mpr hw_uv),
        (mul_le_mul_of_nonneg_left hwv.2 (sub_nonneg.mpr huv)).trans_eq (mul_comm _ _)],
      by linarith [mul_nonneg (sub_nonneg.mpr huv) hwv.1,
        (mul_le_mul hu.2 hd (sub_nonneg.mpr hw_uv) zero_le_one).trans_eq (one_mul _)]⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_; rcases le_total x y with h | h
  · simp_rw [Real.dist_eq]; rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hbd _ hx _ hy h
  · rw [Real.dist_eq, abs_sub_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hbd y hy x hx h
/-- Uniform supremum bound `|w₁ ρ - w₂ ρ| ≤ ε` on `[0, 1]` from `w₁ 1 = w₂ 1 = 0`. -/
theorem abs_sub_le_of_lipschitzOnWith_sub {w₁ w₂ : ℝ → ℝ} {ε : ℝ≥0}
    (hw₁ : w₁ 1 = 0) (hw₂ : w₂ 1 = 0) (hlip : LipschitzOnWith ε (w₁ - w₂) (Icc 0 1))
    {ρ : ℝ} (hρ : ρ ∈ Icc 0 1) : |w₁ ρ - w₂ ρ| ≤ (ε : ℝ) := by
  have hd := hlip.dist_le_mul ρ hρ 1 ⟨zero_le_one, le_rfl⟩
  simp only [Pi.sub_apply, hw₁, hw₂, sub_zero, Real.dist_eq] at hd
  rw [show |ρ - 1| = 1 - ρ by rw [abs_of_nonpos (by linarith [hρ.2])]; ring] at hd
  exact hd.trans (mul_le_of_le_one_right ε.coe_nonneg (by linarith [hρ.1]))
/-- `(2 * ε)`-Lipschitz flux difference stability on `[0, 1]` for `1`-anchored speed profiles. -/
theorem lipschitzOnWith_trafficFlux_sub {w₁ w₂ : ℝ → ℝ} {ε : ℝ≥0}
    (hw₁ : w₁ 1 = 0) (hw₂ : w₂ 1 = 0) (hlip : LipschitzOnWith ε (w₁ - w₂) (Icc 0 1)) :
    LipschitzOnWith (2 * ε) (trafficFlux w₁ - trafficFlux w₂) (Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hdy := abs_sub_le_of_lipschitzOnWith_sub hw₁ hw₂ hlip hy
  have hdxy : |(w₁ x - w₂ x) - (w₁ y - w₂ y)| ≤ (ε : ℝ) * |x - y| := by
    simpa only [Pi.sub_apply, Real.dist_eq] using hlip.dist_le_mul x hx y hy
  rw [Real.dist_eq, Real.dist_eq, show (trafficFlux w₁ - trafficFlux w₂) x -
      (trafficFlux w₁ - trafficFlux w₂) y = x * ((w₁ x - w₂ x) - (w₁ y - w₂ y)) +
        (x - y) * (w₁ y - w₂ y) by simp only [Pi.sub_apply, trafficFlux_apply]; ring,
    NNReal.coe_mul, NNReal.coe_ofNat]
  have htri := (abs_add_le (x * ((w₁ x - w₂ x) - (w₁ y - w₂ y))) ((x - y) * (w₁ y - w₂ y))).trans
    (by rw [abs_mul, abs_mul, abs_of_nonneg hx.1])
  linarith [mul_le_mul hx.2 hdxy (abs_nonneg ((w₁ x - w₂ x) - (w₁ y - w₂ y))) zero_le_one,
    mul_le_mul_of_nonneg_left hdy (abs_nonneg (x - y))]
/-- Projection `clampUnit ρ = max 0 (min 1 ρ)` clamping `ℝ` onto `[0, 1]`. -/
def clampUnit (ρ : ℝ) : ℝ := max 0 (min 1 ρ)
lemma clampUnit_def : clampUnit = fun ρ ↦ max 0 (min 1 ρ) := by rfl
@[grind =] lemma clampUnit_apply (ρ : ℝ) : clampUnit ρ = max 0 (min 1 ρ) := by rfl
lemma clampUnit_mem_Icc (ρ : ℝ) : clampUnit ρ ∈ Icc 0 1 :=
  ⟨le_max_left 0 (min 1 ρ), max_le zero_le_one (min_le_left 1 ρ)⟩
@[simp] lemma clampUnit_eq_self {ρ : ℝ} (hρ : ρ ∈ Icc 0 1) : clampUnit ρ = ρ := by
  rw [clampUnit_apply, min_eq_right hρ.2, max_eq_right hρ.1]
lemma lipschitzWith_clampUnit : LipschitzWith 1 clampUnit := by
  simpa [clampUnit_def] using
    (LipschitzWith.const (0 : ℝ)).max ((LipschitzWith.const (1 : ℝ)).min LipschitzWith.id)
/-- Admissible traffic car-speed profile predicate on `[0, 1]`. -/
def IsTrafficSpeed (w : ℝ → ℝ) : Prop :=
  StrictAntiOn w (Icc 0 1) ∧ w 1 = 0 ∧ ∃ L : ℝ≥0, LipschitzOnWith L w (Icc 0 1)
lemma isTrafficSpeed_def (w) : IsTrafficSpeed w =
    (StrictAntiOn w (Icc 0 1) ∧ w 1 = 0 ∧ ∃ L : ℝ≥0, LipschitzOnWith L w (Icc 0 1)) := by rfl
@[simp, grind =] lemma isTrafficSpeed_iff {w} : IsTrafficSpeed w ↔
    StrictAntiOn w (Icc 0 1) ∧ w 1 = 0 ∧ ∃ L : ℝ≥0, LipschitzOnWith L w (Icc 0 1) := by rfl
private lemma lipschitzWith_trafficFlux_clamp_aux {g : ℝ → ℝ} {K : ℝ≥0} (hg1 : g 1 = 0)
    (hg0 : |g 0| ≤ (K : ℝ)) (hmid : LipschitzOnWith K (trafficFlux g) (Icc 0 1)) :
    LipschitzWith K (trafficFlux (g ∘ clampUnit)) := by
  let F := trafficFlux (g ∘ clampUnit)
  have hdec : ∀ z, F z = min 0 z * g 0 + trafficFlux g (clampUnit z) := fun z ↦ by
    rcases le_total z 0 with h0 | h0
    · simp [F, clampUnit_apply, h0.trans zero_le_one, h0]
    rcases le_total z 1 with h1 | h1
    · simp [F, h0, h1]
    · simp [F, clampUnit_apply, hg1, h0, h1]
  have hsum : ∀ z, min 0 z + clampUnit z = min 1 z := fun z ↦ by
    rcases le_total z 0 with hz | hz
    · simp [clampUnit_apply, min_eq_right hz, min_eq_right (hz.trans zero_le_one), max_eq_left hz]
    · simp [clampUnit_apply, min_eq_left hz, max_eq_right (le_min zero_le_one hz)]
  have hstep : ∀ x y, x ≤ y → |F x - F y| ≤ (K : ℝ) * (y - x) := fun x y hxy ↦ by
    have hm0 : min 0 x ≤ min 0 y := min_le_min_left 0 hxy
    have hcl : clampUnit x ≤ clampUnit y := max_le_max_left 0 (min_le_min_left 1 hxy)
    have hm1 : min 1 y - min 1 x ≤ y - x := by
      rcases le_total x 1 with hx | hx
      · linarith [min_le_right 1 y, min_eq_right hx]
      · linarith [min_le_left 1 y, min_eq_left hx]
    have hd1 : |(min 0 x - min 0 y) * g 0| ≤ (K : ℝ) * (min 0 y - min 0 x) := by
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hm0), neg_sub]
      exact (mul_le_mul_of_nonneg_left hg0 (sub_nonneg.mpr hm0)).trans_eq (mul_comm _ _)
    have hd2 : |trafficFlux g (clampUnit x) - trafficFlux g (clampUnit y)| ≤
        (K : ℝ) * (clampUnit y - clampUnit x) := by
      simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hcl), neg_sub] using
        hmid.dist_le_mul _ (clampUnit_mem_Icc x) _ (clampUnit_mem_Icc y)
    have htri : |F x - F y| ≤ |(min 0 x - min 0 y) * g 0| +
        |trafficFlux g (clampUnit x) - trafficFlux g (clampUnit y)| := by
      rw [hdec x, hdec y, show min 0 x * g 0 + trafficFlux g (clampUnit x) -
        (min 0 y * g 0 + trafficFlux g (clampUnit y)) = (min 0 x - min 0 y) * g 0 +
          (trafficFlux g (clampUnit x) - trafficFlux g (clampUnit y)) by ring]; exact abs_add_le _ _
    linarith [mul_le_mul_of_nonneg_left hm1 K.coe_nonneg, show (K : ℝ) * (min 0 y - min 0 x) +
      (K : ℝ) * (clampUnit y - clampUnit x) = (K : ℝ) * (min 1 y - min 1 x) by
        rw [← mul_add]; congr 1; linarith [hsum x, hsum y]]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; rcases le_total x y with h | h
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hstep x y h
  · rw [Real.dist_eq, abs_sub_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hstep y x h
/-- Global `L`-Lipschitz continuity on `ℝ` of `trafficFlux (w ∘ clampUnit)`. -/
theorem lipschitzWith_trafficFlux_comp_clampUnit {w : ℝ → ℝ} {L : ℝ≥0}
    (hw_anti : AntitoneOn w (Icc 0 1)) (hw1 : w 1 = 0) (hw_lip : LipschitzOnWith L w (Icc 0 1)) :
    LipschitzWith L (trafficFlux (w ∘ clampUnit)) := by
  have hw0 := nonneg_and_le_of_antitoneOn_lipschitzOnWith hw_anti hw1 hw_lip ⟨le_rfl, zero_le_one⟩
  exact lipschitzWith_trafficFlux_clamp_aux hw1 (by rw [abs_of_nonneg hw0.1]; exact hw0.2)
    (lipschitzOnWith_trafficFlux hw_anti hw1 hw_lip)
/-- Global `(2 * ε)`-Lipschitz continuity on `ℝ` of clamped `trafficFlux` difference. -/
theorem lipschitzWith_trafficFlux_comp_clampUnit_sub {w₁ w₂ : ℝ → ℝ} {ε : ℝ≥0}
    (hw₁ : w₁ 1 = 0) (hw₂ : w₂ 1 = 0) (hlip : LipschitzOnWith ε (w₁ - w₂) (Icc 0 1)) :
    LipschitzWith (2 * ε) (trafficFlux (w₁ ∘ clampUnit) - trafficFlux (w₂ ∘ clampUnit)) := by
  have hw0 := abs_sub_le_of_lipschitzOnWith_sub hw₁ hw₂ hlip ⟨le_rfl, zero_le_one⟩
  have hfeq : trafficFlux (w₁ ∘ clampUnit) - trafficFlux (w₂ ∘ clampUnit) =
      trafficFlux ((w₁ - w₂) ∘ clampUnit) := by ext ρ; simp [trafficFlux_apply]; ring
  rw [hfeq]; refine lipschitzWith_trafficFlux_clamp_aux (by simp [hw₁, hw₂])
    (hw0.trans (by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; linarith [ε.coe_nonneg])) ?_
  exact (show trafficFlux (w₁ - w₂) = trafficFlux w₁ - trafficFlux w₂ by
    ext ρ; simp [trafficFlux_apply]; ring) ▸ lipschitzOnWith_trafficFlux_sub hw₁ hw₂ hlip
/-- Banach space of Lipschitz functions `w : Icc (0 : ℝ) 1 → ℝ` anchored at `w 1 = 0`,
equipped with the exact Lipschitz norm `‖w‖ = sSup {|w x - w y| / |x - y| : x ≠ y}`. -/
@[ext] structure AnchoredLipUnit where
  /-- Underlying function on `Icc (0 : ℝ) 1`. -/
  toFun : Icc (0 : ℝ) 1 → ℝ
  /-- Anchoring condition `w 1 = 0`. -/
  map_one' : toFun 1 = 0
  /-- Existence of a finite Lipschitz constant on `[0, 1]`. -/
  exists_lipschitz' : ∃ K : ℝ≥0, LipschitzWith K toFun
namespace AnchoredLipUnit
/-- Coercion of `AnchoredLipUnit` to functions `Icc (0 : ℝ) 1 → ℝ`. -/
instance instCoeFun : CoeFun AnchoredLipUnit (fun _ ↦ Icc (0 : ℝ) 1 → ℝ) := ⟨toFun⟩
@[simp] lemma coe_mk (f : Icc (0 : ℝ) 1 → ℝ) (h1 : f 1 = 0) (hlip : ∃ K : ℝ≥0, LipschitzWith K f) :
    ⇑(⟨f, h1, hlip⟩ : AnchoredLipUnit) = f := by rfl
@[simp, grind =] lemma map_one (w : AnchoredLipUnit) : w 1 = 0 := by exact w.map_one'
private lemma ext_apply {w₁ w₂ : AnchoredLipUnit} (h : ∀ x, w₁ x = w₂ x) : w₁ = w₂ :=
  AnchoredLipUnit.ext (funext h)
private def qSet (w : AnchoredLipUnit) : Set ℝ :=
  {q : ℝ | ∃ x y : Icc (0 : ℝ) 1, x ≠ y ∧ q = |w x - w y| / |(x : ℝ) - (y : ℝ)|}
private lemma qSet_nonempty (w : AnchoredLipUnit) : w.qSet.Nonempty :=
  ⟨_, 0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h), rfl⟩
private lemma bddAbove_qSet (w : AnchoredLipUnit) : BddAbove w.qSet := by
  obtain ⟨K, hK⟩ := w.exists_lipschitz'; refine ⟨(K : ℝ), fun q ⟨x, y, hxy, hq⟩ ↦ hq ▸ ?_⟩
  rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hxy (Subtype.ext h)))]
  simpa [Subtype.dist_eq, Real.dist_eq] using hK.dist_le_mul x y
private lemma sSup_qSet_le_iff (w : AnchoredLipUnit) (C : ℝ) :
    sSup w.qSet ≤ C ↔ ∀ x y : Icc (0 : ℝ) 1, |w x - w y| ≤ C * |(x : ℝ) - (y : ℝ)| := by
  refine ⟨fun hle x y ↦ ?_, fun hbd ↦ csSup_le (qSet_nonempty w) fun q ⟨x, y, hxy, hq⟩ ↦
    hq ▸ (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hxy (Subtype.ext h)))).mpr (hbd x y)⟩
  by_cases hxy : x = y; · subst hxy; simp
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hxy (Subtype.ext h)))).mp
    ((le_csSup (bddAbove_qSet w) ⟨x, y, hxy, rfl⟩).trans hle)
private lemma sSup_qSet_nonneg (w : AnchoredLipUnit) : 0 ≤ sSup w.qSet :=
  let ⟨_, x, y, hxy, hq⟩ := qSet_nonempty w
  (hq ▸ div_nonneg (abs_nonneg _) (abs_nonneg _)).trans (le_csSup (bddAbove_qSet w) ⟨x, y, hxy, hq⟩)
/-- Zero element of `AnchoredLipUnit`. -/
instance instZero : Zero AnchoredLipUnit := ⟨⟨0, rfl, 0, by simp [LipschitzWith]⟩⟩
/-- Pointwise addition on `AnchoredLipUnit`. -/
instance instAdd : Add AnchoredLipUnit := ⟨fun a b ↦ ⟨a + b, by simp,
  let ⟨K₁, h₁⟩ := a.exists_lipschitz'; let ⟨K₂, h₂⟩ := b.exists_lipschitz'; ⟨K₁ + K₂, h₁.add h₂⟩⟩⟩
/-- Pointwise negation on `AnchoredLipUnit`. -/
instance instNeg : Neg AnchoredLipUnit := ⟨fun w ↦ ⟨-w, by simp,
  let ⟨K, h⟩ := w.exists_lipschitz'; ⟨K, by simpa using h.neg⟩⟩⟩
/-- Pointwise subtraction on `AnchoredLipUnit`. -/
instance instSub : Sub AnchoredLipUnit := ⟨fun a b ↦ ⟨a - b, by simp,
  let ⟨K₁, h₁⟩ := a.exists_lipschitz'; let ⟨K₂, h₂⟩ := b.exists_lipschitz'; ⟨K₁ + K₂, h₁.sub h₂⟩⟩⟩
/-- Scalar multiplication by `ℝ` on `AnchoredLipUnit`. -/
instance instSMulReal : SMul ℝ AnchoredLipUnit := ⟨fun c w ↦ ⟨fun x ↦ c * w x, by simp, by
  obtain ⟨K, h⟩ := w.exists_lipschitz'; refine ⟨‖c‖₊ * K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simpa [Real.dist_eq, ← mul_sub, abs_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left (h.dist_le_mul x y) (abs_nonneg c)⟩⟩
@[simp, grind =] lemma zero_apply (x : Icc (0 : ℝ) 1) : (0 : AnchoredLipUnit) x = 0 := by rfl
@[simp, grind =] lemma add_apply (a b : AnchoredLipUnit) (x) : (a + b) x = a x + b x := by rfl
@[simp, grind =] lemma neg_apply (w : AnchoredLipUnit) (x) : (-w) x = -w x := by rfl
@[simp, grind =] lemma sub_apply (a b : AnchoredLipUnit) (x) : (a - b) x = a x - b x := by rfl
@[simp, grind =] lemma smul_apply (c : ℝ) (w : AnchoredLipUnit) (x) : (c • w) x = c * w x := by rfl
/-- Additive commutative group structure on `AnchoredLipUnit`. -/
instance instAddCommGroup : AddCommGroup AnchoredLipUnit where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by exact ext_apply fun _ ↦ add_assoc _ _ _
  zero_add _ := by exact ext_apply fun _ ↦ zero_add _
  add_zero _ := by exact ext_apply fun _ ↦ add_zero _
  sub_eq_add_neg _ _ := by exact ext_apply fun _ ↦ sub_eq_add_neg _ _
  neg_add_cancel _ := by exact ext_apply fun _ ↦ neg_add_cancel _
  add_comm _ _ := by exact ext_apply fun _ ↦ add_comm _ _
/-- Exact Lipschitz norm `‖w‖ = sSup {|w x - w y| / |x - y| : x ≠ y}` on `AnchoredLipUnit`. -/
noncomputable instance instNorm : Norm AnchoredLipUnit :=
  ⟨fun w ↦ sSup {q : ℝ | ∃ x y : Icc (0 : ℝ) 1, x ≠ y ∧ q = |w x - w y| / |(x : ℝ) - (y : ℝ)|}⟩
lemma norm_def (w : AnchoredLipUnit) : ‖w‖ =
    sSup {q : ℝ | ∃ x y : Icc (0 : ℝ) 1, x ≠ y ∧ q = |w x - w y| / |(x : ℝ) - (y : ℝ)|} := by rfl
lemma norm_le_iff {w : AnchoredLipUnit} {C : ℝ} : ‖w‖ ≤ C ↔ ∀ x y : Icc (0 : ℝ) 1,
    |w x - w y| ≤ C * |(x : ℝ) - (y : ℝ)| := by exact sSup_qSet_le_iff w C
lemma abs_sub_le_norm_mul (w : AnchoredLipUnit) (x y : Icc (0 : ℝ) 1) :
    |w x - w y| ≤ ‖w‖ * |(x : ℝ) - (y : ℝ)| := norm_le_iff.mp le_rfl x y
lemma abs_apply_le_norm (w : AnchoredLipUnit) (x : Icc (0 : ℝ) 1) : |w x| ≤ ‖w‖ := by
  have h := w.abs_sub_le_norm_mul x 1; rw [w.map_one, sub_zero, Set.Icc.coe_one,
    show |(x : ℝ) - 1| = 1 - (x : ℝ) by rw [abs_of_nonpos (by linarith [x.2.2])]; ring] at h
  exact h.trans (mul_le_of_le_one_right (sSup_qSet_nonneg w) (by linarith [x.2.1]))
private lemma norm_sub_comm_aux (w₁ w₂ : AnchoredLipUnit) : ‖w₁ - w₂‖ = ‖w₂ - w₁‖ := by
  simp only [norm_def, sub_apply]; congr 1; ext q; exact exists₂_congr fun x y ↦ and_congr_right'
    (by rw [show (w₁ x - w₂ x) - (w₁ y - w₂ y) = -((w₂ x - w₁ x) - (w₂ y - w₁ y)) by ring, abs_neg])
/-- Normed additive commutative group structure on `AnchoredLipUnit`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup AnchoredLipUnit where
  dist w₁ w₂ := ‖w₁ - w₂‖
  dist_self _ := by exact le_antisymm (norm_le_iff.mpr fun _ _ ↦ by simp) (sSup_qSet_nonneg _)
  dist_comm w₁ w₂ := by exact norm_sub_comm_aux w₁ w₂
  dist_triangle w₁ w₂ w₃ := norm_le_iff.mpr fun x y ↦ by
    have h12 := (w₁ - w₂).abs_sub_le_norm_mul x y; have h23 := (w₂ - w₃).abs_sub_le_norm_mul x y
    have htri : |(w₁ x - w₃ x) - (w₁ y - w₃ y)| ≤
        |(w₁ x - w₂ x) - (w₁ y - w₂ y)| + |(w₂ x - w₃ x) - (w₂ y - w₃ y)| := by
      rw [show (w₁ x - w₃ x) - (w₁ y - w₃ y) = ((w₁ x - w₂ x) - (w₁ y - w₂ y)) +
        ((w₂ x - w₃ x) - (w₂ y - w₃ y)) by ring]; exact abs_add_le _ _
    simp only [sub_apply] at h12 h23 ⊢; linarith [add_mul ‖w₁ - w₂‖ ‖w₂ - w₃‖ (|(x : ℝ) - (y : ℝ)|)]
  eq_of_dist_eq_zero {w₁ w₂} h0 := by
    exact ext_apply fun x ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (h0 ▸ (w₁ - w₂).abs_apply_le_norm x))
  dist_eq w₁ w₂ := by
    rw [show -w₁ + w₂ = w₂ - w₁ by exact ext_apply fun _ ↦ neg_add_eq_sub _ _]
    exact norm_sub_comm_aux w₁ w₂
/-- Normed `ℝ`-vector space structure on `AnchoredLipUnit`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ AnchoredLipUnit where
  mul_smul _ _ _ := by exact ext_apply fun _ ↦ mul_assoc _ _ _
  one_smul _ := by exact ext_apply fun _ ↦ one_mul _
  smul_zero _ := by exact ext_apply fun _ ↦ mul_zero _
  smul_add _ _ _ := by exact ext_apply fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := by exact ext_apply fun _ ↦ add_mul _ _ _
  zero_smul _ := by exact ext_apply fun _ ↦ zero_mul _
  norm_smul_le c w := norm_le_iff.mpr fun x y ↦ by
    simp only [smul_apply, ← mul_sub, abs_mul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (w.abs_sub_le_norm_mul x y) (abs_nonneg c)
lemma lipschitzWith (w : AnchoredLipUnit) : LipschitzWith ‖w‖₊ w :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, coe_nnNorm]; exact w.abs_sub_le_norm_mul x y
/-- Completeness of `AnchoredLipUnit` under the Lipschitz norm. -/
instance instCompleteSpace : CompleteSpace AnchoredLipUnit := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ x : Icc (0 : ℝ) 1, CauchySeq (fun n ↦ u n x) := fun x ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun m hm n hn ↦ by rw [Real.dist_eq, ← sub_apply]; exact
        ((u m - u n).abs_apply_le_norm x).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)⟩
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hpt x)
  obtain ⟨M, hM⟩ := hu.isBounded_range.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg (u 0)).trans (hM (u 0) ⟨0, rfl⟩)
  have hg_lip : LipschitzWith M.toNNReal g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal M hM0, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_of_tendsto ((hg x).sub (hg y)).abs <| Eventually.of_forall fun n ↦
      ((u n).abs_sub_le_norm_mul x y).trans <|
        mul_le_mul_of_nonneg_right (hM (u n) ⟨n, rfl⟩) (abs_nonneg _)
  refine ⟨⟨g, tendsto_nhds_unique (hg 1) (by simp), M.toNNReal, hg_lip⟩,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩; rw [dist_eq_norm]
  refine norm_le_iff.mpr fun x y ↦ le_of_tendsto ((((tendsto_const_nhds (x := u n x)).sub
    (hg x)).sub ((tendsto_const_nhds (x := u n y)).sub (hg y))).abs) ?_
  filter_upwards [Filter.Ici_mem_atTop N] with m hm
  simpa only [sub_apply] using ((u n - u m).abs_sub_le_norm_mul x y).trans
    (mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hN n hn m hm).le) (abs_nonneg _))
/-- Borel `MeasurableSpace` structure on `AnchoredLipUnit`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace AnchoredLipUnit := borel _
/-- `BorelSpace` instance on `AnchoredLipUnit`. -/
instance instBorelSpace : BorelSpace AnchoredLipUnit := ⟨by rfl⟩
/-- Canonical extension `w.extFn : ℝ → ℝ` of `w : AnchoredLipUnit` to `ℝ` via `clampUnit`. -/
def extFn (w : AnchoredLipUnit) (ρ : ℝ) : ℝ := w ⟨clampUnit ρ, clampUnit_mem_Icc ρ⟩
lemma extFn_def (w : AnchoredLipUnit) :
    w.extFn = fun ρ ↦ w ⟨clampUnit ρ, clampUnit_mem_Icc ρ⟩ := by rfl
@[grind =] lemma extFn_apply (w : AnchoredLipUnit) (ρ : ℝ) :
    w.extFn ρ = w ⟨clampUnit ρ, clampUnit_mem_Icc ρ⟩ := by rfl
@[simp] lemma extFn_of_mem_Icc (w : AnchoredLipUnit) {ρ : ℝ} (hρ : ρ ∈ Icc 0 1) :
    w.extFn ρ = w ⟨ρ, hρ⟩ := by rw [extFn_apply]; congr 1; exact Subtype.ext (clampUnit_eq_self hρ)
lemma extFn_one (w : AnchoredLipUnit) : w.extFn 1 = 0 := by simp
@[simp] lemma extFn_zero : (0 : AnchoredLipUnit).extFn = 0 := by rfl
@[simp] lemma extFn_sub (w₁ w₂ : AnchoredLipUnit) : (w₁ - w₂).extFn = w₁.extFn - w₂.extFn := by rfl
/-- The clamped extension `w.extFn : ℝ → ℝ` is globally `‖w‖₊`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_extFn (w : AnchoredLipUnit) : LipschitzWith ‖w‖₊ w.extFn := by
  have hc : LipschitzWith 1 (fun ρ : ℝ ↦ (⟨clampUnit ρ, clampUnit_mem_Icc ρ⟩ : Icc (0 : ℝ) 1)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [Subtype.dist_eq] using lipschitzWith_clampUnit.dist_le_mul x y
  have hcomp := w.lipschitzWith.comp hc; rw [mul_one] at hcomp; exact hcomp
/-- Difference of clamped extensions `w₁.extFn - w₂.extFn` is globally `‖w₁ - w₂‖₊`-Lipschitz. -/
theorem lipschitzWith_extFn_sub (w₁ w₂ : AnchoredLipUnit) :
    LipschitzWith ‖w₁ - w₂‖₊ (w₁.extFn - w₂.extFn) :=
  extFn_sub w₁ w₂ ▸ (w₁ - w₂).lipschitzWith_extFn
end AnchoredLipUnit
/-- Admissible strictly decreasing traffic velocity subset `Λ ⊆ AnchoredLipUnit`. -/
def TrafficLambdaSet : Set AnchoredLipUnit := {w : AnchoredLipUnit | StrictAnti ⇑w}
lemma trafficLambdaSet_def : TrafficLambdaSet = {w : AnchoredLipUnit | StrictAnti ⇑w} := by rfl
@[simp, grind =] lemma mem_trafficLambdaSet_iff {w : AnchoredLipUnit} :
    w ∈ TrafficLambdaSet ↔ StrictAnti (w : Icc (0 : ℝ) 1 → ℝ) := by rfl
/-- Every `w ∈ TrafficLambdaSet` extends via `w.extFn` to an `IsTrafficSpeed` profile on `ℝ`. -/
theorem isTrafficSpeed_extFn_of_mem_trafficLambdaSet {w : AnchoredLipUnit}
    (hw : w ∈ TrafficLambdaSet) : IsTrafficSpeed w.extFn :=
  ⟨fun _ hx _ hy hxy ↦ by rw [w.extFn_of_mem_Icc hx, w.extFn_of_mem_Icc hy]; exact hw hxy,
    w.extFn_one, ‖w‖₊, w.lipschitzWith_extFn.lipschitzOnWith⟩
lemma monotone_clampUnit : Monotone clampUnit := fun _ _ hab ↦
  max_le_max_left 0 (min_le_min_left 1 hab)
/-- Clamping any continuous antitone velocity profile on `[0, 1]` yields a global velocity profile
satisfying `SatisfiesVelocityConcaveAssump`. -/
theorem satisfiesVelocityConcaveAssump_comp_clampUnit {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc 0 1)) (hw_anti : AntitoneOn w (Icc 0 1)) :
    SatisfiesVelocityConcaveAssump (w ∘ clampUnit) := by
  refine ⟨hw_cont.comp_continuous lipschitzWith_clampUnit.continuous clampUnit_mem_Icc, ?_,
    fun _ _ hab ↦ hw_anti (clampUnit_mem_Icc _) (clampUnit_mem_Icc _) (monotone_clampUnit hab)⟩
  refine (isCompact_Icc.image_of_continuousOn hw_cont).isBounded.subset ?_
  rintro _ ⟨ρ, rfl⟩; exact ⟨clampUnit ρ, clampUnit_mem_Icc ρ, rfl⟩
/-- Every admissible traffic speed `IsTrafficSpeed w` satisfies `SatisfiesVelocityConcaveAssump`
after clamping to `[0, 1]`. -/
theorem IsTrafficSpeed.satisfiesVelocityConcaveAssump_comp_clampUnit {w : ℝ → ℝ}
    (hw : IsTrafficSpeed w) : SatisfiesVelocityConcaveAssump (w ∘ clampUnit) :=
  let ⟨_, hL⟩ := hw.2.2
  Papers.arxiv_2307_14536.satisfiesVelocityConcaveAssump_comp_clampUnit hL.continuousOn
    hw.1.antitoneOn
/-- Every `w ∈ TrafficLambdaSet` satisfies `SatisfiesVelocityConcaveAssump w.extFn`. -/
theorem satisfiesVelocityConcaveAssump_extFn_of_mem_trafficLambdaSet {w : AnchoredLipUnit}
    (hw : w ∈ TrafficLambdaSet) : SatisfiesVelocityConcaveAssump w.extFn := by
  have heq : w.extFn = w.extFn ∘ clampUnit := funext fun ρ ↦ by
    simp only [Function.comp_apply, AnchoredLipUnit.extFn_apply,
      clampUnit_eq_self (clampUnit_mem_Icc ρ)]
  rw [heq]
  exact (isTrafficSpeed_extFn_of_mem_trafficLambdaSet hw
    ).satisfiesVelocityConcaveAssump_comp_clampUnit
/-- Canonical Greenshields linear traffic velocity `ρ ↦ 1 - ρ` in `AnchoredLipUnit`. -/
def greenshieldsAnchoredLip : AnchoredLipUnit where
  toFun ρ := 1 - (ρ : ℝ)
  map_one' := by simp
  exists_lipschitz' := ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show (1 - (x : ℝ)) - (1 - (y : ℝ)) = (y : ℝ) - (x : ℝ) by ring, abs_sub_comm]⟩
@[simp] lemma greenshieldsAnchoredLip_apply (ρ : Icc (0 : ℝ) 1) :
    greenshieldsAnchoredLip ρ = 1 - (ρ : ℝ) := by rfl
/-- `greenshieldsAnchoredLip` belongs to `TrafficLambdaSet` with exact Lipschitz norm `1`. -/
theorem greenshieldsAnchoredLip_mem_trafficLambdaSet :
    greenshieldsAnchoredLip ∈ TrafficLambdaSet ∧ ‖greenshieldsAnchoredLip‖ = 1 := by
  refine ⟨fun x y hxy ↦ by simp only [greenshieldsAnchoredLip_apply]; linarith [show (x : ℝ) < y
      from hxy], le_antisymm ?_ ?_⟩
  · refine AnchoredLipUnit.norm_le_iff.mpr fun x y ↦ ?_
    simp only [greenshieldsAnchoredLip_apply, one_mul, show (1 - (x : ℝ)) - (1 - (y : ℝ)) =
      (y : ℝ) - (x : ℝ) by ring, abs_sub_comm]
    exact le_rfl
  · have h := greenshieldsAnchoredLip.abs_apply_le_norm 0
    simpa [greenshieldsAnchoredLip_apply] using h
/-- Concrete non-degenerate `SatisfiesVelocityConcaveAssump` and `SatisfiesGenVelocityAssump`
witness via `greenshieldsAnchoredLip.extFn`. -/
theorem satisfiesVelocityConcaveAssump_greenshields :
    SatisfiesVelocityConcaveAssump greenshieldsAnchoredLip.extFn ∧
      SatisfiesGenVelocityAssump false greenshieldsAnchoredLip.extFn ∧
      SatisfiesGenVelocityAssump true (-greenshieldsAnchoredLip.extFn) := by
  have hc := satisfiesVelocityConcaveAssump_extFn_of_mem_trafficLambdaSet
    greenshieldsAnchoredLip_mem_trafficLambdaSet.1
  refine ⟨hc, hc, hc.1.neg, ?_, fun a b hab ↦ neg_le_neg (hc.2.2 hab)⟩
  obtain ⟨C, hC⟩ := hc.2.1.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨ρ, rfl⟩; simpa using hC _ ⟨ρ, rfl⟩
/-! ### Section 4: Bayesian Inverse Problem Definitions -/
section PaperHellinger
open InformationTheory ProbabilityTheory
variable {X : Type*} [MeasurableSpace X]
/-- Normalized Hellinger distance `d_Hell(μ, μ') = d_H(μ, μ') / √2`. -/
noncomputable def paperHellingerDist (μ μ' : Measure X) : ℝ := hellingerDist μ μ' / √2
lemma paperHellingerDist_def :
    paperHellingerDist (X := X) = fun μ μ' ↦ hellingerDist μ μ' / √2 := by rfl
@[grind =] lemma paperHellingerDist_apply (μ μ' : Measure X) :
    paperHellingerDist μ μ' = hellingerDist μ μ' / √2 := by rfl
@[simp, grind =] lemma paperHellingerDist_self (μ : Measure X) : paperHellingerDist μ μ = 0 := by
  simp [paperHellingerDist_apply]
lemma paperHellingerDist_nonneg (μ μ' : Measure X) : 0 ≤ paperHellingerDist μ μ' :=
  div_nonneg (hellingerDist_nonneg μ μ') (Real.sqrt_nonneg 2)
lemma paperHellingerDist_comm (μ μ' : Measure X) :
    paperHellingerDist μ μ' = paperHellingerDist μ' μ := by
  simp only [paperHellingerDist_apply, hellingerDist_comm]
/-- Triangle inequality for `paperHellingerDist` on finite measures. -/
theorem paperHellingerDist_triangle (μ μ' μ'' : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure μ'] [IsFiniteMeasure μ''] :
    paperHellingerDist μ μ'' ≤ paperHellingerDist μ μ' + paperHellingerDist μ' μ'' := by
  rw [paperHellingerDist_apply, paperHellingerDist_apply, paperHellingerDist_apply, ← add_div]
  exact div_le_div_of_nonneg_right (hellingerDist_triangle μ μ' μ'') (Real.sqrt_nonneg 2)
lemma sq_paperHellingerDist (μ μ' : Measure X) :
    paperHellingerDist μ μ' ^ 2 = hellingerSq μ μ' / 2 := by
  rw [paperHellingerDist_apply, div_pow, sq_hellingerDist, Real.sq_sqrt (by linarith)]
/-- Under `σ`-finite `μ₀`, `paperHellingerDist (p μ₀) (q μ₀) ^ 2` equals `densityHellingerSq`. -/
theorem sq_paperHellingerDist_withDensity_eq_densityHellingerSq {μ₀ : Measure X} [SigmaFinite μ₀]
    {p q : X → ℝ} (hp : AEMeasurable p μ₀) (hq : AEMeasurable q μ₀) (hp_nn : 0 ≤ᵐ[μ₀] p)
    (hq_nn : 0 ≤ᵐ[μ₀] q) : paperHellingerDist (μ₀.withDensity (fun u ↦ ENNReal.ofReal (p u)))
      (μ₀.withDensity (fun u ↦ ENNReal.ofReal (q u))) ^ 2 = densityHellingerSq μ₀ p q := by
  rw [sq_paperHellingerDist, hellingerSq_withDensity_ofReal_eq_two_mul_densityHellingerSq
    hp hq hp_nn hq_nn]; ring
/-- Square-root bridge from `paperHellingerDist (p μ₀) (q μ₀)` to `√(densityHellingerSq μ₀ p q)`. -/
theorem paperHellingerDist_withDensity_eq_sqrt_densityHellingerSq {μ₀ : Measure X} [SigmaFinite μ₀]
    {p q : X → ℝ} (hp : AEMeasurable p μ₀) (hq : AEMeasurable q μ₀) (hp_nn : 0 ≤ᵐ[μ₀] p)
    (hq_nn : 0 ≤ᵐ[μ₀] q) : paperHellingerDist (μ₀.withDensity (fun u ↦ ENNReal.ofReal (p u)))
      (μ₀.withDensity (fun u ↦ ENNReal.ofReal (q u))) = √(densityHellingerSq μ₀ p q) := by
  rw [← Real.sqrt_sq (paperHellingerDist_nonneg _ _),
    sq_paperHellingerDist_withDensity_eq_densityHellingerSq hp hq hp_nn hq_nn]
end PaperHellinger
/-- Covariance-weighted Gaussian misfit potential `Φ(u) = (1 / 2) ⟨y - G(u), Γ⁻¹ (y - G(u))⟩`. -/
noncomputable def covMisfitPotential {X : Type*} {J : ℕ} (Γ : Matrix (Fin J) (Fin J) ℝ)
    (G : X → EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin J)) (u : X) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (y - G u) (Matrix.toEuclideanLin Γ⁻¹ (y - G u))
lemma covMisfitPotential_def {X : Type*} {J : ℕ} (Γ : Matrix (Fin J) (Fin J) ℝ)
    (G : X → EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin J)) : covMisfitPotential Γ G y =
      fun u ↦ (1 / 2 : ℝ) * inner ℝ (y - G u) (Matrix.toEuclideanLin Γ⁻¹ (y - G u)) := by rfl
@[simp, grind =] lemma covMisfitPotential_apply {X : Type*} {J : ℕ} (Γ : Matrix (Fin J) (Fin J) ℝ)
    (G : X → EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin J)) (u : X) : covMisfitPotential Γ
      G y u = (1 / 2 : ℝ) * inner ℝ (y - G u) (Matrix.toEuclideanLin Γ⁻¹ (y - G u)) := by rfl
/-- Isotropic covariance bridge `covMisfitPotential ((γ ^ 2) • 1) G y = gaussianMisfitPotential`. -/
theorem covMisfitPotential_smul_one_eq_gaussianMisfitPotential {X : Type*} {J : ℕ} {γ : ℝ}
    (hγ : γ ≠ 0) (G : X → EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin J)) (u : X) :
    covMisfitPotential ((γ ^ 2) • (1 : Matrix (Fin J) (Fin J) ℝ)) G y u =
      ProbabilityTheory.gaussianMisfitPotential γ G y u := by
  have hinv : (((γ ^ 2) • (1 : Matrix (Fin J) (Fin J) ℝ))⁻¹) = (γ ^ 2)⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hγ), one_smul])
  rw [covMisfitPotential_apply, hinv, map_smul, LinearMap.smul_apply,
    show Matrix.toEuclideanLin (1 : Matrix (Fin J) (Fin J) ℝ) (y - G u) = y - G u by
      simp [Matrix.toEuclideanLin_eq_toLin_orthonormal],
    real_inner_smul_right, real_inner_self_eq_norm_sq,
    ProbabilityTheory.gaussianMisfitPotential_apply]; ring
/-- Space-time set `𝒪_ε = {(x, t) ∈ ℝ × [0, T] : |v(x+, t) - v(x-, t)| > ε}` of large shocks. -/
def largeShockSet (ε T : ℝ) (v : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 ∈ Icc 0 T ∧ ε < |essRightTrace (v p.2) p.1 - essLeftTrace (v p.2) p.1|}
lemma largeShockSet_def (ε T v) : largeShockSet ε T v = {p : ℝ × ℝ | p.2 ∈ Icc 0 T ∧
    ε < |essRightTrace (v p.2) p.1 - essLeftTrace (v p.2) p.1|} := by rfl
@[simp, grind =] lemma mem_largeShockSet_iff {ε T v p} : p ∈ largeShockSet ε T v ↔
    p.2 ∈ Icc 0 T ∧ ε < |essRightTrace (v p.2) p.1 - essLeftTrace (v p.2) p.1| := by rfl
/-- Ball-integral Eulerian observation operator `𝒪(g)_j = ∫_{B_r(xObs j)} g(x) dx` in `ℝ^J`. -/
noncomputable def ballEvalObs {J : ℕ} (xObs : Fin J → ℝ) (r : ℝ) (g : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 (fun j ↦ ∫ x in ball (xObs j) r, g x)
lemma ballEvalObs_def {J : ℕ} (xObs : Fin J → ℝ) (r : ℝ) :
    ballEvalObs xObs r = fun g ↦ WithLp.toLp 2 (fun j ↦ ∫ x in ball (xObs j) r, g x) := by rfl
@[simp, grind =] lemma ballEvalObs_apply {J : ℕ} (xObs : Fin J → ℝ) (r g j) :
    ballEvalObs xObs r g j = ∫ x in ball (xObs j) r, g x := by rfl
/-- Coordinatewise `L¹(ℝ)` stability bound for `ballEvalObs` on integrable profiles. -/
theorem abs_ballEvalObs_sub_le {J : ℕ} (xObs : Fin J → ℝ) (r : ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume) (j : Fin J) :
    |ballEvalObs xObs r g₁ j - ballEvalObs xObs r g₂ j| ≤ ∫ x : ℝ, |g₁ x - g₂ x| := by
  rw [ballEvalObs_apply, ballEvalObs_apply, ← integral_sub hg₁.integrableOn hg₂.integrableOn]
  have h1 : |∫ x in ball (xObs j) r, (g₁ x - g₂ x)| ≤ ∫ x in ball (xObs j) r, |g₁ x - g₂ x| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun x ↦ g₁ x - g₂ x)
  exact h1.trans (setIntegral_le_integral (hg₁.sub hg₂).abs (ae_of_all _ fun _ ↦ abs_nonneg _))
end Papers.arxiv_2307_14536
