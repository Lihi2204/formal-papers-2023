module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.Analysis.Calculus.PlanarPartial
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The `(1+1)`-Dimensional `ϕ^4` Model and Variational Field Equation

This module formalizes the foundational `(1+1)`-dimensional `ϕ^4` model definitions and variational
Euler–Lagrange characterization from Section 2 of S. Navarro-Obregón,
L. M. Nieto, and J. M. Queiruga, *Inclusion of radiation in the CCM approach of the $\phi^4$ model*
(`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)):

- The `(1+1)`-dimensional `ϕ^4` Lagrangian density `(2.1)` (`phi4LagrangianDensity`), static energy
  density (`phi4StaticEnergyDensity`), and static energy functional (`phi4StaticEnergy`).
- The nonlinear wave operator `(2.2)` (`phi4WaveOp`) and classical `C²` solution predicate
  (`IsPhi4Solution`).
- The variational action difference (`phi4ActionDiff`), its first variation
  (`hasDerivAt_phi4ActionDiff`), and the Euler–Lagrange equivalence
  (`isPhi4Solution_iff_eulerLagrange`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open scoped Topology

/-! ## The `(1+1)`-Dimensional `ϕ^4` Model and Variational Field Equation -/

/-- The `(1+1)`-dimensional `ϕ^4` Lagrangian density in `(+, -)` metric signature. -/
noncomputable def phi4LagrangianDensity (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  1 / 2 * (deriv (fun s ↦ φ x s) t) ^ 2 - 1 / 2 * (deriv (fun y ↦ φ y t) x) ^ 2 -
    1 / 2 * (φ x t ^ 2 - 1) ^ 2

theorem phi4LagrangianDensity_def : phi4LagrangianDensity = fun φ x t ↦
    1 / 2 * (deriv (fun s ↦ φ x s) t) ^ 2 - 1 / 2 * (deriv (fun y ↦ φ y t) x) ^ 2 -
      1 / 2 * (φ x t ^ 2 - 1) ^ 2 := by rfl

@[simp] theorem phi4LagrangianDensity_apply (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    phi4LagrangianDensity φ x t = 1 / 2 * (deriv (fun s ↦ φ x s) t) ^ 2 -
      1 / 2 * (deriv (fun y ↦ φ y t) x) ^ 2 - 1 / 2 * (φ x t ^ 2 - 1) ^ 2 := by rfl

/-- Static energy density `1 / 2 * (φ'(x))^2 + 1 / 2 * (φ(x)^2 - 1)^2` of a spatial profile. -/
noncomputable def phi4StaticEnergyDensity (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / 2 * (deriv φ x) ^ 2 + 1 / 2 * (φ x ^ 2 - 1) ^ 2

theorem phi4StaticEnergyDensity_def : phi4StaticEnergyDensity = fun φ x ↦
    1 / 2 * (deriv φ x) ^ 2 + 1 / 2 * (φ x ^ 2 - 1) ^ 2 := by rfl

@[simp] theorem phi4StaticEnergyDensity_apply (φ : ℝ → ℝ) (x : ℝ) :
    phi4StaticEnergyDensity φ x = 1 / 2 * (deriv φ x) ^ 2 + 1 / 2 * (φ x ^ 2 - 1) ^ 2 := by rfl

theorem phi4StaticEnergyDensity_nonneg (φ : ℝ → ℝ) (x : ℝ) :
    0 ≤ phi4StaticEnergyDensity φ x := by rw [phi4StaticEnergyDensity_apply]; positivity

theorem phi4LagrangianDensity_static (φ : ℝ → ℝ) (x t : ℝ) :
    phi4LagrangianDensity (fun y _ ↦ φ y) x t = -phi4StaticEnergyDensity φ x := by simp; ring

/-- Static energy functional `∫ x, phi4StaticEnergyDensity φ x` of a spatial profile. -/
noncomputable def phi4StaticEnergy (φ : ℝ → ℝ) : ℝ := ∫ x : ℝ, phi4StaticEnergyDensity φ x

theorem phi4StaticEnergy_def :
    phi4StaticEnergy = fun φ ↦ ∫ x : ℝ, phi4StaticEnergyDensity φ x := by rfl

@[simp] theorem phi4StaticEnergy_apply (φ : ℝ → ℝ) :
    phi4StaticEnergy φ = ∫ x : ℝ, phi4StaticEnergyDensity φ x := by rfl

/-- The nonlinear `(1+1)`-dimensional `ϕ^4` wave operator
`∂_t^2 φ - ∂_x^2 φ + 2 * φ * (φ^2 - 1)`. -/
noncomputable def phi4WaveOp (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (deriv (fun s ↦ φ x s)) t - deriv (deriv (fun y ↦ φ y t)) x +
    2 * φ x t * (φ x t ^ 2 - 1)

theorem phi4WaveOp_def : phi4WaveOp = fun φ x t ↦
    deriv (deriv (fun s ↦ φ x s)) t - deriv (deriv (fun y ↦ φ y t)) x +
      2 * φ x t * (φ x t ^ 2 - 1) := by rfl

@[simp] theorem phi4WaveOp_apply (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    phi4WaveOp φ x t = deriv (deriv (fun s ↦ φ x s)) t - deriv (deriv (fun y ↦ φ y t)) x +
      2 * φ x t * (φ x t ^ 2 - 1) := by rfl

/-- Classical `C²` solution predicate for the `(1+1)`-dimensional `ϕ^4` field equation. -/
def IsPhi4Solution (φ : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry φ) ∧ ∀ x t : ℝ, phi4WaveOp φ x t = 0

theorem IsPhi4Solution_def : IsPhi4Solution = fun φ ↦
    ContDiff ℝ 2 (Function.uncurry φ) ∧ ∀ x t : ℝ, phi4WaveOp φ x t = 0 := by rfl

@[simp] theorem isPhi4Solution_iff (φ : ℝ → ℝ → ℝ) :
    IsPhi4Solution φ ↔ ContDiff ℝ 2 (Function.uncurry φ) ∧ ∀ x t : ℝ, phi4WaveOp φ x t = 0 := by
  rfl

/-- Space-time action difference under a perturbation `φ + ε • η`. -/
noncomputable def phi4ActionDiff (φ η : ℝ → ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ t : ℝ, ∫ x : ℝ,
    (phi4LagrangianDensity (fun y s ↦ φ y s + ε * η y s) x t - phi4LagrangianDensity φ x t)

theorem phi4ActionDiff_def : phi4ActionDiff = fun φ η ε ↦ ∫ t : ℝ, ∫ x : ℝ,
    (phi4LagrangianDensity (fun y s ↦ φ y s + ε * η y s) x t -
      phi4LagrangianDensity φ x t) := by rfl

@[simp] theorem phi4ActionDiff_apply (φ η : ℝ → ℝ → ℝ) (ε : ℝ) :
    phi4ActionDiff φ η ε = ∫ t : ℝ, ∫ x : ℝ,
      (phi4LagrangianDensity (fun y s ↦ φ y s + ε * η y s) x t -
        phi4LagrangianDensity φ x t) := by rfl

private theorem hasDerivAt_poly4_zero (a₁ a₂ a₃ a₄ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ ε * a₁ + ε ^ 2 * a₂ + ε ^ 3 * a₃ + ε ^ 4 * a₄) a₁ 0 := by
  have h1 := (hasDerivAt_id (0 : ℝ)).mul_const a₁
  have h2 := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const a₂
  have h3 := ((hasDerivAt_id (0 : ℝ)).pow 3).mul_const a₃
  have h4 := ((hasDerivAt_id (0 : ℝ)).pow 4).mul_const a₄
  have h : HasDerivAt (fun y : ℝ ↦ y * a₁ + y ^ 2 * a₂ + y ^ 3 * a₃ + y ^ 4 * a₄)
      (1 * a₁ + ↑2 * (0 : ℝ) ^ (2 - 1) * 1 * a₂ + ↑3 * (0 : ℝ) ^ (3 - 1) * 1 * a₃ +
        ↑4 * (0 : ℝ) ^ (4 - 1) * 1 * a₄) 0 := ((h1.add h2).add h3).add h4
  simpa using h

private theorem contDiff_partialFst_planar {n : WithTop ℕ∞} {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ (n + 1) F) : ContDiff ℝ n (partialFst F) := by
  rw [← contDiffOn_univ] at hF ⊢; exact hF.partialFst isOpen_univ

private theorem contDiff_partialSnd_planar {n : WithTop ℕ∞} {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ (n + 1) F) : ContDiff ℝ n (partialSnd F) := by
  rw [← contDiffOn_univ] at hF ⊢; exact hF.partialSnd isOpen_univ

private theorem continuous_uncurry_phi4WaveOp {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    Continuous (Function.uncurry (phi4WaveOp φ)) := by
  have hfxx :=
    (contDiff_partialFst_planar (n := 0) (contDiff_partialFst_planar (n := 1) hφ)).continuous
  have hftt :=
    (contDiff_partialSnd_planar (n := 0) (contDiff_partialSnd_planar (n := 1) hφ)).continuous
  have hc := hφ.continuous
  rw [show Function.uncurry (phi4WaveOp φ) = fun p : ℝ × ℝ ↦
      partialSnd (partialSnd (Function.uncurry φ)) p -
        partialFst (partialFst (Function.uncurry φ)) p +
        2 * Function.uncurry φ p * (Function.uncurry φ p ^ 2 - 1) by
    ext ⟨x, t⟩; simp [Function.uncurry, partialFst_def, partialSnd_def]]
  fun_prop

private theorem integral_mul_deriv_compact_zero {u v u' v' : ℝ → ℝ} {M : ℝ}
    (hu : Continuous u) (hv : Continuous v) (hu' : Continuous u') (hv' : Continuous v')
    (hdu : ∀ z, HasDerivAt u (u' z) z) (hdv : ∀ z, HasDerivAt v (v' z) z)
    (hsupp : ∀ z, |z| > M → v z = 0 ∧ v' z = 0) :
    ∫ z : ℝ, u z * v' z = -∫ z : ℝ, u' z * v z := by
  let B := max M 0 + 1
  have habs : ∀ z : ℝ, z ∉ Icc (-B) B → |z| > M := fun z hz ↦ by
    rcases lt_or_ge z (-B) with hlt | hge
    · rw [abs_of_neg (by linarith [le_max_right M 0])]; linarith [le_max_left M 0]
    · have hgt : B < z := not_le.mp fun hle ↦ hz ⟨hge, hle⟩
      rw [abs_of_pos (by linarith [le_max_right M 0])]; linarith [le_max_left M 0]
  have hi1 : Integrable (fun z ↦ u' z * v z) := (hu'.mul hv).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -B) (b := B)) fun z hz ↦ by
      simp [(hsupp z (habs z hz)).1])
  have hi2 : Integrable (fun z ↦ u z * v' z) := (hu.mul hv').integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -B) (b := B)) fun z hz ↦ by
      simp [(hsupp z (habs z hz)).2])
  have hbot : Tendsto (fun z ↦ u z * v z) atBot (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_lt_atBot (-B)] with z hz
    simp [(hsupp z (habs z fun hm ↦ by linarith [hm.1])).1])
  have htop : Tendsto (fun z ↦ u z * v z) atTop (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop B] with z hz
    simp [(hsupp z (habs z fun hm ↦ by linarith [hm.2])).1])
  have htot := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    (fun z ↦ (hdu z).mul (hdv z)) (hi1.add hi2) hbot htop
  rw [integral_add hi1 hi2, sub_self] at htot; linarith

/-- First variation of `phi4ActionDiff` under a compactly supported `C²` perturbation `η`. -/
theorem hasDerivAt_phi4ActionDiff {φ η : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hη : ContDiff ℝ 2 (Function.uncurry η))
    (hsupp : HasCompactSupport (Function.uncurry η)) :
    HasDerivAt (phi4ActionDiff φ η) (-∫ t : ℝ, ∫ x : ℝ, phi4WaveOp φ x t * η x t) 0 := by
  have hφ1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.of_le one_le_two
  have hη1 : ContDiff ℝ 1 (Function.uncurry η) := hη.of_le one_le_two
  let φx := partialFst (Function.uncurry φ); let φt := partialSnd (Function.uncurry φ)
  let ηx := partialFst (Function.uncurry η); let ηt := partialSnd (Function.uncurry η)
  have hcφ := hφ.continuous; have hcη := hη.continuous
  have hcφx := (contDiff_partialFst_planar (n := 0) hφ1).continuous
  have hcφt := (contDiff_partialSnd_planar (n := 0) hφ1).continuous
  have hcηx := (contDiff_partialFst_planar (n := 0) hη1).continuous
  have hcηt := (contDiff_partialSnd_planar (n := 0) hη1).continuous
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let B := max R 0 + 1
  have hZeroR : ∀ x t : ℝ, max |x| |t| > max R 0 → η x t = 0 := fun x t hgt ↦ by
    by_contra hne
    have hb := hR (subset_tsupport _ (Function.mem_support.mpr
      (show Function.uncurry η (x, t) ≠ 0 from hne)))
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hb
    simp only [Real.norm_eq_abs] at hb; linarith [le_max_left R 0]
  have hOut : ∀ x t : ℝ, max |x| |t| > B → η x t = 0 ∧ ηx (x, t) = 0 ∧ ηt (x, t) = 0 := by
    intro x t hgt
    have hnx : (fun y ↦ η y t) =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.ball_mem_nhds x (zero_lt_one : (0 : ℝ) < 1)] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy; refine hZeroR y t ?_
      rcases le_or_gt |x| |t| with hxt | hxt
      · exact lt_of_lt_of_le (by linarith [max_eq_right hxt]) (le_max_right |y| |t|)
      · have hxy : |x| - 1 < |y| := by
          have htri : |x| ≤ |y| + |x - y| := by simpa using abs_add_le y (x - y)
          rw [abs_sub_comm] at htri; linarith
        exact lt_of_lt_of_le (by linarith [max_eq_left hxt.le]) (le_max_left |y| |t|)
    have hnt : (fun s ↦ η x s) =ᶠ[𝓝 t] 0 := by
      filter_upwards [Metric.ball_mem_nhds t (zero_lt_one : (0 : ℝ) < 1)] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs; refine hZeroR x s ?_
      rcases le_or_gt |t| |x| with hxt | hxt
      · exact lt_of_lt_of_le (by linarith [max_eq_left hxt]) (le_max_left |x| |s|)
      · have hts : |t| - 1 < |s| := by
          have htri : |t| ≤ |s| + |t - s| := by simpa using abs_add_le s (t - s)
          rw [abs_sub_comm] at htri; linarith
        exact lt_of_lt_of_le (by linarith [max_eq_right hxt.le]) (le_max_right |x| |s|)
    exact ⟨hZeroR x t (by linarith),
      by simp [ηx, partialFst_def, Function.uncurry, hnx.deriv_eq],
      by simp [ηt, partialSnd_def, Function.uncurry, hnt.deriv_eq]⟩
  have hIntB : ∀ F : ℝ × ℝ → ℝ, Continuous F → (∀ x t, max |x| |t| > B → F (x, t) = 0) →
      Integrable F := fun F hc hz ↦ hc.integrable_of_hasCompactSupport <| by
    let M := max B 0 + 1
    refine HasCompactSupport.intro ((isCompact_Icc (a := -M) (b := M)).prod
      (isCompact_Icc (a := -M) (b := M))) fun ⟨x, t⟩ hp ↦ hz x t ?_
    by_contra hle; push Not at hle
    exact hp ⟨abs_le.mp (le_trans (le_max_left |x| |t|) (by linarith [le_max_left B 0])),
      abs_le.mp (le_trans (le_max_right |x| |t|) (by linarith [le_max_left B 0]))⟩
  let A₁ : ℝ × ℝ → ℝ := fun p ↦ φt p * ηt p - φx p * ηx p -
    2 * Function.uncurry φ p * (Function.uncurry φ p ^ 2 - 1) * Function.uncurry η p
  let A₂ : ℝ × ℝ → ℝ := fun p ↦ 1 / 2 * ηt p ^ 2 - 1 / 2 * ηx p ^ 2 -
    (3 * Function.uncurry φ p ^ 2 - 1) * Function.uncurry η p ^ 2
  let A₃ : ℝ × ℝ → ℝ := fun p ↦ -2 * Function.uncurry φ p * Function.uncurry η p ^ 3
  let A₄ : ℝ × ℝ → ℝ := fun p ↦ -1 / 2 * Function.uncurry η p ^ 4
  have hA₁ := hIntB A₁ (by fun_prop) fun x t h ↦ by
    rcases hOut x t h with ⟨h1, h2, h3⟩; simp [A₁, Function.uncurry, h1, h2, h3]
  have hA₂ := hIntB A₂ (by fun_prop) fun x t h ↦ by
    rcases hOut x t h with ⟨h1, h2, h3⟩; simp [A₂, Function.uncurry, h1, h2, h3]
  have hA₃ := hIntB A₃ (by fun_prop) fun x t h ↦ by simp [A₃, Function.uncurry, (hOut x t h).1]
  have hA₄ := hIntB A₄ (by fun_prop) fun x t h ↦ by simp [A₄, Function.uncurry, (hOut x t h).1]
  have hSwap : ∀ G : ℝ × ℝ → ℝ, Integrable G → (∫ t : ℝ, ∫ x : ℝ, G (x, t)) = ∫ p, G p := by
    intro G hG
    have hGp : Integrable (fun p : ℝ × ℝ ↦ G p) (volume.prod volume) := by
      simpa [Measure.volume_eq_prod] using hG
    calc (∫ t : ℝ, ∫ x : ℝ, G (x, t))
      _ = ∫ x : ℝ, ∫ t : ℝ, G (x, t) :=
          (MeasureTheory.integral_integral_swap (f := fun x t ↦ G (x, t)) hGp).symm
      _ = ∫ p : ℝ × ℝ, G p ∂(volume.prod volume) :=
          (MeasureTheory.integral_prod G hGp).symm
      _ = ∫ p, G p := by simp [Measure.volume_eq_prod]
  have hDiff : ∀ ε x t : ℝ,
      phi4LagrangianDensity (fun y s ↦ φ y s + ε * η y s) x t - phi4LagrangianDensity φ x t =
        ε * A₁ (x, t) + ε ^ 2 * A₂ (x, t) + ε ^ 3 * A₃ (x, t) + ε ^ 4 * A₄ (x, t) := by
    intro ε x t
    have hdt : deriv (fun s ↦ φ x s + ε * η x s) t = φt (x, t) + ε * ηt (x, t) :=
      (((hφ1.contDiffOn.differentiableAt_snd isOpen_univ le_rfl (mem_univ (x, t))).hasDerivAt).add
        (((hη1.contDiffOn.differentiableAt_snd isOpen_univ le_rfl
          (mem_univ (x, t))).hasDerivAt).const_mul ε)).deriv
    have hdx : deriv (fun y ↦ φ y t + ε * η y t) x = φx (x, t) + ε * ηx (x, t) :=
      (((hφ1.contDiffOn.differentiableAt_fst isOpen_univ le_rfl (mem_univ (x, t))).hasDerivAt).add
        (((hη1.contDiffOn.differentiableAt_fst isOpen_univ le_rfl
          (mem_univ (x, t))).hasDerivAt).const_mul ε)).deriv
    rw [phi4LagrangianDensity_apply, phi4LagrangianDensity_apply, hdt, hdx]
    simp only [A₁, A₂, A₃, A₄, Function.uncurry, φt, φx, partialSnd_def, partialFst_def]
    ring
  have hPoly : phi4ActionDiff φ η = fun ε : ℝ ↦
      ε * (∫ p, A₁ p) + ε ^ 2 * (∫ p, A₂ p) + ε ^ 3 * (∫ p, A₃ p) + ε ^ 4 * (∫ p, A₄ p) := by
    ext ε; rw [phi4ActionDiff_apply]; simp_rw [hDiff ε]
    let S : ℝ × ℝ → ℝ := fun p ↦
      ε * A₁ p + ε ^ 2 * A₂ p + ε ^ 3 * A₃ p + ε ^ 4 * A₄ p
    have hs : Integrable S := (((hA₁.const_mul ε).add (hA₂.const_mul (ε ^ 2))).add
      (hA₃.const_mul (ε ^ 3))).add (hA₄.const_mul (ε ^ 4))
    change (∫ t : ℝ, ∫ x : ℝ, S (x, t)) = _
    rw [hSwap S hs]
    have h12 : (∫ p, ε * A₁ p + ε ^ 2 * A₂ p) =
        (∫ p, ε * A₁ p) + ∫ p, ε ^ 2 * A₂ p :=
      integral_add (hA₁.const_mul ε) (hA₂.const_mul (ε ^ 2))
    have h123 : (∫ p, ε * A₁ p + ε ^ 2 * A₂ p + ε ^ 3 * A₃ p) =
        (∫ p, ε * A₁ p + ε ^ 2 * A₂ p) + ∫ p, ε ^ 3 * A₃ p :=
      integral_add ((hA₁.const_mul ε).add (hA₂.const_mul (ε ^ 2))) (hA₃.const_mul (ε ^ 3))
    have h1234 : (∫ p, S p) =
        (∫ p, ε * A₁ p + ε ^ 2 * A₂ p + ε ^ 3 * A₃ p) + ∫ p, ε ^ 4 * A₄ p :=
      integral_add (((hA₁.const_mul ε).add (hA₂.const_mul (ε ^ 2))).add
        (hA₃.const_mul (ε ^ 3))) (hA₄.const_mul (ε ^ 4))
    rw [h1234, h123, h12]
    simp_rw [integral_const_mul]
  have hftt :=
    (contDiff_partialSnd_planar (n := 0) (contDiff_partialSnd_planar (n := 1) hφ)).continuous
  have hfxx :=
    (contDiff_partialFst_planar (n := 0) (contDiff_partialFst_planar (n := 1) hφ)).continuous
  have hi_t1 := hIntB (fun p ↦ φt p * ηt p) (by fun_prop) fun x t h ↦ by simp [(hOut x t h).2.2]
  have hi_t2 := hIntB (fun p ↦ partialSnd φt p * Function.uncurry η p) (by fun_prop)
    fun x t h ↦ by simp [Function.uncurry, (hOut x t h).1]
  have hi_x1 := hIntB (fun p ↦ φx p * ηx p) (by fun_prop) fun x t h ↦ by simp [(hOut x t h).2.1]
  have hi_x2 := hIntB (fun p ↦ partialFst φx p * Function.uncurry η p) (by fun_prop)
    fun x t h ↦ by simp [Function.uncurry, (hOut x t h).1]
  have hi_p := hIntB (fun p ↦
      2 * Function.uncurry φ p * (Function.uncurry φ p ^ 2 - 1) * Function.uncurry η p)
    (by fun_prop) fun x t h ↦ by simp [Function.uncurry, (hOut x t h).1]
  have hi_w := hIntB (fun p ↦ Function.uncurry (phi4WaveOp φ) p * Function.uncurry η p)
    ((continuous_uncurry_phi4WaveOp hφ).mul hcη)
    fun x t h ↦ by simp [Function.uncurry, (hOut x t h).1]
  have hIBP_t : ∫ p, φt p * ηt p = -∫ p, partialSnd φt p * Function.uncurry η p := by
    have hFub : ∀ G : ℝ × ℝ → ℝ, Integrable G → ∫ p, G p = ∫ x : ℝ, ∫ t : ℝ, G (x, t) :=
      fun G hG ↦ by
        have hGp : Integrable (fun p : ℝ × ℝ ↦ G p) (volume.prod volume) := by
          simpa [Measure.volume_eq_prod] using hG
        simpa [Measure.volume_eq_prod] using MeasureTheory.integral_prod G hGp
    rw [hFub _ hi_t1, hFub _ hi_t2, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact integral_mul_deriv_compact_zero
      (hcφt.comp (.prodMk_right x)) (hcη.comp (.prodMk_right x))
      (hftt.comp (.prodMk_right x)) (hcηt.comp (.prodMk_right x))
      (fun t ↦ ((contDiff_partialSnd_planar (n := 1) hφ).contDiffOn.differentiableAt_snd
        isOpen_univ le_rfl (mem_univ (x, t))).hasDerivAt)
      (fun t ↦ (hη1.contDiffOn.differentiableAt_snd
        isOpen_univ le_rfl (mem_univ (x, t))).hasDerivAt)
      fun t ht ↦ ⟨(hOut x t (lt_of_lt_of_le ht (le_max_right |x| |t|))).1,
        (hOut x t (lt_of_lt_of_le ht (le_max_right |x| |t|))).2.2⟩
  have hIBP_x : ∫ p, φx p * ηx p = -∫ p, partialFst φx p * Function.uncurry η p := by
    rw [← hSwap _ hi_x1, ← hSwap _ hi_x2, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    exact integral_mul_deriv_compact_zero
      (hcφx.comp (.prodMk_left t)) (hcη.comp (.prodMk_left t))
      (hfxx.comp (.prodMk_left t)) (hcηx.comp (.prodMk_left t))
      (fun x ↦ ((contDiff_partialFst_planar (n := 1) hφ).contDiffOn.differentiableAt_fst
        isOpen_univ le_rfl (mem_univ (x, t))).hasDerivAt)
      (fun x ↦ (hη1.contDiffOn.differentiableAt_fst
        isOpen_univ le_rfl (mem_univ (x, t))).hasDerivAt)
      fun x hx ↦ ⟨(hOut x t (lt_of_lt_of_le hx (le_max_left |x| |t|))).1,
        (hOut x t (lt_of_lt_of_le hx (le_max_left |x| |t|))).2.1⟩
  have hI₁ : ∫ p, A₁ p = -∫ t : ℝ, ∫ x : ℝ, phi4WaveOp φ x t * η x t := by
    have hi12 : Integrable (fun p ↦ φt p * ηt p - φx p * ηx p) := hi_t1.sub hi_x1
    have hsplit : ∫ p, A₁ p = (∫ p, φt p * ηt p) - (∫ p, φx p * ηx p) -
        ∫ p, 2 * Function.uncurry φ p * (Function.uncurry φ p ^ 2 - 1) * Function.uncurry η p := by
      rw [← integral_sub hi_t1 hi_x1, ← integral_sub hi12 hi_p]
    have hw_eq : ∫ p, Function.uncurry (phi4WaveOp φ) p * Function.uncurry η p =
        (∫ p, partialSnd φt p * Function.uncurry η p) -
          (∫ p, partialFst φx p * Function.uncurry η p) +
          ∫ p, 2 * Function.uncurry φ p * (Function.uncurry φ p ^ 2 - 1) *
            Function.uncurry η p := by
      have hi22 : Integrable (fun p ↦ partialSnd φt p * Function.uncurry η p -
          partialFst φx p * Function.uncurry η p) := hi_t2.sub hi_x2
      rw [← integral_sub hi_t2 hi_x2, ← integral_add hi22 hi_p]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨x, t⟩ ↦ ?_)
      simp only [phi4WaveOp_apply, Function.uncurry, φt, φx, partialSnd_def, partialFst_def]; ring
    have hw_swap : (∫ t : ℝ, ∫ x : ℝ, phi4WaveOp φ x t * η x t) =
        ∫ p, Function.uncurry (phi4WaveOp φ) p * Function.uncurry η p :=
      hSwap _ hi_w
    rw [hsplit, hIBP_t, hIBP_x, hw_swap, hw_eq]; ring
  rw [← hI₁, hPoly]; exact hasDerivAt_poly4_zero _ _ _ _

/-- Variational Euler–Lagrange characterization of classical `ϕ^4` solutions. -/
theorem isPhi4Solution_iff_eulerLagrange {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    IsPhi4Solution φ ↔
      ∀ η : ℝ → ℝ → ℝ, ContDiff ℝ 2 (Function.uncurry η) →
        HasCompactSupport (Function.uncurry η) → deriv (phi4ActionDiff φ η) 0 = 0 := by
  refine ⟨fun ⟨_, hsol⟩ η hη hsupp ↦ by
    rw [(hasDerivAt_phi4ActionDiff hφ hη hsupp).deriv]
    simp only [hsol, zero_mul, integral_zero, neg_zero], fun hvar ↦ ⟨hφ, ?_⟩⟩
  have hw := continuous_uncurry_phi4WaveOp hφ
  have hae : ∀ᵐ p : ℝ × ℝ ∂volume, Function.uncurry (phi4WaveOp φ) p = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hw.locallyIntegrable fun g hg hgs ↦ ?_
    let η : ℝ → ℝ → ℝ := Function.curry g
    have hu : Function.uncurry η = g := Function.uncurry_curry g
    have hg2 : ContDiff ℝ 2 (Function.uncurry η) := hu ▸ hg.of_le (by simp)
    have hd := (hasDerivAt_phi4ActionDiff hφ hg2 (hu ▸ hgs)).deriv
    rw [hvar η hg2 (hu ▸ hgs)] at hd
    have hint0 : Integrable (fun p : ℝ × ℝ ↦ g p • Function.uncurry (phi4WaveOp φ) p) :=
      (hg.continuous.smul hw).integrable_of_hasCompactSupport
        (hgs.smul_right (f' := Function.uncurry (phi4WaveOp φ)))
    have hint : Integrable (fun p : ℝ × ℝ ↦ g p • Function.uncurry (phi4WaveOp φ) p)
        (volume.prod volume) := by
      simpa [Measure.volume_eq_prod] using hint0
    have hprod : (∫ p : ℝ × ℝ, g p • Function.uncurry (phi4WaveOp φ) p) =
        ∫ t : ℝ, ∫ x : ℝ, g (x, t) • Function.uncurry (phi4WaveOp φ) (x, t) := by
      have h1 : (∫ p : ℝ × ℝ, g p • Function.uncurry (phi4WaveOp φ) p) =
          ∫ p : ℝ × ℝ, g p • Function.uncurry (phi4WaveOp φ) p ∂(volume.prod volume) := by
        simp [Measure.volume_eq_prod]
      rw [h1, MeasureTheory.integral_prod (fun p : ℝ × ℝ ↦ g p • Function.uncurry (phi4WaveOp φ) p)
        hint, MeasureTheory.integral_integral_swap hint]
    rw [hprod]
    have heq : (∫ t : ℝ, ∫ x : ℝ, g (x, t) • Function.uncurry (phi4WaveOp φ) (x, t)) =
        ∫ t : ℝ, ∫ x : ℝ, phi4WaveOp φ x t * η x t := by
      refine integral_congr_ae (μ := (volume : Measure ℝ)) (Filter.Eventually.of_forall fun t ↦ ?_)
      refine integral_congr_ae (μ := (volume : Measure ℝ)) (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [η, Function.uncurry, smul_eq_mul, mul_comm]
    linarith
  intro x t; exact congrFun ((hw.ae_eq_iff_eq volume continuous_zero).mp hae) (x, t)

end Papers.arxiv_2305_00497
