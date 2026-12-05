module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Xiaojing Ye, Haomin Zhou,
   "Neural Control of Parametric Solutions for High-Dimensional Evolution PDEs",
   arXiv:2302.00045, https://arxiv.org/abs/2302.00045, DOI: https://doi.org/10.1137/23m1549870.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00045.ParabolicError

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Total Forward Euler Discretization Bounds, Universal Poincaré Theorem, and Heat Witness

Total Forward-Euler-vs-PDE `L^2(Ω)` error bounds, domain-only universal Poincaré error theorem for
semilinear parabolic PDEs, and joint intended-domain non-vacuity witness on the 1D Dirichlet heat
equation (`arXiv:2302.00045`, Section 3.3.2, Theorem 3.5 and Corollary 3.7).

## Main declarations

- **Total Forward-Euler-vs-PDE `L^2(Ω)` error bounds**:
  `norm_toLp_eulerControlTrajectory_sub_solution_le_gronwallBound`,
  `norm_toLp_eulerControlTrajectory_sub_solution_le_exp_max_zero`,
  `norm_toLp_eulerControlTrajectory_sub_solution_le_exp_of_nonneg`.
- **Domain-only universal Poincaré error theorem**:
  `exists_poincare_semilinearParabolic_error_bounds`.
- **Joint 1D heat-equation non-vacuity witness**:
  `exists_heat_rom_control_euler_witness`.

## Source correspondence

From `main.tex` (`arXiv:2302.00045`):
- Theorem 3.5 (`\label{thm:ode-sol-approx-error}`, `\eqref{eq:utheta-ustar-L2}`):
  `exists_poincare_semilinearParabolic_error_bounds`.
- Corollary 3.7 (`\label{cor:ode-numerical-approx-error}`, `\eqref{eq:uhattheta-ustar-L2}`):
  `norm_toLp_eulerControlTrajectory_sub_solution_le_gronwallBound`,
  `norm_toLp_eulerControlTrajectory_sub_solution_le_exp_max_zero`,
  `norm_toLp_eulerControlTrajectory_sub_solution_le_exp_of_nonneg`,
  `exists_heat_rom_control_euler_witness`.

## Formalization Notes

See `README.md#formalization-notes`: in `\label{cor:ode-numerical-approx-error}`
(`\eqref{eq:uhattheta-ustar-L2}`), the Forward Euler ROM term requires discrete subset invariance
inside `closure Θ` and scales as `L_u * √|Ω| * h * M_V / 2 * (e^{L_V t} - 1)`, while the
parabolic term carries `+B / 2 - \lambda / C_p` and `ε` rather than `-B / 2 + η / C_p` and `ε_bar`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00045

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric PDE Set TauCeti TauCeti.PDE
  TopologicalSpace
open PaperLib.Analysis.PDE
open scoped ContDiff ENNReal Gradient Matrix Real RealInnerProductSpace Topology

private lemma memLp_of_continuousOn_closure {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp w 2 (volume.restrict Ω) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hw
  refine MemLp.of_bound
    ((hw.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) M ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact hM x (subset_closure hx)


section SharedParabolicROM

variable {m d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {lam B C_p T ε_0 ε : ℝ} (hlam : 0 ≤ lam) (hCp : 0 < C_p)
  (hellip : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ ξ : EuclideanSpace ℝ (Fin d),
    lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, A x ξ⟫_ℝ)
  (hA_diff : ContDiffOn ℝ 1 A Ω)
  (hA_bdd : ∃ M_A : ℝ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖A x‖ ≤ M_A)
  (hb_diff : ContDiffOn ℝ 1 b Ω)
  (hb_bdd : ∃ M_b : ℝ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ M_b)
  {Θ : Set (EuclideanSpace ℝ (Fin m))}
  {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
  {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {θ : ℝ → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
  {u_star : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  (hu_lp : ∀ θ' ∈ closure Θ, MemLp (u θ') 2 (volume.restrict Ω))
  (hu_cont : ∀ θ' ∈ closure Θ, ContinuousOn (u θ') (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  (hu_bdy : ∀ θ' ∈ closure Θ, ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u θ' x = 0)
  (hu_diff : ∀ θ' ∈ closure Θ, ContDiffOn ℝ 2 (u θ') Ω)
  (hu_grad : ∀ θ' ∈ closure Θ, MemLp (spatialGrad (u θ')) 2 (volume.restrict Ω))
  (hu_param_diff : ∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
    DifferentiableAt ℝ (fun ζ ↦ u ζ x) θ')
  (hu_param_grad_cont : ∀ θ' ∈ closure Θ,
    ContinuousOn (fun x ↦ spatialGrad (fun ζ ↦ u ζ x) θ') Ω)
  (hV_cont : ContinuousOn V (closure Θ))
  (hθ_mem : ∀ t ∈ Set.Icc 0 T, θ t ∈ closure Θ)
  (hθ_ode : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt θ (V (θ t)) (Set.Icc 0 T) t)
  (hg_lp : MemLp g 2 (volume.restrict Ω))
  (hu_star_lp : ∀ t ∈ Set.Icc 0 T, MemLp (u_star t) 2 (volume.restrict Ω))
  (hu_star_cont : ContinuousOn (Function.uncurry u_star)
    (Set.Icc 0 T ×ˢ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  (hu_star_diff : ∀ s ∈ Set.Ioo 0 T, ContDiffOn ℝ 2 (u_star s) Ω)
  (hu_star_grad : ∀ s ∈ Set.Ioo 0 T, MemLp (spatialGrad (u_star s)) 2 (volume.restrict Ω))


section CombinedEulerPDEError

variable {f : ℝ → ℝ} {L_f h L_V M_V L_u : ℝ} {n : ℕ}
  (hh : 0 ≤ h) (hnh : (n : ℝ) * h ≤ T) (hL_V : 0 ≤ L_V) (hL_u : 0 ≤ L_u)
  (hdivb : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |spatialDiv b x| ≤ B)
  (hf_lip : ∀ r₁ r₂ : ℝ, |f r₁ - f r₂| ≤ L_f * |r₁ - r₂|)
  (hconv : Convex ℝ (closure Θ))
  (hu_grad_le : ∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
    ‖spatialGrad (fun ζ ↦ u ζ x) θ'‖ ≤ L_u)
  (hM_V : ∀ ζ ∈ closure Θ, ‖V ζ‖ ≤ M_V)
  (hLip_V : ∀ ζ₁ ∈ closure Θ, ∀ ζ₂ ∈ closure Θ, ‖V ζ₁ - V ζ₂‖ ≤ L_V * ‖ζ₁ - ζ₂‖)
  (hiter_mem : ∀ k ≤ n, eulerControlTrajectory V h (θ 0) k ∈ closure Θ)
  (hu_star_dt_bdd : ∃ B_star : EuclideanSpace ℝ (Fin d) → ℝ, MemLp B_star 2 (volume.restrict Ω) ∧
    ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |semilinearParabolicOp A b (fun _ r ↦ f r) (u_star s) x| ≤ B_star x)
  (hsol : IsEvolutionIVPSolution (semilinearParabolicOp A b (fun _ r ↦ f r)) Ω T g u_star)
  (hpoinc : ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ},
    ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
    (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0) →
    ContDiffOn ℝ 1 w Ω → MemLp (spatialGrad w) 2 (volume.restrict Ω) →
    ∫ x in Ω, (w x) ^ 2 ≤ C_p * ∫ x in Ω, ‖spatialGrad w x‖ ^ 2)
  (hinit : ‖(hu_lp (θ 0) (hθ_mem 0 ⟨le_rfl, (mul_nonneg (Nat.cast_nonneg n) hh).trans hnh⟩)).toLp
      (u (θ 0)) - hg_lp.toLp g‖ ≤ ε_0)
  (hres_lp : ∀ θ' ∈ closure Θ,
    MemLp (semilinearParabolicOp A b (fun _ r ↦ f r) (u θ')) 2 (volume.restrict Ω))
  (hres : ∀ θ' ∈ closure Θ,
    Real.sqrt (tangentLoss u (semilinearParabolicOp A b (fun _ r ↦ f r))
      (volume.restrict Ω) θ' (V θ')) ≤ ε)

include hΩ hlam hCp hellip hA_diff hA_bdd hb_diff hb_bdd hu_lp hu_cont hu_bdy hu_diff hu_grad
  hu_param_diff hu_param_grad_cont hV_cont hθ_mem hθ_ode hg_lp hu_star_lp hu_star_cont
  hu_star_diff hu_star_grad hh hnh hL_V hL_u hdivb hf_lip hconv hu_grad_le hM_V hLip_V hiter_mem
  hu_star_dt_bdd hsol hpoinc hinit hres_lp hres

/-- **Total Forward-Euler-vs-PDE `L^2(Ω)` error bound (all-sign `gronwallBound` form)**: combines
the repaired Forward Euler ROM discretization bound with the semilinear parabolic approximation
bound at `t = n * h`. -/
theorem norm_toLp_eulerControlTrajectory_sub_solution_le_gronwallBound :
    ‖(hu_lp (eulerControlTrajectory V h (θ 0) n) (hiter_mem n le_rfl)).toLp
        (u (eulerControlTrajectory V h (θ 0) n)) -
      (hu_star_lp (n * h) ⟨mul_nonneg (Nat.cast_nonneg n) hh, hnh⟩).toLp (u_star (n * h))‖ ≤
      L_u * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * h * M_V / 2 *
        (Real.exp (L_V * (n * h)) - 1) +
      gronwallBound ε_0 (L_f + B / 2 - lam / C_p) ε (n * h) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hT : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hh).trans hnh
  have hsub_Icc : Set.Icc 0 ((n : ℝ) * h) ⊆ Set.Icc 0 T := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hnh⟩
  have hnh_mem : (n : ℝ) * h ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg n) hh, hnh⟩
  have heuler := norm_toLp_eulerControlTrajectory_sub_le hΩ hconv hh hL_V hL_u hu_lp
    hu_param_diff hu_grad_le (fun τ hτ ↦ hθ_mem τ (hsub_Icc hτ))
    (fun τ hτ ↦ (hθ_ode τ (hsub_Icc hτ)).mono hsub_Icc) hiter_mem hM_V hLip_V
  have hpde := norm_toLp_sub_le_gronwallBound_of_lipschitz_poincare hΩ hlam hCp hellip hA_diff
    hA_bdd hb_diff hb_bdd hu_lp hu_cont hu_bdy hu_diff hu_grad hu_param_diff hu_param_grad_cont
    hV_cont hθ_mem hθ_ode hg_lp hu_star_lp hu_star_cont hu_star_diff hu_star_grad hT hdivb
    ⟨fun _ ↦ L_u, memLp_const L_u, hu_grad_le⟩ hinit hf_lip hu_star_dt_bdd hsol hpoinc hres_lp
    hres (n * h) hnh_mem
  exact (norm_sub_le_norm_sub_add_norm_sub _
    ((hu_lp (θ (n * h)) (hθ_mem (n * h) hnh_mem)).toLp (u (θ (n * h)))) _).trans
    (add_le_add heuler hpde)

/-- **Total Forward-Euler-vs-PDE `L^2(Ω)` error bound (sign-unrestricted exponential form)**. -/
theorem norm_toLp_eulerControlTrajectory_sub_solution_le_exp_max_zero :
    ‖(hu_lp (eulerControlTrajectory V h (θ 0) n) (hiter_mem n le_rfl)).toLp
        (u (eulerControlTrajectory V h (θ 0) n)) -
      (hu_star_lp (n * h) ⟨mul_nonneg (Nat.cast_nonneg n) hh, hnh⟩).toLp (u_star (n * h))‖ ≤
      L_u * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * h * M_V / 2 *
        (Real.exp (L_V * (n * h)) - 1) +
      Real.exp (max (L_f + B / 2 - lam / C_p) 0 * (n * h)) * (ε_0 + ε * (n * h)) := by
  have hT : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hh).trans hnh
  have hε_nn : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hres (θ 0) (hθ_mem 0 ⟨le_rfl, hT⟩))
  have hε0_nn : 0 ≤ ε_0 := (norm_nonneg _).trans hinit
  exact (norm_toLp_eulerControlTrajectory_sub_solution_le_gronwallBound hΩ hlam hCp hellip
    hA_diff hA_bdd hb_diff hb_bdd hu_lp hu_cont hu_bdy hu_diff hu_grad hu_param_diff
    hu_param_grad_cont hV_cont hθ_mem hθ_ode hg_lp hu_star_lp hu_star_cont hu_star_diff
    hu_star_grad hh hnh hL_V hL_u hdivb hf_lip hconv hu_grad_le hM_V hLip_V hiter_mem
    hu_star_dt_bdd hsol hpoinc hinit hres_lp hres).trans
    (add_le_add le_rfl (ODE.gronwallBound_le_exp_max_zero_mul_add hε0_nn hε_nn
      (mul_nonneg (Nat.cast_nonneg n) hh)))

/-- **Total Forward-Euler-vs-PDE `L^2(Ω)` error bound (nonnegative-rate exponential form)**. -/
theorem norm_toLp_eulerControlTrajectory_sub_solution_le_exp_of_nonneg
    (hrate : 0 ≤ L_f + B / 2 - lam / C_p) :
    ‖(hu_lp (eulerControlTrajectory V h (θ 0) n) (hiter_mem n le_rfl)).toLp
        (u (eulerControlTrajectory V h (θ 0) n)) -
      (hu_star_lp (n * h) ⟨mul_nonneg (Nat.cast_nonneg n) hh, hnh⟩).toLp (u_star (n * h))‖ ≤
      L_u * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * h * M_V / 2 *
        (Real.exp (L_V * (n * h)) - 1) +
      Real.exp ((L_f + B / 2 - lam / C_p) * (n * h)) * (ε_0 + ε * (n * h)) := by
  have hT : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hh).trans hnh
  have hε_nn : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hres (θ 0) (hθ_mem 0 ⟨le_rfl, hT⟩))
  exact (norm_toLp_eulerControlTrajectory_sub_solution_le_gronwallBound hΩ hlam hCp hellip
    hA_diff hA_bdd hb_diff hb_bdd hu_lp hu_cont hu_bdy hu_diff hu_grad hu_param_diff
    hu_param_grad_cont hV_cont hθ_mem hθ_ode hg_lp hu_star_lp hu_star_cont hu_star_diff
    hu_star_grad hh hnh hL_V hL_u hdivb hf_lip hconv hu_grad_le hM_V hLip_V hiter_mem
    hu_star_dt_bdd hsol hpoinc hinit hres_lp hres).trans
    (add_le_add le_rfl (ODE.gronwallBound_le_exp_mul_add_of_nonneg hrate hε_nn))

end CombinedEulerPDEError

end SharedParabolicROM

/-- **Domain-only universal Poincaré error theorem for semilinear parabolic PDEs**: on any bounded
open set `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`), there exists a squared Poincaré constant
`C_p > 0` depending **only** on `(d, Ω)` such that for every uniformly elliptic, divergence-bounded
semilinear parabolic IVP and neural-controlled reduced-order trajectory, all three error bounds
(exact all-sign `gronwallBound`, sign-unrestricted `exp (max α 0 * t)`, and nonnegative-rate
`exp (α * t)`) hold simultaneously across `Set.Icc 0 T`. -/
theorem exists_poincare_semilinearParabolic_error_bounds {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C_p > 0, ∀ {m : ℕ}
      {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {f : ℝ → ℝ} {lam B L_f T ε_0 ε : ℝ} {Θ : Set (EuclideanSpace ℝ (Fin m))}
      {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
      {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
      {θ : ℝ → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
      {u_star : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hT : 0 ≤ T)
      (hu_lp : ∀ θ' ∈ closure Θ, MemLp (u θ') 2 (volume.restrict Ω))
      (hθ_mem : ∀ t ∈ Set.Icc 0 T, θ t ∈ closure Θ)
      (hg_lp : MemLp g 2 (volume.restrict Ω))
      (hu_star_lp : ∀ t ∈ Set.Icc 0 T, MemLp (u_star t) 2 (volume.restrict Ω)),
      0 ≤ lam →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ ξ : EuclideanSpace ℝ (Fin d),
        lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, A x ξ⟫_ℝ) →
      ContDiffOn ℝ 1 A Ω → (∃ M_A : ℝ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖A x‖ ≤ M_A) →
      ContDiffOn ℝ 1 b Ω → (∃ M_b : ℝ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ M_b) →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |spatialDiv b x| ≤ B) →
      (∀ r₁ r₂ : ℝ, |f r₁ - f r₂| ≤ L_f * |r₁ - r₂|) →
      (∀ θ' ∈ closure Θ, ContinuousOn (u θ') (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      (∀ θ' ∈ closure Θ, ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u θ' x = 0) →
      (∀ θ' ∈ closure Θ, ContDiffOn ℝ 2 (u θ') Ω) →
      (∀ θ' ∈ closure Θ, MemLp (spatialGrad (u θ')) 2 (volume.restrict Ω)) →
      (∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        DifferentiableAt ℝ (fun ζ ↦ u ζ x) θ') →
      (∀ θ' ∈ closure Θ, ContinuousOn (fun x ↦ spatialGrad (fun ζ ↦ u ζ x) θ') Ω) →
      (∃ B_u : EuclideanSpace ℝ (Fin d) → ℝ, MemLp B_u 2 (volume.restrict Ω) ∧
        ∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖spatialGrad (fun ζ ↦ u ζ x) θ'‖ ≤ B_u x) →
      ContinuousOn V (closure Θ) →
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt θ (V (θ t)) (Set.Icc 0 T) t) →
      ContinuousOn (Function.uncurry u_star)
        (Set.Icc 0 T ×ˢ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      (∀ s ∈ Set.Ioo 0 T, ContDiffOn ℝ 2 (u_star s) Ω) →
      (∀ s ∈ Set.Ioo 0 T, MemLp (spatialGrad (u_star s)) 2 (volume.restrict Ω)) →
      (∃ B_star : EuclideanSpace ℝ (Fin d) → ℝ, MemLp B_star 2 (volume.restrict Ω) ∧
        ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          |semilinearParabolicOp A b (fun _ r ↦ f r) (u_star s) x| ≤ B_star x) →
      IsEvolutionIVPSolution (semilinearParabolicOp A b (fun _ r ↦ f r)) Ω T g u_star →
      ‖(hu_lp (θ 0) (hθ_mem 0 ⟨le_rfl, hT⟩)).toLp (u (θ 0)) - hg_lp.toLp g‖ ≤ ε_0 →
      (∀ θ' ∈ closure Θ,
        MemLp (semilinearParabolicOp A b (fun _ r ↦ f r) (u θ')) 2 (volume.restrict Ω)) →
      (∀ θ' ∈ closure Θ,
        Real.sqrt (tangentLoss u (semilinearParabolicOp A b (fun _ r ↦ f r))
          (volume.restrict Ω) θ' (V θ')) ≤ ε) →
      ∀ t (ht : t ∈ Set.Icc 0 T),
        ‖(hu_lp (θ t) (hθ_mem t ht)).toLp (u (θ t)) - (hu_star_lp t ht).toLp (u_star t)‖ ≤
          gronwallBound ε_0 (L_f + B / 2 - lam / C_p) ε t ∧
        ‖(hu_lp (θ t) (hθ_mem t ht)).toLp (u (θ t)) - (hu_star_lp t ht).toLp (u_star t)‖ ≤
          Real.exp (max (L_f + B / 2 - lam / C_p) 0 * t) * (ε_0 + ε * t) ∧
        (0 ≤ L_f + B / 2 - lam / C_p →
          ‖(hu_lp (θ t) (hθ_mem t ht)).toLp (u (θ t)) - (hu_star_lp t ht).toLp (u_star t)‖ ≤
            Real.exp ((L_f + B / 2 - lam / C_p) * t) * (ε_0 + ε * t)) := by
  obtain ⟨C_p, hCp_pos, hpoinc⟩ := exists_poincare_constant_of_isBounded hd hΩ
  refine ⟨C_p, hCp_pos, ?_⟩
  intro m A b f lam B L_f T ε_0 ε Θ u V θ g u_star hT hu_lp hθ_mem hg_lp hu_star_lp hlam hellip
    hA_diff hA_bdd hb_diff hb_bdd hdivb hf_lip hu_cont hu_bdy hu_diff hu_grad hu_param_diff
    hu_param_grad_cont hu_param_grad_bdd hV_cont hθ_ode hu_star_cont hu_star_diff hu_star_grad
    hu_star_dt_bdd hsol hinit hres_lp hres t ht
  have h1 := norm_toLp_sub_le_gronwallBound_of_lipschitz_poincare hΩ hlam hCp_pos hellip hA_diff
    hA_bdd hb_diff hb_bdd hu_lp hu_cont hu_bdy hu_diff hu_grad hu_param_diff hu_param_grad_cont
    hV_cont hθ_mem hθ_ode hg_lp hu_star_lp hu_star_cont hu_star_diff hu_star_grad hT hdivb
    hu_param_grad_bdd hinit hf_lip hu_star_dt_bdd hsol hpoinc hres_lp hres t ht
  have hε_nn : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hres (θ 0) (hθ_mem 0 ⟨le_rfl, hT⟩))
  have hε0_nn : 0 ≤ ε_0 := (norm_nonneg _).trans hinit
  exact ⟨h1, h1.trans (ODE.gronwallBound_le_exp_max_zero_mul_add hε0_nn hε_nn ht.1),
    fun hrate ↦ h1.trans (ODE.gronwallBound_le_exp_mul_add_of_nonneg hrate hε_nn)⟩

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness on the 1D Heat Equation -/

section JointHeatWitness

private lemma eulerControlTrajectory_linear_smul {m : ℕ} (c h : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    eulerControlTrajectory (fun θ ↦ c • θ) h θ₀ k = (1 + h * c) ^ k • θ₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [eulerControlTrajectory_succ, ih, smul_smul, smul_smul, ← add_smul, pow_succ]
    congr 1; ring

private lemma normalizedBoxSineMode_one_props :
    ContDiff ℝ ⊤ (normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1)) ∧
      ContDiff ℝ ⊤
        (spatialGrad (normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1))) ∧
      (∫ x in (openBox (0 : Fin 1 → ℝ) (fun _ ↦ 1) : Set (EuclideanSpace ℝ (Fin 1))),
        (normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1) x) ^ 2 = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        |normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1) x| ≤ Real.sqrt 2) ∧
      ∀ x : EuclideanSpace ℝ (Fin 1),
        spatialDiv (spatialGrad
          (normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1))) x =
          -π ^ 2 * normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1) x := by
  let g := normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
  have hg_smooth : ContDiff ℝ ⊤ g := contDiff_normalizedBoxSineMode _ _ _
  have hg_grad_smooth : ContDiff ℝ ⊤ (spatialGrad g) := by
    rw [funext (spatialGrad_eq_gradient g)]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm.contDiff.comp
      (hg_smooth.fderiv_right le_top)
  refine ⟨hg_smooth, hg_grad_smooth, setIntegral_norm_spatialGrad_sq_normalizedBoxSineMode_one.1,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [normalizedBoxSineMode_apply, boxSineMode_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Pi.zero_apply,
      sub_zero, div_one]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)
  · rw [spatialDiv_spatialGrad ((hg_smooth.of_le le_top : ContDiff ℝ 2 g).contDiffAt),
      laplacian_normalizedBoxSineMode]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Nat.cast_one, one_mul, Pi.zero_apply,
      sub_zero, div_one, Finset.sum_singleton]

private lemma laplacian_const_mul_sineMode (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    let A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let g := normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
    semilinearParabolicOp A 0 (fun _ _ ↦ 0) (fun y ↦ c * g y) x = -π ^ 2 * c * g x := by
  intro A g
  obtain ⟨hg_smooth, hg_grad_smooth, _, _, hg_lap⟩ := normalizedBoxSineMode_one_props
  rw [semilinearParabolicOp_apply]
  simp only [A, ContinuousLinearMap.id_apply, Pi.zero_apply, inner_zero_left, add_zero]
  have hgrad_smul : spatialGrad (fun y ↦ c * g y) = fun y ↦ c • spatialGrad g y := by
    ext y i
    have hdiff_y : DifferentiableAt ℝ g y :=
      ((hg_smooth.of_le le_top : ContDiff ℝ 1 g).differentiable one_ne_zero).differentiableAt
    simpa only [spatialGrad_apply, PiLp.smul_apply, smul_eq_mul] using
      partialDeriv_const_smul i c hdiff_y
  have hdiv_smul : spatialDiv (fun y ↦ c • spatialGrad g y) x =
      c * spatialDiv (spatialGrad g) x := by
    rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgi : DifferentiableAt ℝ (fun y ↦ spatialGrad g y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
        (((hg_grad_smooth.of_le le_top : ContDiff ℝ 1 (spatialGrad g)).differentiable
          one_ne_zero).differentiableAt)
    simpa only [PiLp.smul_apply, smul_eq_mul] using partialDeriv_const_smul i c hgi
  rw [hgrad_smul, hdiv_smul, hg_lap x]; ring

private lemma hasDerivAt_exp_neg_pi_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-π ^ 2 * s)) (-π ^ 2 * Real.exp (-π ^ 2 * t)) t := by
  have hd := ((hasDerivAt_id t).const_mul (-π ^ 2)).exp
  exact hd.congr_deriv (by simp only [id_eq, mul_one]; ring)

private lemma heat_witness_ivp_and_loss :
    let Ω := openBox (0 : Fin 1 → ℝ) (fun _ ↦ 1)
    let A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let g := normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
    let u_star : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ Real.exp (-π ^ 2 * t) * g x
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
    let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun θ x ↦ θ 0 * g x
    let V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun θ ↦ (-π ^ 2) • θ
    let θ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    IsEvolutionIVPSolution (semilinearParabolicOp A 0 (fun _ _ ↦ 0)) Ω 1 g u_star ∧
      (∀ (θ' x : EuclideanSpace ℝ (Fin 1)), spatialGrad (fun ζ ↦ u ζ x) θ' = g x • θ₀) ∧
      ∀ θ' ∈ closure Θ,
        tangentLoss u (semilinearParabolicOp A 0 (fun _ _ ↦ 0))
          (volume.restrict Ω) θ' (V θ') = 0 := by
  intro Ω A g u_star Θ u V θ₀
  have hab : ∀ i : Fin 1, (0 : Fin 1 → ℝ) i < (fun _ : Fin 1 ↦ (1 : ℝ)) i := fun _ ↦ zero_lt_one
  have hpderiv_u : ∀ (θ' x : EuclideanSpace ℝ (Fin 1)),
      spatialGrad (fun ζ ↦ u ζ x) θ' = g x • θ₀ := fun θ' x ↦ by
    ext i; fin_cases i
    have hclm : (fun ζ : EuclideanSpace ℝ (Fin 1) ↦ u ζ x) =
        fun ζ ↦ (g x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ζ := by ext ζ; simp [u, mul_comm]
    rw [spatialGrad_apply, hclm, partialDeriv_clm]; simp [θ₀, EuclideanSpace.single]
  refine ⟨isEvolutionIVPSolution_iff.mpr ⟨fun t _ x _ ↦ ?_, fun x _ ↦ by simp [u_star],
    fun t _ x hx ↦ ?_⟩, hpderiv_u, fun θ' _ ↦ ?_⟩
  · exact ((hasDerivAt_exp_neg_pi_sq t).mul_const (g x)).congr_deriv
      (by rw [laplacian_const_mul_sineMode])
  · dsimp only [u_star, g]; rw [normalizedBoxSineMode_eq_zero_on_frontier hab _ hx, mul_zero]
  · rw [tangentLoss_def]
    have hzero : (fun x ↦ (paramDirectionalDeriv u θ' (V θ') x -
        semilinearParabolicOp A 0 (fun _ _ ↦ 0) (u θ') x) ^ 2) = fun _ ↦ 0 := by
      ext x
      rw [paramDirectionalDeriv_apply, hpderiv_u θ' x,
        show u θ' = fun y ↦ θ' 0 * g y from rfl, laplacian_const_mul_sineMode (θ' 0) x]
      dsimp only [V]; rw [real_inner_smul_left, real_inner_smul_right]
      have hinner_single : ⟪θ₀, θ'⟫_ℝ = θ' 0 := by
        simp [θ₀, EuclideanSpace.single, PiLp.inner_apply]
      rw [hinner_single]; ring
    rw [hzero]; exact integral_zero _ _

/-- **Joint intended-domain witness on `Ω = openBox 0 1 ⊆ EuclideanSpace ℝ (Fin 1)`**: for the 1D
Dirichlet heat equation `∂_t u = Δ u` (`A = id`, `b = 0`, `f = 0`, `lam = 1`, `B = 0`, `L_f = 0`,
`C_p = 1`) with nontrivial initial mode `g = normalizedBoxSineMode 0 1 1`, exact solution
`u_star t x = exp (-π^2 * t) * g x`, 1-parameter ROM `u θ x = θ 0 * g x` on `Θ = Metric.ball 0 2`,
and linear control field `V θ = (-π^2) • θ`, all hypotheses of the parabolic approximation and
Forward Euler discretization theorems hold simultaneously (`h = 1 / 10`, `n = 10`, `T = 1`),
achieving exact `0` continuous-time ROM error and explicit `O(h)` Forward Euler error. -/
theorem exists_heat_rom_control_euler_witness :
    let Ω := openBox (0 : Fin 1 → ℝ) (fun _ ↦ 1)
    let A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let g := normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
    let u_star : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ Real.exp (-π ^ 2 * t) * g x
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
    let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun θ x ↦ θ 0 * g x
    let V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun θ ↦ (-π ^ 2) • θ
    let θ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let θ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (-π ^ 2 * t) • θ₀
    ∃ (hg_lp : MemLp g 2 (volume.restrict Ω))
      (hu_lp : ∀ θ' ∈ closure Θ, MemLp (u θ') 2 (volume.restrict Ω))
      (hu_star_lp : ∀ t ∈ Set.Icc (0 : ℝ) 1, MemLp (u_star t) 2 (volume.restrict Ω))
      (hθ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ t ∈ closure Θ)
      (hiter_mem : ∀ k ≤ 10, eulerControlTrajectory V (1 / 10) (θ 0) k ∈ closure Θ),
      hg_lp.toLp g ≠ 0 ∧
      IsEvolutionIVPSolution (semilinearParabolicOp A 0 (fun _ _ ↦ 0)) Ω 1 g u_star ∧
      (∀ θ' ∈ closure Θ,
        tangentLoss u (semilinearParabolicOp A 0 (fun _ _ ↦ 0))
          (volume.restrict Ω) θ' (V θ') = 0) ∧
      (∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
        ‖(hu_lp (θ t) (hθ_mem t ht)).toLp (u (θ t)) - (hu_star_lp t ht).toLp (u_star t)‖ = 0) ∧
      ‖(hu_lp (eulerControlTrajectory V (1 / 10) (θ 0) 10) (hiter_mem 10 le_rfl)).toLp
          (u (eulerControlTrajectory V (1 / 10) (θ 0) 10)) -
        (hu_star_lp ((10 : ℕ) * (1 / 10 : ℝ)) ⟨by norm_num, by norm_num⟩).toLp
          (u_star ((10 : ℕ) * (1 / 10 : ℝ)))‖ ≤
        Real.sqrt 2 * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 1)))) *
          (1 / 10) * (2 * π ^ 2) / 2 * (Real.exp (π ^ 2 * ((10 : ℕ) * (1 / 10 : ℝ))) - 1) := by
  intro Ω A g u_star Θ u V θ₀ θ
  have hab : ∀ i : Fin 1, (0 : Fin 1 → ℝ) i < (fun _ : Fin 1 ↦ (1 : ℝ)) i := fun _ ↦ zero_lt_one
  have hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := isBounded_openBox _ _
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨hg_smooth, hg_grad_smooth, hg_sq, hg_abs, _⟩ := normalizedBoxSineMode_one_props
  obtain ⟨hsol, hpderiv_u, hloss0⟩ := heat_witness_ivp_and_loss
  have hg_lp : MemLp g 2 (volume.restrict Ω) :=
    memLp_of_continuousOn_closure hΩ hg_smooth.continuous.continuousOn
  have hg_grad_lp : MemLp (spatialGrad g) 2 (volume.restrict Ω) :=
    (memLp_of_continuousOn_closure hΩ hg_grad_smooth.continuous.norm.continuousOn).of_le_mul
      (c := 1) hg_grad_smooth.continuous.aestronglyMeasurable.restrict
      (.of_forall fun _ ↦ by simp [g])
  have hu_lp : ∀ θ' ∈ closure Θ, MemLp (u θ') 2 (volume.restrict Ω) :=
    fun θ' _ ↦ hg_lp.const_mul (θ' 0)
  have hu_star_lp : ∀ t ∈ Set.Icc (0 : ℝ) 1, MemLp (u_star t) 2 (volume.restrict Ω) :=
    fun t _ ↦ hg_lp.const_mul (Real.exp (-π ^ 2 * t))
  have hcl_eq : closure Θ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 :=
    closure_ball 0 (by norm_num)
  have hθ0_norm : ‖θ₀‖ = 1 := by simp [θ₀]
  have hθ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ t ∈ closure Θ := fun t ht ↦ by
    rw [hcl_eq, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), hθ0_norm, mul_one]
    linarith [Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg π)) ht.1)]
  have hθ0_eq : θ 0 = θ₀ := by simp [θ]
  have hiter_mem : ∀ k ≤ 10, eulerControlTrajectory V (1 / 10) (θ 0) k ∈ closure Θ := fun k _ ↦ by
    rw [hcl_eq, hθ0_eq, eulerControlTrajectory_linear_smul (-π ^ 2) (1 / 10) θ₀ k,
      Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_pow, hθ0_norm,
      mul_one]
    have hfactor : |1 + 1 / 10 * -π ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [Real.pi_gt_three, Real.pi_lt_four]
    exact (pow_le_one₀ (abs_nonneg _) hfactor).trans (by norm_num)
  have hg_ne_zero : hg_lp.toLp g ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have hsq0 : ‖hg_lp.toLp g‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
    rwa [norm_lp_two_sq_eq_integral hg_lp.coeFn_toLp, hg_sq] at hsq0
  have hθ_ode : ∀ t : ℝ, HasDerivAt θ (V (θ t)) t := fun t ↦
    ((hasDerivAt_exp_neg_pi_sq t).smul_const θ₀).congr_deriv (by simp [V, θ, smul_smul])
  have hgrad_scale : ∀ c : ℝ, spatialGrad (fun y ↦ c * g y) = c • spatialGrad g := fun c ↦ by
    ext y i
    have hdy : DifferentiableAt ℝ g y :=
      ((hg_smooth.of_le le_top : ContDiff ℝ 1 g).differentiable one_ne_zero).differentiableAt
    simpa only [spatialGrad_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] using
      partialDeriv_const_smul i c hdy
  have hu_cont : ∀ θ' ∈ closure Θ, ContinuousOn (u θ') (closure (Ω : Set _)) :=
    fun _ _ ↦ continuousOn_const.mul hg_smooth.continuous.continuousOn
  have hu_bdy : ∀ θ' ∈ closure Θ, ∀ x ∈ frontier (Ω : Set _), u θ' x = 0 := fun _ _ x hx ↦ by
    dsimp only [u, g]; rw [normalizedBoxSineMode_eq_zero_on_frontier hab _ hx, mul_zero]
  have hu_diff : ∀ θ' ∈ closure Θ, ContDiffOn ℝ 2 (u θ') Ω :=
    fun _ _ ↦ (contDiff_const.mul (hg_smooth.of_le le_top)).contDiffOn
  have hu_grad : ∀ θ' ∈ closure Θ, MemLp (spatialGrad (u θ')) 2 (volume.restrict Ω) :=
    fun θ' _ ↦ (hgrad_scale (θ' 0)) ▸ hg_grad_lp.const_smul (θ' 0)
  have hu_param_diff : ∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set _),
      DifferentiableAt ℝ (fun ζ ↦ u ζ x) θ' :=
    fun _ _ x _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.mul_const (g x)
  have hu_param_grad_cont : ∀ θ' ∈ closure Θ,
      ContinuousOn (fun x ↦ spatialGrad (fun ζ ↦ u ζ x) θ') Ω := fun θ' _ ↦ by
    rw [funext (hpderiv_u θ')]; exact hg_smooth.continuous.continuousOn.smul continuousOn_const
  have hu_grad_le : ∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set _),
      ‖spatialGrad (fun ζ ↦ u ζ x) θ'‖ ≤ Real.sqrt 2 := fun θ' _ x _ ↦ by
    rw [hpderiv_u θ' x, norm_smul, Real.norm_eq_abs, hθ0_norm, mul_one]; exact hg_abs x
  have hu_star_cont : ContinuousOn (Function.uncurry u_star) (Set.Icc 0 1 ×ˢ closure (Ω : Set _)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (hg_smooth.continuous.comp continuous_snd)).continuousOn
  have hu_star_diff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ContDiffOn ℝ 2 (u_star s) Ω :=
    fun _ _ ↦ (contDiff_const.mul (hg_smooth.of_le le_top)).contDiffOn
  have hu_star_grad : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      MemLp (spatialGrad (u_star s)) 2 (volume.restrict Ω) := fun s _ ↦
    (hgrad_scale (Real.exp (-π ^ 2 * s))) ▸ hg_grad_lp.const_smul (Real.exp (-π ^ 2 * s))
  have hu_star_dt_bdd : ∃ B_star : EuclideanSpace ℝ (Fin 1) → ℝ,
      MemLp B_star 2 (volume.restrict Ω) ∧ ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ (Ω : Set _),
        |semilinearParabolicOp A 0 (fun _ _ ↦ 0) (u_star s) x| ≤ B_star x := by
    refine ⟨fun _ ↦ π ^ 2 * Real.sqrt 2, memLp_const _, fun s hs x _ ↦ ?_⟩
    rw [show u_star s = fun y ↦ Real.exp (-π ^ 2 * s) * g y from rfl,
      laplacian_const_mul_sineMode (Real.exp (-π ^ 2 * s)) x, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg π), abs_of_pos (Real.exp_pos _)]
    have hexp1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg π)) hs.1.le)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (sq_nonneg π)) (hg_abs x)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hpoinc : ∀ {w : EuclideanSpace ℝ (Fin 1) → ℝ}, ContinuousOn w (closure (Ω : Set _)) →
      (∀ x ∈ frontier (Ω : Set _), w x = 0) → ContDiffOn ℝ 1 w Ω →
      MemLp (spatialGrad w) 2 (volume.restrict Ω) →
      ∫ x in Ω, (w x) ^ 2 ≤ 1 * ∫ x in Ω, ‖spatialGrad w x‖ ^ 2 := fun hw_c hw_z hw_d hw_g ↦ by
    have hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), x 0 ∈ Set.Icc (0 : ℝ) 1 :=
      fun x hx ↦ by rw [coe_openBox] at hx; exact ⟨(hx 0).1.le, (hx 0).2.le⟩
    simpa using setIntegral_sq_le_mul_setIntegral_norm_spatialGrad_sq_of_subset_slab hΩ hslab
      hw_c hw_z hw_d hw_g
  have hinit0 : ‖(hu_lp (θ 0) (hθ_mem 0 ⟨le_rfl, zero_le_one⟩)).toLp (u (θ 0)) -
      hg_lp.toLp g‖ ≤ 0 := by
    have heq : u (θ 0) = g := by ext x; simp [u, hθ0_eq, θ₀, EuclideanSpace.single]
    have htoLp_eq : (hu_lp (θ 0) (hθ_mem 0 ⟨le_rfl, zero_le_one⟩)).toLp (u (θ 0)) =
        hg_lp.toLp g := by rw [MemLp.toLp_eq_toLp_iff, heq]
    rw [htoLp_eq, sub_self, norm_zero]
  have hres_lp : ∀ θ' ∈ closure Θ,
      MemLp (semilinearParabolicOp A 0 (fun _ _ ↦ 0) (u θ')) 2 (volume.restrict Ω) := fun θ' _ ↦ by
    rw [show u θ' = fun y ↦ θ' 0 * g y from rfl, funext (laplacian_const_mul_sineMode (θ' 0))]
    exact hg_lp.const_mul (-π ^ 2 * θ' 0)
  have hres0 : ∀ θ' ∈ closure Θ, Real.sqrt (tangentLoss u (semilinearParabolicOp A 0 (fun _ _ ↦ 0))
      (volume.restrict Ω) θ' (V θ')) ≤ 0 := fun θ' hθ' ↦ by rw [hloss0 θ' hθ', Real.sqrt_zero]
  have hV_cont : ContinuousOn V (closure Θ) := continuousOn_id.const_smul (-π ^ 2)
  have hpde_zero : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
      ‖(hu_lp (θ t) (hθ_mem t ht)).toLp (u (θ t)) - (hu_star_lp t ht).toLp (u_star t)‖ = 0 := by
    intro t ht
    have hle := norm_toLp_sub_le_gronwallBound_of_lipschitz_poincare
      (A := A) (b := 0) (f := fun _ ↦ 0) (u := u) (V := V) (θ := θ) (g := g) (u_star := u_star)
      (lam := 1) (B := 0) (C_p := 1) (L_f := 0) (T := 1) (ε_0 := 0) (ε := 0)
      hΩ zero_le_one zero_lt_one (fun _ _ _ ↦ by simp [A])
      contDiffOn_const ⟨1, fun _ _ ↦ by simp [A]⟩ contDiffOn_const ⟨0, fun _ _ ↦ by simp⟩
      hu_lp hu_cont hu_bdy hu_diff hu_grad hu_param_diff hu_param_grad_cont hV_cont hθ_mem
      (fun s _ ↦ (hθ_ode s).hasDerivWithinAt) hg_lp hu_star_lp hu_star_cont hu_star_diff
      hu_star_grad zero_le_one (fun _ _ ↦ by simp [spatialDiv_apply])
      ⟨fun _ ↦ Real.sqrt 2, memLp_const _, hu_grad_le⟩ hinit0 (fun _ _ ↦ by simp) hu_star_dt_bdd
      hsol hpoinc hres_lp hres0 t ht
    rw [gronwallBound_ε0_δ0] at hle; exact le_antisymm hle (norm_nonneg _)
  have hMV : ∀ ζ ∈ closure Θ, ‖V ζ‖ ≤ 2 * π ^ 2 := fun ζ hζ ↦ by
    rw [hcl_eq, Metric.mem_closedBall, dist_zero_right] at hζ
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg π), mul_comm]
    exact mul_le_mul_of_nonneg_right hζ (sq_nonneg π)
  have hLipV : ∀ ζ₁ ∈ closure Θ, ∀ ζ₂ ∈ closure Θ, ‖V ζ₁ - V ζ₂‖ ≤ π ^ 2 * ‖ζ₁ - ζ₂‖ :=
    fun _ _ _ _ ↦ by
      dsimp only [V]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg π)]
  have heuler_tot := norm_toLp_eulerControlTrajectory_sub_solution_le_gronwallBound
    (A := A) (b := 0) (f := fun _ ↦ 0) (u := u) (V := V) (θ := θ) (g := g) (u_star := u_star)
    (lam := 1) (B := 0) (C_p := 1) (L_f := 0) (T := 1) (ε_0 := 0) (ε := 0)
    (h := 1 / 10) (L_V := π ^ 2) (M_V := 2 * π ^ 2) (L_u := Real.sqrt 2) (n := 10)
    hΩ zero_le_one zero_lt_one (fun _ _ _ ↦ by simp [A]) contDiffOn_const
    ⟨1, fun _ _ ↦ by simp [A]⟩ contDiffOn_const ⟨0, fun _ _ ↦ by simp⟩
    hu_lp hu_cont hu_bdy hu_diff hu_grad hu_param_diff hu_param_grad_cont hV_cont hθ_mem
    (fun s _ ↦ (hθ_ode s).hasDerivWithinAt) hg_lp hu_star_lp hu_star_cont hu_star_diff
    hu_star_grad (by norm_num) (by norm_num) (sq_nonneg π) (Real.sqrt_nonneg 2)
    (fun _ _ ↦ by simp [spatialDiv_apply]) (fun _ _ ↦ by simp) (hcl_eq ▸ convex_closedBall 0 2)
    hu_grad_le hMV hLipV hiter_mem hu_star_dt_bdd hsol hpoinc hinit0 hres_lp hres0
  rw [gronwallBound_ε0_δ0, add_zero] at heuler_tot
  exact ⟨hg_lp, hu_lp, hu_star_lp, hθ_mem, hiter_mem, hg_ne_zero, hsol, hloss0, hpde_zero,
    heuler_tot⟩

end JointHeatWitness

end Papers.arxiv_2302_00045

end
