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

public import PaperLib.Analysis.ODE.ConstantGronwall
public import PaperLib.Analysis.PDE.ParabolicEnergy
public import Papers.arxiv_2302_00045.L2EvolutionBridge

/-!
# Semilinear Parabolic Reduced-Order Error Bounds and Allen–Cahn Extensions

Continuous-time `L^2(Ω)` reduced-order approximation bounds for neural control of divergence-form
semilinear parabolic PDEs across all dissipation-rate signs (`arXiv:2302.00045`, Section 3.3.2,
Theorem 3.5 and Remark 3.6).

## Main declarations

- **Semilinear parabolic reduced-order approximation bounds**:
  `norm_toLp_sub_le_gronwallBound_of_poincare`,
  `norm_toLp_sub_le_exp_max_zero_of_poincare`,
  `norm_toLp_sub_le_exp_of_poincare_of_nonneg`,
  `norm_toLp_sub_le_gronwallBound_of_lipschitz_poincare`.
- **Local-Lipschitz and Allen–Cahn reaction extensions**:
  `allenCahn_one_sided_monotone`,
  `norm_toLp_sub_le_gronwallBound_of_local_lipschitz`,
  `norm_toLp_sub_le_gronwallBound_allenCahn`.

## Source correspondence

From `main.tex` (`arXiv:2302.00045`):
- Theorem 3.5 (`\label{thm:ode-sol-approx-error}`, `\eqref{eq:utheta-ustar-L2}`,
  `\eqref{eq:dD}`–`\eqref{eq:J}`): `norm_toLp_sub_le_gronwallBound_of_poincare`,
  `norm_toLp_sub_le_exp_max_zero_of_poincare`, `norm_toLp_sub_le_exp_of_poincare_of_nonneg`,
  `norm_toLp_sub_le_gronwallBound_of_lipschitz_poincare`.
- Remark 3.6 (`lines 1104–1108`) & Section 4.5 (`\eqref{eq:ivp-AC-eq}`):
  `allenCahn_one_sided_monotone`, `norm_toLp_sub_le_gronwallBound_of_local_lipschitz`,
  `norm_toLp_sub_le_gronwallBound_allenCahn`.

## Formalization Notes

See `README.md#formalization-notes`: in `\label{thm:ode-sol-approx-error}`
(`\eqref{eq:utheta-ustar-L2}`), `C_p` in `-\lambda / C_p` is the squared Dirichlet Poincaré
constant `∫_Ω w^2 ≤ C_p ∫_Ω ‖∇w‖^2`, and when `L_f + B / 2 - \lambda / C_p < 0` with `ε > 0`, the
expression `e^{(L_f + B / 2 - \lambda / C_p) t} (ε_0 + ε t)` is strictly smaller than
`gronwallBound`; all-sign `gronwallBound`, `exp (max α 0 * t)`, and `0 ≤ α` forms are proved.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00045

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric PDE Set TauCeti TauCeti.PDE
  TopologicalSpace
open PaperLib.Analysis.PDE
open scoped ContDiff ENNReal Gradient Matrix Real RealInnerProductSpace Topology

/-! ### 1. Spatial Flux Regularity and Allen–Cahn Monotonicity Helpers -/

section ParabolicHelpers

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

private lemma flux_and_div_regularity {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hA_diff : ContDiffOn ℝ 1 A Ω)
    (hA_bdd : ∃ M_A : ℝ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖A x‖ ≤ M_A)
    (hb_diff : ContDiffOn ℝ 1 b Ω)
    (hb_bdd : ∃ M_b : ℝ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ M_b)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_diff : ContDiffOn ℝ 2 w Ω)
    (hw_grad : MemLp (spatialGrad w) 2 (volume.restrict Ω))
    (hfw_lp : MemLp (fun x ↦ f x (w x)) 2 (volume.restrict Ω)) :
    ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad w y)) Ω ∧
      MemLp (fun y ↦ A y (spatialGrad w y)) 2 (volume.restrict Ω) ∧
      AEStronglyMeasurable (semilinearParabolicOp A b f w) (volume.restrict Ω) ∧
      (MemLp (semilinearParabolicOp A b f w) 2 (volume.restrict Ω) →
        MemLp (spatialDiv (fun y ↦ A y (spatialGrad w y))) 2 (volume.restrict Ω)) := by
  have hgrad_eq : spatialGrad w = fun y ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ w y) := by
    ext y i; rw [spatialGrad_eq_gradient]; rfl
  have hgrad_diff : ContDiffOn ℝ 1 (spatialGrad w) Ω := by
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp_contDiffOn
      (hw_diff.fderiv_of_isOpen Ω.isOpen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hflux_diff : ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad w y)) Ω :=
    hA_diff.clm_apply hgrad_diff
  obtain ⟨M_A, hM_A⟩ := hA_bdd
  have hflux_lp : MemLp (fun y ↦ A y (spatialGrad w y)) 2 (volume.restrict Ω) := by
    refine hw_grad.of_le_mul (c := max M_A 0)
      (hflux_diff.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    exact (ContinuousLinearMap.le_opNorm (A y) (spatialGrad w y)).trans
      (mul_le_mul_of_nonneg_right ((hM_A y hy).trans (le_max_left M_A 0)) (norm_nonneg _))
  obtain ⟨M_b, hM_b⟩ := hb_bdd
  have hadv_cont : ContinuousOn (fun x ↦ ⟪b x, spatialGrad w x⟫_ℝ) Ω :=
    hb_diff.continuousOn.inner hgrad_diff.continuousOn
  have hadv_lp : MemLp (fun x ↦ ⟪b x, spatialGrad w x⟫_ℝ) 2 (volume.restrict Ω) := by
    refine hw_grad.of_le_mul (c := max M_b 0)
      (hadv_cont.aestronglyMeasurable Ω.isOpen.measurableSet) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (b x) (spatialGrad w x)).trans
      (mul_le_mul_of_nonneg_right ((hM_b x hx).trans (le_max_left M_b 0)) (norm_nonneg _))
  have hdiv_cont : ContinuousOn (spatialDiv (fun y ↦ A y (spatialGrad w y))) Ω := by
    rw [funext (spatialDiv_def (fun y ↦ A y (spatialGrad w y)))]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hi : ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad w y) i) Ω :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hflux_diff
    exact (hi.partialDeriv Ω.isOpen (m := 0) (by norm_num) i).continuousOn
  have hF_meas : AEStronglyMeasurable (semilinearParabolicOp A b f w) (volume.restrict Ω) := by
    rw [semilinearParabolicOp_def]
    exact ((hdiv_cont.aestronglyMeasurable Ω.isOpen.measurableSet).add
      hadv_lp.aestronglyMeasurable).add hfw_lp.aestronglyMeasurable
  refine ⟨hflux_diff, hflux_lp, hF_meas, fun hFw_lp ↦ ?_⟩
  have hdiv_eq : spatialDiv (fun y ↦ A y (spatialGrad w y)) =
      fun x ↦ semilinearParabolicOp A b f w x - ⟪b x, spatialGrad w x⟫_ℝ - f x (w x) := by
    ext x; rw [semilinearParabolicOp_apply]; ring
  rw [hdiv_eq]
  exact (hFw_lp.sub hadv_lp).sub hfw_lp

private lemma memLp_spatialDiv_of_abs_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hb_diff : ContDiffOn ℝ 1 b Ω)
    (hdivb : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |spatialDiv b x| ≤ B) :
    MemLp (spatialDiv b) 2 (volume.restrict Ω) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hdiv_cont : ContinuousOn (spatialDiv b) Ω := by
    rw [funext (spatialDiv_def b)]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hbi : ContDiffOn ℝ 1 (fun y ↦ b y i) Ω :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hb_diff
    exact (hbi.partialDeriv Ω.isOpen (m := 0) (by norm_num) i).continuousOn
  refine MemLp.of_bound (hdiv_cont.aestronglyMeasurable Ω.isOpen.measurableSet) B ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs]; exact hdivb x hx

private lemma memLp_partialDeriv_of_grad_bdd {m d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
    {B_u : EuclideanSpace ℝ (Fin d) → ℝ} (hBu_lp : MemLp B_u 2 (volume.restrict Ω))
    (hu_param_grad_cont : ∀ θ' ∈ closure Θ,
      ContinuousOn (fun x ↦ spatialGrad (fun ζ ↦ u ζ x) θ') Ω)
    (hBu : ∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖spatialGrad (fun ζ ↦ u ζ x) θ'‖ ≤ B_u x)
    {θ' : EuclideanSpace ℝ (Fin m)} (hθ' : θ' ∈ closure Θ) (i : Fin m) :
    MemLp (fun x ↦ partialDeriv i (fun ζ ↦ u ζ x) θ') 2 (volume.restrict Ω) := by
  have hi_cont : ContinuousOn (fun x ↦ partialDeriv i (fun ζ ↦ u ζ x) θ') Ω := by
    have heq : (fun x ↦ partialDeriv i (fun ζ ↦ u ζ x) θ') =
        fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (spatialGrad (fun ζ ↦ u ζ x) θ') := by
      ext x; exact (spatialGrad_apply (fun ζ ↦ u ζ x) θ' i).symm
    rw [heq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      (hu_param_grad_cont θ' hθ')
  refine hBu_lp.of_le_mul (c := 1) (hi_cont.aestronglyMeasurable Ω.isOpen.measurableSet) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hi_le : |partialDeriv i (fun ζ ↦ u ζ x) θ'| ≤ ‖spatialGrad (fun ζ ↦ u ζ x) θ'‖ := by
    simpa only [spatialGrad_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (spatialGrad (fun ζ ↦ u ζ x) θ') i
  exact (hi_le.trans (hBu θ' hθ' x hx)).trans (le_abs_self _)

private lemma hasDerivWithinAt_rom_pullback_lp {m d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Θ : Set (EuclideanSpace ℝ (Fin m))} {T : ℝ}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {θ : ℝ → EuclideanSpace ℝ (Fin m)} {U_rom : ℝ → Lp ℝ 2 (volume.restrict Ω)}
    (hU_rom_ae : ∀ s ∈ Set.Icc 0 T, ⇑(U_rom s) =ᵐ[volume.restrict Ω] u (θ s))
    (hu_param_diff : ∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ (fun ζ ↦ u ζ x) θ')
    {B_u : EuclideanSpace ℝ (Fin d) → ℝ} (hBu_lp : MemLp B_u 2 (volume.restrict Ω))
    (hBu : ∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖spatialGrad (fun ζ ↦ u ζ x) θ'‖ ≤ B_u x)
    (hgrad_lp : ∀ θ' ∈ closure Θ, ∀ i : Fin m,
      MemLp (fun x ↦ partialDeriv i (fun ζ ↦ u ζ x) θ') 2 (volume.restrict Ω))
    (hV_cont : ContinuousOn V (closure Θ))
    (hθ_mem : ∀ t ∈ Set.Icc 0 T, θ t ∈ closure Θ)
    (hθ_ode : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt θ (V (θ t)) (Set.Icc 0 T) t)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    HasDerivWithinAt U_rom
      ((memLp_paramDirectionalDeriv (hgrad_lp (θ s) (hθ_mem s hs)) (V (θ s))).toLp
        (paramDirectionalDeriv u (θ s) (V (θ s))))
      (Set.Icc 0 T) s := by
  have hθ_cont : ContinuousOn θ (Set.Icc 0 T) := fun τ hτ ↦ (hθ_ode τ hτ).continuousWithinAt
  obtain ⟨M_V, hMV⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hV_cont.comp hθ_cont hθ_mem)
  refine hasDerivWithinAt_lp_of_dominated_deriv
    (w := fun τ ↦ u (θ τ)) (w_t := fun τ ↦ paramDirectionalDeriv u (θ τ) (V (θ τ)))
    (convex_Icc 0 T) hs hU_rom_ae
    (memLp_paramDirectionalDeriv (hgrad_lp (θ s) (hθ_mem s hs)) (V (θ s)))
    (fun τ hτ x hx ↦ ?_)
    ⟨fun x ↦ max M_V 0 * B_u x, hBu_lp.const_mul (max M_V 0), fun τ hτ x hx ↦ ?_⟩
  · rw [paramDirectionalDeriv_eq_fderiv]
    exact (hu_param_diff (θ τ) (hθ_mem τ hτ) x hx).hasFDerivAt.comp_hasDerivWithinAt τ
      (hθ_ode τ hτ)
  · rw [paramDirectionalDeriv_apply]
    have hV_le : ‖V (θ τ)‖ ≤ max M_V 0 := (hMV τ hτ).trans (le_max_left M_V 0)
    calc |⟪spatialGrad (fun ζ ↦ u ζ x) (θ τ), V (θ τ)⟫_ℝ|
        ≤ ‖spatialGrad (fun ζ ↦ u ζ x) (θ τ)‖ * ‖V (θ τ)‖ := abs_real_inner_le_norm _ _
      _ ≤ B_u x * max M_V 0 :=
          mul_le_mul (hBu (θ τ) (hθ_mem τ hτ) x hx) hV_le (norm_nonneg _)
            ((norm_nonneg _).trans (hBu (θ τ) (hθ_mem τ hτ) x hx))
      _ = max M_V 0 * B_u x := mul_comm _ _

end ParabolicHelpers

/-- **Global one-sided monotonicity of the cubic Allen–Cahn reaction `r ↦ c * (r - r ^ 3)`**:
for any `c ≥ 0` (in particular `c = 3 / 2`) and all `r₁, r₂ : ℝ` without any amplitude bound,
`(r₁ - r₂) * (c * (r₁ - r₁ ^ 3) - c * (r₂ - r₂ ^ 3)) ≤ c * (r₁ - r₂) ^ 2`. -/
theorem allenCahn_one_sided_monotone {c : ℝ} (hc : 0 ≤ c) (r₁ r₂ : ℝ) :
    (r₁ - r₂) * (c * (r₁ - r₁ ^ 3) - c * (r₂ - r₂ ^ 3)) ≤ c * (r₁ - r₂) ^ 2 := by
  have hquad : 0 ≤ (r₁ + r₂ / 2) ^ 2 + 3 / 4 * r₂ ^ 2 := by positivity
  have hcub : 0 ≤ c * (r₁ - r₂) ^ 2 * ((r₁ + r₂ / 2) ^ 2 + 3 / 4 * r₂ ^ 2) :=
    mul_nonneg (mul_nonneg hc (sq_nonneg _)) hquad
  linarith [show (r₁ - r₂) * (c * (r₁ - r₁ ^ 3) - c * (r₂ - r₂ ^ 3)) =
    c * (r₁ - r₂) ^ 2 - c * (r₁ - r₂) ^ 2 * ((r₁ + r₂ / 2) ^ 2 + 3 / 4 * r₂ ^ 2) by ring]

/-! ### 2. Semilinear Parabolic Approximation, Allen–Cahn, and Total Forward Euler Bounds -/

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

section PoincareParameterized

variable {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {L_f : ℝ} (hT : 0 ≤ T)
  (hdivb_lp : MemLp (spatialDiv b) 2 (volume.restrict Ω))
  (hdivb_ge : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -B ≤ spatialDiv b x)
  (hu_param_grad_bdd : ∃ B_u : EuclideanSpace ℝ (Fin d) → ℝ, MemLp B_u 2 (volume.restrict Ω) ∧
    ∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖spatialGrad (fun ζ ↦ u ζ x) θ'‖ ≤ B_u x)
  (hu_star_dt_bdd : ∃ B_star : EuclideanSpace ℝ (Fin d) → ℝ, MemLp B_star 2 (volume.restrict Ω) ∧
    ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |semilinearParabolicOp A b f (u_star s) x| ≤ B_star x)
  (hsol : IsEvolutionIVPSolution (semilinearParabolicOp A b f) Ω T g u_star)
  (hpoinc : ∀ s ∈ Set.Ioo 0 T, ∫ x in Ω, (u (θ s) x - u_star s x) ^ 2 ≤
    C_p * ∫ x in Ω, ‖spatialGrad (fun y ↦ u (θ s) y - u_star s y) x‖ ^ 2)
  (hfu_lp : ∀ s ∈ Set.Ioo 0 T, MemLp (fun x ↦ f x (u (θ s) x)) 2 (volume.restrict Ω))
  (hfstar_lp : ∀ s ∈ Set.Ioo 0 T, MemLp (fun x ↦ f x (u_star s x)) 2 (volume.restrict Ω))
  (hf_mono : ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
    (u (θ s) x - u_star s x) * (f x (u (θ s) x) - f x (u_star s x)) ≤
      L_f * (u (θ s) x - u_star s x) ^ 2)
  (hinit : ‖(hu_lp (θ 0) (hθ_mem 0 ⟨le_rfl, hT⟩)).toLp (u (θ 0)) - hg_lp.toLp g‖ ≤ ε_0)
  (hres_lp : ∀ θ' ∈ closure Θ, MemLp (semilinearParabolicOp A b f (u θ')) 2 (volume.restrict Ω))
  (hres : ∀ θ' ∈ closure Θ,
    Real.sqrt (tangentLoss u (semilinearParabolicOp A b f) (volume.restrict Ω) θ' (V θ')) ≤ ε)

include hΩ hlam hCp hellip hA_diff hA_bdd hb_diff hb_bdd hu_lp hu_cont hu_bdy hu_diff hu_grad
  hu_param_diff hu_param_grad_cont hV_cont hθ_mem hθ_ode hg_lp hu_star_lp hu_star_cont
  hu_star_diff hu_star_grad hT hdivb_lp hdivb_ge hu_param_grad_bdd hu_star_dt_bdd hsol hpoinc
  hfu_lp hfstar_lp hf_mono hinit hres_lp hres

/-- **Poincaré-parameterized all-sign Grönwall approximation bound** for neural control of
divergence-form semilinear parabolic evolution PDEs under trajectory-pointwise one-sided reaction
monotonicity. Valid for arbitrary rate sign `L_f + B / 2 - lam / C_p : ℝ` without dividing by
`‖δ(t)‖_{L^2(Ω)}`. -/
theorem norm_toLp_sub_le_gronwallBound_of_poincare :
    ∀ t (ht : t ∈ Set.Icc 0 T),
      ‖(hu_lp (θ t) (hθ_mem t ht)).toLp (u (θ t)) - (hu_star_lp t ht).toLp (u_star t)‖ ≤
        gronwallBound ε_0 (L_f + B / 2 - lam / C_p) ε t := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hsol_iff := isEvolutionIVPSolution_iff.mp hsol
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hε_nn : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hres (θ 0) (hθ_mem 0 h0_mem))
  have hustar0_eq : (hu_star_lp 0 h0_mem).toLp (u_star 0) = hg_lp.toLp g := by
    rw [MemLp.toLp_eq_toLp_iff]
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hsol_iff.2.1 x (subset_closure hx)
  rcases hT.eq_or_lt with rfl | hT_pos
  · intro t ht; have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0
    simpa only [gronwallBound_x0, hustar0_eq] using hinit
  · obtain ⟨B_u, hBu_lp, hBu⟩ := hu_param_grad_bdd
    obtain ⟨B_star, hBstar_lp, hBstar⟩ := hu_star_dt_bdd
    obtain ⟨M_b, hM_b⟩ := hb_bdd
    have hb_lp : MemLp b 2 μ := by
      refine MemLp.of_bound (hb_diff.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
        (max M_b 0) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      exact (hM_b x hx).trans (le_max_left M_b 0)
    have hgrad_lp : ∀ θ' ∈ closure Θ, ∀ i : Fin m,
        MemLp (fun x ↦ partialDeriv i (fun ζ ↦ u ζ x) θ') 2 μ :=
      fun _ hθ' i ↦ memLp_partialDeriv_of_grad_bdd hBu_lp hu_param_grad_cont hBu hθ' i
    let U_rom : ℝ → Lp ℝ 2 μ := fun s ↦
      if hs : s ∈ Set.Icc 0 T then (hu_lp (θ s) (hθ_mem s hs)).toLp (u (θ s)) else 0
    let U_star : ℝ → Lp ℝ 2 μ := fun s ↦
      if hs : s ∈ Set.Icc 0 T then (hu_star_lp s hs).toLp (u_star s) else 0
    let D_lp : ℝ → Lp ℝ 2 μ := U_rom - U_star
    have hU_rom_ae : ∀ s ∈ Set.Icc 0 T, ⇑(U_rom s) =ᵐ[μ] u (θ s) := fun s hs ↦ by
      simp only [U_rom, dite_eq_left hs]; exact (hu_lp (θ s) (hθ_mem s hs)).coeFn_toLp
    have hU_star_ae : ∀ s ∈ Set.Icc 0 T, ⇑(U_star s) =ᵐ[μ] u_star s := fun s hs ↦ by
      simp only [U_star, dite_eq_left hs]; exact (hu_star_lp s hs).coeFn_toLp
    have hU_rom_deriv_Icc : ∀ s (hs : s ∈ Set.Icc 0 T),
        HasDerivWithinAt U_rom
          ((memLp_paramDirectionalDeriv (hgrad_lp (θ s) (hθ_mem s hs)) (V (θ s))).toLp
            (paramDirectionalDeriv u (θ s) (V (θ s)))) (Set.Icc 0 T) s := fun _ hs ↦
      hasDerivWithinAt_rom_pullback_lp hU_rom_ae hu_param_diff hBu_lp hBu hgrad_lp hV_cont
        hθ_mem hθ_ode hs
    have hU_rom_cont : ContinuousOn U_rom (Set.Icc 0 T) :=
      fun s hs ↦ (hU_rom_deriv_Icc s hs).continuousWithinAt
    have hD_cont : ContinuousOn D_lp (Set.Icc 0 T) :=
      hU_rom_cont.sub (continuousOn_lp_of_continuousOn_prod hΩ hU_star_ae hu_star_cont)
    have hFstar_lp : ∀ s ∈ Set.Ioo 0 T,
        MemLp (semilinearParabolicOp A b f (u_star s)) 2 μ := fun s hs ↦ by
      have hmeas := (flux_and_div_regularity hA_diff hA_bdd hb_diff ⟨M_b, hM_b⟩
        (hu_star_diff s hs) (hu_star_grad s hs) (hfstar_lp s hs)).2.2.1
      refine hBstar_lp.of_le_mul (c := 1) hmeas ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hBstar s hs x hx).trans (le_abs_self _)
    let D_lp' : ℝ → Lp ℝ 2 μ := fun s ↦
      if hs : s ∈ Set.Ioo 0 T then
        (memLp_paramDirectionalDeriv (hgrad_lp (θ s) (hθ_mem s (Ioo_subset_Icc_self hs)))
            (V (θ s))).toLp (paramDirectionalDeriv u (θ s) (V (θ s))) -
          (hFstar_lp s hs).toLp (semilinearParabolicOp A b f (u_star s))
      else 0
    have hD_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt D_lp (D_lp' s) s := fun s hs ↦ by
      have hd_rom := (hU_rom_deriv_Icc s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
      have hd_star := hasDerivAt_lp_of_dominated_deriv_Ioo hs
        (fun τ hτ ↦ hU_star_ae τ (Ioo_subset_Icc_self hτ)) (hFstar_lp s hs)
        hsol_iff.1 ⟨B_star, hBstar_lp, hBstar⟩
      simpa only [D_lp', dite_eq_left hs] using hd_rom.sub hd_star
    have hD_init : ‖D_lp 0‖ ≤ ε_0 := by
      simpa only [D_lp, Pi.sub_apply, U_rom, U_star, dite_eq_left h0_mem, hustar0_eq] using hinit
    have hD_inner : ∀ s ∈ Set.Ioo 0 T,
        ⟪D_lp s, D_lp' s⟫_ℝ ≤ (L_f + B / 2 - lam / C_p) * ‖D_lp s‖ ^ 2 + ε * ‖D_lp s‖ := by
      intro s hs
      have hs_Icc : s ∈ Set.Icc 0 T := Ioo_subset_Icc_self hs
      have hθs : θ s ∈ closure Θ := hθ_mem s hs_Icc
      let F := semilinearParabolicOp A b f
      let r_s := fun x ↦ paramDirectionalDeriv u (θ s) (V (θ s)) x - F (u (θ s)) x
      have hr_lp : MemLp r_s 2 μ :=
        (memLp_paramDirectionalDeriv (hgrad_lp (θ s) hθs) (V (θ s))).sub (hres_lp (θ s) hθs)
      let F_diff_lp : Lp ℝ 2 μ :=
        (hres_lp (θ s) hθs).toLp (F (u (θ s))) - (hFstar_lp s hs).toLp (F (u_star s))
      let R_lp : Lp ℝ 2 μ := hr_lp.toLp r_s
      have hsplit_lp : D_lp' s = F_diff_lp + R_lp := by
        simp only [D_lp', dite_eq_left hs]; rw [Lp.ext_iff]
        filter_upwards [Lp.coeFn_sub
          ((memLp_paramDirectionalDeriv (hgrad_lp (θ s) hθs) (V (θ s))).toLp _)
          ((hFstar_lp s hs).toLp _), Lp.coeFn_add F_diff_lp R_lp,
          Lp.coeFn_sub ((hres_lp (θ s) hθs).toLp (F (u (θ s))))
            ((hFstar_lp s hs).toLp (F (u_star s))),
          (memLp_paramDirectionalDeriv (hgrad_lp (θ s) hθs) (V (θ s))).coeFn_toLp,
          (hres_lp (θ s) hθs).coeFn_toLp, (hFstar_lp s hs).coeFn_toLp, hr_lp.coeFn_toLp]
          with x hx1 hx2 hx3 hxd hxfu hxfstar hxr
        rw [hx1, hx2, Pi.sub_apply, Pi.add_apply, hx3, Pi.sub_apply, hxd, hxfu, hxfstar, hxr]
        dsimp only [r_s]; ring
      have hD_ae : ⇑(D_lp s) =ᵐ[μ] fun x ↦ u (θ s) x - u_star s x := by
        filter_upwards [Lp.coeFn_sub (U_rom s) (U_star s), hU_rom_ae s hs_Icc,
          hU_star_ae s hs_Icc] with x hx1 hx2 hx3
        change ⇑(U_rom s - U_star s) x = u (θ s) x - u_star s x
        rw [hx1, Pi.sub_apply, hx2, hx3]
      have hF_ae : ⇑F_diff_lp =ᵐ[μ] fun x ↦ F (u (θ s)) x - F (u_star s) x := by
        filter_upwards [Lp.coeFn_sub ((hres_lp (θ s) hθs).toLp (F (u (θ s))))
          ((hFstar_lp s hs).toLp (F (u_star s))),
          (hres_lp (θ s) hθs).coeFn_toLp, (hFstar_lp s hs).coeFn_toLp] with x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, hx3]
      obtain ⟨hAu_diff, hAu_lp, _, hdivAu⟩ := flux_and_div_regularity hA_diff hA_bdd hb_diff
        ⟨M_b, hM_b⟩ (hu_diff (θ s) hθs) (hu_grad (θ s) hθs) (hfu_lp s hs)
      obtain ⟨hAv_diff, hAv_lp, _, hdivAv⟩ := flux_and_div_regularity hA_diff hA_bdd hb_diff
        ⟨M_b, hM_b⟩ (hu_star_diff s hs) (hu_star_grad s hs) (hfstar_lp s hs)
      have hv_cont : ContinuousOn (u_star s) (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        hu_star_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hs_Icc, hx⟩
      have hbc : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
          u (θ s) x = u_star s x := fun x hx ↦ by
        rw [hu_bdy (θ s) hθs x hx, hsol_iff.2.2 s hs_Icc x hx]
      have hf_int : IntegrableOn
          (fun x ↦ (u (θ s) x - u_star s x) * (f x (u (θ s) x) - f x (u_star s x))) Ω volume :=
        ((hu_lp (θ s) hθs).sub (hu_star_lp s hs_Icc)).integrable_mul
          ((hfu_lp s hs).sub (hfstar_lp s hs))
      have hcoerc := setIntegral_sub_mul_semilinearParabolicOp_sub_le hΩ hlam hCp hellip hb_diff
        hb_lp hdivb_lp hdivb_ge (hu_cont (θ s) hθs) hv_cont hbc
        ((hu_diff (θ s) hθs).of_le one_le_two) ((hu_star_diff s hs).of_le one_le_two)
        (hu_grad (θ s) hθs) (hu_star_grad s hs) hAu_diff hAv_diff hAu_lp hAv_lp
        (hdivAu (hres_lp (θ s) hθs)) (hdivAv (hFstar_lp s hs)) (hpoinc s hs) hf_int
        (hf_mono s hs)
      have hterm1 : ⟪D_lp s, F_diff_lp⟫_ℝ ≤ (L_f + B / 2 - lam / C_p) * ‖D_lp s‖ ^ 2 := by
        rw [inner_lp_two_eq_integral hD_ae hF_ae, norm_lp_two_sq_eq_integral hD_ae]
        exact hcoerc
      have hR_norm : ‖R_lp‖ ≤ ε := by
        have hsq : ‖R_lp‖ ^ 2 = tangentLoss u F μ (θ s) (V (θ s)) := by
          rw [norm_lp_two_sq_eq_integral hr_lp.coeFn_toLp, tangentLoss_def]
        rw [← Real.sqrt_sq (norm_nonneg R_lp), hsq]; exact hres (θ s) hθs
      have hterm2 : ⟪D_lp s, R_lp⟫_ℝ ≤ ε * ‖D_lp s‖ := by
        calc ⟪D_lp s, R_lp⟫_ℝ ≤ ‖D_lp s‖ * ‖R_lp‖ := real_inner_le_norm _ _
          _ = ‖R_lp‖ * ‖D_lp s‖ := mul_comm _ _
          _ ≤ ε * ‖D_lp s‖ := mul_le_mul_of_nonneg_right hR_norm (norm_nonneg _)
      rw [hsplit_lp, inner_add_right]; exact add_le_add hterm1 hterm2
    have hgron := ODE.norm_le_gronwallBound_of_inner_hasDerivAt_le hD_cont hD_deriv hD_init hε_nn
      hD_inner
    intro t ht
    simpa only [D_lp, Pi.sub_apply, U_rom, U_star, dite_eq_left ht, sub_zero] using hgron t ht

/-- Sign-unrestricted exponential upper-envelope corollary of
`norm_toLp_sub_le_gronwallBound_of_poincare`, valid across all signs of
`L_f + B / 2 - lam / C_p`. -/
theorem norm_toLp_sub_le_exp_max_zero_of_poincare :
    ∀ t (ht : t ∈ Set.Icc 0 T),
      ‖(hu_lp (θ t) (hθ_mem t ht)).toLp (u (θ t)) - (hu_star_lp t ht).toLp (u_star t)‖ ≤
        Real.exp (max (L_f + B / 2 - lam / C_p) 0 * t) * (ε_0 + ε * t) := fun t ht ↦
  (norm_toLp_sub_le_gronwallBound_of_poincare hΩ hlam hCp hellip hA_diff hA_bdd hb_diff hb_bdd
    hu_lp hu_cont hu_bdy hu_diff hu_grad hu_param_diff hu_param_grad_cont hV_cont hθ_mem hθ_ode
    hg_lp hu_star_lp hu_star_cont hu_star_diff hu_star_grad hT hdivb_lp hdivb_ge hu_param_grad_bdd
    hu_star_dt_bdd hsol hpoinc hfu_lp hfstar_lp hf_mono hinit hres_lp hres t ht).trans
    (ODE.gronwallBound_le_exp_max_zero_mul_add ((norm_nonneg _).trans hinit)
      ((Real.sqrt_nonneg _).trans (hres (θ 0) (hθ_mem 0 ⟨le_rfl, hT⟩))) ht.1)

/-- Nonnegative-rate (`0 ≤ L_f + B / 2 - lam / C_p`) exponential product bound for
`norm_toLp_sub_le_gronwallBound_of_poincare`. -/
theorem norm_toLp_sub_le_exp_of_poincare_of_nonneg (hrate : 0 ≤ L_f + B / 2 - lam / C_p) :
    ∀ t (ht : t ∈ Set.Icc 0 T),
      ‖(hu_lp (θ t) (hθ_mem t ht)).toLp (u (θ t)) - (hu_star_lp t ht).toLp (u_star t)‖ ≤
        Real.exp ((L_f + B / 2 - lam / C_p) * t) * (ε_0 + ε * t) := fun t ht ↦
  (norm_toLp_sub_le_gronwallBound_of_poincare hΩ hlam hCp hellip hA_diff hA_bdd hb_diff hb_bdd
    hu_lp hu_cont hu_bdy hu_diff hu_grad hu_param_diff hu_param_grad_cont hV_cont hθ_mem hθ_ode
    hg_lp hu_star_lp hu_star_cont hu_star_diff hu_star_grad hT hdivb_lp hdivb_ge hu_param_grad_bdd
    hu_star_dt_bdd hsol hpoinc hfu_lp hfstar_lp hf_mono hinit hres_lp hres t ht).trans
    (ODE.gronwallBound_le_exp_mul_add_of_nonneg hrate
      ((Real.sqrt_nonneg _).trans (hres (θ 0) (hθ_mem 0 ⟨le_rfl, hT⟩))))

end PoincareParameterized

section LipschitzAndNonlinearReactions

variable (hT : 0 ≤ T)
  (hdivb : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |spatialDiv b x| ≤ B)
  (hu_param_grad_bdd : ∃ B_u : EuclideanSpace ℝ (Fin d) → ℝ, MemLp B_u 2 (volume.restrict Ω) ∧
    ∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖spatialGrad (fun ζ ↦ u ζ x) θ'‖ ≤ B_u x)
  (hinit : ‖(hu_lp (θ 0) (hθ_mem 0 ⟨le_rfl, hT⟩)).toLp (u (θ 0)) - hg_lp.toLp g‖ ≤ ε_0)

include hΩ hlam hCp hellip hA_diff hA_bdd hb_diff hb_bdd hu_lp hu_cont hu_bdy hu_diff hu_grad
  hu_param_diff hu_param_grad_cont hV_cont hθ_mem hθ_ode hg_lp hu_star_lp hu_star_cont
  hu_star_diff hu_star_grad hT hdivb hu_param_grad_bdd hinit

private lemma gronwallBound_of_continuous_scalar_reaction {f : ℝ → ℝ} {L_f : ℝ}
    (hf_cont : Continuous f)
    (hu_star_dt_bdd : ∃ B_star : EuclideanSpace ℝ (Fin d) → ℝ, MemLp B_star 2 (volume.restrict Ω) ∧
      ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        |semilinearParabolicOp A b (fun _ r ↦ f r) (u_star s) x| ≤ B_star x)
    (hsol : IsEvolutionIVPSolution (semilinearParabolicOp A b (fun _ r ↦ f r)) Ω T g u_star)
    (hpoinc : ∀ s ∈ Set.Ioo 0 T, ∫ x in Ω, (u (θ s) x - u_star s x) ^ 2 ≤
      C_p * ∫ x in Ω, ‖spatialGrad (fun y ↦ u (θ s) y - u_star s y) x‖ ^ 2)
    (hf_mono : ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (u (θ s) x - u_star s x) * (f (u (θ s) x) - f (u_star s x)) ≤
        L_f * (u (θ s) x - u_star s x) ^ 2)
    (hres_lp : ∀ θ' ∈ closure Θ,
      MemLp (semilinearParabolicOp A b (fun _ r ↦ f r) (u θ')) 2 (volume.restrict Ω))
    (hres : ∀ θ' ∈ closure Θ,
      Real.sqrt (tangentLoss u (semilinearParabolicOp A b (fun _ r ↦ f r))
        (volume.restrict Ω) θ' (V θ')) ≤ ε) :
    ∀ t (ht : t ∈ Set.Icc 0 T),
      ‖(hu_lp (θ t) (hθ_mem t ht)).toLp (u (θ t)) - (hu_star_lp t ht).toLp (u_star t)‖ ≤
        gronwallBound ε_0 (L_f + B / 2 - lam / C_p) ε t :=
  norm_toLp_sub_le_gronwallBound_of_poincare hΩ hlam hCp hellip hA_diff hA_bdd hb_diff hb_bdd
    hu_lp hu_cont hu_bdy hu_diff hu_grad hu_param_diff hu_param_grad_cont hV_cont hθ_mem hθ_ode
    hg_lp hu_star_lp hu_star_cont hu_star_diff hu_star_grad hT
    (memLp_spatialDiv_of_abs_le hΩ hb_diff hdivb)
    (fun x hx ↦ neg_le_of_abs_le (hdivb x hx)) hu_param_grad_bdd hu_star_dt_bdd hsol hpoinc
    (fun s hs ↦ memLp_of_continuousOn_closure hΩ
      (hf_cont.comp_continuousOn (hu_cont (θ s) (hθ_mem s (Ioo_subset_Icc_self hs)))))
    (fun _ hs ↦ memLp_of_continuousOn_closure hΩ
      (hf_cont.comp_continuousOn (hu_star_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hx ↦ ⟨Ioo_subset_Icc_self hs, hx⟩)))
    hf_mono hinit hres_lp hres

/-- **Lipschitz-reaction Poincaré-parameterized approximation bound**: when `f : ℝ → ℝ` is
`L_f`-Lipschitz and `|spatialDiv b x| ≤ B` on `Ω`, all integrability, measurability, and
compressibility conditions discharge automatically. -/
theorem norm_toLp_sub_le_gronwallBound_of_lipschitz_poincare {f : ℝ → ℝ} {L_f : ℝ}
    (hf_lip : ∀ r₁ r₂ : ℝ, |f r₁ - f r₂| ≤ L_f * |r₁ - r₂|)
    (hu_star_dt_bdd : ∃ B_star : EuclideanSpace ℝ (Fin d) → ℝ, MemLp B_star 2 (volume.restrict Ω) ∧
      ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        |semilinearParabolicOp A b (fun _ r ↦ f r) (u_star s) x| ≤ B_star x)
    (hsol : IsEvolutionIVPSolution (semilinearParabolicOp A b (fun _ r ↦ f r)) Ω T g u_star)
    (hpoinc : ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ},
      ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0) →
      ContDiffOn ℝ 1 w Ω → MemLp (spatialGrad w) 2 (volume.restrict Ω) →
      ∫ x in Ω, (w x) ^ 2 ≤ C_p * ∫ x in Ω, ‖spatialGrad w x‖ ^ 2)
    (hres_lp : ∀ θ' ∈ closure Θ,
      MemLp (semilinearParabolicOp A b (fun _ r ↦ f r) (u θ')) 2 (volume.restrict Ω))
    (hres : ∀ θ' ∈ closure Θ,
      Real.sqrt (tangentLoss u (semilinearParabolicOp A b (fun _ r ↦ f r))
        (volume.restrict Ω) θ' (V θ')) ≤ ε) :
    ∀ t (ht : t ∈ Set.Icc 0 T),
      ‖(hu_lp (θ t) (hθ_mem t ht)).toLp (u (θ t)) - (hu_star_lp t ht).toLp (u_star t)‖ ≤
        gronwallBound ε_0 (L_f + B / 2 - lam / C_p) ε t := by
  have hLf_nn : 0 ≤ L_f := by
    have h01 := hf_lip 0 1; have habs : (0 : ℝ) ≤ |f 0 - f 1| := abs_nonneg _
    norm_num at h01; linarith
  have hf_cont : Continuous f :=
    (lipschitzWith_iff_dist_le_mul.mpr fun r₁ r₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L_f hLf_nn]; exact hf_lip r₁ r₂).continuous
  have hsol_iff := isEvolutionIVPSolution_iff.mp hsol
  refine gronwallBound_of_continuous_scalar_reaction hΩ hlam hCp hellip hA_diff hA_bdd hb_diff
    hb_bdd hu_lp hu_cont hu_bdy hu_diff hu_grad hu_param_diff hu_param_grad_cont hV_cont hθ_mem
    hθ_ode hg_lp hu_star_lp hu_star_cont hu_star_diff hu_star_grad hT hdivb hu_param_grad_bdd hinit
    hf_cont hu_star_dt_bdd hsol (fun s hs ↦ ?_) (fun s _ x _ ↦ ?_) hres_lp hres
  · have hs_Icc : s ∈ Set.Icc 0 T := Ioo_subset_Icc_self hs
    have hθs : θ s ∈ closure Θ := hθ_mem s hs_Icc
    have hv_cont : ContinuousOn (u_star s) (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      hu_star_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hs_Icc, hx⟩
    have hw_grad_eq : EqOn (spatialGrad (fun y ↦ u (θ s) y - u_star s y))
        (fun y ↦ spatialGrad (u (θ s)) y - spatialGrad (u_star s) y) Ω := fun y hy ↦ by
      ext i
      have h1 := (((hu_diff (θ s) hθs).of_le one_le_two).differentiableOn
        one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hy)
      have h2 := (((hu_star_diff s hs).of_le one_le_two).differentiableOn
        one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hy)
      rw [spatialGrad_apply, PiLp.sub_apply, spatialGrad_apply, spatialGrad_apply,
        partialDeriv_sub i h1 h2]
    exact hpoinc ((hu_cont (θ s) hθs).sub hv_cont)
      (fun x hx ↦ by rw [hu_bdy (θ s) hθs x hx, hsol_iff.2.2 s hs_Icc x hx, sub_self])
      (((hu_diff (θ s) hθs).of_le one_le_two).sub ((hu_star_diff s hs).of_le one_le_two))
      (((hu_grad (θ s) hθs).sub (hu_star_grad s hs)).ae_eq
        ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦ (hw_grad_eq hy).symm))
  · calc (u (θ s) x - u_star s x) * (f (u (θ s) x) - f (u_star s x))
        ≤ |(u (θ s) x - u_star s x) * (f (u (θ s) x) - f (u_star s x))| := le_abs_self _
      _ = |u (θ s) x - u_star s x| * |f (u (θ s) x) - f (u_star s x)| := abs_mul _ _
      _ ≤ |u (θ s) x - u_star s x| * (L_f * |u (θ s) x - u_star s x|) :=
          mul_le_mul_of_nonneg_left (hf_lip _ _) (abs_nonneg _)
      _ = L_f * (u (θ s) x - u_star s x) ^ 2 := by rw [← sq_abs (u (θ s) x - u_star s x)]; ring

/-- **Trajectory-bounded local-Lipschitz reaction extension**: when `f : ℝ → ℝ` is locally
`L_f`-Lipschitz on `Set.Icc (-R) R` and both `u (θ t)` and `u_star t` remain bounded in magnitude
by `R` on `(0, T) × Ω`, the all-sign Grönwall error bound holds with local Lipschitz constant
`L_f`. -/
theorem norm_toLp_sub_le_gronwallBound_of_local_lipschitz {f : ℝ → ℝ} {L_f R : ℝ}
    (hf_cont : Continuous f)
    (hf_loc_lip : ∀ r₁ ∈ Set.Icc (-R) R, ∀ r₂ ∈ Set.Icc (-R) R, |f r₁ - f r₂| ≤ L_f * |r₁ - r₂|)
    (hu_star_dt_bdd : ∃ B_star : EuclideanSpace ℝ (Fin d) → ℝ, MemLp B_star 2 (volume.restrict Ω) ∧
      ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        |semilinearParabolicOp A b (fun _ r ↦ f r) (u_star s) x| ≤ B_star x)
    (hu_range : ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |u (θ s) x| ≤ R)
    (hustar_range : ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |u_star s x| ≤ R)
    (hsol : IsEvolutionIVPSolution (semilinearParabolicOp A b (fun _ r ↦ f r)) Ω T g u_star)
    (hpoinc : ∀ s ∈ Set.Ioo 0 T, ∫ x in Ω, (u (θ s) x - u_star s x) ^ 2 ≤
      C_p * ∫ x in Ω, ‖spatialGrad (fun y ↦ u (θ s) y - u_star s y) x‖ ^ 2)
    (hres_lp : ∀ θ' ∈ closure Θ,
      MemLp (semilinearParabolicOp A b (fun _ r ↦ f r) (u θ')) 2 (volume.restrict Ω))
    (hres : ∀ θ' ∈ closure Θ,
      Real.sqrt (tangentLoss u (semilinearParabolicOp A b (fun _ r ↦ f r))
        (volume.restrict Ω) θ' (V θ')) ≤ ε) :
    ∀ t (ht : t ∈ Set.Icc 0 T),
      ‖(hu_lp (θ t) (hθ_mem t ht)).toLp (u (θ t)) - (hu_star_lp t ht).toLp (u_star t)‖ ≤
        gronwallBound ε_0 (L_f + B / 2 - lam / C_p) ε t := by
  refine gronwallBound_of_continuous_scalar_reaction hΩ hlam hCp hellip hA_diff hA_bdd hb_diff
    hb_bdd hu_lp hu_cont hu_bdy hu_diff hu_grad hu_param_diff hu_param_grad_cont hV_cont hθ_mem
    hθ_ode hg_lp hu_star_lp hu_star_cont hu_star_diff hu_star_grad hT hdivb hu_param_grad_bdd hinit
    hf_cont hu_star_dt_bdd hsol hpoinc (fun s hs x hx ↦ ?_) hres_lp hres
  have hlip := hf_loc_lip (u (θ s) x) (abs_le.mp (hu_range s hs x hx))
    (u_star s x) (abs_le.mp (hustar_range s hs x hx))
  calc (u (θ s) x - u_star s x) * (f (u (θ s) x) - f (u_star s x))
      ≤ |(u (θ s) x - u_star s x) * (f (u (θ s) x) - f (u_star s x))| := le_abs_self _
    _ = |u (θ s) x - u_star s x| * |f (u (θ s) x) - f (u_star s x)| := abs_mul _ _
    _ ≤ |u (θ s) x - u_star s x| * (L_f * |u (θ s) x - u_star s x|) :=
        mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
    _ = L_f * (u (θ s) x - u_star s x) ^ 2 := by rw [← sq_abs (u (θ s) x - u_star s x)]; ring

/-- **Unconditional Allen–Cahn parabolic approximation error bound**: for the cubic Allen–Cahn
reaction `r ↦ (3 / 2) * (r - r ^ 3)` (which is not globally Lipschitz on `ℝ`), global one-sided
monotonicity with `L_f = 3 / 2` yields the exact Grönwall approximation bound without any
trajectory amplitude restriction. -/
theorem norm_toLp_sub_le_gronwallBound_allenCahn
    (hu_star_dt_bdd : ∃ B_star : EuclideanSpace ℝ (Fin d) → ℝ, MemLp B_star 2 (volume.restrict Ω) ∧
      ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        |semilinearParabolicOp A b (fun _ r ↦ (3 / 2 : ℝ) * (r - r ^ 3)) (u_star s) x| ≤
          B_star x)
    (hsol : IsEvolutionIVPSolution
      (semilinearParabolicOp A b (fun _ r ↦ (3 / 2 : ℝ) * (r - r ^ 3))) Ω T g u_star)
    (hpoinc : ∀ s ∈ Set.Ioo 0 T, ∫ x in Ω, (u (θ s) x - u_star s x) ^ 2 ≤
      C_p * ∫ x in Ω, ‖spatialGrad (fun y ↦ u (θ s) y - u_star s y) x‖ ^ 2)
    (hres_lp : ∀ θ' ∈ closure Θ,
      MemLp (semilinearParabolicOp A b (fun _ r ↦ (3 / 2 : ℝ) * (r - r ^ 3)) (u θ')) 2
        (volume.restrict Ω))
    (hres : ∀ θ' ∈ closure Θ,
      Real.sqrt (tangentLoss u (semilinearParabolicOp A b (fun _ r ↦ (3 / 2 : ℝ) * (r - r ^ 3)))
        (volume.restrict Ω) θ' (V θ')) ≤ ε) :
    ∀ t (ht : t ∈ Set.Icc 0 T),
      ‖(hu_lp (θ t) (hθ_mem t ht)).toLp (u (θ t)) - (hu_star_lp t ht).toLp (u_star t)‖ ≤
        gronwallBound ε_0 ((3 / 2 : ℝ) + B / 2 - lam / C_p) ε t :=
  gronwallBound_of_continuous_scalar_reaction hΩ hlam hCp hellip hA_diff hA_bdd hb_diff hb_bdd
    hu_lp hu_cont hu_bdy hu_diff hu_grad hu_param_diff hu_param_grad_cont hV_cont hθ_mem hθ_ode
    hg_lp hu_star_lp hu_star_cont hu_star_diff hu_star_grad hT hdivb hu_param_grad_bdd hinit
    (by fun_prop) hu_star_dt_bdd hsol hpoinc
    (fun s _ x _ ↦ allenCahn_one_sided_monotone (by norm_num) (u (θ s) x) (u_star s x))
    hres_lp hres

end LipschitzAndNonlinearReactions


end SharedParabolicROM

end Papers.arxiv_2302_00045

end
