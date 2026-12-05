module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathis Kelm, Carina Bringedal, Bernd
   Flemisch, "Upscaling and Effective Behavior for Two-Phase Porous-Medium Flow using a Diffuse
   Interface Model", arXiv:2306.17644, https://arxiv.org/abs/2306.17644. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17644.PoreScaleModels

/-!
# Sharp-Interface Limit via Matched Asymptotic Expansions

Formalizes Appendix A of Mathis Kelm, Carina Bringedal, and Bernd Flemisch,
"Upscaling and Effective Behavior for Two-Phase Porous-Medium Flow using a Diffuse Interface Model"
(`arXiv:2306.17644`, 2023-06-30 preprint), recovering the sharp-interface two-phase Navier–Stokes
model from the diffuse-interface Navier–Stokes–Allen–Cahn system as `ξbar = ξ / L → 0`:

1. **Outer expansions**: bulk regions `outerBulkPhaseOne`, `outerBulkPhaseTwo`, equilibrium
   `doubleWellDeriv_outer_eq_zero_iff`, stability signs `doubleWellSecondDeriv_outer_stability`,
   and bulk recovery (`outerExpansion_recovers_sharpInterface`);
2. **Inner profile & integrals**: profiles `innerProfileDec`, `innerProfileInc`, `tanh` identities,
   derivatives, ODEs, first integrals, limits at `±∞`, improper integrals
   (`integral_deriv_innerProfileDec_sq`, `integral_interfaceIndicator_innerProfileDec`), and
   `appA_tanh_sign_counterexample`;
3. **Inner matching & jump laws**: `interface_normal_velocity_of_inner_integral`,
   `mass_jump_of_inner_balance`, `tangential_deriv_eq_zero_of_inner_mom`, and Young–Laplace jump
   `capillary_stress_jump_of_inner_momentum`.

## Main declarations

- `outerBulkPhaseOne`, `outerBulkPhaseTwo`, `disjoint_outerBulkPhaseOne_outerBulkPhaseTwo`,
  `doubleWellDeriv_outer_eq_zero_iff`, `doubleWellSecondDeriv_zero_pos`,
  `doubleWellSecondDeriv_one_pos`, `doubleWellSecondDeriv_half_neg`,
  `doubleWellSecondDeriv_outer_stability`, `outerExpansion_recovers_sharpInterface`.
- `innerProfileDec`, `innerProfileInc`, `innerProfileInc_eq_innerProfileDec_neg`,
  `innerProfileDec_add_innerProfileInc`, `innerProfileDec_mem_Ioo`, `innerProfileInc_mem_Ioo`,
  `innerProfileDec_zero`, `innerProfileInc_zero`, `innerProfileDec_eq_half_sub_tanh`,
  `innerProfileInc_eq_half_add_tanh`, `hasDerivAt_innerProfileDec`, `deriv_innerProfileDec`,
  `hasDerivAt_innerProfileInc`, `deriv_innerProfileInc`, `appA_tanh_sign_counterexample`,
  `innerProfileDec_ode`, `innerProfileInc_ode`, `innerProfileDec_firstIntegral`,
  `innerProfileInc_firstIntegral`, `tendsto_innerProfileDec_atBot`,
  `tendsto_innerProfileDec_atTop`, `tendsto_deriv_innerProfileDec_atBot`,
  `tendsto_deriv_innerProfileDec_atTop`, `integrable_deriv_innerProfileDec_sq`,
  `integral_deriv_innerProfileDec_sq`, `integrable_interfaceIndicator_innerProfileDec`,
  `integral_interfaceIndicator_innerProfileDec`.
- `interface_normal_velocity_of_inner_integral`, `interface_normal_velocity_of_inner_phaseField`,
  `mass_jump_of_inner_balance`, `mass_jump_of_inner_balance_normal`,
  `tangential_shear_eq_zero_of_inner_mom`, `tangential_shear_eq_zero_of_inner_mom_witness`,
  `tangential_deriv_eq_zero_of_inner_mom`, `tangential_deriv_eq_zero_of_inner_mom_witness`,
  `u₀_const_of_pressureFree_inner_mom_normal`, `appA_inner_mom_normal_pressure_discrepancy`,
  `capillary_prefactor_mul_integral_deriv_sq`, `capillary_stress_jump_of_inner_momentum`,
  `stressJump_eq_of_capillary_jump`, `innerCapillaryJump_witness`.

## Source correspondence

- `preprint_kelm_20230630.tex` (`arXiv:2306.17644`, 2023-06-30):
  `\label{app:si}`, `\label{eq:si_mass}`–`\label{eq:si_interface_jump}`.

## Formalization Notes

1. Lines 1829, 1841–1848 (`arXiv:2306.17644`, 2023-06-30): with normal `n` into fluid 2 (`u = 0`),
   `u₀(z) = (1 + exp (4 * z / L))⁻¹` decreases from `1` to `0`, satisfies
   `∂_z u₀ = -L⁻¹ √(2 P(u₀)) < 0`, and equals `(1 - tanh (2 * z / L)) / 2`; the preprint writes
   `u₀(y_{1/2-}) = 0`, `∂_z u₀ ≥ 0`, `∂_z u₀ = L⁻¹ √(2 P(u₀))`, and `(1 + tanh (2 * z / L)) / 2`
   (`appA_tanh_sign_counterexample`).
2. Lines 1868, 1870, 1872: inner mass balance omits `· n₀` on `\partial_z (v₀ ρ(u₀))` and `v₁, v₂`
   and swaps `ρ(1), ρ(0)` at `y_{1/2±}` (`mass_jump_of_inner_balance_normal`).
3. Lines 1929–2012: the `O(ξbar⁻²)` inner momentum balance
   omits `-∂_z p_{-1}^\inn n₀`; combining the full unprojected pressure-free vector equation with
   `∂_z v₀ · n₀ = 0` (`γ, L ≠ 0`, `u₀ ∈ [0, 1]`) forces `u₀` to be constant
   (`u₀_const_of_pressureFree_inner_mom_normal`, `appA_inner_mom_normal_pressure_discrepancy`).
   Restricting to tangential projections `⟪·, t₀⟫ = 0` (`t₀ ⊥ n₀`, matching lines 2000–2003) before
   applying `∂_z v₀ · n₀ = 0` resolves the inconsistency cleanly in arbitrary dimension `d`
   (`tangential_deriv_eq_zero_of_inner_mom`, `tangential_deriv_eq_zero_of_inner_mom_witness`).
4. Lines 1912, 1997–1998, 2028, 2033, 2046–2052: moving momentum RHS to `0 = ...` keeps
   `-(3 / 2) γ L ...`, line 1997 drops `n₀` on `(∂_z v₀ · n₀)`, line 2028 drops `+∇_Γ v₀`, and
   lines 2046–2049 invert the FTC sign (`[ψ]` vs `-[ψ]`), the two flips canceling to give Eq. (4)
   (`capillary_stress_jump_of_inner_momentum`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_17644

open Filter InnerProductSpace Laplacian MeasureTheory Set
open PaperLib.Analysis.PDE
open scoped Matrix RealInnerProductSpace Topology

/-! ### 1. Outer Expansions and Bulk Sharp-Interface Recovery -/

section OuterExpansions

variable {d : ℕ}

/-- Leading-order outer bulk region of fluid phase 1 (`u₀ x = 1`). -/
def outerBulkPhaseOne (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | u₀ x = 1}
theorem outerBulkPhaseOne_def (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    outerBulkPhaseOne u₀ = {x | u₀ x = 1} := rfl
@[simp, grind =] theorem mem_outerBulkPhaseOne_iff {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ outerBulkPhaseOne u₀ ↔ u₀ x = 1 := Iff.rfl

/-- Leading-order outer bulk region of fluid phase 2 (`u₀ x = 0`). -/
def outerBulkPhaseTwo (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | u₀ x = 0}
theorem outerBulkPhaseTwo_def (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    outerBulkPhaseTwo u₀ = {x | u₀ x = 0} := rfl
@[simp, grind =] theorem mem_outerBulkPhaseTwo_iff {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ outerBulkPhaseTwo u₀ ↔ u₀ x = 0 := Iff.rfl

/-- The two leading-order bulk phase regions are disjoint. -/
theorem disjoint_outerBulkPhaseOne_outerBulkPhaseTwo (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Disjoint (outerBulkPhaseOne u₀) (outerBulkPhaseTwo u₀) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [mem_outerBulkPhaseOne_iff] at h1; rw [mem_outerBulkPhaseTwo_iff] at h2; linarith

/-- Leading-order `O(ξbar)` outer phase-field equilibrium `(σ * L) * P'(u₀) = 0` holds iff
`u₀ ∈ {0, 1, 1 / 2}`. -/
theorem doubleWellDeriv_outer_eq_zero_iff {σ L : ℝ} (hσ : σ ≠ 0) (hL : L ≠ 0) (u₀ : ℝ) :
    σ * L * doubleWellDeriv u₀ = 0 ↔ u₀ = 0 ∨ u₀ = 1 ∨ u₀ = 1 / 2 := by
  rw [mul_eq_zero, or_iff_right (mul_ne_zero hσ hL), doubleWellDeriv_eq_zero_iff]

/-- Second-derivative stability sign at `u = 0`: `0 < doubleWellSecondDeriv 0`. -/
theorem doubleWellSecondDeriv_zero_pos : 0 < doubleWellSecondDeriv 0 := by simp
/-- Second-derivative stability sign at `u = 1`: `0 < doubleWellSecondDeriv 1`. -/
theorem doubleWellSecondDeriv_one_pos : 0 < doubleWellSecondDeriv 1 := by simp
/-- Second-derivative instability sign at `u = 1 / 2`: `doubleWellSecondDeriv (1 / 2) < 0`. -/
theorem doubleWellSecondDeriv_half_neg : doubleWellSecondDeriv (1 / 2) < 0 := by
  rw [doubleWellSecondDeriv_half]; norm_num

/-- Combined double-well second-derivative stability values and signs at `0`, `1`, and `1 / 2`. -/
theorem doubleWellSecondDeriv_outer_stability :
    doubleWellSecondDeriv 0 = 16 ∧ 0 < doubleWellSecondDeriv 0 ∧
    doubleWellSecondDeriv 1 = 16 ∧ 0 < doubleWellSecondDeriv 1 ∧
    doubleWellSecondDeriv (1 / 2) = -8 ∧ doubleWellSecondDeriv (1 / 2) < 0 :=
  ⟨doubleWellSecondDeriv_zero, doubleWellSecondDeriv_zero_pos, doubleWellSecondDeriv_one,
    doubleWellSecondDeriv_one_pos, doubleWellSecondDeriv_half, doubleWellSecondDeriv_half_neg⟩

private lemma divMatrix_congr_nhds_local
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : σ₁ =ᶠ[𝓝 x] σ₂) :
    divMatrix σ₁ x = divMatrix σ₂ x := by
  ext i; rw [divMatrix_apply, divMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ partialDeriv_congr_nhds j ?_
  filter_upwards [h] with y hy using congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hy

private lemma sharpInterfaceBulkSol_of_diffuse_const {P : FluidProperties d} (hP : P.IsPositive)
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ωc : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    {u₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} (hc : c = 0 ∨ c = 1)
    (hΩc_open : ∀ t ∈ I, IsOpen (Ωc t)) (hΩc_sub : ∀ t ∈ I, Ωc t ⊆ Ω)
    (huc_space : ∀ t ∈ I, ∀ x ∈ Ωc t, u₀ t x = c)
    (huc_time : ∀ t ∈ I, ∀ x ∈ Ωc t, ∀ᶠ s in 𝓝 t, s ∈ I ∧ x ∈ Ωc s)
    (hmass : IsDiffuseMassEq P I Ω u₀ v₀) (hmom : IsDiffuseMomentumEq P I Ω u₀ v₀ p₀) :
    IsSharpInterfaceBulkSol (phaseDensity P.ρ₁ P.ρ₂ c) (phaseViscosity P.μ₁ P.μ₂ c) P.g
      I Ωc v₀ p₀ := by
  let ρc := phaseDensity P.ρ₁ P.ρ₂ c; let μc := phaseViscosity P.μ₁ P.μ₂ c
  have hρ_ne : ρc ≠ 0 := by
    rcases hc with rfl | rfl <;> [simpa [ρc] using hP.ρ₂_pos.ne'; simpa [ρc] using hP.ρ₁_pos.ne']
  rw [isSharpInterfaceBulkSol_iff]
  have hdiv_of : ∀ t ∈ I, ∀ x ∈ Ωc t, spatialDiv (v₀ t) x = 0 := fun t ht x hx ↦ by
    have hv_diff := ((isDiffuseMomentumEq_iff.mp hmom) t ht x
      (hΩc_sub t ht hx)).2.1.differentiableAt (by norm_num)
    have hmeq := ((isDiffuseMassEq_iff.mp hmass) t ht x (hΩc_sub t ht hx)).2.2
    have hρt : (fun s ↦ phaseDensity P.ρ₁ P.ρ₂ (u₀ s x)) =ᶠ[𝓝 t] fun _ ↦ ρc := by
      filter_upwards [huc_time t ht x hx] with s ⟨hsI, hsx⟩; simp [ρc, huc_space s hsI x hsx]
    have hρx : (fun y ↦ phaseDensity P.ρ₁ P.ρ₂ (u₀ t y) • v₀ t y) =ᶠ[𝓝 x]
        fun y ↦ ρc • v₀ t y := by
      filter_upwards [(hΩc_open t ht).mem_nhds hx] with y hy; simp [ρc, huc_space t ht y hy]
    rw [hρt.deriv_eq, deriv_const, zero_add, TauCeti.PDE.spatialDiv_congr_nhds hρx,
      TauCeti.PDE.spatialDiv_const_smul ρc hv_diff] at hmeq
    exact (mul_eq_zero.mp hmeq).resolve_left hρ_ne
  intro t ht x hx
  obtain ⟨_, hv_c2, hp_diff, _, hvt_diff, hmom_eq⟩ :=
    (isDiffuseMomentumEq_iff.mp hmom) t ht x (hΩc_sub t ht hx)
  have hv_diff := hv_c2.differentiableAt (by norm_num)
  have huc_nhds : u₀ t =ᶠ[𝓝 x] fun _ ↦ c :=
    Filter.eventually_of_mem ((hΩc_open t ht).mem_nhds hx) (huc_space t ht)
  have hdiv_nhds : spatialDiv (v₀ t) =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem ((hΩc_open t ht).mem_nhds hx) (hdiv_of t ht)
  have htd_eq : deriv (fun s ↦ phaseDensity P.ρ₁ P.ρ₂ (u₀ s x) • v₀ s x) t =
      ρc • deriv (fun s ↦ v₀ s x) t := by
    have hfeq : (fun s ↦ phaseDensity P.ρ₁ P.ρ₂ (u₀ s x) • v₀ s x) =ᶠ[𝓝 t]
        fun s ↦ ρc • v₀ s x := by
      filter_upwards [huc_time t ht x hx] with s ⟨hsI, hsx⟩; simp [ρc, huc_space s hsI x hsx]
    rw [hfeq.deriv_eq]
    exact ((hasDerivAt_const t ρc).smul hvt_diff.hasDerivAt).congr_deriv (by simp) |>.deriv
  have hconv_eq : divOuterProd
      (fun y ↦ phaseDensity P.ρ₁ P.ρ₂ (u₀ t y) • v₀ t y) (v₀ t) x =
      ρc • divOuterProd (v₀ t) (v₀ t) x := by
    have hfeq : (fun y ↦ Matrix.vecMulVec
        (phaseDensity P.ρ₁ P.ρ₂ (u₀ t y) • v₀ t y).ofLp (v₀ t y).ofLp) =ᶠ[𝓝 x]
        fun y ↦ Matrix.vecMulVec (ρc • v₀ t y).ofLp (v₀ t y).ofLp := by
      filter_upwards [huc_nhds] with y hy; simp [ρc, hy]
    rw [divOuterProd_def, divMatrix_congr_nhds_local hfeq,
      ← divOuterProd_def, divOuterProd_const_smul_left ρc hv_diff hv_diff]
  have hvisc_eq : divMatrix
      (fun y ↦ newtonViscousStress (phaseViscosity P.μ₁ P.μ₂ (u₀ t y)) 0
        (gradMatrix (v₀ t) y)) x = μc • Δ (v₀ t) x := by
    have hfeq : (fun y ↦ newtonViscousStress (phaseViscosity P.μ₁ P.μ₂ (u₀ t y)) 0
          (gradMatrix (v₀ t) y)) =ᶠ[𝓝 x]
        fun y ↦ newtonViscousStress μc 0 (gradMatrix (v₀ t) y) := by
      filter_upwards [huc_nhds] with y hy; simp [μc, hy]
    have hgrad_div : spatialGrad (spatialDiv (v₀ t)) x = 0 := by
      rw [TauCeti.PDE.spatialGrad_congr_nhds hdiv_nhds]; exact TauCeti.PDE.spatialGrad_const 0 x
    rw [divMatrix_congr_nhds_local hfeq, divMatrix_newtonViscousStress_const μc hv_c2,
      hgrad_div, smul_zero, add_zero]
  have hcap_eq : divMatrix (capillaryTensor (u₀ t)) x = 0 := by
    have hgrad0 : spatialGrad (u₀ t) =ᶠ[𝓝 x] 0 := by
      filter_upwards [eventually_eventually_nhds.mpr huc_nhds] with y hy
      rw [TauCeti.PDE.spatialGrad_congr_nhds hy]; exact TauCeti.PDE.spatialGrad_const c y
    have hfeq : capillaryTensor (u₀ t) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hgrad0] with y hy; ext i j; simp [capillaryTensor_apply, hy]
    rw [divMatrix_congr_nhds_local hfeq]; ext i; simp [divMatrix_apply]
  rw [htd_eq, hconv_eq, hvisc_eq, huc_space t ht x hx, hcap_eq, smul_zero, sub_zero] at hmom_eq
  exact ⟨hv_c2, hp_diff, hvt_diff, hdiv_of t ht x hx, hmom_eq⟩

/-- On open bulk regions `Ω₁ t ⊆ outerBulkPhaseOne (u₀ t)` and
`Ω₂ t ⊆ outerBulkPhaseTwo (u₀ t)` inside `Ω` (whose spacetime trajectories stay locally inside
`Ω₁` and `Ω₂`), the leading-order outer diffuse-interface mass balance, momentum balance, and
Navier-slip boundary condition recover `IsSharpInterfaceBulkSol P.ρ₁ P.μ₁ P.g I Ω₁ v₀ p₀`,
`IsSharpInterfaceBulkSol P.ρ₂ P.μ₂ P.g I Ω₂ v₀ p₀`, and `IsNavierSlipBC` on `Γ₁ t, Γ₂ t ⊆ Γ`. -/
theorem outerExpansion_recovers_sharpInterface {P : FluidProperties d} (hP : P.IsPositive)
    {I : Set ℝ} {Ω Γ : Set (EuclideanSpace ℝ (Fin d))}
    {Ω₁ Ω₂ Γ₁ Γ₂ : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ₁ : ∀ t ∈ I, IsOpen (Ω₁ t)) (hΩ₂ : ∀ t ∈ I, IsOpen (Ω₂ t))
    (hsub₁ : ∀ t ∈ I, Ω₁ t ⊆ Ω) (hsub₂ : ∀ t ∈ I, Ω₂ t ⊆ Ω)
    (hu₁ : ∀ t ∈ I, Ω₁ t ⊆ outerBulkPhaseOne (u₀ t))
    (hu₂ : ∀ t ∈ I, Ω₂ t ⊆ outerBulkPhaseTwo (u₀ t))
    (ht₁ : ∀ t ∈ I, ∀ x ∈ Ω₁ t, ∀ᶠ s in 𝓝 t, s ∈ I ∧ x ∈ Ω₁ s)
    (ht₂ : ∀ t ∈ I, ∀ x ∈ Ω₂ t, ∀ᶠ s in 𝓝 t, s ∈ I ∧ x ∈ Ω₂ s)
    (hΓ₁ : ∀ t ∈ I, Γ₁ t ⊆ Γ) (hΓ₂ : ∀ t ∈ I, Γ₂ t ⊆ Γ)
    (hmass : IsDiffuseMassEq P I Ω u₀ v₀) (hmom : IsDiffuseMomentumEq P I Ω u₀ v₀ p₀)
    (hslip : ∀ t ∈ I, IsNavierSlipBC P.slip Γ n (v₀ t)) :
    IsSharpInterfaceBulkSol P.ρ₁ P.μ₁ P.g I Ω₁ v₀ p₀ ∧
    IsSharpInterfaceBulkSol P.ρ₂ P.μ₂ P.g I Ω₂ v₀ p₀ ∧
    (∀ t ∈ I, IsNavierSlipBC P.slip (Γ₁ t) n (v₀ t)) ∧
    (∀ t ∈ I, IsNavierSlipBC P.slip (Γ₂ t) n (v₀ t)) := by
  have hb₁ := sharpInterfaceBulkSol_of_diffuse_const hP (Or.inr rfl) hΩ₁ hsub₁
    (fun t ht x hx ↦ (mem_outerBulkPhaseOne_iff).mp (hu₁ t ht hx)) ht₁ hmass hmom
  have hb₂ := sharpInterfaceBulkSol_of_diffuse_const hP (Or.inl rfl) hΩ₂ hsub₂
    (fun t ht x hx ↦ (mem_outerBulkPhaseTwo_iff).mp (hu₂ t ht hx)) ht₂ hmass hmom
  simp only [phaseDensity_one, phaseViscosity_one] at hb₁
  simp only [phaseDensity_zero, phaseViscosity_zero] at hb₂
  exact ⟨hb₁, hb₂, fun t ht x hx ↦ (isNavierSlipBC_iff.mp (hslip t ht)) x (hΓ₁ t ht hx),
    fun t ht x hx ↦ (isNavierSlipBC_iff.mp (hslip t ht)) x (hΓ₂ t ht hx)⟩

end OuterExpansions

/-! ### 2. Inner Phase-Field Profile, ODE, and Exact Improper Integrals -/

section InnerProfile

/-- Decreasing inner phase-field transition profile `(1 + Real.exp (4 * z / L))⁻¹`. -/
def innerProfileDec (L z : ℝ) : ℝ := (1 + Real.exp (4 * z / L))⁻¹
theorem innerProfileDec_def (L z : ℝ) :
    innerProfileDec L z = (1 + Real.exp (4 * z / L))⁻¹ := rfl

/-- Increasing inner phase-field transition profile `(1 + Real.exp (-(4 * z / L)))⁻¹`. -/
def innerProfileInc (L z : ℝ) : ℝ := (1 + Real.exp (-(4 * z / L)))⁻¹
theorem innerProfileInc_def (L z : ℝ) :
    innerProfileInc L z = (1 + Real.exp (-(4 * z / L)))⁻¹ := rfl

/-- Spatial reflection relates the increasing and decreasing inner profiles. -/
theorem innerProfileInc_eq_innerProfileDec_neg (L z : ℝ) :
    innerProfileInc L z = innerProfileDec L (-z) := by
  simp [innerProfileInc_def, innerProfileDec_def, mul_neg, neg_div]

/-- The decreasing and increasing inner profiles sum identically to `1`. -/
theorem innerProfileDec_add_innerProfileInc (L z : ℝ) :
    innerProfileDec L z + innerProfileInc L z = 1 := by
  rw [innerProfileDec_def, innerProfileInc_def, Real.exp_neg]
  have he := Real.exp_pos (4 * z / L)
  have h1 : 1 + Real.exp (4 * z / L) ≠ 0 := by positivity
  have h2 : 1 + (Real.exp (4 * z / L))⁻¹ ≠ 0 := by positivity
  field_simp; ring

/-- The decreasing inner profile takes values strictly inside `(0, 1)`. -/
theorem innerProfileDec_mem_Ioo (L z : ℝ) : innerProfileDec L z ∈ Set.Ioo 0 1 := by
  rw [innerProfileDec_def, Set.mem_Ioo]; have he := Real.exp_pos (4 * z / L)
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- The increasing inner profile takes values strictly inside `(0, 1)`. -/
theorem innerProfileInc_mem_Ioo (L z : ℝ) : innerProfileInc L z ∈ Set.Ioo 0 1 := by
  rw [innerProfileInc_eq_innerProfileDec_neg]; exact innerProfileDec_mem_Ioo L (-z)

@[simp] theorem innerProfileDec_zero (L : ℝ) : innerProfileDec L 0 = 1 / 2 := by
  rw [innerProfileDec_def]; norm_num
@[simp] theorem innerProfileInc_zero (L : ℝ) : innerProfileInc L 0 = 1 / 2 := by
  rw [innerProfileInc_def]; norm_num

/-- Hyperbolic-tangent identity `innerProfileDec L z = (1 - Real.tanh (2 * z / L)) / 2`. -/
theorem innerProfileDec_eq_half_sub_tanh (L z : ℝ) :
    innerProfileDec L z = (1 - Real.tanh (2 * z / L)) / 2 := by
  rw [innerProfileDec_def, Real.tanh_eq, Real.exp_neg,
    show 4 * z / L = 2 * z / L + 2 * z / L by ring, Real.exp_add]
  have he := Real.exp_pos (2 * z / L)
  have hsum : Real.exp (2 * z / L) + (Real.exp (2 * z / L))⁻¹ ≠ 0 := by positivity
  have hden : 1 + Real.exp (2 * z / L) * Real.exp (2 * z / L) ≠ 0 := by positivity
  field_simp; ring

/-- Hyperbolic-tangent identity `innerProfileInc L z = (1 + Real.tanh (2 * z / L)) / 2`. -/
theorem innerProfileInc_eq_half_add_tanh (L z : ℝ) :
    innerProfileInc L z = (1 + Real.tanh (2 * z / L)) / 2 := by
  rw [innerProfileInc_eq_innerProfileDec_neg, innerProfileDec_eq_half_sub_tanh, mul_neg, neg_div,
    Real.tanh_neg]; ring

/-- Derivative of `innerProfileDec L` at `z` equals `-interfaceIndicator L (innerProfileDec L z)`.
-/
theorem hasDerivAt_innerProfileDec (L z : ℝ) :
    HasDerivAt (innerProfileDec L) (-interfaceIndicator L (innerProfileDec L z)) z := by
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (4 * t / L))
      ((4 / L) * Real.exp (4 * z / L)) z := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 4 * t / L) (4 / L) z := by
      simpa [mul_comm] using ((hasDerivAt_id' z).const_mul 4).div_const L
    simpa [mul_comm] using (hlin.exp).const_add 1
  refine (hexp.inv (by positivity : 1 + Real.exp (4 * z / L) ≠ 0)).congr_deriv ?_
  rw [interfaceIndicator_def, innerProfileDec_def]
  have hden : 1 + Real.exp (4 * z / L) ≠ 0 := by positivity
  field_simp; ring

@[simp, grind =] theorem deriv_innerProfileDec (L z : ℝ) :
    deriv (innerProfileDec L) z = -interfaceIndicator L (innerProfileDec L z) :=
  (hasDerivAt_innerProfileDec L z).deriv

/-- Derivative of `innerProfileInc L` at `z` equals `+interfaceIndicator L (innerProfileInc L z)`.
-/
theorem hasDerivAt_innerProfileInc (L z : ℝ) :
    HasDerivAt (innerProfileInc L) (interfaceIndicator L (innerProfileInc L z)) z := by
  have hcomp := (hasDerivAt_innerProfileDec L (-z)).comp z (hasDerivAt_neg z)
  rw [show innerProfileInc L = innerProfileDec L ∘ Neg.neg from
    funext fun t ↦ innerProfileInc_eq_innerProfileDec_neg L t]
  exact hcomp.congr_deriv (by simp [← innerProfileInc_eq_innerProfileDec_neg])

@[simp, grind =] theorem deriv_innerProfileInc (L z : ℝ) :
    deriv (innerProfileInc L) z = interfaceIndicator L (innerProfileInc L z) :=
  (hasDerivAt_innerProfileInc L z).deriv

/-- Discrepancy witness for Appendix A (lines 1841, 1847–1848 of `arXiv:2306.17644`, 2023-06-30):
for any `0 < L`, `innerProfileDec L` has strictly negative derivative `-L⁻¹ < 0` at `z = 0`
(refuting `0 ≤ ∂_z u₀`) and differs from `(1 + Real.tanh (2 * z / L)) / 2` at `z = L`. -/
theorem appA_tanh_sign_counterexample {L : ℝ} (hL : 0 < L) :
    deriv (innerProfileDec L) 0 = -L⁻¹ ∧ deriv (innerProfileDec L) 0 < 0 ∧
    ¬ (0 ≤ deriv (innerProfileDec L) 0) ∧
    innerProfileDec L L ≠ (1 + Real.tanh (2 * L / L)) / 2 := by
  have hd0 : deriv (innerProfileDec L) 0 = -L⁻¹ := by
    rw [deriv_innerProfileDec, innerProfileDec_zero, interfaceIndicator_def]; ring
  have hneg : deriv (innerProfileDec L) 0 < 0 := by
    rw [hd0]; exact neg_neg_iff_pos.mpr (inv_pos.mpr hL)
  have hdiff : innerProfileDec L L ≠ (1 + Real.tanh (2 * L / L)) / 2 := by
    rw [innerProfileDec_eq_half_sub_tanh, show 2 * L / L = (2 : ℝ) by field_simp]
    intro heq
    have htanh0 : Real.tanh 2 = 0 := by linarith
    rw [Real.tanh_eq] at htanh0
    have hpos : 0 < Real.exp 2 - Real.exp (-2) := by
      have h1 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have h2 : 1 < Real.exp (2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith
    exact (div_pos hpos (by positivity)).ne' htanh0
  exact ⟨hd0, hneg, not_le.mpr hneg, hdiff⟩

private lemma hasDerivAt_interfaceIndicator_comp {L : ℝ} {u : ℝ → ℝ} {u' z : ℝ}
    (hu : HasDerivAt u u' z) :
    HasDerivAt (fun t ↦ interfaceIndicator L (u t)) (4 * L⁻¹ * (1 - 2 * u z) * u') z := by
  rw [show (fun t ↦ interfaceIndicator L (u t)) = fun t ↦ 4 * L⁻¹ * (u t * (1 - u t)) from
    funext fun t ↦ by rw [interfaceIndicator_def]; ring]
  have hsub : HasDerivAt (fun t ↦ 1 - u t) (-u') z :=
    ((hasDerivAt_const z (1 : ℝ)).fun_sub hu).congr_deriv (zero_sub u')
  exact ((hu.fun_mul hsub).const_mul (4 * L⁻¹)).congr_deriv (by ring)

/-- Second-order Allen–Cahn inner ODE `-L^2 ∂_{zz} u₀ + P'(u₀) = 0` for `innerProfileDec`. -/
theorem innerProfileDec_ode (L z : ℝ) :
    -L ^ 2 * deriv (deriv (innerProfileDec L)) z + doubleWellDeriv (innerProfileDec L z) = 0 := by
  rw [show deriv (innerProfileDec L) = fun t ↦ -interfaceIndicator L (innerProfileDec L t) from
    funext fun t ↦ deriv_innerProfileDec L t]
  have hd := (hasDerivAt_interfaceIndicator_comp (L := L)
    (hasDerivAt_innerProfileDec L z)).fun_neg.deriv
  rw [hd, interfaceIndicator_def, doubleWellDeriv_def]
  by_cases hL : L = 0
  · subst hL; simp [innerProfileDec_def]; norm_num
  · field_simp; ring

/-- Second-order Allen–Cahn inner ODE `-L^2 ∂_{zz} u₀ + P'(u₀) = 0` for `innerProfileInc`. -/
theorem innerProfileInc_ode (L z : ℝ) :
    -L ^ 2 * deriv (deriv (innerProfileInc L)) z + doubleWellDeriv (innerProfileInc L z) = 0 := by
  rw [show deriv (innerProfileInc L) = fun t ↦ interfaceIndicator L (innerProfileInc L t) from
    funext fun t ↦ deriv_innerProfileInc L t]
  have hd := (hasDerivAt_interfaceIndicator_comp (L := L)
    (hasDerivAt_innerProfileInc L z)).deriv
  rw [hd, interfaceIndicator_def, doubleWellDeriv_def]
  by_cases hL : L = 0
  · subst hL; simp [innerProfileInc_def]; norm_num
  · field_simp; ring

/-- First-integral energy balance and signed square-root derivative for `innerProfileDec L` when
`L ≠ 0`. -/
theorem innerProfileDec_firstIntegral {L : ℝ} (hL : L ≠ 0) (z : ℝ) :
    L ^ 2 * (deriv (innerProfileDec L) z) ^ 2 = 2 * doubleWell (innerProfileDec L z) ∧
    deriv (innerProfileDec L) z = -L⁻¹ * Real.sqrt (2 * doubleWell (innerProfileDec L z)) := by
  rw [deriv_innerProfileDec, interfaceIndicator_def,
    sqrt_two_mul_doubleWell_eq (Set.Ioo_subset_Icc_self (innerProfileDec_mem_Ioo L z)),
    doubleWell_def]
  refine ⟨?_, by ring⟩; field_simp; ring

/-- First-integral energy balance and signed square-root derivative for `innerProfileInc L` when
`L ≠ 0`. -/
theorem innerProfileInc_firstIntegral {L : ℝ} (hL : L ≠ 0) (z : ℝ) :
    L ^ 2 * (deriv (innerProfileInc L) z) ^ 2 = 2 * doubleWell (innerProfileInc L z) ∧
    deriv (innerProfileInc L) z = L⁻¹ * Real.sqrt (2 * doubleWell (innerProfileInc L z)) := by
  rw [deriv_innerProfileInc, interfaceIndicator_def,
    sqrt_two_mul_doubleWell_eq (Set.Ioo_subset_Icc_self (innerProfileInc_mem_Ioo L z)),
    doubleWell_def]
  refine ⟨?_, by ring⟩; field_simp; ring

private lemma tendsto_four_mul_div_atTop {L : ℝ} (hL : 0 < L) :
    Tendsto (fun z : ℝ ↦ 4 * z / L) atTop atTop := by
  rw [show (fun z : ℝ ↦ 4 * z / L) = fun z ↦ (4 / L) * z from funext fun z ↦ by ring]
  exact tendsto_id.const_mul_atTop (div_pos (by norm_num) hL)

/-- Asymptotic limit of the decreasing inner profile at `-∞` (fluid 1): `u₀(z) → 1`. -/
theorem tendsto_innerProfileDec_atBot {L : ℝ} (hL : 0 < L) :
    Tendsto (innerProfileDec L) atBot (𝓝 1) := by
  have hexp : Tendsto (fun z : ℝ ↦ Real.exp (4 * z / L)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (by
      rw [show (fun z : ℝ ↦ 4 * z / L) = fun z ↦ -((4 * (-z)) / L) from funext fun z ↦ by ring]
      exact tendsto_neg_atTop_atBot.comp
        ((tendsto_four_mul_div_atTop hL).comp tendsto_neg_atBot_atTop))
  simpa only [show innerProfileDec L = fun z ↦ (1 + Real.exp (4 * z / L))⁻¹ from
    funext fun z ↦ innerProfileDec_def L z, add_zero, inv_one] using
    ((tendsto_const_nhds (x := (1 : ℝ))).add hexp).inv₀ (by norm_num)

/-- Asymptotic limit of the decreasing inner profile at `+∞` (fluid 2): `u₀(z) → 0`. -/
theorem tendsto_innerProfileDec_atTop {L : ℝ} (hL : 0 < L) :
    Tendsto (innerProfileDec L) atTop (𝓝 0) := by
  have hadd := tendsto_atTop_mono (fun z ↦ le_add_of_nonneg_left zero_le_one)
    (Real.tendsto_exp_atTop.comp (tendsto_four_mul_div_atTop hL))
  rw [show innerProfileDec L = (fun r : ℝ ↦ r⁻¹) ∘ fun z ↦ 1 + Real.exp (4 * z / L) from
    funext fun z ↦ innerProfileDec_def L z]
  exact tendsto_inv_atTop_zero.comp hadd

private lemma deriv_innerProfileDec_eq_poly (L : ℝ) :
    deriv (innerProfileDec L) =
      fun z ↦ -(4 * L⁻¹ * (innerProfileDec L z * (1 - innerProfileDec L z))) :=
  funext fun z ↦ by rw [deriv_innerProfileDec, interfaceIndicator_def]; ring

/-- Asymptotic derivative decay of the decreasing inner profile at `-∞`: `∂_z u₀(z) → 0`. -/
theorem tendsto_deriv_innerProfileDec_atBot {L : ℝ} (hL : 0 < L) :
    Tendsto (deriv (innerProfileDec L)) atBot (𝓝 0) := by
  rw [deriv_innerProfileDec_eq_poly]; have hu := tendsto_innerProfileDec_atBot hL
  simpa using ((tendsto_const_nhds (x := 4 * L⁻¹)).mul
    (hu.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hu))).neg

/-- Asymptotic derivative decay of the decreasing inner profile at `+∞`: `∂_z u₀(z) → 0`. -/
theorem tendsto_deriv_innerProfileDec_atTop {L : ℝ} (hL : 0 < L) :
    Tendsto (deriv (innerProfileDec L)) atTop (𝓝 0) := by
  rw [deriv_innerProfileDec_eq_poly]; have hu := tendsto_innerProfileDec_atTop hL
  simpa using ((tendsto_const_nhds (x := 4 * L⁻¹)).mul
    (hu.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hu))).neg

private lemma integrable_and_integral_eq_sub_of_nonneg_hasDerivAt
    {F f : ℝ → ℝ} {a b : ℝ} (hF : ∀ z, HasDerivAt F (f z) z)
    (hf : ∀ z, 0 ≤ f z) (hbot : Tendsto F atBot (𝓝 a)) (htop : Tendsto F atTop (𝓝 b)) :
    Integrable f ∧ ∫ z : ℝ, f z = b - a := by
  have hIoi := integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ)) (fun x _ ↦ hF x)
    (fun x _ ↦ hf x) htop
  have hValIoi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hF x) hIoi htop
  have hGIoi := integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ))
    (g := fun z ↦ -F (-z)) (g' := fun z ↦ f (-z))
    (fun z _ ↦ (((hF (-z)).comp z (hasDerivAt_neg z)).neg).congr_deriv (by ring))
    (fun x _ ↦ hf (-x)) ((hbot.comp tendsto_neg_atTop_atBot).neg)
  have hIio : IntegrableOn f (Iio 0) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := f) (s := Iio (0 : ℝ))
    rw [show (Neg.neg : ℝ → ℝ) ⁻¹' Iio (0 : ℝ) = Ioi 0 from by ext x; simp] at hmp
    exact hmp.mp hGIoi
  have hIic : IntegrableOn f (Iic 0) := hIio.congr_set_ae Iio_ae_eq_Iic.symm
  have hValIic := integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hF x) hIic hbot
  refine ⟨by rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi hIic hIoi, hValIic, hValIoi]; ring

private lemma hasDerivAt_innerProfileDec_sq_antideriv (L z : ℝ) :
    HasDerivAt (fun t : ℝ ↦
      -(4 / L) * (innerProfileDec L t ^ 2 / 2 - innerProfileDec L t ^ 3 / 3))
      ((deriv (innerProfileDec L) z) ^ 2) z := by
  have hu := hasDerivAt_innerProfileDec L z
  have h2 : HasDerivAt (fun t ↦ innerProfileDec L t ^ 2 / 2)
      (innerProfileDec L z * (-interfaceIndicator L (innerProfileDec L z))) z :=
    ((hu.fun_pow 2).div_const 2).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t ↦ innerProfileDec L t ^ 3 / 3)
      (innerProfileDec L z ^ 2 * (-interfaceIndicator L (innerProfileDec L z))) z :=
    ((hu.fun_pow 3).div_const 3).congr_deriv (by ring)
  refine ((h2.fun_sub h3).const_mul (-(4 / L))).congr_deriv ?_
  rw [deriv_innerProfileDec, interfaceIndicator_def]; ring

private lemma tendsto_innerProfileDec_sq_antideriv_atBot {L : ℝ} (hL : 0 < L) :
    Tendsto (fun t : ℝ ↦ -(4 / L) * (innerProfileDec L t ^ 2 / 2 - innerProfileDec L t ^ 3 / 3))
      atBot (𝓝 (-(2 / (3 * L)))) := by
  have hu := tendsto_innerProfileDec_atBot hL
  convert (tendsto_const_nhds (x := -(4 / L))).mul
    (((hu.pow 2).div_const 2).sub ((hu.pow 3).div_const 3)) using 2; field_simp; ring

private lemma tendsto_innerProfileDec_sq_antideriv_atTop {L : ℝ} (hL : 0 < L) :
    Tendsto (fun t : ℝ ↦ -(4 / L) * (innerProfileDec L t ^ 2 / 2 - innerProfileDec L t ^ 3 / 3))
      atTop (𝓝 0) := by
  have hu := tendsto_innerProfileDec_atTop hL
  simpa using (tendsto_const_nhds (x := -(4 / L))).mul
    (((hu.pow 2).div_const 2).sub ((hu.pow 3).div_const 3))

private lemma deriv_innerProfileDec_sq_antideriv {L : ℝ} (hL : 0 < L) :
    Integrable (fun z : ℝ ↦ (deriv (innerProfileDec L) z) ^ 2) ∧
    ∫ z : ℝ, (deriv (innerProfileDec L) z) ^ 2 = 2 / (3 * L) := by
  simpa using integrable_and_integral_eq_sub_of_nonneg_hasDerivAt
    (hasDerivAt_innerProfileDec_sq_antideriv L) (fun z ↦ sq_nonneg _)
    (tendsto_innerProfileDec_sq_antideriv_atBot hL)
    (tendsto_innerProfileDec_sq_antideriv_atTop hL)

/-- Integrability of `(∂_z (innerProfileDec L)) ^ 2` over `ℝ` for `0 < L`. -/
theorem integrable_deriv_innerProfileDec_sq {L : ℝ} (hL : 0 < L) :
    Integrable (fun z : ℝ ↦ (deriv (innerProfileDec L) z) ^ 2) :=
  (deriv_innerProfileDec_sq_antideriv hL).1

/-- Exact improper integral `∫ z : ℝ, (deriv (innerProfileDec L) z) ^ 2 = 2 / (3 * L)` for
`0 < L`. -/
theorem integral_deriv_innerProfileDec_sq {L : ℝ} (hL : 0 < L) :
    ∫ z : ℝ, (deriv (innerProfileDec L) z) ^ 2 = 2 / (3 * L) :=
  (deriv_innerProfileDec_sq_antideriv hL).2

private lemma interfaceIndicator_innerProfileDec_antideriv {L : ℝ} (hL : 0 < L) :
    Integrable (fun z : ℝ ↦ interfaceIndicator L (innerProfileDec L z)) ∧
    ∫ z : ℝ, interfaceIndicator L (innerProfileDec L z) = 1 := by
  have hF : ∀ z : ℝ, HasDerivAt (fun t ↦ -innerProfileDec L t)
      (interfaceIndicator L (innerProfileDec L z)) z := fun z ↦
    (hasDerivAt_innerProfileDec L z).neg.congr_deriv (neg_neg _)
  have hnonneg : ∀ z : ℝ, 0 ≤ interfaceIndicator L (innerProfileDec L z) := fun z ↦ by
    have hu := innerProfileDec_mem_Ioo L z; rw [interfaceIndicator_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hL.le)) hu.1.le)
      (sub_nonneg.mpr hu.2.le)
  have hres := integrable_and_integral_eq_sub_of_nonneg_hasDerivAt hF hnonneg
    (tendsto_innerProfileDec_atBot hL).neg (by simpa using (tendsto_innerProfileDec_atTop hL).neg)
  simpa only [sub_neg_eq_add, zero_add] using hres

/-- Integrability of `interfaceIndicator L (innerProfileDec L z)` over `ℝ` for `0 < L`. -/
theorem integrable_interfaceIndicator_innerProfileDec {L : ℝ} (hL : 0 < L) :
    Integrable (fun z : ℝ ↦ interfaceIndicator L (innerProfileDec L z)) :=
  (interfaceIndicator_innerProfileDec_antideriv hL).1

/-- Exact normalization integral `∫ z : ℝ, interfaceIndicator L (innerProfileDec L z) = 1` for
`0 < L`. -/
theorem integral_interfaceIndicator_innerProfileDec {L : ℝ} (hL : 0 < L) :
    ∫ z : ℝ, interfaceIndicator L (innerProfileDec L z) = 1 :=
  (interfaceIndicator_innerProfileDec_antideriv hL).2

end InnerProfile

/-! ### 3. Inner Velocity Matching, Mass Jump, and Young–Laplace Jump -/

section InnerMatchingAndJumps

/-- Leading-order `O(ξbar)` inner solvability condition: from `0 < L` and
`∫ z : ℝ, (-vN0 + vDotN) * L ^ 2 * (deriv (innerProfileDec L) z) ^ 2 = 0`, we deduce
`vN0 = vDotN`. -/
theorem interface_normal_velocity_of_inner_integral {L vN0 vDotN : ℝ} (hL : 0 < L)
    (hint : ∫ z : ℝ, (-vN0 + vDotN) * L ^ 2 * (deriv (innerProfileDec L) z) ^ 2 = 0) :
    vN0 = vDotN := by
  have hval : ∫ z : ℝ, (-vN0 + vDotN) * L ^ 2 * (deriv (innerProfileDec L) z) ^ 2 =
      (-vN0 + vDotN) * (2 * L / 3) := by
    rw [MeasureTheory.integral_const_mul, integral_deriv_innerProfileDec_sq hL]; field_simp
  rw [hint] at hval
  linarith [(mul_eq_zero.mp hval.symm).resolve_right (by positivity : (2 * L / 3 : ℝ) ≠ 0)]

/-- Full `O(ξbar)` inner phase-field orthogonality condition: since `innerProfileDec L` solves
`-L^2 ∂_{zz} u₀ + P'(u₀) = 0`, the advective Allen–Cahn solvability integral gives `vN0 = vDotN`.
-/
theorem interface_normal_velocity_of_inner_phaseField {L σ vN0 vDotN : ℝ} (hL : 0 < L)
    (hint : ∫ z : ℝ, (σ * (-L ^ 3 * deriv (deriv (innerProfileDec L)) z +
      L * doubleWellDeriv (innerProfileDec L z)) * deriv (innerProfileDec L) z +
      (-vN0 + vDotN) * L ^ 2 * (deriv (innerProfileDec L) z) ^ 2) = 0) :
    vN0 = vDotN := by
  have hvanish : ∀ z : ℝ,
      σ * (-L ^ 3 * deriv (deriv (innerProfileDec L)) z +
        L * doubleWellDeriv (innerProfileDec L z)) * deriv (innerProfileDec L) z = 0 := fun z ↦ by
    rw [show -L ^ 3 * deriv (deriv (innerProfileDec L)) z +
          L * doubleWellDeriv (innerProfileDec L z) =
        L * (-L ^ 2 * deriv (deriv (innerProfileDec L)) z +
          doubleWellDeriv (innerProfileDec L z)) by ring,
      innerProfileDec_ode L z, mul_zero, mul_zero, zero_mul]
  simp_rw [hvanish, zero_add] at hint
  exact interface_normal_velocity_of_inner_integral hL hint

private lemma continuous_phaseDensity (ρ₁ ρ₂ : ℝ) : Continuous (phaseDensity ρ₁ ρ₂) := by
  rw [show phaseDensity ρ₁ ρ₂ = fun t ↦ ρ₁ * t + ρ₂ * (1 - t) from
    funext (phaseDensity_def ρ₁ ρ₂)]
  exact (continuous_const.mul continuous_id).add
    (continuous_const.mul (continuous_const.sub continuous_id))

/-- Integrating the `O(ξbar⁻¹)` inner mass balance `∂_z ((-vN0 + vDotN z) * ρ(u z)) = 0` over `ℝ`
with `u → 1`, `vDotN → v1N` at `-∞` and `u → 0`, `vDotN → v2N` at `+∞` recovers
`-(vN0 * (ρ₁ - ρ₂)) + (v1N * ρ₁ - v2N * ρ₂) = 0`. -/
theorem mass_jump_of_inner_balance {ρ₁ ρ₂ vN0 v1N v2N : ℝ} {u vDotN : ℝ → ℝ}
    (hu_diff : Differentiable ℝ u) (hv_diff : Differentiable ℝ vDotN)
    (hbal : ∀ z : ℝ, deriv (fun s ↦ (-vN0 + vDotN s) * phaseDensity ρ₁ ρ₂ (u s)) z = 0)
    (hu_bot : Tendsto u atBot (𝓝 1)) (hu_top : Tendsto u atTop (𝓝 0))
    (hv_bot : Tendsto vDotN atBot (𝓝 v1N)) (hv_top : Tendsto vDotN atTop (𝓝 v2N)) :
    -(vN0 * (ρ₁ - ρ₂)) + (v1N * ρ₁ - v2N * ρ₂) = 0 := by
  let F : ℝ → ℝ := fun s ↦ (-vN0 + vDotN s) * phaseDensity ρ₁ ρ₂ (u s)
  have hF_deriv : ∀ z : ℝ, HasDerivAt F (deriv F z) z := fun z ↦
    (((differentiableAt_const _).add (hv_diff z)).mul
      (((hasDerivAt_phaseDensity ρ₁ ρ₂ (u z)).comp z
        (hu_diff z).hasDerivAt).differentiableAt)).hasDerivAt
  have hF'_int : Integrable (deriv F) := by
    have h0 : deriv F = 0 := funext hbal; rw [h0]; exact integrable_zero _ _ _
  have hρ_cont := continuous_phaseDensity ρ₁ ρ₂
  have hF_bot : Tendsto F atBot (𝓝 ((-vN0 + v1N) * ρ₁)) := (tendsto_const_nhds.add hv_bot).mul
    (by simpa only [Function.comp_def, phaseDensity_one] using
      hρ_cont.continuousAt.tendsto.comp hu_bot)
  have hF_top : Tendsto F atTop (𝓝 ((-vN0 + v2N) * ρ₂)) := (tendsto_const_nhds.add hv_top).mul
    (by simpa only [Function.comp_def, phaseDensity_zero] using
      hρ_cont.continuousAt.tendsto.comp hu_top)
  have hint := integral_of_hasDerivAt_of_tendsto hF_deriv hF'_int hF_bot hF_top
  have hzero : ∫ z : ℝ, deriv F z = 0 := by
    have h0 : (fun z ↦ deriv F z) = 0 := funext hbal; rw [h0]; simp
  rw [hzero] at hint; linarith

private lemma differentiableAt_inner_right {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (n₀ : EuclideanSpace ℝ (Fin d)) {z : ℝ} (hv : DifferentiableAt ℝ v z) :
    DifferentiableAt ℝ (fun s ↦ ⟪v s, n₀⟫_ℝ) z := by
  simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
    ((innerSL ℝ n₀).hasFDerivAt.comp_hasDerivAt z hv.hasDerivAt).differentiableAt

/-- Vector-velocity form of `mass_jump_of_inner_balance` with explicit normal dot product
`⟪·, n₀⟫_ℝ` (supplying the omitted `· n₀` in Appendix A line 1872). -/
theorem mass_jump_of_inner_balance_normal {d : ℕ} {ρ₁ ρ₂ vN0 : ℝ}
    {n₀ v₁ v₂ : EuclideanSpace ℝ (Fin d)} {u : ℝ → ℝ} {v₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu_diff : Differentiable ℝ u) (hv_diff : Differentiable ℝ v₀)
    (hbal : ∀ z : ℝ,
      deriv (fun s ↦ (-vN0 + ⟪v₀ s, n₀⟫_ℝ) * phaseDensity ρ₁ ρ₂ (u s)) z = 0)
    (hu_bot : Tendsto u atBot (𝓝 1)) (hu_top : Tendsto u atTop (𝓝 0))
    (hv_bot : Tendsto v₀ atBot (𝓝 v₁)) (hv_top : Tendsto v₀ atTop (𝓝 v₂)) :
    -(vN0 * (ρ₁ - ρ₂)) + (⟪v₁, n₀⟫_ℝ * ρ₁ - ⟪v₂, n₀⟫_ℝ * ρ₂) = 0 :=
  mass_jump_of_inner_balance hu_diff (fun z ↦ differentiableAt_inner_right n₀ (hv_diff z))
    hbal hu_bot hu_top (hv_bot.inner tendsto_const_nhds) (hv_top.inner tendsto_const_nhds)

private lemma vecMulVec_toEuclideanLin {d : ℕ} (a b c : EuclideanSpace ℝ (Fin d)) :
    (Matrix.vecMulVec a b).toEuclideanLin c = ⟪b, c⟫_ℝ • a := by
  have hbc : ∑ j : Fin d, b j * c j = ⟪b, c⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  ext i; change Matrix.mulVec (Matrix.vecMulVec a b) c i = _
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [show ∀ j : Fin d, a i * b j * c j = a i * (b j * c j) by intro j; ring,
    ← Finset.mul_sum, hbc, mul_comm]

private lemma trace_vecMulVec {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (Matrix.vecMulVec a b) = ⟪a, b⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change ∑ i : Fin d, Matrix.vecMulVec a.ofLp b.ofLp i i = _
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.vecMulVec_apply, mul_comm]

private lemma inner_viscous_capillary_n₀_eq {d : ℕ} (μ γ L a : ℝ)
    {w n₀ : EuclideanSpace ℝ (Fin d)} (hn : ‖n₀‖ = 1) :
    (-(newtonViscousStress μ 0 (Matrix.vecMulVec w n₀)) -
      ((3 / 2 : ℝ) * γ * L) • Matrix.vecMulVec (a • n₀) (a • n₀)).toEuclideanLin n₀ =
    -(μ • (w + (1 / 3 : ℝ) • ⟪w, n₀⟫_ℝ • n₀)) - (((3 / 2 : ℝ) * γ * L * a ^ 2) • n₀) := by
  have hnn : ⟪n₀, n₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin n₀ = n₀ := by
    ext i; change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ n₀.ofLp) i = n₀ i; simp
  have htr : (Matrix.vecMulVec w.ofLp n₀.ofLp)ᵀ = Matrix.vecMulVec n₀.ofLp w.ofLp := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  rw [newtonViscousStress_def, newtonDeviatoricStress_def,
    trace_vecMulVec, zero_smul, add_zero]
  simp only [map_sub, map_add, map_neg, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, htr, vecMulVec_toEuclideanLin, h1, hnn, one_smul,
    real_inner_smul_left, smul_smul]
  module

private lemma tangential_shear_eq_zero_of_inner_mom_proj {d : ℕ} {μ₁ μ₂ γ L : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) {n₀ t₀ : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n₀‖ = 1) (hnt : ⟪n₀, t₀⟫_ℝ = 0)
    {u₀ : ℝ → ℝ} {v₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu_mem : ∀ z : ℝ, u₀ z ∈ Set.Icc 0 1)
    (hu_diff : Differentiable ℝ u₀) (hdu_diff : Differentiable ℝ (deriv u₀))
    (hdv_diff : Differentiable ℝ (deriv v₀)) (hdv_top : Tendsto (deriv v₀) atTop (𝓝 0))
    (hmom_proj : ∀ z : ℝ, ⟪deriv (fun s ↦
      (-(newtonViscousStress (phaseViscosity μ₁ μ₂ (u₀ s)) 0
          (Matrix.vecMulVec (deriv v₀ s : EuclideanSpace ℝ (Fin d)) n₀)) -
        ((3 / 2 : ℝ) * γ * L) •
          Matrix.vecMulVec (deriv u₀ s • n₀) (deriv u₀ s • n₀)).toEuclideanLin n₀) z,
      t₀⟫_ℝ = 0) :
    ∀ z : ℝ, ⟪deriv v₀ z, t₀⟫_ℝ = 0 := by
  let Φ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    (-(newtonViscousStress (phaseViscosity μ₁ μ₂ (u₀ s)) 0
        (Matrix.vecMulVec (deriv v₀ s : EuclideanSpace ℝ (Fin d)) n₀)) -
      ((3 / 2 : ℝ) * γ * L) •
        Matrix.vecMulVec (deriv u₀ s • n₀) (deriv u₀ s • n₀)).toEuclideanLin n₀
  have hΦ_eq : Φ = fun s ↦
      -(phaseViscosity μ₁ μ₂ (u₀ s) • (deriv v₀ s + (1 / 3 : ℝ) • ⟪deriv v₀ s, n₀⟫_ℝ • n₀)) -
        (((3 / 2 : ℝ) * γ * L * (deriv u₀ s) ^ 2) • n₀) :=
    funext fun s ↦ inner_viscous_capillary_n₀_eq _ γ L (deriv u₀ s) hn
  let g : ℝ → ℝ := fun s ↦ -(phaseViscosity μ₁ μ₂ (u₀ s) * ⟪deriv v₀ s, t₀⟫_ℝ)
  have hg_eq : g = (innerSL ℝ t₀) ∘ Φ := funext fun s ↦ by
    change g s = ⟪t₀, Φ s⟫_ℝ; rw [real_inner_comm, hΦ_eq]
    simp only [g, inner_sub_left, inner_neg_left, real_inner_smul_left, inner_add_left, hnt,
      mul_zero, add_zero, sub_zero]
  have hg_diff : Differentiable ℝ g := fun z ↦
    ((((hasDerivAt_phaseViscosity μ₁ μ₂ (u₀ z)).comp z (hu_diff z).hasDerivAt).differentiableAt).mul
      (differentiableAt_inner_right t₀ (hdv_diff z))).neg
  have hg_deriv_zero : ∀ z : ℝ, deriv g z = 0 := fun z ↦ by
    have hΦ_diff : DifferentiableAt ℝ Φ z := by
      rw [hΦ_eq]
      have hμ :=
        ((hasDerivAt_phaseViscosity μ₁ μ₂ (u₀ z)).comp z (hu_diff z).hasDerivAt).differentiableAt
      exact ((hμ.smul ((hdv_diff z).add
        (((differentiableAt_inner_right n₀ (hdv_diff z)).smul_const n₀).const_smul
          (1 / 3 : ℝ)))).neg).sub
        ((((hdu_diff z).pow 2).const_mul ((3 / 2 : ℝ) * γ * L)).smul_const n₀)
    have hdg : HasDerivAt g ((innerSL ℝ t₀) (deriv Φ z)) z := by
      rw [hg_eq]; exact (innerSL ℝ t₀).hasFDerivAt.comp_hasDerivAt z hΦ_diff.hasDerivAt
    rw [hdg.deriv]
    change ⟪t₀, deriv Φ z⟫_ℝ = 0
    rw [real_inner_comm]
    exact hmom_proj z
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have hbound : ∀ s : ℝ, ‖g s‖ ≤ (μ₁ + μ₂) * (‖deriv v₀ s‖ * ‖t₀‖) := fun s ↦ by
      have hμ_pos := phaseViscosity_pos_of_mem_Icc hμ₁ hμ₂ (hu_mem s)
      have hμ_le : phaseViscosity μ₁ μ₂ (u₀ s) ≤ μ₁ + μ₂ := by
        rw [phaseViscosity_def]; have hu := hu_mem s
        linarith [mul_le_of_le_one_right hμ₁.le hu.2,
          mul_le_of_le_one_right hμ₂.le (by linarith [hu.1] : 1 - u₀ s ≤ 1)]
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hμ_pos]
      exact mul_le_mul hμ_le (abs_real_inner_le_norm (deriv v₀ s) t₀) (abs_nonneg _) (by positivity)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (by simpa using tendsto_const_nhds.mul ((hdv_top.norm).mul tendsto_const_nhds)))
  intro z
  have hgz0 : g z = 0 := tendsto_const_nhds_iff.mp
    (hg_top.congr fun s ↦ is_const_of_deriv_eq_zero hg_diff hg_deriv_zero s z)
  exact (mul_eq_zero.mp (by simpa [g] using neg_eq_zero.mp hgz0)).resolve_left
    (phaseViscosity_pos_of_mem_Icc hμ₁ hμ₂ (hu_mem z)).ne'

/-- `O(ξbar⁻²)` inner tangential shear balance in arbitrary dimension `d`: orthogonal projection
onto any tangential vector `t₀` (`⟪n₀, t₀⟫_ℝ = 0`) annihilates the capillary and normal terms,
yielding `∂_z (μ(u₀) ⟪∂_z v₀, t₀⟫) = 0`. With `0 < μ₁, μ₂`, `u₀ ∈ [0, 1]`, and `∂_z v₀ → 0`
at `+∞`, every tangential derivative vanishes identically: `⟪deriv v₀ z, t₀⟫_ℝ = 0`. -/
theorem tangential_shear_eq_zero_of_inner_mom {d : ℕ} {μ₁ μ₂ γ L : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) {n₀ t₀ : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n₀‖ = 1) (hnt : ⟪n₀, t₀⟫_ℝ = 0)
    {u₀ : ℝ → ℝ} {v₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu_mem : ∀ z : ℝ, u₀ z ∈ Set.Icc 0 1)
    (hu_diff : Differentiable ℝ u₀) (hdu_diff : Differentiable ℝ (deriv u₀))
    (hdv_diff : Differentiable ℝ (deriv v₀)) (hdv_top : Tendsto (deriv v₀) atTop (𝓝 0))
    (hmom : ∀ z : ℝ, deriv (fun s ↦
      (-(newtonViscousStress (phaseViscosity μ₁ μ₂ (u₀ s)) 0
          (Matrix.vecMulVec (deriv v₀ s : EuclideanSpace ℝ (Fin d)) n₀)) -
        ((3 / 2 : ℝ) * γ * L) •
          Matrix.vecMulVec (deriv u₀ s • n₀) (deriv u₀ s • n₀)).toEuclideanLin n₀) z = 0) :
    ∀ z : ℝ, ⟪deriv v₀ z, t₀⟫_ℝ = 0 :=
  tangential_shear_eq_zero_of_inner_mom_proj hμ₁ hμ₂ hn hnt hu_mem hu_diff hdu_diff hdv_diff
    hdv_top fun z ↦ by rw [hmom z, inner_zero_left]

/-- Non-vacuity witness for `tangential_shear_eq_zero_of_inner_mom` with nontrivial
`u₀ = innerProfileDec 1` and `γ = L = 1`: choosing `v₀(z) = -(9 / 8) * F_sq(z) • n₀` makes
`v₀` non-constant (`deriv v₀ 0 ≠ 0`) while satisfying the full vector `O(ξbar⁻²)` inner momentum
balance identically. -/
theorem tangential_shear_eq_zero_of_inner_mom_witness :
    let n₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let t₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let u₀ : ℝ → ℝ := innerProfileDec 1
    let Fsq : ℝ → ℝ := fun z ↦
      -(4 / 1) * (innerProfileDec 1 z ^ 2 / 2 - innerProfileDec 1 z ^ 3 / 3)
    let v₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ (-(9 / 8 : ℝ) * Fsq z) • n₀
    (∀ z : ℝ, deriv (fun s ↦
      (-(newtonViscousStress (phaseViscosity 1 1 (u₀ s)) 0
          (Matrix.vecMulVec (deriv v₀ s : EuclideanSpace ℝ (Fin 2)) n₀)) -
        ((3 / 2 : ℝ) * 1 * 1) •
          Matrix.vecMulVec (deriv u₀ s • n₀) (deriv u₀ s • n₀)).toEuclideanLin n₀) z = 0) ∧
      (∀ z : ℝ, ⟪deriv v₀ z, t₀⟫_ℝ = 0) ∧ deriv v₀ 0 ≠ 0 := by
  intro n₀ t₀ u₀ Fsq v₀
  have hn : ‖n₀‖ = 1 := by simp [n₀]
  have hnt : ⟪n₀, t₀⟫_ℝ = 0 := by
    dsimp [n₀, t₀]; rw [EuclideanSpace.inner_single_left]; simp
  have hFsq_d : ∀ z : ℝ, HasDerivAt Fsq ((deriv u₀ z) ^ 2) z :=
    hasDerivAt_innerProfileDec_sq_antideriv 1
  have hdv : ∀ z : ℝ, deriv v₀ z = (-(9 / 8 : ℝ) * (deriv u₀ z) ^ 2) • n₀ := fun z ↦
    (((hFsq_d z).const_mul (-(9 / 8 : ℝ))).smul_const n₀).deriv
  have hu_diff : Differentiable ℝ u₀ := fun z ↦ (hasDerivAt_innerProfileDec 1 z).differentiableAt
  have hdu_diff : Differentiable ℝ (deriv u₀) := fun z ↦ by
    rw [deriv_innerProfileDec_eq_poly]
    exact (((hu_diff z).mul ((differentiableAt_const (1 : ℝ)).sub (hu_diff z))).const_mul _).neg
  have hdv_diff : Differentiable ℝ (deriv v₀) := fun z ↦ by
    rw [show deriv v₀ = fun s ↦ (-(9 / 8 : ℝ) * (deriv u₀ s) ^ 2) • n₀ from funext hdv]
    exact (((hdu_diff z).pow 2).const_mul _).smul_const n₀
  have hdv_top : Tendsto (deriv v₀) atTop (𝓝 0) := by
    rw [show deriv v₀ = fun s ↦ (-(9 / 8 : ℝ) * (deriv u₀ s) ^ 2) • n₀ from funext hdv]
    convert ((tendsto_const_nhds (x := -(9 / 8 : ℝ))).mul
      ((tendsto_deriv_innerProfileDec_atTop (L := 1) one_pos).pow 2)).smul_const n₀
    norm_num
  have hmom : ∀ z : ℝ, deriv (fun s ↦
      (-(newtonViscousStress (phaseViscosity 1 1 (u₀ s)) 0
          (Matrix.vecMulVec (deriv v₀ s : EuclideanSpace ℝ (Fin 2)) n₀)) -
        ((3 / 2 : ℝ) * 1 * 1) •
          Matrix.vecMulVec (deriv u₀ s • n₀) (deriv u₀ s • n₀)).toEuclideanLin n₀) z = 0 := by
    intro z
    have hzero : (fun s ↦
        (-(newtonViscousStress (phaseViscosity 1 1 (u₀ s)) 0
            (Matrix.vecMulVec (deriv v₀ s : EuclideanSpace ℝ (Fin 2)) n₀)) -
          ((3 / 2 : ℝ) * 1 * 1) •
            Matrix.vecMulVec (deriv u₀ s • n₀) (deriv u₀ s • n₀)).toEuclideanLin n₀) =
        fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := funext fun s ↦ by
      rw [inner_viscous_capillary_n₀_eq _ 1 1 (deriv u₀ s) hn, hdv s]
      have hμ : phaseViscosity 1 1 (u₀ s) = 1 := by rw [phaseViscosity_def]; ring
      have hnn : ⟪n₀, n₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
      rw [hμ, one_smul, real_inner_smul_left, hnn, mul_one, smul_smul, sub_eq_add_neg,
        ← add_smul, ← neg_smul, ← neg_smul, ← add_smul]
      convert zero_smul ℝ n₀; ring
    rw [hzero, deriv_const]
  refine ⟨hmom, tangential_shear_eq_zero_of_inner_mom one_pos one_pos hn hnt
    (fun z ↦ Set.Ioo_subset_Icc_self (innerProfileDec_mem_Ioo 1 z))
    hu_diff hdu_diff hdv_diff hdv_top hmom, ?_⟩
  rw [hdv 0, deriv_innerProfileDec, innerProfileDec_zero, interfaceIndicator_def]
  intro h0
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  norm_num [n₀] at h1

/-- In arbitrary dimension `d`, combining the tangential projection of the `O(ξbar⁻²)` inner
momentum balance (`⟪∂_z Φ, t₀⟫ = 0` for all `t₀ ⊥ n₀`, matching Appendix A lines 2000–2003) with
`⟪∂_z v₀, n₀⟫ = 0` forces `⟪∂_z v₀, t₀⟫ = 0` for every tangent vector, `∂_z v₀ = 0`, and hence
`v₀` is constant in `z` across the inner transition layer. -/
theorem tangential_deriv_eq_zero_of_inner_mom {d : ℕ} {μ₁ μ₂ γ L : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) {n₀ : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n₀‖ = 1) {u₀ : ℝ → ℝ} {v₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu_mem : ∀ z : ℝ, u₀ z ∈ Set.Icc 0 1)
    (hu_diff : Differentiable ℝ u₀) (hdu_diff : Differentiable ℝ (deriv u₀))
    (hv₀ : Differentiable ℝ v₀) (hdv_diff : Differentiable ℝ (deriv v₀))
    (hdv_top : Tendsto (deriv v₀) atTop (𝓝 0))
    (hnormal : ∀ z : ℝ, ⟪deriv v₀ z, n₀⟫_ℝ = 0)
    (hmom : ∀ t₀ : EuclideanSpace ℝ (Fin d), ⟪n₀, t₀⟫_ℝ = 0 → ∀ z : ℝ, ⟪deriv (fun s ↦
      (-(newtonViscousStress (phaseViscosity μ₁ μ₂ (u₀ s)) 0
          (Matrix.vecMulVec (deriv v₀ s : EuclideanSpace ℝ (Fin d)) n₀)) -
        ((3 / 2 : ℝ) * γ * L) •
          Matrix.vecMulVec (deriv u₀ s • n₀) (deriv u₀ s • n₀)).toEuclideanLin n₀) z,
      t₀⟫_ℝ = 0) :
    (∀ t₀ : EuclideanSpace ℝ (Fin d), ⟪n₀, t₀⟫_ℝ = 0 → ∀ z : ℝ, ⟪deriv v₀ z, t₀⟫_ℝ = 0) ∧
    (∀ z : ℝ, deriv v₀ z = 0) ∧
    (∀ z : ℝ, v₀ z = v₀ 0) := by
  have htan : ∀ t₀ : EuclideanSpace ℝ (Fin d), ⟪n₀, t₀⟫_ℝ = 0 →
      ∀ z : ℝ, ⟪deriv v₀ z, t₀⟫_ℝ = 0 := fun t₀ hnt ↦
    tangential_shear_eq_zero_of_inner_mom_proj hμ₁ hμ₂ hn hnt hu_mem hu_diff hdu_diff hdv_diff
      hdv_top (hmom t₀ hnt)
  have hderiv_zero : ∀ z : ℝ, deriv v₀ z = 0 := fun z ↦
    inner_self_eq_zero.mp (htan (deriv v₀ z) (by rw [real_inner_comm, hnormal z]) z)
  exact ⟨htan, hderiv_zero, fun z ↦ is_const_of_deriv_eq_zero hv₀ hderiv_zero z 0⟩

/-- Non-vacuity witness for `tangential_deriv_eq_zero_of_inner_mom` on the intended diffuse
interface domain (`γ = 1, L = 1, u₀ = innerProfileDec 1, v₀ = const e₁ ≠ 0`). -/
theorem tangential_deriv_eq_zero_of_inner_mom_witness :
    let n₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u₀ : ℝ → ℝ := innerProfileDec 1
    let v₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 1 1
    (∀ t₀ : EuclideanSpace ℝ (Fin 2), ⟪n₀, t₀⟫_ℝ = 0 → ∀ z : ℝ, ⟪deriv (fun s ↦
      (-(newtonViscousStress (phaseViscosity 2 1 (u₀ s)) 0
          (Matrix.vecMulVec (deriv v₀ s : EuclideanSpace ℝ (Fin 2)) n₀)) -
        ((3 / 2 : ℝ) * 1 * 1) •
          Matrix.vecMulVec (deriv u₀ s • n₀) (deriv u₀ s • n₀)).toEuclideanLin n₀) z,
      t₀⟫_ℝ = 0) ∧
    (∀ z : ℝ, deriv v₀ z = 0) ∧ (∀ z : ℝ, v₀ z = v₀ 0) ∧ v₀ 0 ≠ 0 := by
  intro n₀ u₀ v₀
  have hn : ‖n₀‖ = 1 := by simp [n₀]
  have hu_diff : Differentiable ℝ u₀ := fun z ↦ (hasDerivAt_innerProfileDec 1 z).differentiableAt
  have hdu_diff : Differentiable ℝ (deriv u₀) := fun z ↦ by
    rw [deriv_innerProfileDec_eq_poly]
    exact (((hu_diff z).mul ((differentiableAt_const (1 : ℝ)).sub (hu_diff z))).const_mul _).neg
  have hmom : ∀ t₀ : EuclideanSpace ℝ (Fin 2), ⟪n₀, t₀⟫_ℝ = 0 → ∀ z : ℝ, ⟪deriv (fun s ↦
      (-(newtonViscousStress (phaseViscosity 2 1 (u₀ s)) 0
          (Matrix.vecMulVec (deriv v₀ s : EuclideanSpace ℝ (Fin 2)) n₀)) -
        ((3 / 2 : ℝ) * 1 * 1) •
          Matrix.vecMulVec (deriv u₀ s • n₀) (deriv u₀ s • n₀)).toEuclideanLin n₀) z,
      t₀⟫_ℝ = 0 := by
    intro t₀ hnt z
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
      (-(newtonViscousStress (phaseViscosity 2 1 (u₀ s)) 0
          (Matrix.vecMulVec (deriv v₀ s : EuclideanSpace ℝ (Fin 2)) n₀)) -
        ((3 / 2 : ℝ) * 1 * 1) •
          Matrix.vecMulVec (deriv u₀ s • n₀) (deriv u₀ s • n₀)).toEuclideanLin n₀
    have hΦ_eq : Φ = fun s ↦ -(((3 / 2 : ℝ) * 1 * 1 * (deriv u₀ s) ^ 2) • n₀) := funext fun s ↦ by
      dsimp only [Φ]
      rw [show deriv v₀ s = 0 from by simp [v₀],
        inner_viscous_capillary_n₀_eq _ 1 1 (deriv u₀ s) hn]
      simp
    have hΦ_diff : DifferentiableAt ℝ Φ z := by
      rw [hΦ_eq]
      exact ((((hdu_diff z).pow 2).const_mul ((3 / 2 : ℝ) * 1 * 1)).smul_const n₀).neg
    have htn : ⟪t₀, n₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact hnt
    have hzero_fun : (fun s ↦ (innerSL ℝ t₀) (Φ s)) = fun _ ↦ 0 := funext fun s ↦ by
      rw [hΦ_eq]; simp [inner_neg_right, real_inner_smul_right, htn]
    have hdg : HasDerivAt (fun s ↦ (innerSL ℝ t₀) (Φ s)) ((innerSL ℝ t₀) (deriv Φ z)) z :=
      (innerSL ℝ t₀).hasFDerivAt.comp_hasDerivAt z hΦ_diff.hasDerivAt
    have hd0 : deriv (fun s ↦ (innerSL ℝ t₀) (Φ s)) z = 0 := by rw [hzero_fun, deriv_const]
    have hd1 : (innerSL ℝ t₀) (deriv Φ z) = 0 := hdg.deriv.symm.trans hd0
    simpa only [Φ, innerSL_apply_apply, real_inner_comm] using hd1
  have hdv_zero : deriv v₀ = 0 := funext fun _ ↦ by simp [v₀]
  obtain ⟨_, hdv0, hconst⟩ := tangential_deriv_eq_zero_of_inner_mom (u₀ := u₀) (v₀ := v₀)
    (by norm_num) one_pos hn (fun z ↦ Set.Ioo_subset_Icc_self (innerProfileDec_mem_Ioo 1 z))
    hu_diff hdu_diff (differentiable_const _)
    (by rw [hdv_zero]; exact differentiable_const 0)
    (by rw [hdv_zero]; exact tendsto_const_nhds)
    (fun z ↦ by simp [v₀]) hmom
  refine ⟨hmom, hdv0, hconst, ?_⟩
  intro h0
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
  norm_num [v₀] at h1

/-- **Pressure-free normal inconsistency of Appendix A**:
combining the unprojected full vector `O(ξbar⁻²)` momentum balance (omitting `-∂_z p_{-1}^\inn n₀`)
with `⟪∂_z v₀, n₀⟫_ℝ = 0`, `γ ≠ 0`, `L ≠ 0`, and `u₀ ∈ [0, 1]` annihilates the viscous normal stress
and forces `(∂_z u₀)^2` to be constant, whence by continuity and boundedness `u₀` must be
identically constant. -/
theorem u₀_const_of_pressureFree_inner_mom_normal {d : ℕ} {μ₁ μ₂ γ L : ℝ}
    (hγ : γ ≠ 0) (hL : L ≠ 0) {n₀ : EuclideanSpace ℝ (Fin d)} (hn : ‖n₀‖ = 1)
    {u₀ : ℝ → ℝ} {v₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu_mem : ∀ z : ℝ, u₀ z ∈ Set.Icc 0 1)
    (hu_diff : Differentiable ℝ u₀) (hdu_diff : Differentiable ℝ (deriv u₀))
    (hdv_diff : Differentiable ℝ (deriv v₀))
    (hnormal : ∀ z : ℝ, ⟪deriv v₀ z, n₀⟫_ℝ = 0)
    (hmom : ∀ z : ℝ, deriv (fun s ↦
      (-(newtonViscousStress (phaseViscosity μ₁ μ₂ (u₀ s)) 0
          (Matrix.vecMulVec (deriv v₀ s : EuclideanSpace ℝ (Fin d)) n₀)) -
        ((3 / 2 : ℝ) * γ * L) •
          Matrix.vecMulVec (deriv u₀ s • n₀) (deriv u₀ s • n₀)).toEuclideanLin n₀) z = 0) :
    ∀ z : ℝ, u₀ z = u₀ 0 := by
  let Φ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    (-(newtonViscousStress (phaseViscosity μ₁ μ₂ (u₀ s)) 0
        (Matrix.vecMulVec (deriv v₀ s : EuclideanSpace ℝ (Fin d)) n₀)) -
      ((3 / 2 : ℝ) * γ * L) •
        Matrix.vecMulVec (deriv u₀ s • n₀) (deriv u₀ s • n₀)).toEuclideanLin n₀
  have hΦ_eq : Φ = fun s ↦ -(phaseViscosity μ₁ μ₂ (u₀ s) • deriv v₀ s) -
      (((3 / 2 : ℝ) * γ * L * (deriv u₀ s) ^ 2) • n₀) := funext fun s ↦ by
    dsimp only [Φ]
    rw [inner_viscous_capillary_n₀_eq _ γ L (deriv u₀ s) hn, hnormal s, zero_smul, smul_zero,
      add_zero]
  let g : ℝ → ℝ := fun s ↦ -((3 / 2 : ℝ) * γ * L * (deriv u₀ s) ^ 2)
  have hnn : ⟪n₀, n₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hg_eq : g = (innerSL ℝ n₀) ∘ Φ := funext fun s ↦ by
    change g s = ⟪n₀, Φ s⟫_ℝ
    have hnv : ⟪n₀, deriv v₀ s⟫_ℝ = 0 := by rw [real_inner_comm]; exact hnormal s
    rw [hΦ_eq, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
      hnv, hnn]
    simp [g]
  have hg_diff : Differentiable ℝ g := fun z ↦
    ((((hdu_diff z).pow 2).const_mul ((3 / 2 : ℝ) * γ * L)).neg)
  have hg_deriv : ∀ z : ℝ, deriv g z = 0 := fun z ↦ by
    have hΦ_diff : DifferentiableAt ℝ Φ z := by
      rw [hΦ_eq]
      have hμ :=
        ((hasDerivAt_phaseViscosity μ₁ μ₂ (u₀ z)).comp z (hu_diff z).hasDerivAt).differentiableAt
      exact (hμ.smul (hdv_diff z)).neg.sub
        ((((hdu_diff z).pow 2).const_mul ((3 / 2 : ℝ) * γ * L)).smul_const n₀)
    have hdg : HasDerivAt g ((innerSL ℝ n₀) (deriv Φ z)) z := by
      rw [hg_eq]; exact (innerSL ℝ n₀).hasFDerivAt.comp_hasDerivAt z hΦ_diff.hasDerivAt
    rw [hdg.deriv, hmom z, map_zero]
  have hg_const : ∀ z : ℝ, g z = g 0 := fun z ↦
    is_const_of_deriv_eq_zero hg_diff hg_deriv z 0
  have hfac : -((3 / 2 : ℝ) * γ * L) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hγ) hL)
  have hsq : ∀ z : ℝ, (deriv u₀ z) ^ 2 = (deriv u₀ 0) ^ 2 := fun z ↦ by
    have hz : -((3 / 2 : ℝ) * γ * L) * (deriv u₀ z) ^ 2 =
        -((3 / 2 : ℝ) * γ * L) * (deriv u₀ 0) ^ 2 := by
      simpa only [g, neg_mul, mul_assoc] using hg_const z
    exact mul_left_cancel₀ hfac hz
  by_cases ha : deriv u₀ 0 = 0
  · exact fun z ↦ is_const_of_deriv_eq_zero hu_diff (fun w ↦ by
      have hw := hsq w
      rw [ha, zero_pow two_ne_zero] at hw
      exact sq_eq_zero_iff.mp hw) z 0
  · have hderiv_eq : ∀ z : ℝ, deriv u₀ z = deriv u₀ 0 := by
      intro z
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq z) with hz | hz
      · exact hz
      · exfalso
        have h0_mem : (0 : ℝ) ∈ Set.uIcc (deriv u₀ 0) (deriv u₀ z) := by
          rw [hz, Set.mem_uIcc]
          rcases le_total (deriv u₀ 0) 0 with hle | hge
          · exact Or.inl ⟨hle, neg_nonneg.mpr hle⟩
          · exact Or.inr ⟨neg_nonpos.mpr hge, hge⟩
        obtain ⟨w, _, hw⟩ :=
          intermediate_value_uIcc hdu_diff.continuous.continuousOn h0_mem
        have h0 := hsq w
        rw [hw, zero_pow two_ne_zero] at h0
        exact ha (sq_eq_zero_iff.mp h0.symm)
    let a := deriv u₀ 0
    let h : ℝ → ℝ := fun z ↦ u₀ z - a * z
    have hh_diff : Differentiable ℝ h := fun z ↦
      (hu_diff z).fun_sub (differentiableAt_id.const_mul a)
    have hh_deriv : ∀ z : ℝ, deriv h z = 0 := fun z ↦ by
      have hd : HasDerivAt h (deriv u₀ z - a) z := by
        simpa only [h, mul_one] using
          (hu_diff z).hasDerivAt.fun_sub ((hasDerivAt_id' z).const_mul a)
      rw [hd.deriv, hderiv_eq z]; ring
    have hc := is_const_of_deriv_eq_zero hh_diff hh_deriv (2 / a) 0
    have hval : u₀ (2 / a) = u₀ 0 + 2 := by
      have hm : a * (2 / a) = 2 := mul_div_cancel₀ 2 ha
      dsimp [h] at hc
      linarith
    linarith [(hu_mem 0).1, (hu_mem (2 / a)).2]

/-- Explicit Appendix A counterexample showing that for `u₀ = innerProfileDec L` (`γ ≠ 0`, `L ≠ 0`)
and any `v₀` satisfying `⟪∂_z v₀, n₀⟫_ℝ = 0`, the unprojected full vector `O(ξbar⁻²)` momentum
balance (without `-∂_z p_{-1}^\inn n₀`) cannot hold. -/
theorem appA_inner_mom_normal_pressure_discrepancy {d : ℕ} {μ₁ μ₂ γ L : ℝ}
    (hγ : γ ≠ 0) (hL : L ≠ 0) {n₀ : EuclideanSpace ℝ (Fin d)} (hn : ‖n₀‖ = 1)
    {v₀ : ℝ → EuclideanSpace ℝ (Fin d)} (hdv_diff : Differentiable ℝ (deriv v₀))
    (hnormal : ∀ z : ℝ, ⟪deriv v₀ z, n₀⟫_ℝ = 0) :
    ¬ (∀ z : ℝ, deriv (fun s ↦
      (-(newtonViscousStress (phaseViscosity μ₁ μ₂ (innerProfileDec L s)) 0
          (Matrix.vecMulVec (deriv v₀ s : EuclideanSpace ℝ (Fin d)) n₀)) -
        ((3 / 2 : ℝ) * γ * L) •
          Matrix.vecMulVec (deriv (innerProfileDec L) s • n₀)
            (deriv (innerProfileDec L) s • n₀)).toEuclideanLin n₀) z = 0) := by
  intro hmom
  have hu_diff : Differentiable ℝ (innerProfileDec L) := fun z ↦
    (hasDerivAt_innerProfileDec L z).differentiableAt
  have hdu_diff : Differentiable ℝ (deriv (innerProfileDec L)) := fun z ↦ by
    rw [deriv_innerProfileDec_eq_poly]
    exact (((hu_diff z).mul ((differentiableAt_const (1 : ℝ)).sub (hu_diff z))).const_mul _).neg
  have hconst := u₀_const_of_pressureFree_inner_mom_normal hγ hL hn
    (fun z ↦ Set.Ioo_subset_Icc_self (innerProfileDec_mem_Ioo L z))
    hu_diff hdu_diff hdv_diff hnormal hmom
  have hd0 : deriv (innerProfileDec L) 0 = 0 := by
    rw [show innerProfileDec L = fun _ ↦ innerProfileDec L 0 from funext hconst, deriv_const]
  rw [deriv_innerProfileDec, innerProfileDec_zero, interfaceIndicator_def] at hd0
  have hL0 : L⁻¹ = 0 := by linarith
  exact hL (inv_eq_zero.mp hL0)

/-- Calibration of the Korteweg capillary prefactor `(3 / 2) * γ * L` against the exact
squared-gradient integral of `innerProfileDec L`:
`((3 / 2 : ℝ) * γ * L) * ∫ z : ℝ, (deriv (innerProfileDec L) z) ^ 2 = γ` for `0 < L`. -/
theorem capillary_prefactor_mul_integral_deriv_sq {L : ℝ} (hL : 0 < L) (γ : ℝ) :
    ((3 / 2 : ℝ) * γ * L) * ∫ z : ℝ, (deriv (innerProfileDec L) z) ^ 2 = γ := by
  rw [integral_deriv_innerProfileDec_sq hL]; field_simp

private lemma tendsto_convective_limit_zero {d : ℕ} {ρ₁ ρ₂ vN0 c : ℝ}
    {n₀ vc : EuclideanSpace ℝ (Fin d)} {u : ℝ → ℝ} {v₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    {l : Filter ℝ} (hu : Tendsto u l (𝓝 c)) (hv : Tendsto v₀ l (𝓝 vc))
    (hvn : ⟪vc, n₀⟫_ℝ = vN0) :
    Tendsto (fun s ↦ -vN0 • (phaseDensity ρ₁ ρ₂ (u s) • v₀ s) +
      (phaseDensity ρ₁ ρ₂ (u s) • Matrix.vecMulVec (v₀ s) (v₀ s)).toEuclideanLin n₀) l (𝓝 0) := by
  have hρl := (continuous_phaseDensity ρ₁ ρ₂).continuousAt.tendsto.comp hu
  simp_rw [show ∀ s : ℝ, (-vN0 • (phaseDensity ρ₁ ρ₂ (u s) • v₀ s) +
      (phaseDensity ρ₁ ρ₂ (u s) • Matrix.vecMulVec (v₀ s) (v₀ s)).toEuclideanLin n₀) =
      (-vN0 * phaseDensity ρ₁ ρ₂ (u s) + phaseDensity ρ₁ ρ₂ (u s) * ⟪v₀ s, n₀⟫_ℝ) • v₀ s
    from fun s ↦ by
      rw [map_smul, LinearMap.smul_apply, vecMulVec_toEuclideanLin, smul_smul, smul_smul, add_smul]]
  have hlim := ((tendsto_const_nhds (x := -vN0)).mul hρl).add
    (hρl.mul (hv.inner (tendsto_const_nhds (x := n₀))))
  have hc : Tendsto (fun s ↦ -vN0 * phaseDensity ρ₁ ρ₂ (u s) +
      phaseDensity ρ₁ ρ₂ (u s) * ⟪v₀ s, n₀⟫_ℝ) l (𝓝 0) := by
    simpa only [Function.comp_def, hvn, show -vN0 * phaseDensity ρ₁ ρ₂ c +
      phaseDensity ρ₁ ρ₂ c * vN0 = 0 by ring] using hlim
  simpa using hc.smul hv

/-- Integrating the `O(ξbar⁻¹)` inner momentum balance over `ℝ` with `innerProfileDec L`
(`u₀ → 1` at `-∞`, `u₀ → 0` at `+∞`), matching limits `v₀ → v₁, v₂` (`⟪v₁, n₀⟫ = ⟪v₂, n₀⟫ = vN0`),
`p₀ → p₁, p₂`, `S → T₁, T₂`, bounded `du₁`, and using
`((3 / 2 : ℝ) * γ * L) * ∫ z, (deriv (innerProfileDec L) z) ^ 2 = γ` yields the exact
Young–Laplace capillary stress jump `(-p₁ + p₂) • n₀ + (T₁ - T₂) = -(γ * κ₀) • n₀`. -/
theorem capillary_stress_jump_of_inner_momentum {d : ℕ} {ρ₁ ρ₂ γ L vN0 κ₀ p₁ p₂ : ℝ}
    (hL : 0 < L) {n₀ v₁ v₂ T₁ T₂ : EuclideanSpace ℝ (Fin d)}
    {v₀ S : ℝ → EuclideanSpace ℝ (Fin d)} {p₀ du₁ : ℝ → ℝ}
    (hv₀_diff : Differentiable ℝ v₀) (hp₀_diff : Differentiable ℝ p₀)
    (hS_diff : Differentiable ℝ S) (hdu₁_diff : Differentiable ℝ du₁)
    (hv_bot : Tendsto v₀ atBot (𝓝 v₁)) (hv_top : Tendsto v₀ atTop (𝓝 v₂))
    (hv₁n : ⟪v₁, n₀⟫_ℝ = vN0) (hv₂n : ⟪v₂, n₀⟫_ℝ = vN0)
    (hp_bot : Tendsto p₀ atBot (𝓝 p₁)) (hp_top : Tendsto p₀ atTop (𝓝 p₂))
    (hS_bot : Tendsto S atBot (𝓝 T₁)) (hS_top : Tendsto S atTop (𝓝 T₂))
    (hdu₁_bdd : ∃ C : ℝ, ∀ z : ℝ, |du₁ z| ≤ C)
    (hmom : ∀ z : ℝ, deriv (fun s ↦
      (-vN0 • (phaseDensity ρ₁ ρ₂ (innerProfileDec L s) • v₀ s) +
        (phaseDensity ρ₁ ρ₂ (innerProfileDec L s) •
          Matrix.vecMulVec (v₀ s) (v₀ s)).toEuclideanLin n₀) +
      p₀ s • n₀ - S s +
      ((3 * γ * L) * deriv (innerProfileDec L) s * du₁ s) • n₀) z +
      (((3 / 2 : ℝ) * γ * L * κ₀) * (deriv (innerProfileDec L) z) ^ 2) • n₀ = 0) :
    (-p₁ + p₂) • n₀ + (T₁ - T₂) = -(γ * κ₀) • n₀ := by
  let u := innerProfileDec L
  let F : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    (-vN0 • (phaseDensity ρ₁ ρ₂ (u s) • v₀ s) +
      (phaseDensity ρ₁ ρ₂ (u s) • Matrix.vecMulVec (v₀ s) (v₀ s)).toEuclideanLin n₀) +
    p₀ s • n₀ - S s + ((3 * γ * L) * deriv u s * du₁ s) • n₀
  have hu_diff : Differentiable ℝ u := fun z ↦ (hasDerivAt_innerProfileDec L z).differentiableAt
  have hdu_diff : Differentiable ℝ (deriv u) := fun z ↦ by
    rw [deriv_innerProfileDec_eq_poly]
    exact (((hu_diff z).mul ((differentiableAt_const (1 : ℝ)).sub (hu_diff z))).const_mul _).neg
  have hF_deriv : ∀ z : ℝ, HasDerivAt F (deriv F z) z := fun z ↦ by
    have hρ :=
      ((hasDerivAt_phaseDensity ρ₁ ρ₂ (u z)).comp z (hu_diff z).hasDerivAt).differentiableAt
    have hconv2 : DifferentiableAt ℝ (fun s ↦
        (phaseDensity ρ₁ ρ₂ (u s) • Matrix.vecMulVec (v₀ s) (v₀ s)).toEuclideanLin n₀) z := by
      rw [show (fun s ↦ (phaseDensity ρ₁ ρ₂ (u s) •
          Matrix.vecMulVec (v₀ s) (v₀ s)).toEuclideanLin n₀) =
          fun s ↦ (phaseDensity ρ₁ ρ₂ (u s) * ⟪v₀ s, n₀⟫_ℝ) • v₀ s from funext fun s ↦ by
            rw [map_smul, LinearMap.smul_apply, vecMulVec_toEuclideanLin, smul_smul]]
      exact (hρ.mul (differentiableAt_inner_right n₀ (hv₀_diff z))).smul (hv₀_diff z)
    exact ((((((hρ.smul (hv₀_diff z)).const_smul (-vN0)).add hconv2).add
      ((hp₀_diff z).smul_const n₀)).sub (hS_diff z)).add
      ((((hdu_diff z).const_mul (3 * γ * L)).mul (hdu₁_diff z)).smul_const n₀)).hasDerivAt
  have hderiv_eq : ∀ z : ℝ, deriv F z = (-((3 / 2 : ℝ) * γ * L * κ₀) * (deriv u z) ^ 2) • n₀ :=
    fun z ↦ by
      have hz := eq_neg_of_add_eq_zero_left (hmom z)
      simpa [F, u, neg_smul, mul_assoc] using hz
  have hF'_int : Integrable (deriv F) := by
    rw [show deriv F = fun z ↦ (-((3 / 2 : ℝ) * γ * L * κ₀) * (deriv u z) ^ 2) • n₀ from
      funext hderiv_eq]
    exact ((integrable_deriv_innerProfileDec_sq hL).const_mul _).smul_const n₀
  obtain ⟨C, hC⟩ := hdu₁_bdd
  have hdu_prod_lim : ∀ (l : Filter ℝ), Tendsto (deriv u) l (𝓝 0) →
      Tendsto (fun s ↦ (3 * γ * L) * deriv u s * du₁ s) l (𝓝 0) := fun l hl ↦ by
    have hb : ∀ s : ℝ, ‖(3 * γ * L) * deriv u s * du₁ s‖ ≤ |3 * γ * L| * (‖deriv u s‖ * C) :=
      fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hC s) (abs_nonneg _)) (abs_nonneg _)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hb
      (by simpa using tendsto_const_nhds.mul ((hl.norm).mul tendsto_const_nhds)))
  have hF_bot : Tendsto F atBot (𝓝 (p₁ • n₀ - T₁)) := by
    have hcb := tendsto_convective_limit_zero (ρ₁ := ρ₁) (ρ₂ := ρ₂)
      (tendsto_innerProfileDec_atBot hL) hv_bot hv₁n
    simpa [F, u] using (((hcb.add (hp_bot.smul_const n₀)).sub hS_bot).add
      ((hdu_prod_lim atBot (tendsto_deriv_innerProfileDec_atBot hL)).smul_const n₀))
  have hF_top : Tendsto F atTop (𝓝 (p₂ • n₀ - T₂)) := by
    have hct := tendsto_convective_limit_zero (ρ₁ := ρ₁) (ρ₂ := ρ₂)
      (tendsto_innerProfileDec_atTop hL) hv_top hv₂n
    simpa [F, u] using (((hct.add (hp_top.smul_const n₀)).sub hS_top).add
      ((hdu_prod_lim atTop (tendsto_deriv_innerProfileDec_atTop hL)).smul_const n₀))
  have hint_ftc := integral_of_hasDerivAt_of_tendsto hF_deriv hF'_int hF_bot hF_top
  have hint_val : ∫ z : ℝ, deriv F z = -(γ * κ₀) • n₀ := by
    rw [show deriv F = fun z ↦ (-((3 / 2 : ℝ) * γ * L * κ₀) * (deriv u z) ^ 2) • n₀ from
      funext hderiv_eq, integral_smul_const, integral_const_mul]
    rw [show (-((3 / 2 : ℝ) * γ * L * κ₀)) * ∫ z : ℝ, (deriv u z) ^ 2 = -(γ * κ₀) by
      calc (-((3 / 2 : ℝ) * γ * L * κ₀)) * ∫ z : ℝ, (deriv u z) ^ 2
          = -((((3 / 2 : ℝ) * γ * L) * ∫ z : ℝ, (deriv (innerProfileDec L) z) ^ 2) * κ₀) := by
              ring
        _ = -(γ * κ₀) := by rw [capillary_prefactor_mul_integral_deriv_sq hL γ]]
  have hdiff : (p₂ • n₀ - T₂) - (p₁ • n₀ - T₁) = (-p₁ + p₂) • n₀ + (T₁ - T₂) := by
    rw [add_smul, neg_smul]; abel
  rw [hint_val, hdiff] at hint_ftc; exact hint_ftc.symm

/-- Bridges the Young–Laplace jump `(-p₁ + p₂) • n₀ + (T₁ - T₂) = -(γ * κ₀) • n₀` for
Newtonian viscous tractions
`T_α = (newtonViscousStress μ_α 0 (gradMatrix v_α x)).toEuclideanLin n₀`
directly to the tensor jump expression of `IsSharpInterfaceFluidInterface` (Eq. 4). -/
theorem stressJump_eq_of_capillary_jump {d : ℕ} {μ₁ μ₂ γ κ₀ p₁ p₂ : ℝ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x n₀ : EuclideanSpace ℝ (Fin d)}
    (hjump : (-p₁ + p₂) • n₀ +
      ((newtonViscousStress μ₁ 0 (gradMatrix v₁ x)).toEuclideanLin n₀ -
        (newtonViscousStress μ₂ 0 (gradMatrix v₂ x)).toEuclideanLin n₀) =
      -(γ * κ₀) • n₀) :
    ((-p₁ • (1 : Matrix (Fin d) (Fin d) ℝ) +
        newtonViscousStress μ₁ 0 (gradMatrix v₁ x)) -
      (-p₂ • (1 : Matrix (Fin d) (Fin d) ℝ) +
        newtonViscousStress μ₂ 0 (gradMatrix v₂ x))
    ).toEuclideanLin n₀ = -(γ * κ₀) • n₀ := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin n₀ = n₀ := by
    ext i; change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ n₀.ofLp) i = n₀ i; simp
  have hlin : ((-p₁ • (1 : Matrix (Fin d) (Fin d) ℝ) +
        newtonViscousStress μ₁ 0 (gradMatrix v₁ x)) -
      (-p₂ • (1 : Matrix (Fin d) (Fin d) ℝ) +
        newtonViscousStress μ₂ 0 (gradMatrix v₂ x))).toEuclideanLin n₀ =
      (-p₁ + p₂) • n₀ +
        ((newtonViscousStress μ₁ 0 (gradMatrix v₁ x)).toEuclideanLin n₀ -
          (newtonViscousStress μ₂ 0
            (gradMatrix v₂ x)).toEuclideanLin n₀) := by
    simp only [map_sub, map_add, map_neg, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.smul_apply, h1, add_smul, neg_smul]; abel
  rw [hlin, hjump]

/-- Concrete 2D intended-domain non-vacuity witness for `capillary_stress_jump_of_inner_momentum`
and `stressJump_eq_of_capillary_jump`: with `L = 1`, `γ = 1`, `κ₀ = 1`, `v₀ = 0`, `S = 0`,
`du₁ = 0`, and `p₀(z) = 1 - (3 / 2) * F_sq(z)`, all inner momentum hypotheses hold and yield the
exact Young–Laplace jump `(-2 + 1) • n₀ = -1 • n₀`. -/
theorem innerCapillaryJump_witness :
    let n₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (-2 + (1 : ℝ)) • n₀ +
      ((newtonViscousStress 2 0
          (gradMatrix (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) 0)).toEuclideanLin n₀ -
        (newtonViscousStress 1 0
          (gradMatrix (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) 0)).toEuclideanLin n₀) =
      -(1 * 1 : ℝ) • n₀ := by
  let n₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let Fsq : ℝ → ℝ := fun z ↦
    -(4 / 1) * (innerProfileDec 1 z ^ 2 / 2 - innerProfileDec 1 z ^ 3 / 3)
  let p₀ : ℝ → ℝ := fun z ↦ 1 - (3 / 2 : ℝ) * Fsq z
  have hp₀_deriv : ∀ z : ℝ, HasDerivAt p₀ (-(3 / 2 : ℝ) * (deriv (innerProfileDec 1) z) ^ 2) z :=
    fun z ↦ (((hasDerivAt_innerProfileDec_sq_antideriv 1 z).const_mul (3 / 2 : ℝ)).const_sub
      1).congr_deriv (by ring)
  have hp_bot : Tendsto p₀ atBot (𝓝 2) := by
    have hFbot : Tendsto Fsq atBot (𝓝 (-(2 / 3 : ℝ))) := by
      simpa only [Fsq, mul_one] using tendsto_innerProfileDec_sq_antideriv_atBot (L := 1) one_pos
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (3 / 2 : ℝ))).mul hFbot) using 2; norm_num
  have hp_top : Tendsto p₀ atTop (𝓝 1) := by
    have hFtop : Tendsto Fsq atTop (𝓝 0) := by
      simpa only [Fsq] using tendsto_innerProfileDec_sq_antideriv_atTop (L := 1) one_pos
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (3 / 2 : ℝ))).mul hFtop) using 2; norm_num
  have hmom : ∀ z : ℝ, deriv (fun s ↦
      (-(0 : ℝ) • (phaseDensity 10 1 (innerProfileDec 1 s) • (0 : EuclideanSpace ℝ (Fin 2))) +
        (phaseDensity 10 1 (innerProfileDec 1 s) • Matrix.vecMulVec
          (0 : EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2))).toEuclideanLin n₀) +
      p₀ s • n₀ - 0 +
      ((3 * 1 * 1) * deriv (innerProfileDec 1) s * (0 : ℝ)) • n₀) z +
      (((3 / 2 : ℝ) * 1 * 1 * 1) * (deriv (innerProfileDec 1) z) ^ 2) • n₀ = 0 := fun z ↦ by
    have hfun : (fun s ↦
        (-(0 : ℝ) • (phaseDensity 10 1 (innerProfileDec 1 s) • (0 : EuclideanSpace ℝ (Fin 2))) +
          (phaseDensity 10 1 (innerProfileDec 1 s) • Matrix.vecMulVec
            (0 : EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2))).toEuclideanLin n₀) +
        p₀ s • n₀ - 0 +
        ((3 * 1 * 1) * deriv (innerProfileDec 1) s * (0 : ℝ)) • n₀) = fun s ↦ p₀ s • n₀ := by
      funext s; simp
    rw [hfun, ((hp₀_deriv z).smul_const n₀).deriv]; simp [neg_smul]
  have hjump := capillary_stress_jump_of_inner_momentum (L := 1) one_pos
    (v₀ := fun _ ↦ 0) (S := fun _ ↦ 0) (p₀ := p₀) (du₁ := fun _ ↦ 0) (n₀ := n₀)
    (v₁ := 0) (v₂ := 0) (T₁ := 0) (T₂ := 0) (ρ₁ := 10) (ρ₂ := 1) (γ := 1) (vN0 := 0)
    (κ₀ := 1) (p₁ := 2) (p₂ := 1)
    (differentiable_const (c := (0 : EuclideanSpace ℝ (Fin 2))))
    (fun z ↦ (hp₀_deriv z).differentiableAt)
    (differentiable_const (c := (0 : EuclideanSpace ℝ (Fin 2))))
    (differentiable_const (c := (0 : ℝ)))
    tendsto_const_nhds tendsto_const_nhds (by simp) (by simp) hp_bot hp_top
    tendsto_const_nhds tendsto_const_nhds ⟨0, fun _ ↦ by norm_num⟩ hmom
  have hvisc : ∀ (μ : ℝ),
      (newtonViscousStress μ 0
        (gradMatrix (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) 0)
      ).toEuclideanLin n₀ = 0 := fun μ ↦ by
    have hm : newtonViscousStress μ 0
        (gradMatrix (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) 0) = 0 := by
      ext i j
      rw [newtonViscousStress_gradMatrix_apply]
      simp [symmGrad_apply, partialDeriv_const, TauCeti.PDE.spatialDiv_const]
    rw [hm]; simp
  dsimp only; rw [hvisc 2, hvisc 1]
  simpa only [n₀, sub_self, add_zero] using hjump

end InnerMatchingAndJumps

end Papers.arxiv_2306_17644
