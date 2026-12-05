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

public import Papers.arxiv_2306_17644.Defs

/-!
# Pore-Scale Sharp-Interface and Diffuse-Interface Two-Phase Flow Models

Formalization of the pore-scale mathematical models on `EuclideanSpace ℝ (Fin d)` from Section 2 of
Mathis Kelm, Carina Bringedal, and Bernd Flemisch, "Upscaling and Effective Behavior for Two-Phase
Porous-Medium Flow using a Diffuse Interface Model" (`arXiv:2306.17644`, 2023-06-30 preprint):

1. The sharp-interface two-phase incompressible Navier–Stokes system with Navier-slip solid
   boundary conditions and capillary stress-jump interface transmission conditions;
2. The diffuse-interface (phase-field) quasi-incompressible Navier–Stokes–Allen–Cahn system with
   linearly interpolated density/viscosity, Korteweg capillary stress, Navier-slip velocity boundary
   conditions, and equilibrium contact-angle Neumann conditions;
3. Structural equivalences (`isSharpInterfaceBulkSol_iff_stressConvection`,
   `isContactAngleBC_pi_div_two_iff`, `isNavierSlipBC_zero_iff`,
   `isDiffuseMassEq_and_eq_const_bulk`) and non-vacuity / discrepancy witnesses.

## Main declarations

- **Sharp-interface model**: `IsNavierSlipBC`, `eq_zero_of_isNavierSlipBC_zero`,
  `IsSharpInterfaceBulkSol`, `isSharpInterfaceBulkSol_iff_stressConvection`,
  `literalScalarPressureMomResidual`, `literalScalarPressureMomResidual_counterexample`,
  `IsSharpInterfaceFluidInterface`, `IsSharpInterfaceSol`, `capillaryJumpSharpSol`.
- **Diffuse-interface model**: `IsDiffuseMassEq`, `IsDiffuseMomentumEq`,
  `IsAdvectiveAllenCahnEq`, `IsContactAngleBC`, `IsDiffuseInterfaceSol`,
  `isContactAngleBC_pi_div_two_iff`, `isNavierSlipBC_zero_iff`,
  `isDiffuseMassEq_and_eq_const_bulk`, `isDiffuseInterfaceSol_const_one_iff`,
  `isDiffuseInterfaceSol_const_zero_iff`.
- **2D hydrostatic witness**: `hydrostaticFluidProperties`, `hydrostaticPressure`,
  `hydrostaticDiffuseSol`.

## Source correspondence

- `preprint_kelm_20230630.tex` (`arXiv:2306.17644`, 2023-06-30):
  - `\label{sec:si_model}`, `\label{eq:si_interface_jump}`: `IsNavierSlipBC`,
    `IsSharpInterfaceBulkSol`, `isSharpInterfaceBulkSol_iff_stressConvection`,
    `literalScalarPressureMomResidual`, `IsSharpInterfaceFluidInterface`, `IsSharpInterfaceSol`.
  - `\label{sec:pf_model}`, `\label{eq:diff_bc_contact_angle}`:
    `IsDiffuseMassEq`, `IsDiffuseMomentumEq`, `IsAdvectiveAllenCahnEq`, `IsContactAngleBC`,
    `IsDiffuseInterfaceSol`, `isContactAngleBC_pi_div_two_iff`, `isNavierSlipBC_zero_iff`,
    `isDiffuseMassEq_and_eq_const_bulk`.

## Formalization Notes

1. In `\label{eq:si_momentum}` (`preprint_kelm_20230630.tex`,
   line 269 of `arXiv:2306.17644`, 2023-06-30 preprint), the pressure term prints `-p_\alpha`
   instead of `-\nabla p_\alpha` (compare `-\nabla p` in `\label{eq:diff_momentum}`). Formalized
   with `-spatialGrad (p t) x` in `IsSharpInterfaceBulkSol`, with the literal
   `-p_\alpha` residual (`literalScalarPressureMomResidual`) refuted by a constant-pressure
   hydrostatic state in `literalScalarPressureMomResidual_counterexample`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_17644

open InnerProductSpace Laplacian Set
open PaperLib.Analysis.PDE
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

private lemma divOuterProd_zero_fun {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    divOuterProd (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) (fun _ ↦ 0) x = 0 :=
  divOuterProd_zero_left 0 x

private lemma laplacian_zero_fun {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) x = 0 :=
  congrFun (laplacian_const (c := (0 : EuclideanSpace ℝ (Fin d)))) x

/-! ### 1. Sharp-Interface Two-Phase Flow Model -/
section SharpInterfaceModel
variable {d : ℕ}

/-- Navier-slip boundary condition `v(x) = -λ ∂_n v_t(x)` on a boundary `Γ` with normal field `n`
and slip length `slip`, guarded by Fréchet differentiability of `v` at `x ∈ Γ`. -/
def IsNavierSlipBC (slip : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x ∈ Γ, DifferentiableAt ℝ v x ∧ v x = -(slip • tangentialNormalDeriv v (n x) x)
theorem isNavierSlipBC_def (slip : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsNavierSlipBC slip Γ n v =
      (∀ x ∈ Γ, DifferentiableAt ℝ v x ∧ v x = -(slip • tangentialNormalDeriv v (n x) x)) := rfl
@[simp, grind =]
theorem isNavierSlipBC_iff {slip : ℝ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {n v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsNavierSlipBC slip Γ n v ↔
      ∀ x ∈ Γ, DifferentiableAt ℝ v x ∧ v x = -(slip • tangentialNormalDeriv v (n x) x) := Iff.rfl

/-- At zero slip length, the Navier-slip boundary condition reduces to homogeneous Dirichlet
conditions (`DifferentiableAt ℝ v x ∧ v x = 0`). -/
theorem isNavierSlipBC_zero_iff {slip : ℝ} (hslip : slip = 0)
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {n v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsNavierSlipBC slip Γ n v ↔ ∀ x ∈ Γ, DifferentiableAt ℝ v x ∧ v x = 0 := by simp [hslip]

/-- A vector field satisfying the Navier-slip boundary condition with zero slip length vanishes
identically on `Γ`. -/
theorem eq_zero_of_isNavierSlipBC_zero {slip : ℝ} (hslip : slip = 0)
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {n v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hbc : IsNavierSlipBC slip Γ n v) : ∀ x ∈ Γ, v x = 0 :=
  fun x hx ↦ ((isNavierSlipBC_zero_iff hslip).mp hbc x hx).2

/-- Sharp-interface bulk incompressible Navier–Stokes equations on evolving subdomains `Ω t` for
`t ∈ I`, with repaired pressure gradient `-spatialGrad (p t) x`. -/
def IsSharpInterfaceBulkSol (ρ μ : ℝ) (g : EuclideanSpace ℝ (Fin d)) (I : Set ℝ)
    (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d)))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω t,
    ContDiffAt ℝ 2 (v t) x ∧ DifferentiableAt ℝ (p t) x ∧
    DifferentiableAt ℝ (fun s ↦ v s x) t ∧ spatialDiv (v t) x = 0 ∧
    ρ • deriv (fun s ↦ v s x) t + ρ • divOuterProd (v t) (v t) x =
      -spatialGrad (p t) x + μ • Δ (v t) x + ρ • g
theorem isSharpInterfaceBulkSol_def (ρ μ : ℝ) (g : EuclideanSpace ℝ (Fin d)) (I : Set ℝ)
    (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d)))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSharpInterfaceBulkSol ρ μ g I Ω v p = (∀ t ∈ I, ∀ x ∈ Ω t,
      ContDiffAt ℝ 2 (v t) x ∧ DifferentiableAt ℝ (p t) x ∧
      DifferentiableAt ℝ (fun s ↦ v s x) t ∧ spatialDiv (v t) x = 0 ∧
      ρ • deriv (fun s ↦ v s x) t + ρ • divOuterProd (v t) (v t) x =
        -spatialGrad (p t) x + μ • Δ (v t) x + ρ • g) := rfl
@[simp, grind =]
theorem isSharpInterfaceBulkSol_iff {ρ μ : ℝ} {g : EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSharpInterfaceBulkSol ρ μ g I Ω v p ↔ ∀ t ∈ I, ∀ x ∈ Ω t,
      ContDiffAt ℝ 2 (v t) x ∧ DifferentiableAt ℝ (p t) x ∧
      DifferentiableAt ℝ (fun s ↦ v s x) t ∧ spatialDiv (v t) x = 0 ∧
      ρ • deriv (fun s ↦ v s x) t + ρ • divOuterProd (v t) (v t) x =
        -spatialGrad (p t) x + μ • Δ (v t) x + ρ • g := Iff.rfl

private lemma sharpInterfaceBulkSol_zero_const (ρ μ c : ℝ) (I : Set ℝ)
    (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))) :
    IsSharpInterfaceBulkSol ρ μ (0 : EuclideanSpace ℝ (Fin d)) I Ω (fun _ _ ↦ 0) (fun _ _ ↦ c) :=
  fun _ _ x _ ↦ ⟨contDiffAt_const, differentiableAt_const c, differentiableAt_const 0,
    TauCeti.PDE.spatialDiv_zero x, by
      rw [deriv_const, smul_zero, divOuterProd_zero_fun, smul_zero, add_zero,
        TauCeti.PDE.spatialGrad_const, laplacian_zero_fun]; simp⟩

private lemma divMatrix_newtonViscousStress_eq_smul_laplacian (μ : ℝ)
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hw : ContDiffAt ℝ 2 w x) (hdiv : spatialDiv w =ᶠ[𝓝 x] 0) :
    divMatrix
        (fun y ↦ newtonViscousStress μ 0 (gradMatrix w y)) x =
      μ • Δ w x := by
  have hgrad_div : spatialGrad (spatialDiv w) x = 0 := by
    rw [TauCeti.PDE.spatialGrad_congr_nhds hdiv]; exact TauCeti.PDE.spatialGrad_const 0 x
  rw [divMatrix_newtonViscousStress_const μ hw, hgrad_div, smul_zero, add_zero]

/-- On open bulk domains `Ω t`, the conservative divergence-Laplacian Navier–Stokes form
`IsSharpInterfaceBulkSol` is equivalent to the stress-divergence / directional-convection form. -/
theorem isSharpInterfaceBulkSol_iff_stressConvection {ρ μ : ℝ}
    {g : EuclideanSpace ℝ (Fin d)} {I : Set ℝ} {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : ∀ t ∈ I, IsOpen (Ω t))
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSharpInterfaceBulkSol ρ μ g I Ω v p ↔
      ∀ t ∈ I, ∀ x ∈ Ω t,
        ContDiffAt ℝ 2 (v t) x ∧ DifferentiableAt ℝ (p t) x ∧
        DifferentiableAt ℝ (fun s ↦ v s x) t ∧ spatialDiv (v t) x = 0 ∧
        ρ • deriv (fun s ↦ v s x) t + ρ • TauCeti.PDE.directionalConvection (v t) (v t) x =
          -spatialGrad (p t) x +
            divMatrix
              (fun y ↦ newtonViscousStress μ 0 (gradMatrix (v t) y)) x +
            ρ • g := by
  have hstep : ∀ t ∈ I, (∀ x ∈ Ω t, spatialDiv (v t) x = 0) → ∀ x ∈ Ω t,
      ContDiffAt ℝ 2 (v t) x →
      divOuterProd (v t) (v t) x = TauCeti.PDE.directionalConvection (v t) (v t) x ∧
      divMatrix
          (fun y ↦ newtonViscousStress μ 0 (gradMatrix (v t) y)) x =
        μ • Δ (v t) x :=
    fun t ht hdiv x hx hv ↦
      ⟨divOuterProd_eq_directionalConvection (hv.differentiableAt (by norm_num))
         (hv.differentiableAt (by norm_num)) (hdiv x hx),
       divMatrix_newtonViscousStress_eq_smul_laplacian μ hv
         (Filter.eventually_of_mem ((hΩ t ht).mem_nhds hx) hdiv)⟩
  constructor
  · intro h t ht x hx
    obtain ⟨hv, hp, hvt, hdiv, hmom⟩ := h t ht x hx
    obtain ⟨h1, h2⟩ := hstep t ht (fun y hy ↦ (h t ht y hy).2.2.2.1) x hx hv
    refine ⟨hv, hp, hvt, hdiv, ?_⟩
    rw [← h1, h2]; exact hmom
  · intro h t ht x hx
    obtain ⟨hv, hp, hvt, hdiv, hmom⟩ := h t ht x hx
    obtain ⟨h1, h2⟩ := hstep t ht (fun y hy ↦ (h t ht y hy).2.2.2.1) x hx hv
    refine ⟨hv, hp, hvt, hdiv, ?_⟩
    rw [h1, ← h2]; exact hmom

/-- Residual of the literal printed sharp-interface momentum equation when `-p_\alpha` is placed
along `e₀` without the spatial gradient `∇`. -/
def literalScalarPressureMomResidual [NeZero d] (ρ μ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (ρ • deriv (fun s ↦ v s x) t + ρ • divOuterProd (v t) (v t) x) -
    ((-p t x) • EuclideanSpace.single (0 : Fin d) (1 : ℝ) + μ • Δ (v t) x + ρ • g)
theorem literalScalarPressureMomResidual_def [NeZero d] (ρ μ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    literalScalarPressureMomResidual ρ μ g v p t x =
      (ρ • deriv (fun s ↦ v s x) t + ρ • divOuterProd (v t) (v t) x) -
        ((-p t x) • EuclideanSpace.single (0 : Fin d) (1 : ℝ) + μ • Δ (v t) x + ρ • g) := rfl
@[simp, grind =]
theorem literalScalarPressureMomResidual_apply [NeZero d] (ρ μ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    literalScalarPressureMomResidual ρ μ g v p t x =
      (ρ • deriv (fun s ↦ v s x) t + ρ • divOuterProd (v t) (v t) x) -
        ((-p t x) • EuclideanSpace.single (0 : Fin d) (1 : ℝ) + μ • Δ (v t) x + ρ • g) := rfl

/-- Constant-pressure hydrostatic counterexample: `v = 0`, `p = 1`, `g = 0`, `ρ = 1`, `μ = 1`
satisfies the repaired sharp-interface bulk equations `IsSharpInterfaceBulkSol` everywhere while
having nonzero residual (`1 ≠ 0` in coordinate `0`) for the literal `-p_\alpha` form. -/
theorem literalScalarPressureMomResidual_counterexample [NeZero d]
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsSharpInterfaceBulkSol 1 1 (0 : EuclideanSpace ℝ (Fin d)) Set.univ (fun _ ↦ Set.univ)
      (fun _ _ ↦ 0) (fun _ _ ↦ 1) ∧
    literalScalarPressureMomResidual 1 1 (0 : EuclideanSpace ℝ (Fin d))
      (fun _ _ ↦ 0) (fun _ _ ↦ 1) t x 0 = 1 ∧
    literalScalarPressureMomResidual 1 1 (0 : EuclideanSpace ℝ (Fin d))
      (fun _ _ ↦ 0) (fun _ _ ↦ 1) t x ≠ 0 := by
  have hres : literalScalarPressureMomResidual 1 1 (0 : EuclideanSpace ℝ (Fin d))
      (fun _ _ ↦ 0) (fun _ _ ↦ 1) t x = EuclideanSpace.single (0 : Fin d) (1 : ℝ) := by
    rw [literalScalarPressureMomResidual_def, deriv_const, smul_zero, divOuterProd_zero_fun,
      smul_zero, add_zero, laplacian_zero_fun]
    simp
  refine ⟨sharpInterfaceBulkSol_zero_const 1 1 1 _ _, by rw [hres]; simp, fun hzero ↦ ?_⟩
  have hcoord : literalScalarPressureMomResidual 1 1 (0 : EuclideanSpace ℝ (Fin d))
      (fun _ _ ↦ 0) (fun _ _ ↦ 1) t x 0 = 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w 0) hzero
  rw [hres] at hcoord; simp at hcoord

/-- Fluid–fluid interface velocity-continuity and capillary stress-jump condition across
`Γf t` with normal `nΓ t`, normal velocity `VΓ t`, curvature `HΓ t`, and surface tension `γ`. -/
def IsSharpInterfaceFluidInterface (μ₁ μ₂ γ : ℝ)
    (Γf : ℝ → Set (EuclideanSpace ℝ (Fin d)))
    (nΓ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VΓ HΓ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ t, ∀ x ∈ Γf t,
    DifferentiableAt ℝ (v₁ t) x ∧ DifferentiableAt ℝ (v₂ t) x ∧
    v₁ t x = VΓ t x • nΓ t x ∧ v₂ t x = VΓ t x • nΓ t x ∧
    ((-p₁ t x • (1 : Matrix (Fin d) (Fin d) ℝ) +
        newtonViscousStress μ₁ 0 (gradMatrix (v₁ t) x)) -
      (-p₂ t x • (1 : Matrix (Fin d) (Fin d) ℝ) +
        newtonViscousStress μ₂ 0 (gradMatrix (v₂ t) x))
    ).toEuclideanLin (nΓ t x) = -(γ * HΓ t x) • nΓ t x
theorem isSharpInterfaceFluidInterface_def (μ₁ μ₂ γ : ℝ)
    (Γf : ℝ → Set (EuclideanSpace ℝ (Fin d)))
    (nΓ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VΓ HΓ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSharpInterfaceFluidInterface μ₁ μ₂ γ Γf nΓ VΓ HΓ v₁ v₂ p₁ p₂ = (∀ t, ∀ x ∈ Γf t,
      DifferentiableAt ℝ (v₁ t) x ∧ DifferentiableAt ℝ (v₂ t) x ∧
      v₁ t x = VΓ t x • nΓ t x ∧ v₂ t x = VΓ t x • nΓ t x ∧
      ((-p₁ t x • (1 : Matrix (Fin d) (Fin d) ℝ) +
          newtonViscousStress μ₁ 0 (gradMatrix (v₁ t) x)) -
        (-p₂ t x • (1 : Matrix (Fin d) (Fin d) ℝ) +
          newtonViscousStress μ₂ 0 (gradMatrix (v₂ t) x))
      ).toEuclideanLin (nΓ t x) = -(γ * HΓ t x) • nΓ t x) := rfl
@[simp, grind =]
theorem isSharpInterfaceFluidInterface_iff {μ₁ μ₂ γ : ℝ}
    {Γf : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    {nΓ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {VΓ HΓ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSharpInterfaceFluidInterface μ₁ μ₂ γ Γf nΓ VΓ HΓ v₁ v₂ p₁ p₂ ↔ ∀ t, ∀ x ∈ Γf t,
      DifferentiableAt ℝ (v₁ t) x ∧ DifferentiableAt ℝ (v₂ t) x ∧
      v₁ t x = VΓ t x • nΓ t x ∧ v₂ t x = VΓ t x • nΓ t x ∧
      ((-p₁ t x • (1 : Matrix (Fin d) (Fin d) ℝ) +
          newtonViscousStress μ₁ 0 (gradMatrix (v₁ t) x)) -
        (-p₂ t x • (1 : Matrix (Fin d) (Fin d) ℝ) +
          newtonViscousStress μ₂ 0 (gradMatrix (v₂ t) x))
      ).toEuclideanLin (nΓ t x) = -(γ * HΓ t x) • nΓ t x := Iff.rfl

/-- Coupled sharp-interface two-phase Navier–Stokes system on `t ∈ I`, combining bulk
incompressible Navier–Stokes on `Ω₁ t, Ω₂ t`, Navier-slip boundary conditions on `Γ₁ t, Γ₂ t`,
and velocity continuity plus capillary stress jump on `Γf t`. -/
def IsSharpInterfaceSol (ρ₁ ρ₂ μ₁ μ₂ γ slip : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (I : Set ℝ) (Ω₁ Ω₂ Γ₁ Γ₂ Γf : ℝ → Set (EuclideanSpace ℝ (Fin d)))
    (nSolid : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (nΓ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VΓ HΓ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsSharpInterfaceBulkSol ρ₁ μ₁ g I Ω₁ v₁ p₁ ∧
  IsSharpInterfaceBulkSol ρ₂ μ₂ g I Ω₂ v₂ p₂ ∧
  (∀ t ∈ I, IsNavierSlipBC slip (Γ₁ t) nSolid (v₁ t)) ∧
  (∀ t ∈ I, IsNavierSlipBC slip (Γ₂ t) nSolid (v₂ t)) ∧
  IsSharpInterfaceFluidInterface μ₁ μ₂ γ (fun t ↦ {x | t ∈ I ∧ x ∈ Γf t})
    nΓ VΓ HΓ v₁ v₂ p₁ p₂
theorem isSharpInterfaceSol_def (ρ₁ ρ₂ μ₁ μ₂ γ slip : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (I : Set ℝ) (Ω₁ Ω₂ Γ₁ Γ₂ Γf : ℝ → Set (EuclideanSpace ℝ (Fin d)))
    (nSolid : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (nΓ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VΓ HΓ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSharpInterfaceSol ρ₁ ρ₂ μ₁ μ₂ γ slip g I Ω₁ Ω₂ Γ₁ Γ₂ Γf nSolid nΓ VΓ HΓ v₁ v₂ p₁ p₂ =
      (IsSharpInterfaceBulkSol ρ₁ μ₁ g I Ω₁ v₁ p₁ ∧ IsSharpInterfaceBulkSol ρ₂ μ₂ g I Ω₂ v₂ p₂ ∧
       (∀ t ∈ I, IsNavierSlipBC slip (Γ₁ t) nSolid (v₁ t)) ∧
       (∀ t ∈ I, IsNavierSlipBC slip (Γ₂ t) nSolid (v₂ t)) ∧
       IsSharpInterfaceFluidInterface μ₁ μ₂ γ (fun t ↦ {x | t ∈ I ∧ x ∈ Γf t})
         nΓ VΓ HΓ v₁ v₂ p₁ p₂) := rfl
@[simp, grind =]
theorem isSharpInterfaceSol_iff {ρ₁ ρ₂ μ₁ μ₂ γ slip : ℝ} {g : EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {Ω₁ Ω₂ Γ₁ Γ₂ Γf : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    {nSolid : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {nΓ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {VΓ HΓ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSharpInterfaceSol ρ₁ ρ₂ μ₁ μ₂ γ slip g I Ω₁ Ω₂ Γ₁ Γ₂ Γf nSolid nΓ VΓ HΓ v₁ v₂ p₁ p₂ ↔
      IsSharpInterfaceBulkSol ρ₁ μ₁ g I Ω₁ v₁ p₁ ∧ IsSharpInterfaceBulkSol ρ₂ μ₂ g I Ω₂ v₂ p₂ ∧
      (∀ t ∈ I, IsNavierSlipBC slip (Γ₁ t) nSolid (v₁ t)) ∧
      (∀ t ∈ I, IsNavierSlipBC slip (Γ₂ t) nSolid (v₂ t)) ∧
      IsSharpInterfaceFluidInterface μ₁ μ₂ γ (fun t ↦ {x | t ∈ I ∧ x ∈ Γf t})
        nΓ VΓ HΓ v₁ v₂ p₁ p₂ := Iff.rfl

/-- Static sharp-interface non-vacuity witness in `d = 2` with nontrivial capillary pressure jump
`p₁ - p₂ = γ * HΓ = 1` across a curved interface (`γ = 1`, `HΓ = 1`, `v₁ = v₂ = 0`). -/
theorem capillaryJumpSharpSol :
    IsSharpInterfaceSol 10 1 2 1 1 0 (0 : EuclideanSpace ℝ (Fin 2)) Set.univ
      (fun _ ↦ {x | ‖x‖ < 1 / 2}) (fun _ ↦ {x | 1 / 2 < ‖x‖}) (fun _ ↦ ∅) (fun _ ↦ ∅)
      (fun _ ↦ {x | ‖x‖ = 1 / 2}) 0 (fun _ x ↦ (2 : ℝ) • x) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 0) := by
  have hvisc0 : ∀ (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      newtonViscousStress μ 0 (gradMatrix (fun _ ↦ 0) x) = 0 :=
    fun μ x ↦ by
      ext i j
      simp [gradMatrix_apply, TauCeti.PDE.spatialDiv_const]
  refine ⟨sharpInterfaceBulkSol_zero_const 10 2 1 _ _,
    sharpInterfaceBulkSol_zero_const 1 1 0 _ _, fun _ _ x hx ↦ False.elim hx,
    fun _ _ x hx ↦ False.elim hx, fun t x _ ↦
      ⟨differentiableAt_const 0, differentiableAt_const 0, by simp, by simp, by simp [hvisc0]⟩⟩

end SharpInterfaceModel

/-! ### 2. Diffuse-Interface Phase-Field Model -/

section DiffuseInterfaceModel

variable {d : ℕ}

/-- Conservative diffuse-interface mass balance `∂_t ρ(u) + div (ρ(u) v) = 0` on `I × Ω`. -/
def IsDiffuseMassEq (P : FluidProperties d) (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ phaseDensity P.ρ₁ P.ρ₂ (u s x)) t ∧
    DifferentiableAt ℝ (fun y ↦ phaseDensity P.ρ₁ P.ρ₂ (u t y) • v t y) x ∧
    deriv (fun s ↦ phaseDensity P.ρ₁ P.ρ₂ (u s x)) t +
      spatialDiv (fun y ↦ phaseDensity P.ρ₁ P.ρ₂ (u t y) • v t y) x = 0
theorem isDiffuseMassEq_def (P : FluidProperties d) (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsDiffuseMassEq P I Ω u v = (∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ phaseDensity P.ρ₁ P.ρ₂ (u s x)) t ∧
      DifferentiableAt ℝ (fun y ↦ phaseDensity P.ρ₁ P.ρ₂ (u t y) • v t y) x ∧
      deriv (fun s ↦ phaseDensity P.ρ₁ P.ρ₂ (u s x)) t +
        spatialDiv (fun y ↦ phaseDensity P.ρ₁ P.ρ₂ (u t y) • v t y) x = 0) := rfl
@[simp, grind =]
theorem isDiffuseMassEq_iff {P : FluidProperties d} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsDiffuseMassEq P I Ω u v ↔ ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ phaseDensity P.ρ₁ P.ρ₂ (u s x)) t ∧
      DifferentiableAt ℝ (fun y ↦ phaseDensity P.ρ₁ P.ρ₂ (u t y) • v t y) x ∧
      deriv (fun s ↦ phaseDensity P.ρ₁ P.ρ₂ (u s x)) t +
        spatialDiv (fun y ↦ phaseDensity P.ρ₁ P.ρ₂ (u t y) • v t y) x = 0 := Iff.rfl

/-- Conservative diffuse-interface quasi-incompressible momentum balance with Korteweg capillary
stress `- (3 / 2) ξ γ div (∇u ⊗ ∇u)` on `I × Ω`. -/
def IsDiffuseMomentumEq (P : FluidProperties d) (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    ContDiffAt ℝ 2 (u t) x ∧ ContDiffAt ℝ 2 (v t) x ∧ DifferentiableAt ℝ (p t) x ∧
    DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (fun s ↦ v s x) t ∧
    deriv (fun s ↦ phaseDensity P.ρ₁ P.ρ₂ (u s x) • v s x) t +
      divOuterProd (fun y ↦ phaseDensity P.ρ₁ P.ρ₂ (u t y) • v t y) (v t) x =
      -spatialGrad (p t) x +
        divMatrix (fun y ↦ newtonViscousStress
          (phaseViscosity P.μ₁ P.μ₂ (u t y)) 0 (gradMatrix (v t) y)) x +
        phaseDensity P.ρ₁ P.ρ₂ (u t x) • P.g -
        ((3 / 2 : ℝ) * P.ξ * P.γ) • divMatrix (capillaryTensor (u t)) x
theorem isDiffuseMomentumEq_def (P : FluidProperties d) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDiffuseMomentumEq P I Ω u v p = (∀ t ∈ I, ∀ x ∈ Ω,
      ContDiffAt ℝ 2 (u t) x ∧ ContDiffAt ℝ 2 (v t) x ∧ DifferentiableAt ℝ (p t) x ∧
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (fun s ↦ v s x) t ∧
      deriv (fun s ↦ phaseDensity P.ρ₁ P.ρ₂ (u s x) • v s x) t +
        divOuterProd (fun y ↦ phaseDensity P.ρ₁ P.ρ₂ (u t y) • v t y) (v t) x =
        -spatialGrad (p t) x +
          divMatrix (fun y ↦ newtonViscousStress
            (phaseViscosity P.μ₁ P.μ₂ (u t y)) 0 (gradMatrix (v t) y)) x +
          phaseDensity P.ρ₁ P.ρ₂ (u t x) • P.g -
          ((3 / 2 : ℝ) * P.ξ * P.γ) • divMatrix (capillaryTensor (u t)) x) := rfl
@[simp, grind =]
theorem isDiffuseMomentumEq_iff {P : FluidProperties d} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsDiffuseMomentumEq P I Ω u v p ↔ ∀ t ∈ I, ∀ x ∈ Ω,
      ContDiffAt ℝ 2 (u t) x ∧ ContDiffAt ℝ 2 (v t) x ∧ DifferentiableAt ℝ (p t) x ∧
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (fun s ↦ v s x) t ∧
      deriv (fun s ↦ phaseDensity P.ρ₁ P.ρ₂ (u s x) • v s x) t +
        divOuterProd (fun y ↦ phaseDensity P.ρ₁ P.ρ₂ (u t y) • v t y) (v t) x =
        -spatialGrad (p t) x +
          divMatrix (fun y ↦ newtonViscousStress
            (phaseViscosity P.μ₁ P.μ₂ (u t y)) 0 (gradMatrix (v t) y)) x +
          phaseDensity P.ρ₁ P.ρ₂ (u t x) • P.g -
          ((3 / 2 : ℝ) * P.ξ * P.γ) • divMatrix (capillaryTensor (u t)) x := Iff.rfl

/-- Advective Allen–Cahn phase-field equation `∂_t u + div (u v) = σ ξ (Δ u - ξ⁻² P'(u))` on
`I × Ω`. -/
def IsAdvectiveAllenCahnEq (P : FluidProperties d) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    ContDiffAt ℝ 2 (u t) x ∧ DifferentiableAt ℝ (v t) x ∧ DifferentiableAt ℝ (fun s ↦ u s x) t ∧
    deriv (fun s ↦ u s x) t + spatialDiv (fun y ↦ u t y • v t y) x =
      (P.σ * P.ξ) * (Δ (u t) x - P.ξ ^ (-2 : ℤ) * doubleWellDeriv (u t x))
theorem isAdvectiveAllenCahnEq_def (P : FluidProperties d) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsAdvectiveAllenCahnEq P I Ω u v = (∀ t ∈ I, ∀ x ∈ Ω,
      ContDiffAt ℝ 2 (u t) x ∧ DifferentiableAt ℝ (v t) x ∧
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧
      deriv (fun s ↦ u s x) t + spatialDiv (fun y ↦ u t y • v t y) x =
        (P.σ * P.ξ) * (Δ (u t) x - P.ξ ^ (-2 : ℤ) * doubleWellDeriv (u t x))) := rfl
@[simp, grind =]
theorem isAdvectiveAllenCahnEq_iff {P : FluidProperties d} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsAdvectiveAllenCahnEq P I Ω u v ↔ ∀ t ∈ I, ∀ x ∈ Ω,
      ContDiffAt ℝ 2 (u t) x ∧ DifferentiableAt ℝ (v t) x ∧
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧
      deriv (fun s ↦ u s x) t + spatialDiv (fun y ↦ u t y • v t y) x =
        (P.σ * P.ξ) * (Δ (u t) x - P.ξ ^ (-2 : ℤ) * doubleWellDeriv (u t x)) := Iff.rfl

/-- Contact-angle Neumann boundary condition `∂_n u = -cos(θ_eq) ξ⁻¹ √(2 P(u))` on `Γ`. -/
def IsContactAngleBC (P : FluidProperties d) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x ∈ Γ, DifferentiableAt ℝ u x ∧
    TauCeti.Manifold.normalDeriv n u x =
      -Real.cos P.thetaEq * P.ξ⁻¹ * Real.sqrt (2 * doubleWell (u x))
theorem isContactAngleBC_def (P : FluidProperties d) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsContactAngleBC P Γ n u = (∀ x ∈ Γ, DifferentiableAt ℝ u x ∧
      TauCeti.Manifold.normalDeriv n u x =
        -Real.cos P.thetaEq * P.ξ⁻¹ * Real.sqrt (2 * doubleWell (u x))) := rfl
@[simp, grind =]
theorem isContactAngleBC_iff {P : FluidProperties d} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsContactAngleBC P Γ n u ↔ ∀ x ∈ Γ, DifferentiableAt ℝ u x ∧
      TauCeti.Manifold.normalDeriv n u x =
        -Real.cos P.thetaEq * P.ξ⁻¹ * Real.sqrt (2 * doubleWell (u x)) := Iff.rfl

/-- Neutral contact angle `θ_eq = π / 2` reduces `IsContactAngleBC` to the homogeneous Neumann
condition `DifferentiableAt ℝ u x ∧ TauCeti.Manifold.normalDeriv n u x = 0`. -/
theorem isContactAngleBC_pi_div_two_iff {P : FluidProperties d} (hθ : P.thetaEq = Real.pi / 2)
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsContactAngleBC P Γ n u ↔
      ∀ x ∈ Γ, DifferentiableAt ℝ u x ∧ TauCeti.Manifold.normalDeriv n u x = 0 := by
  simp [hθ, Real.cos_pi_div_two]

/-- Full pore-scale diffuse-interface solution predicate on `I × Ω` with solid boundary `Γ`,
bundling phase-field bounds `0 ≤ u ≤ 1`, mass conservation, momentum balance, advective Allen–Cahn,
Navier-slip velocity boundary conditions, and contact-angle phase-field boundary conditions. -/
def IsDiffuseInterfaceSol (P : FluidProperties d) (I : Set ℝ)
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω, 0 ≤ u t x ∧ u t x ≤ 1) ∧
  IsDiffuseMassEq P I Ω u v ∧ IsDiffuseMomentumEq P I Ω u v p ∧
  IsAdvectiveAllenCahnEq P I Ω u v ∧
  (∀ t ∈ I, IsNavierSlipBC P.slip Γ n (v t)) ∧ (∀ t ∈ I, IsContactAngleBC P Γ n (u t))
theorem isDiffuseInterfaceSol_def (P : FluidProperties d) (I : Set ℝ)
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDiffuseInterfaceSol P I Ω Γ n u v p = ((∀ t ∈ I, ∀ x ∈ Ω, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      IsDiffuseMassEq P I Ω u v ∧ IsDiffuseMomentumEq P I Ω u v p ∧
      IsAdvectiveAllenCahnEq P I Ω u v ∧
      (∀ t ∈ I, IsNavierSlipBC P.slip Γ n (v t)) ∧
      (∀ t ∈ I, IsContactAngleBC P Γ n (u t))) := rfl
@[simp, grind =]
theorem isDiffuseInterfaceSol_iff {P : FluidProperties d} {I : Set ℝ}
    {Ω Γ : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsDiffuseInterfaceSol P I Ω Γ n u v p ↔ (∀ t ∈ I, ∀ x ∈ Ω, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      IsDiffuseMassEq P I Ω u v ∧ IsDiffuseMomentumEq P I Ω u v p ∧
      IsAdvectiveAllenCahnEq P I Ω u v ∧
      (∀ t ∈ I, IsNavierSlipBC P.slip Γ n (v t)) ∧
      (∀ t ∈ I, IsContactAngleBC P Γ n (u t)) := Iff.rfl

private lemma capillaryTensor_const_divMatrix_zero (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    divMatrix (capillaryTensor (fun _ ↦ c)) x = 0 := by
  have h0 : ∀ y, spatialGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) y = 0 :=
    TauCeti.PDE.spatialGrad_const c
  rw [divMatrix_capillaryTensor (contDiffAt_const), h0 x, smul_zero, zero_add]
  have hnorm : (fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖spatialGrad (fun _ ↦ c) y‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    funext y; simp [h0 y]
  rw [hnorm, TauCeti.PDE.spatialGrad_const, smul_zero]

/-- For a constant pure-phase order parameter `u ≡ c` (`c = 0` or `c = 1`) and positive fluid
parameters on an open pore domain `Ω`, `IsDiffuseInterfaceSol` is equivalent to the corresponding
single-phase incompressible Navier–Stokes bulk system (`IsSharpInterfaceBulkSol` with density
`phaseDensity P.ρ₁ P.ρ₂ c` and viscosity `phaseViscosity P.μ₁ P.μ₂ c`) plus Navier-slip boundary
conditions. -/
theorem isDiffuseMassEq_and_eq_const_bulk {P : FluidProperties d} (hP : P.IsPositive)
    {I : Set ℝ} {Ω Γ : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} (hc : c = 0 ∨ c = 1) :
    IsDiffuseInterfaceSol P I Ω Γ n (fun _ _ ↦ c) v p ↔
      IsSharpInterfaceBulkSol (phaseDensity P.ρ₁ P.ρ₂ c) (phaseViscosity P.μ₁ P.μ₂ c) P.g
        I (fun _ ↦ Ω) v p ∧ ∀ t ∈ I, IsNavierSlipBC P.slip Γ n (v t) := by
  have hc_mem : 0 ≤ c ∧ c ≤ 1 := by rcases hc with rfl | rfl <;> norm_num
  have hdw : doubleWell c = 0 := by rcases hc with rfl | rfl <;> simp
  have hdwd : doubleWellDeriv c = 0 := by rcases hc with rfl | rfl <;> simp
  have hρ_ne : phaseDensity P.ρ₁ P.ρ₂ c ≠ 0 := by
    rcases hc with rfl | rfl
    · simpa using hP.ρ₂_pos.ne'
    · simpa using hP.ρ₁_pos.ne'
  let ρc : ℝ := phaseDensity P.ρ₁ P.ρ₂ c
  let μc : ℝ := phaseViscosity P.μ₁ P.μ₂ c
  have hdiv_visc : ∀ t x, ContDiffAt ℝ 2 (v t) x → spatialDiv (v t) =ᶠ[𝓝 x] 0 →
      divMatrix
        (fun y ↦ newtonViscousStress μc 0 (gradMatrix (v t) y)) x =
        μc • Δ (v t) x :=
    fun t x hv hdiv ↦ divMatrix_newtonViscousStress_eq_smul_laplacian μc hv hdiv
  have htd : ∀ t x, DifferentiableAt ℝ (fun s ↦ v s x) t →
      deriv (fun s ↦ ρc • v s x) t = ρc • deriv (fun s ↦ v s x) t := fun t x h ↦
    (h.hasDerivAt.const_smul ρc).deriv
  have hconv : ∀ t x, DifferentiableAt ℝ (v t) x →
      divOuterProd (fun y ↦ ρc • v t y) (v t) x =
        ρc • divOuterProd (v t) (v t) x := fun t x h ↦
    divOuterProd_const_smul_left ρc h h
  constructor
  · rintro ⟨_, hmass, hmom, _, hslip, _⟩
    refine ⟨fun t ht x hx ↦ ?_, hslip⟩
    obtain ⟨_, hv_c2, hp_diff, _, hvt_diff, hmom_eq⟩ := hmom t ht x hx
    have hdiv_of : ∀ y ∈ Ω, spatialDiv (v t) y = 0 := fun y hy ↦ by
      have hv_y : DifferentiableAt ℝ (v t) y :=
        (hmom t ht y hy).2.1.differentiableAt (by norm_num)
      have hmeq := (hmass t ht y hy).2.2
      rw [deriv_const, zero_add, TauCeti.PDE.spatialDiv_const_smul ρc hv_y] at hmeq
      exact (mul_eq_zero.mp hmeq).resolve_left hρ_ne
    have hdiv_x : spatialDiv (v t) x = 0 := hdiv_of x hx
    have hdiv_nhds : spatialDiv (v t) =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) hdiv_of
    have hv_diff : DifferentiableAt ℝ (v t) x := hv_c2.differentiableAt (by norm_num)
    rw [htd t x hvt_diff, hconv t x hv_diff, hdiv_visc t x hv_c2 hdiv_nhds,
      capillaryTensor_const_divMatrix_zero c x, smul_zero, sub_zero] at hmom_eq
    exact ⟨hv_c2, hp_diff, hvt_diff, hdiv_x, hmom_eq⟩
  · rintro ⟨hbulk, hslip⟩
    refine ⟨fun _ _ _ _ ↦ hc_mem, ?_, ?_, ?_, hslip, ?_⟩
    · intro t ht x hx
      obtain ⟨hv_c2, _, _, hdiv_x, _⟩ := hbulk t ht x hx
      have hv_diff : DifferentiableAt ℝ (v t) x := hv_c2.differentiableAt (by norm_num)
      refine ⟨differentiableAt_const ρc, hv_diff.const_smul ρc, ?_⟩
      rw [deriv_const, zero_add, TauCeti.PDE.spatialDiv_const_smul ρc hv_diff, hdiv_x, mul_zero]
    · intro t ht x hx
      obtain ⟨hv_c2, hp_diff, hvt_diff, _, hmom_eq⟩ := hbulk t ht x hx
      have hv_diff : DifferentiableAt ℝ (v t) x := hv_c2.differentiableAt (by norm_num)
      have hdiv_nhds : spatialDiv (v t) =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (hbulk t ht y hy).2.2.2.1
      refine ⟨contDiffAt_const, hv_c2, hp_diff, differentiableAt_const c, hvt_diff, ?_⟩
      rw [htd t x hvt_diff, hconv t x hv_diff, hdiv_visc t x hv_c2 hdiv_nhds,
        capillaryTensor_const_divMatrix_zero c x, smul_zero, sub_zero]
      exact hmom_eq
    · intro t ht x hx
      obtain ⟨hv_c2, _, _, hdiv_x, _⟩ := hbulk t ht x hx
      have hv_diff : DifferentiableAt ℝ (v t) x := hv_c2.differentiableAt (by norm_num)
      refine ⟨contDiffAt_const, hv_diff, differentiableAt_const c, ?_⟩
      have hlap_c : Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 :=
        congrFun (laplacian_const (c := c)) x
      rw [deriv_const, zero_add, TauCeti.PDE.spatialDiv_const_smul c hv_diff, hdiv_x, mul_zero,
        hlap_c, hdwd, mul_zero, sub_zero, mul_zero]
    · intro t _ x _
      refine ⟨differentiableAt_const c, ?_⟩
      simp [TauCeti.Manifold.normalDeriv_def, hdw]

/-- Pure fluid-1 (`u ≡ 1`) reduction of `IsDiffuseInterfaceSol` to single-phase Navier–Stokes
with bulk parameters `(P.ρ₁, P.μ₁)`. -/
theorem isDiffuseInterfaceSol_const_one_iff {P : FluidProperties d} (hP : P.IsPositive)
    {I : Set ℝ} {Ω Γ : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsDiffuseInterfaceSol P I Ω Γ n (fun _ _ ↦ 1) v p ↔
      IsSharpInterfaceBulkSol P.ρ₁ P.μ₁ P.g I (fun _ ↦ Ω) v p ∧
        ∀ t ∈ I, IsNavierSlipBC P.slip Γ n (v t) := by
  simpa using isDiffuseMassEq_and_eq_const_bulk hP hΩ (v := v) (p := p) (n := n)
    (Γ := Γ) (I := I) (Or.inr rfl)

/-- Pure fluid-2 (`u ≡ 0`) reduction of `IsDiffuseInterfaceSol` to single-phase Navier–Stokes
with bulk parameters `(P.ρ₂, P.μ₂)`. -/
theorem isDiffuseInterfaceSol_const_zero_iff {P : FluidProperties d} (hP : P.IsPositive)
    {I : Set ℝ} {Ω Γ : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsDiffuseInterfaceSol P I Ω Γ n (fun _ _ ↦ 0) v p ↔
      IsSharpInterfaceBulkSol P.ρ₂ P.μ₂ P.g I (fun _ ↦ Ω) v p ∧
        ∀ t ∈ I, IsNavierSlipBC P.slip Γ n (v t) := by
  simpa using isDiffuseMassEq_and_eq_const_bulk hP hΩ (v := v) (p := p) (n := n)
    (Γ := Γ) (I := I) (Or.inl rfl)

end DiffuseInterfaceModel

/-! ### 3. Two-Dimensional Hydrostatic Non-Vacuity Witness -/

section HydrostaticWitness

/-- Benchmark fluid parameters modified with no-slip (`slip = 0`) and neutral contact angle
(`thetaEq = π / 2`). -/
def hydrostaticFluidProperties : FluidProperties 2 :=
  { benchmarkFluidProperties with slip := 0, thetaEq := Real.pi / 2 }
theorem hydrostaticFluidProperties_def :
    hydrostaticFluidProperties =
      { benchmarkFluidProperties with slip := 0, thetaEq := Real.pi / 2 } := rfl

/-- Hydrostatic pressure field `p(x) = ρ₁ ⟪g, x⟫` balancing gravity in fluid 1 (`u = 1`). -/
def hydrostaticPressure {d : ℕ} (P : FluidProperties d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.ρ₁ * ⟪P.g, x⟫_ℝ
theorem hydrostaticPressure_def {d : ℕ} (P : FluidProperties d) (x : EuclideanSpace ℝ (Fin d)) :
    hydrostaticPressure P x = P.ρ₁ * ⟪P.g, x⟫_ℝ := rfl
@[simp, grind =]
theorem hydrostaticPressure_apply {d : ℕ} (P : FluidProperties d) (x : EuclideanSpace ℝ (Fin d)) :
    hydrostaticPressure P x = P.ρ₁ * ⟪P.g, x⟫_ℝ := rfl

private lemma mem_pore_inter_interior_unitCube_of_coords {x : EuclideanSpace ℝ (Fin 2)}
    (hx0_lo : 0 < x 0) (hx0_hi : x 0 < 1 / 4) (hx1_lo : 0 < x 1) (hx1_hi : x 1 < 1) :
    x ∈ centerSquarePoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {y | ∀ i : Fin 2, y i ∈ Set.Ioo (0 : ℝ) 1}
  have hU_open : IsOpen U := by
    have hEq : U = ⋂ i : Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
      ext y; simp [U]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hU_sub : U ⊆ MeasureTheory.unitCubeIcc 2 := fun y hy ↦
    MeasureTheory.mem_unitCubeIcc_iff.mpr fun i ↦ Set.Ioo_subset_Icc_self (hy i)
  have hx_U : x ∈ U := fun i ↦ by
    fin_cases i <;> dsimp
    · exact ⟨hx0_lo, by linarith⟩
    · exact ⟨hx1_lo, hx1_hi⟩
  have hx_int : x ∈ interior (MeasureTheory.unitCubeIcc 2) := interior_maximal hU_sub hU_open hx_U
  have hx_not_solid : x ∉ centerSquareSolid := fun hs ↦ by
    have hs0 : x 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := hs 0; linarith [hs0.1]
  exact ⟨⟨interior_subset hx_int, hx_not_solid⟩, hx_int⟩

/-- Concrete 2D intended-domain non-vacuity witness: on the open obstacle pore domain
`centerSquarePoreCell.pore ∩ interior (unitCubeIcc 2)` with `hydrostaticFluidProperties`
(`slip = 0`, `thetaEq = π / 2`), the hydrostatic state `(u = 1, v = 0, p = ρ₁ ⟪g, x⟫)` is a
solution of `IsDiffuseInterfaceSol` with strictly positive parameters and non-constant pressure. -/
theorem hydrostaticDiffuseSol :
    hydrostaticFluidProperties.IsPositive ∧
    IsDiffuseInterfaceSol hydrostaticFluidProperties Set.univ
      (centerSquarePoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2))
      centerSquarePoreCell.wall centerSquarePoreCell.normal
      (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ x ↦ hydrostaticPressure hydrostaticFluidProperties x) ∧
    ∃ x ∈ centerSquarePoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2),
    ∃ y ∈ centerSquarePoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2),
      hydrostaticPressure hydrostaticFluidProperties x ≠
        hydrostaticPressure hydrostaticFluidProperties y := by
  have hpos : hydrostaticFluidProperties.IsPositive := by
    rw [FluidProperties.isPositive_iff]
    exact ⟨isPositive_benchmarkFluidProperties.ρ₁_pos, isPositive_benchmarkFluidProperties.ρ₂_pos,
      isPositive_benchmarkFluidProperties.μ₁_pos, isPositive_benchmarkFluidProperties.μ₂_pos,
      isPositive_benchmarkFluidProperties.γ_nonneg, le_rfl,
      isPositive_benchmarkFluidProperties.σ_pos, isPositive_benchmarkFluidProperties.ξ_pos⟩
  have hopen : IsOpen (centerSquarePoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2)) :=
    isAdmissiblePoreCell_centerSquarePoreCell.isOpen_pore_inter_interior
  let pLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := hydrostaticPressure hydrostaticFluidProperties
      map_add' := fun a b ↦ by simp [hydrostaticPressure_apply, inner_add_right, mul_add]
      map_smul' := fun r a ↦ by
        simp only [hydrostaticPressure_apply, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]
        ring }
  have hp_eq : hydrostaticPressure hydrostaticFluidProperties = ⇑pLin := rfl
  have hsol : IsDiffuseInterfaceSol hydrostaticFluidProperties Set.univ
      (centerSquarePoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2))
      centerSquarePoreCell.wall centerSquarePoreCell.normal
      (fun _ _ ↦ 1) (fun _ _ ↦ 0)
      (fun _ x ↦ hydrostaticPressure hydrostaticFluidProperties x) := by
    rw [isDiffuseInterfaceSol_const_one_iff hpos hopen]
    refine ⟨fun t _ x _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hgrad : spatialGrad (hydrostaticPressure hydrostaticFluidProperties) x =
          hydrostaticFluidProperties.ρ₁ • hydrostaticFluidProperties.g := by
        ext i
        rw [spatialGrad_apply, partialDeriv_apply, hp_eq,
          pLin.hasFDerivAt.fderiv]
        change hydrostaticPressure hydrostaticFluidProperties (EuclideanSpace.single i 1) =
          (hydrostaticFluidProperties.ρ₁ • hydrostaticFluidProperties.g) i
        simp [hydrostaticPressure_apply, EuclideanSpace.inner_single_right]
      refine ⟨contDiffAt_const, hp_eq ▸ pLin.hasFDerivAt.differentiableAt,
        differentiableAt_const 0, TauCeti.PDE.spatialDiv_zero x, ?_⟩
      rw [deriv_const, smul_zero, divOuterProd_zero_fun, smul_zero, add_zero, hgrad,
        laplacian_zero_fun, smul_zero, add_zero, eq_comm]
      exact neg_add_cancel _
    · rw [isNavierSlipBC_zero_iff (rfl : hydrostaticFluidProperties.slip = 0)]
      exact fun x _ ↦ ⟨differentiableAt_const 0, rfl⟩
  let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 8, 1 / 8]
  let x₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 8, 7 / 8]
  have hx₁ := mem_pore_inter_interior_unitCube_of_coords (x := x₁)
    (by norm_num [x₁]) (by norm_num [x₁]) (by norm_num [x₁]) (by norm_num [x₁])
  have hx₂ := mem_pore_inter_interior_unitCube_of_coords (x := x₂)
    (by norm_num [x₂]) (by norm_num [x₂]) (by norm_num [x₂]) (by norm_num [x₂])
  have hne : hydrostaticPressure hydrostaticFluidProperties x₁ ≠
      hydrostaticPressure hydrostaticFluidProperties x₂ := by
    have hρ₁ : hydrostaticFluidProperties.ρ₁ = 10 := rfl
    have hg : hydrostaticFluidProperties.g = EuclideanSpace.single 1 (-1) := rfl
    rw [hydrostaticPressure_apply, hydrostaticPressure_apply, hρ₁, hg,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    norm_num [x₁, x₂]
  exact ⟨hpos, hsol, x₁, hx₁, x₂, hx₂, hne⟩

end HydrostaticWitness

end Papers.arxiv_2306_17644
