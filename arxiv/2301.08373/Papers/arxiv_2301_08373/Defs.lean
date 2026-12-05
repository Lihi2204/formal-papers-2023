module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob C. Vandenberg, Mark B. Flegg, "Turing
   pattern or system heterogeneity? A numerical continuation approach to assessing the role of
   Turing instabilities in heterogeneous reaction-diffusion systems", arXiv:2301.08373 (v1),
   https://arxiv.org/abs/2301.08373v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic
public import TauCeti.Analysis.PDE.Spectrum.Interval
public import TauCeti.Analysis.Calculus.Gradient

/-!
# Homogeneous, Heterogeneous, and Parameterized Reaction-Diffusion Definitions

Formalization of the reaction-diffusion operators, steady-state predicates, canonical
spatial-average reaction decomposition, nonlinear parameterizations, and Definition 1
(spatially-dependent Turing base state) from Section 2 ( through
) of Vandenberg and Flegg (`arXiv:2301.08373v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_08373.IsHomogeneousSteadyState`, `SatisfiesHomogeneousRDE`,
  `satisfiesHomogeneousRDE_const_iff`.
* `Papers.arxiv_2301_08373.IsHeterogeneousSteadyState`, `SatisfiesHeterogeneousRDE`,
  `pointwise_zero_isHeterogeneousSteadyState_iff_div_eq_zero`.
* `Papers.arxiv_2301_08373.IsParameterizedSteadyState`, `SatisfiesParameterizedRDE`,
  `satisfiesParameterizedRDE_zero_iff`, `satisfiesParameterizedRDE_one_iff`,
  `satisfiesParameterizedRDE_absorb`.
* `Papers.arxiv_2301_08373.IsNonlinearParameterizedSteadyState`,
  `SatisfiesNonlinearParameterizedRDE`, `satisfiesNonlinearParameterizedRDE_zero_iff`,
  `satisfiesNonlinearParameterizedRDE_one_iff`.
* `Papers.arxiv_2301_08373.avgReaction`, `hetFluctuation`, `avgReaction_add_hetFluctuation`,
  `integral_hetFluctuation_eq_zero`, `eq_avgReaction_and_hetFluctuation_of_integral_eq_zero`,
  `avgReaction_of_additive`, `hetFluctuation_of_additive`,
  `avgReaction_and_hetFluctuation_parameterized`.
* `Papers.arxiv_2301_08373.IsTuringBaseStateBranch`, `IsTuringBaseState`.

## Source correspondence

* – (`main.tex:156–164`):
  `IsHomogeneousSteadyState`, `SatisfiesHomogeneousRDE`, `satisfiesHomogeneousRDE_const_iff`.
* – (`main.tex:167–175`):
  `IsHeterogeneousSteadyState`, `SatisfiesHeterogeneousRDE`,
  `pointwise_zero_isHeterogeneousSteadyState_iff_div_eq_zero`.
* – (`main.tex:180–191`):
  `IsParameterizedSteadyState`, `SatisfiesParameterizedRDE`, `satisfiesParameterizedRDE_zero_iff`,
  `satisfiesParameterizedRDE_one_iff`, `satisfiesParameterizedRDE_absorb`.
* – (`main.tex:193–203`): `avgReaction`,
  `hetFluctuation`, `avgReaction_add_hetFluctuation`, `integral_hetFluctuation_eq_zero`,
  `eq_avgReaction_and_hetFluctuation_of_integral_eq_zero`, `avgReaction_of_additive`,
  `hetFluctuation_of_additive`, `avgReaction_and_hetFluctuation_parameterized`.
*  (`main.tex:279–284`, together with `main.tex:233, 241`):
  `IsTuringBaseStateBranch`, `IsTuringBaseState`.
*  (`main.tex:374–378`): `IsNonlinearParameterizedSteadyState`,
  `SatisfiesNonlinearParameterizedRDE`.

## Formalization Notes

* In Definition 1 (, `main.tex:279–284`), the printed clause writes
  $\mathbf{u}^\star_\theta(\mathbf{x}; \theta) \in C^1(\Omega \times (0, 1], \mathbb{R}^{N_s})$
  together with $\mathbf{u}^\star_0(\mathbf{x}; 0) = \mathbf{u}_0$, omitting at $\theta = 0$ the
  continuity requirement stated in the surrounding prose (`main.tex:233, 241`).
  `IsTuringBaseStateBranch` records `ContinuousOn` on $\Omega \times [0, 1]$ alongside $C^1$
  regularity on $\Omega \times (0, 1]$; see `README.md#formalization-notes` and
  `exists_discontinuous_at_zero_branch_counterexample` in `BaseStateContinuation.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_08373

open InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Real

private lemma spatialDiv_const_smul_gradient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    PaperLib.Analysis.PDE.spatialDiv (fun y ↦ c • ∇ f y) x = c * Δ f x := by
  rw [PaperLib.Analysis.PDE.spatialDiv_smul (differentiableAt_const c)
      ((hf.eventually_differentiableAt_gradient le_rfl).self_of_nhds),
    show PaperLib.Analysis.PDE.spatialGrad (fun _ ↦ c) x = 0 by
      ext i; simp [PaperLib.Analysis.PDE.spatialGrad_apply],
    inner_zero_left, zero_add,
    show ∇ f = PaperLib.Analysis.PDE.spatialGrad f from
      funext fun y ↦ (PaperLib.Analysis.PDE.spatialGrad_eq_gradient f y).symm,
    PaperLib.Analysis.PDE.spatialDiv_spatialGrad hf]

private lemma differentiableOn_const_smul_gradient {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ω : Set _)) (c : ℝ) :
    DifferentiableOn ℝ (fun y ↦ c • ∇ g y) (Ω : Set _) := fun _ hx ↦
  (((hg.contDiffAt (Ω.isOpen.mem_nhds hx)).eventually_differentiableAt_gradient
    le_rfl).self_of_nhds.const_smul c).differentiableWithinAt

/-! ### Homogeneous reaction-diffusion systems and uniform steady states -/

section Homogeneous

variable {d Ns : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (T : Set ℝ)
  (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (D : Fin Ns → ℝ) (γ : ℝ) (F : (Fin Ns → ℝ) → (Fin Ns → ℝ))

omit d Ω T n D γ in
/-- Uniform steady state condition $\mathbf{F}(\mathbf{u}^\star) = \mathbf{0}$. -/
def IsHomogeneousSteadyState (uStar : Fin Ns → ℝ) : Prop := F uStar = 0

omit d Ω T n D γ in
theorem isHomogeneousSteadyState_def (uStar : Fin Ns → ℝ) :
    IsHomogeneousSteadyState F uStar = (F uStar = 0) := by rfl

omit d Ω T n D γ in
@[simp, grind =] theorem isHomogeneousSteadyState_iff (uStar : Fin Ns → ℝ) :
    IsHomogeneousSteadyState F uStar ↔ F uStar = 0 := by rfl

omit d Ω T n D γ in
theorem isHomogeneousSteadyState_iff_forall (uStar : Fin Ns → ℝ) :
    IsHomogeneousSteadyState F uStar ↔ ∀ i : Fin Ns, F uStar i = 0 := funext_iff

/-- Spatially homogeneous reaction-diffusion system on $\Omega \subseteq \mathbb{R}^d$ over $T$
with outward normal $n$, diffusion $D$, scaling $\gamma$, reaction $\mathbf{F}$, and Neumann
boundary conditions. -/
def SatisfiesHomogeneousRDE (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) : Prop :=
  (∀ t ∈ T, ∀ i : Fin Ns, ContDiffOn ℝ 2 (fun y ↦ u t y i) (Ω : Set _)) ∧
  (∀ t ∈ T, ∀ x ∈ (Ω : Set _), ∀ i : Fin Ns,
    HasDerivAt (fun s ↦ u s x i) (D i * Δ (fun y ↦ u t y i) x + γ * F (u t x) i) t) ∧
  (∀ t ∈ T, ∀ x ∈ frontier (Ω : Set _), ∀ i : Fin Ns,
    DifferentiableAt ℝ (fun y ↦ u t y i) x ∧ fderiv ℝ (fun y ↦ u t y i) x (n x) = 0)

@[simp, grind =]
theorem satisfiesHomogeneousRDE_iff (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    SatisfiesHomogeneousRDE Ω T n D γ F u ↔
      (∀ t ∈ T, ∀ i : Fin Ns, ContDiffOn ℝ 2 (fun y ↦ u t y i) (Ω : Set _)) ∧
      (∀ t ∈ T, ∀ x ∈ (Ω : Set _), ∀ i : Fin Ns,
        HasDerivAt (fun s ↦ u s x i) (D i * Δ (fun y ↦ u t y i) x + γ * F (u t x) i) t) ∧
      (∀ t ∈ T, ∀ x ∈ frontier (Ω : Set _), ∀ i : Fin Ns,
        DifferentiableAt ℝ (fun y ↦ u t y i) x ∧ fderiv ℝ (fun y ↦ u t y i) x (n x) = 0) := by
  rfl

variable {Ω T n D γ F}

/-- Every uniform steady state yields a constant solution of `SatisfiesHomogeneousRDE`. -/
theorem IsHomogeneousSteadyState.satisfiesHomogeneousRDE_const {uStar : Fin Ns → ℝ}
    (hF : IsHomogeneousSteadyState F uStar) :
    SatisfiesHomogeneousRDE Ω T n D γ F (fun _ _ ↦ uStar) :=
  ⟨fun _ _ _ ↦ contDiffOn_const, fun t _ _ _ i ↦
    by simpa [congrFun hF i] using hasDerivAt_const t (uStar i),
   fun _ _ x _ i ↦ ⟨differentiableAt_const (uStar i), by simp⟩⟩

/-- A constant state solves `SatisfiesHomogeneousRDE` on nonempty $T, \Omega$ with $\gamma \ne 0$
iff $\mathbf{F}(\mathbf{u}^\star) = \mathbf{0}$. -/
theorem satisfiesHomogeneousRDE_const_iff {uStar : Fin Ns → ℝ} (hT : T.Nonempty)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (hγ : γ ≠ 0) :
    SatisfiesHomogeneousRDE Ω T n D γ F (fun _ _ ↦ uStar) ↔
      IsHomogeneousSteadyState F uStar := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.satisfiesHomogeneousRDE_const⟩
  obtain ⟨t, ht⟩ := hT; obtain ⟨x, hx⟩ := hΩ
  rw [isHomogeneousSteadyState_iff_forall]; intro i
  have heq := (h.2.1 t ht x hx i).unique (hasDerivAt_const t (uStar i))
  simp only [laplacian_const, Pi.zero_apply, mul_zero, zero_add, mul_eq_zero] at heq
  exact heq.resolve_left hγ

end Homogeneous

/-! ### Spatially heterogeneous reaction-diffusion systems and steady states -/

section Heterogeneous

variable {d Ns : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (T : Set ℝ)
  (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (D : EuclideanSpace ℝ (Fin d) → Fin Ns → ℝ) (γ : ℝ)
  (F : (Fin Ns → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ))

omit T in
/-- Steady-state problem for the heterogeneous system with $D(\mathbf{x})$ and
$\mathbf{F}(\mathbf{u}, \mathbf{x})$. -/
def IsHeterogeneousSteadyState (uStar : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) : Prop :=
  (∀ i : Fin Ns, ContDiffOn ℝ 2 (fun y ↦ uStar y i) (Ω : Set _)) ∧
  (∀ i : Fin Ns, DifferentiableOn ℝ (fun y ↦ D y i • ∇ (fun z ↦ uStar z i) y) (Ω : Set _)) ∧
  (∀ x ∈ (Ω : Set _), ∀ i : Fin Ns,
    PaperLib.Analysis.PDE.spatialDiv (fun y ↦ D y i • ∇ (fun z ↦ uStar z i) y) x +
      γ * F (uStar x) x i = 0) ∧
  (∀ x ∈ frontier (Ω : Set _), ∀ i : Fin Ns,
    DifferentiableAt ℝ (fun y ↦ uStar y i) x ∧ fderiv ℝ (fun y ↦ uStar y i) x (n x) = 0)

omit T in
@[simp, grind =] theorem isHeterogeneousSteadyState_iff
    (uStar : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    IsHeterogeneousSteadyState Ω n D γ F uStar ↔
      (∀ i, ContDiffOn ℝ 2 (fun y ↦ uStar y i) ↑Ω) ∧
      (∀ i, DifferentiableOn ℝ (fun y ↦ D y i • ∇ (fun z ↦ uStar z i) y) ↑Ω) ∧
      (∀ x ∈ ↑Ω, ∀ i,
        PaperLib.Analysis.PDE.spatialDiv (fun y ↦ D y i • ∇ (fun z ↦ uStar z i) y) x +
          γ * F (uStar x) x i = 0) ∧
      (∀ x ∈ frontier ↑Ω, ∀ i,
        DifferentiableAt ℝ (fun y ↦ uStar y i) x ∧ fderiv ℝ (fun y ↦ uStar y i) x (n x) = 0) := by
  rfl

/-- Time-dependent heterogeneous system with $D(\mathbf{x})$, $\mathbf{F}(\mathbf{u}, \mathbf{x})$,
and Neumann boundary conditions. -/
def SatisfiesHeterogeneousRDE (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) : Prop :=
  (∀ t ∈ T, ∀ i : Fin Ns, ContDiffOn ℝ 2 (fun y ↦ u t y i) (Ω : Set _)) ∧
  (∀ t ∈ T, ∀ i : Fin Ns,
    DifferentiableOn ℝ (fun y ↦ D y i • ∇ (fun z ↦ u t z i) y) (Ω : Set _)) ∧
  (∀ t ∈ T, ∀ x ∈ (Ω : Set _), ∀ i : Fin Ns, HasDerivAt (fun s ↦ u s x i)
    (PaperLib.Analysis.PDE.spatialDiv (fun y ↦ D y i • ∇ (fun z ↦ u t z i) y) x +
      γ * F (u t x) x i) t) ∧
  (∀ t ∈ T, ∀ x ∈ frontier (Ω : Set _), ∀ i : Fin Ns,
    DifferentiableAt ℝ (fun y ↦ u t y i) x ∧ fderiv ℝ (fun y ↦ u t y i) x (n x) = 0)

@[simp, grind =] theorem satisfiesHeterogeneousRDE_iff
    (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    SatisfiesHeterogeneousRDE Ω T n D γ F u ↔
      (∀ t ∈ T, ∀ i, ContDiffOn ℝ 2 (fun y ↦ u t y i) ↑Ω) ∧
      (∀ t ∈ T, ∀ i, DifferentiableOn ℝ (fun y ↦ D y i • ∇ (fun z ↦ u t z i) y) ↑Ω) ∧
      (∀ t ∈ T, ∀ x ∈ ↑Ω, ∀ i, HasDerivAt (fun s ↦ u s x i)
        (PaperLib.Analysis.PDE.spatialDiv (fun y ↦ D y i • ∇ (fun z ↦ u t z i) y) x +
          γ * F (u t x) x i) t) ∧
      (∀ t ∈ T, ∀ x ∈ frontier ↑Ω, ∀ i,
        DifferentiableAt ℝ (fun y ↦ u t y i) x ∧ fderiv ℝ (fun y ↦ u t y i) x (n x) = 0) := by
  rfl

variable {Ω T n D γ F}

/-- A heterogeneous steady state yields a time-independent solution of
`SatisfiesHeterogeneousRDE`. -/
theorem IsHeterogeneousSteadyState.satisfiesHeterogeneousRDE
    {uStar : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)}
    (hu : IsHeterogeneousSteadyState Ω n D γ F uStar) :
    SatisfiesHeterogeneousRDE Ω T n D γ F (fun _ ↦ uStar) :=
  ⟨fun _ _ ↦ hu.1, fun _ _ ↦ hu.2.1, fun t _ x hx i ↦
    by rw [hu.2.2.1 x hx i]; exact hasDerivAt_const t (uStar x i), fun _ _ ↦ hu.2.2.2⟩

/-- A time-independent profile solves `SatisfiesHeterogeneousRDE` on nonempty $T$ iff it is a
heterogeneous steady state. -/
theorem satisfiesHeterogeneousRDE_constTime_iff
    {uStar : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)} (hT : T.Nonempty) :
    SatisfiesHeterogeneousRDE Ω T n D γ F (fun _ ↦ uStar) ↔
      IsHeterogeneousSteadyState Ω n D γ F uStar :=
  ⟨fun h ↦ let ⟨t, ht⟩ := hT; ⟨h.1 t ht, h.2.1 t ht, fun x hx i ↦
    (h.2.2.1 t ht x hx i).unique (hasDerivAt_const t (uStar x i)), h.2.2.2 t ht⟩,
   fun h ↦ h.satisfiesHeterogeneousRDE⟩

/-- When $D_0, \mathbf{F}_0$ are spatially independent, `SatisfiesHeterogeneousRDE` reduces to
`SatisfiesHomogeneousRDE`. -/
theorem satisfiesHeterogeneousRDE_hom_iff (D0 : Fin Ns → ℝ) (F0 : (Fin Ns → ℝ) → (Fin Ns → ℝ))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    SatisfiesHeterogeneousRDE Ω T n (fun _ ↦ D0) γ (fun v _ ↦ F0 v) u ↔
      SatisfiesHomogeneousRDE Ω T n D0 γ F0 u :=
  ⟨fun ⟨hreg, _, hpde, hbc⟩ ↦ ⟨hreg, fun t ht x hx i ↦ by
      have h1 := hpde t ht x hx i
      rwa [spatialDiv_const_smul_gradient ((hreg t ht i).contDiffAt (Ω.isOpen.mem_nhds hx)) (D0 i)]
        at h1, hbc⟩,
   fun ⟨hreg, hpde, hbc⟩ ↦ ⟨hreg, fun t ht i ↦ differentiableOn_const_smul_gradient
      (hreg t ht i) (D0 i), fun t ht x hx i ↦ by
      rw [spatialDiv_const_smul_gradient ((hreg t ht i).contDiffAt (Ω.isOpen.mem_nhds hx)) (D0 i)]
      exact hpde t ht x hx i, hbc⟩⟩

omit T in
/-- For a pointwise reaction root $\mathbf{F}(\mathbf{u}^\star(\mathbf{x}), \mathbf{x}) =
\mathbf{0}$ on $\Omega$, $\mathbf{u}^\star$ is a heterogeneous steady state iff
$\mathrm{div}(D\nabla u^\star_i) = 0$ on $\Omega$ and $\nabla u^\star_i \cdot \mathbf{n} = 0$
on $\partial\Omega$. -/
theorem pointwise_zero_isHeterogeneousSteadyState_iff_div_eq_zero
    {uStar : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)}
    (hu_reg : ∀ i : Fin Ns, ContDiffOn ℝ 2 (fun y ↦ uStar y i) (Ω : Set _))
    (hflux : ∀ i : Fin Ns, DifferentiableOn ℝ
      (fun y ↦ D y i • ∇ (fun z ↦ uStar z i) y) (Ω : Set _))
    (hu_bdry : ∀ x ∈ frontier (Ω : Set _), ∀ i : Fin Ns, DifferentiableAt ℝ (fun y ↦ uStar y i) x)
    (hF : ∀ x ∈ (Ω : Set _), F (uStar x) x = 0) :
    IsHeterogeneousSteadyState Ω n D γ F uStar ↔
      (∀ x ∈ (Ω : Set _), ∀ i : Fin Ns,
        PaperLib.Analysis.PDE.spatialDiv (fun y ↦ D y i • ∇ (fun z ↦ uStar z i) y) x = 0) ∧
      (∀ x ∈ frontier (Ω : Set _), ∀ i : Fin Ns, fderiv ℝ (fun y ↦ uStar y i) x (n x) = 0) :=
  ⟨fun h ↦ ⟨fun x hx i ↦ by
      have hFi : F (uStar x) x i = 0 := by simpa using congrFun (hF x hx) i
      have heq := h.2.2.1 x hx i; rwa [hFi, mul_zero, add_zero] at heq,
    fun x hx i ↦ (h.2.2.2 x hx i).2⟩,
   fun ⟨hdiv, hbc⟩ ↦ ⟨hu_reg, hflux, fun x hx i ↦ by
      have hFi : F (uStar x) x i = 0 := by simpa using congrFun (hF x hx) i
      rw [hFi, mul_zero, add_zero]; exact hdiv x hx i,
    fun x hx i ↦ ⟨hu_bdry x hx i, hbc x hx i⟩⟩⟩

end Heterogeneous

/-! ### Parameterized heterogeneous reaction-diffusion systems -/

section Parameterized

variable {d Ns : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (T : Set ℝ)
  (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (D : Fin Ns → ℝ) (γ : ℝ) (Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ))
  (G : (Fin Ns → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) (θ : ℝ)

omit T in
/-- Parameterized steady-state problem with reaction
$\hat{\mathbf{F}}(\mathbf{u}) + \theta \mathbf{G}(\mathbf{u}, \mathbf{x})$ and Neumann boundary
conditions. -/
def IsParameterizedSteadyState (uStar : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) : Prop :=
  (∀ i : Fin Ns, ContDiffOn ℝ 2 (fun y ↦ uStar y i) (Ω : Set _)) ∧
  (∀ x ∈ (Ω : Set _), ∀ i : Fin Ns,
    D i * Δ (fun y ↦ uStar y i) x + γ * (Fhat (uStar x) i + θ * G (uStar x) x i) = 0) ∧
  (∀ x ∈ frontier (Ω : Set _), ∀ i : Fin Ns,
    DifferentiableAt ℝ (fun y ↦ uStar y i) x ∧ fderiv ℝ (fun y ↦ uStar y i) x (n x) = 0)

omit T in
@[simp, grind =] theorem isParameterizedSteadyState_iff
    (uStar : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    IsParameterizedSteadyState Ω n D γ Fhat G θ uStar ↔
      (∀ i, ContDiffOn ℝ 2 (fun y ↦ uStar y i) ↑Ω) ∧
      (∀ x ∈ ↑Ω, ∀ i,
        D i * Δ (fun y ↦ uStar y i) x + γ * (Fhat (uStar x) i + θ * G (uStar x) x i) = 0) ∧
      (∀ x ∈ frontier ↑Ω, ∀ i,
        DifferentiableAt ℝ (fun y ↦ uStar y i) x ∧ fderiv ℝ (fun y ↦ uStar y i) x (n x) = 0) := by
  rfl

/-- Time-dependent parameterized system with $\hat{\mathbf{F}}(\mathbf{u}) + \theta
\mathbf{G}(\mathbf{u}, \mathbf{x})$ and Neumann boundary conditions. -/
def SatisfiesParameterizedRDE (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) : Prop :=
  (∀ t ∈ T, ∀ i : Fin Ns, ContDiffOn ℝ 2 (fun y ↦ u t y i) (Ω : Set _)) ∧
  (∀ t ∈ T, ∀ x ∈ (Ω : Set _), ∀ i : Fin Ns, HasDerivAt (fun s ↦ u s x i)
    (D i * Δ (fun y ↦ u t y i) x + γ * (Fhat (u t x) i + θ * G (u t x) x i)) t) ∧
  (∀ t ∈ T, ∀ x ∈ frontier (Ω : Set _), ∀ i : Fin Ns,
    DifferentiableAt ℝ (fun y ↦ u t y i) x ∧ fderiv ℝ (fun y ↦ u t y i) x (n x) = 0)

@[simp, grind =] theorem satisfiesParameterizedRDE_iff
    (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    SatisfiesParameterizedRDE Ω T n D γ Fhat G θ u ↔
      (∀ t ∈ T, ∀ i, ContDiffOn ℝ 2 (fun y ↦ u t y i) ↑Ω) ∧
      (∀ t ∈ T, ∀ x ∈ ↑Ω, ∀ i, HasDerivAt (fun s ↦ u s x i)
        (D i * Δ (fun y ↦ u t y i) x + γ * (Fhat (u t x) i + θ * G (u t x) x i)) t) ∧
      (∀ t ∈ T, ∀ x ∈ frontier ↑Ω, ∀ i,
        DifferentiableAt ℝ (fun y ↦ u t y i) x ∧ fderiv ℝ (fun y ↦ u t y i) x (n x) = 0) := by
  rfl

variable {Ω T n D γ Fhat G θ}

/-- A parameterized steady state gives a time-independent solution of
`SatisfiesParameterizedRDE`. -/
theorem IsParameterizedSteadyState.satisfiesParameterizedRDE
    {uStar : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)}
    (hu : IsParameterizedSteadyState Ω n D γ Fhat G θ uStar) :
    SatisfiesParameterizedRDE Ω T n D γ Fhat G θ (fun _ ↦ uStar) :=
  ⟨fun _ _ ↦ hu.1, fun t _ x hx i ↦ by simpa [hu.2.1 x hx i] using hasDerivAt_const t (uStar x i),
   fun _ _ ↦ hu.2.2⟩

/-- A time-independent profile solves `SatisfiesParameterizedRDE` on nonempty $T$ iff it
satisfies `IsParameterizedSteadyState`. -/
theorem satisfiesParameterizedRDE_constTime_iff
    {uStar : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)} (hT : T.Nonempty) :
    SatisfiesParameterizedRDE Ω T n D γ Fhat G θ (fun _ ↦ uStar) ↔
      IsParameterizedSteadyState Ω n D γ Fhat G θ uStar :=
  ⟨fun h ↦ let ⟨t, ht⟩ := hT; ⟨h.1 t ht, fun x hx i ↦
    (h.2.1 t ht x hx i).unique (hasDerivAt_const t (uStar x i)), h.2.2 t ht⟩,
   fun h ↦ h.satisfiesParameterizedRDE⟩

/-- Equivalence between `SatisfiesParameterizedRDE` and `SatisfiesHeterogeneousRDE`. -/
theorem satisfiesParameterizedRDE_iff_satisfiesHeterogeneousRDE
    (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    SatisfiesParameterizedRDE Ω T n D γ Fhat G θ u ↔
      SatisfiesHeterogeneousRDE Ω T n (fun _ ↦ D) γ (fun v x ↦ Fhat v + θ • G v x) u :=
  ⟨fun ⟨hreg, hpde, hbc⟩ ↦ ⟨hreg, fun t ht i ↦ differentiableOn_const_smul_gradient
      (hreg t ht i) (D i), fun t ht x hx i ↦ by
      rw [spatialDiv_const_smul_gradient ((hreg t ht i).contDiffAt (Ω.isOpen.mem_nhds hx)) (D i)]
      exact hpde t ht x hx i, hbc⟩,
   fun ⟨hreg, _, hpde, hbc⟩ ↦ ⟨hreg, fun t ht x hx i ↦ by
      have h1 := hpde t ht x hx i
      rwa [spatialDiv_const_smul_gradient ((hreg t ht i).contDiffAt (Ω.isOpen.mem_nhds hx)) (D i)]
        at h1, hbc⟩⟩

omit T in
/-- Equivalence between `IsParameterizedSteadyState` and `IsHeterogeneousSteadyState`. -/
theorem isParameterizedSteadyState_iff_isHeterogeneousSteadyState
    (uStar : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    IsParameterizedSteadyState Ω n D γ Fhat G θ uStar ↔
      IsHeterogeneousSteadyState Ω n (fun _ ↦ D) γ (fun v x ↦ Fhat v + θ • G v x) uStar := by
  have h := satisfiesParameterizedRDE_iff_satisfiesHeterogeneousRDE (T := {0}) (Ω := Ω) (n := n)
    (D := D) (γ := γ) (Fhat := Fhat) (G := G) (θ := θ) (fun _ ↦ uStar)
  rwa [satisfiesParameterizedRDE_constTime_iff (Set.singleton_nonempty 0),
    satisfiesHeterogeneousRDE_constTime_iff (Set.singleton_nonempty 0)] at h

/-- At $\theta = 0$, `SatisfiesParameterizedRDE` reduces to `SatisfiesHomogeneousRDE` for
$\hat{\mathbf{F}}$. -/
theorem satisfiesParameterizedRDE_zero_iff
    (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    SatisfiesParameterizedRDE Ω T n D γ Fhat G 0 u ↔ SatisfiesHomogeneousRDE Ω T n D γ Fhat u := by
  simp [satisfiesParameterizedRDE_iff, satisfiesHomogeneousRDE_iff]

/-- At $\theta = 0$, a constant state satisfies `IsParameterizedSteadyState` on nonempty $\Omega$
with $\gamma \ne 0$ iff $\hat{\mathbf{F}}(\mathbf{u}^\star) = \mathbf{0}$. -/
theorem isParameterizedSteadyState_zero_const_iff {uStar : Fin Ns → ℝ}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (hγ : γ ≠ 0) :
    IsParameterizedSteadyState Ω n D γ Fhat G 0 (fun _ ↦ uStar) ↔
      IsHomogeneousSteadyState Fhat uStar := by
  rw [← satisfiesParameterizedRDE_constTime_iff (T := {0}) (Set.singleton_nonempty 0),
    satisfiesParameterizedRDE_zero_iff,
    satisfiesHomogeneousRDE_const_iff (Set.singleton_nonempty 0) hΩ hγ]

/-- At $\theta = 1$, `SatisfiesParameterizedRDE` recovers the full heterogeneous system. -/
theorem satisfiesParameterizedRDE_one_iff (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    SatisfiesParameterizedRDE Ω T n D γ Fhat G 1 u ↔
      SatisfiesHeterogeneousRDE Ω T n (fun _ ↦ D) γ (fun v x ↦ Fhat v + G v x) u := by
  simpa using satisfiesParameterizedRDE_iff_satisfiesHeterogeneousRDE (Ω := Ω) (T := T) (n := n)
    (D := D) (γ := γ) (Fhat := Fhat) (G := G) (θ := 1) u

omit T in
/-- At $\theta = 1$, `IsParameterizedSteadyState` recovers the full heterogeneous steady-state
problem. -/
theorem isParameterizedSteadyState_one_iff (uStar : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    IsParameterizedSteadyState Ω n D γ Fhat G 1 uStar ↔
      IsHeterogeneousSteadyState Ω n (fun _ ↦ D) γ (fun v x ↦ Fhat v + G v x) uStar := by
  simpa using isParameterizedSteadyState_iff_isHeterogeneousSteadyState (Ω := Ω) (n := n)
    (D := D) (γ := γ) (Fhat := Fhat) (G := G) (θ := 1) uStar

/-- Absorbing $\theta$ into $\mathbf{G}' = \theta \mathbf{G}$ reduces `SatisfiesParameterizedRDE`
at $\theta$ to parameter $1$. -/
theorem satisfiesParameterizedRDE_absorb (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    SatisfiesParameterizedRDE Ω T n D γ Fhat G θ u ↔
      SatisfiesParameterizedRDE Ω T n D γ Fhat (fun v x ↦ θ • G v x) 1 u := by
  simp [satisfiesParameterizedRDE_iff]

omit T in
/-- Steady-state absorption of $\theta$ into $\mathbf{G}' = \theta \mathbf{G}$. -/
theorem isParameterizedSteadyState_absorb (uStar : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    IsParameterizedSteadyState Ω n D γ Fhat G θ uStar ↔
      IsParameterizedSteadyState Ω n D γ Fhat (fun v x ↦ θ • G v x) 1 uStar := by
  simp [isParameterizedSteadyState_iff]

end Parameterized

/-! ### General nonlinear parameterizations -/

section NonlinearParameterized

variable {d Ns : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (T : Set ℝ)
  (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (D : Fin Ns → ℝ) (γ : ℝ) (Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ))
  (Gθ : (Fin Ns → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ → (Fin Ns → ℝ)) (θ : ℝ)

omit T in
/-- Steady-state problem for a general nonlinear parameterization
$\hat{\mathbf{F}}(\mathbf{u}) + \mathbf{G}(\mathbf{u}, \mathbf{x}; \theta)$ with Neumann boundary
conditions. -/
def IsNonlinearParameterizedSteadyState
    (uStar : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) : Prop :=
  IsParameterizedSteadyState Ω n D γ Fhat (fun v x ↦ Gθ v x θ) 1 uStar

omit T in
@[simp, grind =] theorem isNonlinearParameterizedSteadyState_iff
    (uStar : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    IsNonlinearParameterizedSteadyState Ω n D γ Fhat Gθ θ uStar ↔
      IsParameterizedSteadyState Ω n D γ Fhat (fun v x ↦ Gθ v x θ) 1 uStar := by rfl

/-- Time-dependent reaction-diffusion system for a general nonlinear parameterization
$\hat{\mathbf{F}}(\mathbf{u}) + \mathbf{G}(\mathbf{u}, \mathbf{x}; \theta)$ with Neumann boundary
conditions. -/
def SatisfiesNonlinearParameterizedRDE
    (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) : Prop :=
  SatisfiesParameterizedRDE Ω T n D γ Fhat (fun v x ↦ Gθ v x θ) 1 u

@[simp, grind =] theorem satisfiesNonlinearParameterizedRDE_iff
    (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    SatisfiesNonlinearParameterizedRDE Ω T n D γ Fhat Gθ θ u ↔
      SatisfiesParameterizedRDE Ω T n D γ Fhat (fun v x ↦ Gθ v x θ) 1 u := by rfl

variable {Ω T n D γ Fhat Gθ θ}

/-- When $\mathbf{G}(\mathbf{u}, \mathbf{x}; 0) = \mathbf{0}$ on $\Omega$, the nonlinear
parameterized system at $\theta = 0$ recovers the homogeneous system for $\hat{\mathbf{F}}$. -/
theorem satisfiesNonlinearParameterizedRDE_zero_iff
    (hG0 : ∀ v, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), Gθ v x 0 = 0)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    SatisfiesNonlinearParameterizedRDE Ω T n D γ Fhat Gθ 0 u ↔
      SatisfiesHomogeneousRDE Ω T n D γ Fhat u := by
  rw [satisfiesNonlinearParameterizedRDE_iff, satisfiesParameterizedRDE_iff,
    satisfiesHomogeneousRDE_iff]
  refine and_congr Iff.rfl (and_congr ⟨fun h t ht x hx i ↦ ?_, fun h t ht x hx i ↦ ?_⟩ Iff.rfl)
  · have h1 := h t ht x hx i
    rwa [show Gθ (u t x) x 0 i = 0 by simpa using congrFun (hG0 (u t x) x hx) i,
      one_mul, add_zero] at h1
  · rw [show Gθ (u t x) x 0 i = 0 by simpa using congrFun (hG0 (u t x) x hx) i,
      one_mul, add_zero]
    exact h t ht x hx i

/-- When $\hat{\mathbf{F}}(\mathbf{u}) + \mathbf{G}(\mathbf{u}, \mathbf{x}; 1) =
\mathbf{F}(\mathbf{u}, \mathbf{x})$ on $\Omega$, the nonlinear parameterized system at $\theta = 1$
recovers the full heterogeneous system for $\mathbf{F}$. -/
theorem satisfiesNonlinearParameterizedRDE_one_iff
    {F : (Fin Ns → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)}
    (hG1 : ∀ v, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), Fhat v + Gθ v x 1 = F v x)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    SatisfiesNonlinearParameterizedRDE Ω T n D γ Fhat Gθ 1 u ↔
      SatisfiesHeterogeneousRDE Ω T n (fun _ ↦ D) γ F u := by
  rw [satisfiesNonlinearParameterizedRDE_iff, satisfiesParameterizedRDE_one_iff]
  simp only [satisfiesHeterogeneousRDE_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr ⟨fun h t ht x hx i ↦ ?_, fun h t ht x hx i ↦ ?_⟩ Iff.rfl))
  · have h1 := h t ht x hx i
    have hsum : (Fhat (u t x) + Gθ (u t x) x 1) i = F (u t x) x i :=
      congrFun (hG1 (u t x) x hx) i
    rwa [hsum] at h1
  · have hsum : (Fhat (u t x) + Gθ (u t x) x 1) i = F (u t x) x i :=
      congrFun (hG1 (u t x) x hx) i
    rw [hsum]
    exact h t ht x hx i

/-- Linear scaling $\mathbf{G}(\mathbf{u}, \mathbf{x}; \theta) = \theta \mathbf{G}_1(\mathbf{u},
\mathbf{x})$ reduces `SatisfiesNonlinearParameterizedRDE` to `SatisfiesParameterizedRDE`. -/
theorem satisfiesNonlinearParameterizedRDE_linear_iff
    (G1 : (Fin Ns → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    SatisfiesNonlinearParameterizedRDE Ω T n D γ Fhat (fun v x τ ↦ τ • G1 v x) θ u ↔
      SatisfiesParameterizedRDE Ω T n D γ Fhat G1 θ u :=
  (satisfiesParameterizedRDE_absorb u).symm

end NonlinearParameterized

/-! ### Canonical spatial-average decomposition -/

section Decomposition

variable {d Ns : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
  (F : (Fin Ns → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ))

/-- Spatial average reaction $\hat{\mathbf{F}}(\mathbf{u}) = |\Omega|^{-1} \int_\Omega
\mathbf{F}(\mathbf{u}, \mathbf{x}) \, d\mathbf{x}$. -/
def avgReaction (u : Fin Ns → ℝ) : Fin Ns → ℝ :=
  (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal⁻¹ •
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F u x

theorem avgReaction_def (u : Fin Ns → ℝ) : avgReaction Ω F u =
    (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal⁻¹ •
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F u x := by rfl

@[simp, grind =] theorem avgReaction_apply (u : Fin Ns → ℝ) (i : Fin Ns) :
    avgReaction Ω F u i = (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal⁻¹ *
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F u x) i := by rfl

/-- `avgReaction` coincides with Mathlib's set average `⨍ x in Ω, F u x`. -/
theorem avgReaction_eq_setAverage (u : Fin Ns → ℝ) :
    avgReaction Ω F u = ⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F u x := by
  rw [avgReaction_def, MeasureTheory.setAverage_eq, Measure.real_def]

/-- Heterogeneous fluctuation $\mathbf{G}(\mathbf{u}, \mathbf{x}) =
\mathbf{F}(\mathbf{u}, \mathbf{x}) - \hat{\mathbf{F}}(\mathbf{u})$. -/
def hetFluctuation (u : Fin Ns → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin Ns → ℝ :=
  F u x - avgReaction Ω F u

theorem hetFluctuation_def (u : Fin Ns → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hetFluctuation Ω F u x = F u x - avgReaction Ω F u := by rfl

@[simp, grind =] theorem hetFluctuation_apply
    (u : Fin Ns → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin Ns) :
    hetFluctuation Ω F u x i = F u x i - avgReaction Ω F u i := by rfl

@[simp] theorem avgReaction_add_hetFluctuation (u : Fin Ns → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    avgReaction Ω F u + hetFluctuation Ω F u x = F u x := add_sub_cancel _ _

variable {Ω F}

/-- Under finite nonzero volume and integrability on $\Omega$, `hetFluctuation` integrates to
zero. -/
theorem integral_hetFluctuation_eq_zero {u : Fin Ns → ℝ}
    (hvol : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal)
    (hF : IntegrableOn (F u) (Ω : Set _) volume) :
    ∫ x in (Ω : Set _), hetFluctuation Ω F u x = 0 := by
  have hfin := (ENNReal.toReal_pos_iff.mp hvol).2.ne
  simp_rw [hetFluctuation_def]
  rw [integral_sub hF (integrableOn_const hfin), setIntegral_const,
    show volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) • avgReaction Ω F u =
      ∫ x in (Ω : Set _), F u x by rw [avgReaction_def, Measure.real_def, smul_inv_smul₀ hvol.ne'],
    sub_self]

/-- Uniqueness of the zero-mean decomposition on an open set $\Omega$ of finite nonzero volume. -/
theorem eq_avgReaction_and_hetFluctuation_of_integral_eq_zero
    {u Fhat_u : Fin Ns → ℝ} {G_u : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)}
    (hvol : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal)
    (hG_int : IntegrableOn G_u (Ω : Set _) volume) (hG_mean : ∫ x in (Ω : Set _), G_u x = 0)
    (hdecomp : ∀ x ∈ (Ω : Set _), F u x = Fhat_u + G_u x) :
    Fhat_u = avgReaction Ω F u ∧ ∀ x ∈ (Ω : Set _), G_u x = hetFluctuation Ω F u x := by
  have hfin := (ENNReal.toReal_pos_iff.mp hvol).2.ne
  have hint : ∫ x in (Ω : Set _), F u x =
      (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal • Fhat_u := by
    rw [setIntegral_congr_fun Ω.isOpen.measurableSet hdecomp,
      integral_add (integrableOn_const hfin) hG_int, setIntegral_const, hG_mean, add_zero,
      Measure.real_def]
  have hFhat : Fhat_u = avgReaction Ω F u := by rw [avgReaction_def, hint, inv_smul_smul₀ hvol.ne']
  exact ⟨hFhat, fun x hx ↦ by rw [hetFluctuation_def, hdecomp x hx, ← hFhat, add_sub_cancel_left]⟩

/-- For $\mathbf{F}(\mathbf{u}, \mathbf{x}) = \mathbf{F}_0(\mathbf{u}) + \mathbf{S}(\mathbf{x})$,
`avgReaction` shifts $\mathbf{F}_0(\mathbf{u})$ by the spatial mean of $\mathbf{S}$. -/
theorem avgReaction_of_additive_source {F0 : (Fin Ns → ℝ) → (Fin Ns → ℝ)}
    {S : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)} {u : Fin Ns → ℝ}
    (hvol : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal)
    (hS_int : IntegrableOn S (Ω : Set _) volume) (hadd : ∀ x ∈ (Ω : Set _), F u x = F0 u + S x) :
    avgReaction Ω F u = F0 u + (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal⁻¹ •
        ∫ x in (Ω : Set _), S x := by
  have hfin := (ENNReal.toReal_pos_iff.mp hvol).2.ne
  rw [avgReaction_def, setIntegral_congr_fun Ω.isOpen.measurableSet hadd,
    integral_add (integrableOn_const hfin) hS_int, setIntegral_const, Measure.real_def,
    smul_add, inv_smul_smul₀ hvol.ne']

/-- For $\mathbf{F}(\mathbf{u}, \mathbf{x}) = \mathbf{F}_0(\mathbf{u}) + \mathbf{S}(\mathbf{x})$,
`hetFluctuation` equals the centered spatial source. -/
theorem hetFluctuation_of_additive_source {F0 : (Fin Ns → ℝ) → (Fin Ns → ℝ)}
    {S : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)} {u : Fin Ns → ℝ}
    (hvol : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal)
    (hS_int : IntegrableOn S (Ω : Set _) volume) (hadd : ∀ x ∈ (Ω : Set _), F u x = F0 u + S x)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set _)) :
    hetFluctuation Ω F u x = S x - (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal⁻¹ •
        ∫ y in (Ω : Set _), S y := by
  rw [hetFluctuation_def, hadd x hx, avgReaction_of_additive_source hvol hS_int hadd,
    add_sub_add_left_eq_sub]

/-- When $\mathbf{F}(\mathbf{u}, \mathbf{x}) = \mathbf{F}_0(\mathbf{u}) + \mathbf{G}(\mathbf{x})$
with zero-mean integrable $\mathbf{G}$, `avgReaction` recovers $\mathbf{F}_0(\mathbf{u})$. -/
theorem avgReaction_of_additive {F0 : (Fin Ns → ℝ) → (Fin Ns → ℝ)}
    {G : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)} {u : Fin Ns → ℝ}
    (hvol : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal)
    (hG_int : IntegrableOn G (Ω : Set _) volume) (hG_mean : ∫ x in (Ω : Set _), G x = 0)
    (hadd : ∀ x ∈ (Ω : Set _), F u x = F0 u + G x) : avgReaction Ω F u = F0 u := by
  rw [avgReaction_of_additive_source hvol hG_int hadd, hG_mean, smul_zero, add_zero]

/-- When $\mathbf{F}(\mathbf{u}, \mathbf{x}) = \mathbf{F}_0(\mathbf{u}) + \mathbf{G}(\mathbf{x})$
with zero-mean integrable $\mathbf{G}$, `hetFluctuation` recovers $\mathbf{G}(\mathbf{x})$ on
$\Omega$. -/
theorem hetFluctuation_of_additive {F0 : (Fin Ns → ℝ) → (Fin Ns → ℝ)}
    {G : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)} {u : Fin Ns → ℝ}
    (hvol : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal)
    (hG_int : IntegrableOn G (Ω : Set _) volume) (hG_mean : ∫ x in (Ω : Set _), G x = 0)
    (hadd : ∀ x ∈ (Ω : Set _), F u x = F0 u + G x)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set _)) : hetFluctuation Ω F u x = G x := by
  rw [hetFluctuation_of_additive_source hvol hG_int hadd hx, hG_mean, smul_zero, sub_zero]

/-- Parameterization invariance: for every $\theta \in \mathbb{R}$,
$\hat{\mathbf{F}}(\mathbf{u}) + \theta \mathbf{G}(\mathbf{u}, \mathbf{x})$ has the same
average reaction $\hat{\mathbf{F}}$ and fluctuation $\theta \mathbf{G}$. -/
theorem avgReaction_and_hetFluctuation_parameterized {u : Fin Ns → ℝ} (θ : ℝ)
    (hvol : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal)
    (hF : IntegrableOn (F u) (Ω : Set _) volume) :
    avgReaction Ω (fun v x ↦ avgReaction Ω F v + θ • hetFluctuation Ω F v x) u =
      avgReaction Ω F u ∧
    hetFluctuation Ω (fun v x ↦ avgReaction Ω F v + θ • hetFluctuation Ω F v x) u =
      fun x ↦ θ • hetFluctuation Ω F u x := by
  have hfin := (ENNReal.toReal_pos_iff.mp hvol).2.ne
  have hθ_int : IntegrableOn (fun x ↦ θ • hetFluctuation Ω F u x) (Ω : Set _) volume :=
    (hF.sub (integrableOn_const hfin)).smul θ
  have hθ_mean : ∫ x in (Ω : Set _), θ • hetFluctuation Ω F u x = 0 := by
    rw [integral_smul, integral_hetFluctuation_eq_zero hvol hF, smul_zero]
  have havg := avgReaction_of_additive hvol hθ_int hθ_mean (F := fun v x ↦
    avgReaction Ω F v + θ • hetFluctuation Ω F v x) (F0 := avgReaction Ω F) (u := u)
    fun _ _ ↦ rfl
  exact ⟨havg, funext fun x ↦ by rw [hetFluctuation_def, havg, add_sub_cancel_left]⟩

end Decomposition

/-! ### Spatially-dependent Turing base state via steady-state continuation -/

section TuringBaseState

variable {d Ns : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
  (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (D : Fin Ns → ℝ) (γ : ℝ) (Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ))
  (G : (Fin Ns → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ))

/-- A steady-state continuation branch $\theta \mapsto \mathbf{u}^\star_\theta$ on $[0, 1]$
connecting a homogeneous root $\mathbf{u}_0 \in \mathbb{R}^{N_s}$ ($\hat{\mathbf{F}}(\mathbf{u}_0)
= \mathbf{0}$) continuously from $\theta = 0$ across $(0, 1]$ with $C^1$ regularity on
$\Omega \times (0, 1]$ and steady-state satisfaction on $(0, 1]$. -/
def IsTuringBaseStateBranch (u0 : Fin Ns → ℝ)
    (uBranch : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) : Prop :=
  IsHomogeneousSteadyState Fhat u0 ∧
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ uBranch p.2 p.1)
    ((Ω : Set _) ×ˢ Icc (0 : ℝ) 1) ∧
  ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ uBranch p.2 p.1)
    ((Ω : Set _) ×ˢ Ioc (0 : ℝ) 1) ∧
  (∀ θ ∈ Ioc (0 : ℝ) 1, IsParameterizedSteadyState Ω n D γ Fhat G θ (uBranch θ)) ∧
  (∀ x ∈ (Ω : Set _), uBranch 0 x = u0)

@[simp, grind =]
theorem isTuringBaseStateBranch_iff (u0 : Fin Ns → ℝ)
    (uBranch : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    IsTuringBaseStateBranch Ω n D γ Fhat G u0 uBranch ↔
      IsHomogeneousSteadyState Fhat u0 ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ uBranch p.2 p.1)
        ((Ω : Set _) ×ˢ Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ uBranch p.2 p.1)
        ((Ω : Set _) ×ˢ Ioc (0 : ℝ) 1) ∧
      (∀ θ ∈ Ioc (0 : ℝ) 1, IsParameterizedSteadyState Ω n D γ Fhat G θ (uBranch θ)) ∧
      (∀ x ∈ (Ω : Set _), uBranch 0 x = u0) := by rfl

/-- Spatially-dependent Turing base state $\mathbf{u}^\star_1$ associated with a uniform base state
$\mathbf{u}_0 \in \mathbb{R}^{N_s}$ satisfying $\hat{\mathbf{F}}(\mathbf{u}_0) = \mathbf{0}$:
there exists a continuation branch `uBranch` satisfying `IsTuringBaseStateBranch` with terminal
profile `uBranch 1 = u1`. -/
def IsTuringBaseState (u0 : Fin Ns → ℝ)
    (u1 : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) : Prop :=
  ∃ uBranch : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ),
    IsTuringBaseStateBranch Ω n D γ Fhat G u0 uBranch ∧ uBranch 1 = u1

@[simp, grind =]
theorem isTuringBaseState_iff (u0 : Fin Ns → ℝ)
    (u1 : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)) :
    IsTuringBaseState Ω n D γ Fhat G u0 u1 ↔
      ∃ uBranch : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ),
        IsTuringBaseStateBranch Ω n D γ Fhat G u0 uBranch ∧ uBranch 1 = u1 := by rfl

variable {Ω n D γ Fhat G}

/-- The anchor $\mathbf{u}_0$ of any Turing base state satisfies $\hat{\mathbf{F}}(\mathbf{u}_0) =
\mathbf{0}$. -/
theorem IsTuringBaseState.isHomogeneousSteadyState {u0 : Fin Ns → ℝ}
    {u1 : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)}
    (h : IsTuringBaseState Ω n D γ Fhat G u0 u1) :
    IsHomogeneousSteadyState Fhat u0 := by
  rcases h with ⟨_, hb, _⟩
  exact hb.1

/-- Every Turing base state solves the parameterized steady-state problem at $\theta = 1$. -/
theorem IsTuringBaseState.isParameterizedSteadyState_one {u0 : Fin Ns → ℝ}
    {u1 : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)}
    (h : IsTuringBaseState Ω n D γ Fhat G u0 u1) :
    IsParameterizedSteadyState Ω n D γ Fhat G 1 u1 := by
  rcases h with ⟨uBranch, hb, rfl⟩
  exact hb.2.2.2.1 1 ⟨zero_lt_one, le_rfl⟩

/-- Every Turing base state is a steady state of the full heterogeneous reaction-diffusion system
with reaction $\hat{\mathbf{F}}(\mathbf{u}) + \mathbf{G}(\mathbf{u}, \mathbf{x})$. -/
theorem IsTuringBaseState.isHeterogeneousSteadyState {u0 : Fin Ns → ℝ}
    {u1 : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)}
    (h : IsTuringBaseState Ω n D γ Fhat G u0 u1) :
    IsHeterogeneousSteadyState Ω n (fun _ ↦ D) γ (fun v x ↦ Fhat v + G v x) u1 :=
  (isParameterizedSteadyState_one_iff u1).mp h.isParameterizedSteadyState_one

/-- Classical recovery: when the heterogeneous perturbation vanishes ($\mathbf{G} = \mathbf{0}$),
every uniform steady state $\mathbf{u}_0$ is a Turing base state associated with itself via the
constant continuation branch. -/
theorem IsHomogeneousSteadyState.isTuringBaseState_zero_het {u0 : Fin Ns → ℝ}
    (hu0 : IsHomogeneousSteadyState Fhat u0) :
    IsTuringBaseState Ω n D γ Fhat (fun _ _ ↦ 0) u0 (fun _ ↦ u0) := by
  refine ⟨fun _ _ ↦ u0, ⟨hu0, continuousOn_const, contDiffOn_const, fun θ _ ↦ ?_, fun _ _ ↦ rfl⟩,
    rfl⟩
  refine ⟨fun _ ↦ contDiffOn_const, fun _ _ i ↦ ?_,
    fun _ _ _ ↦ ⟨differentiableAt_const _, by simp⟩⟩
  have hF0 : Fhat u0 i = 0 := congrFun hu0 i
  simp [hF0]

end TuringBaseState

end Papers.arxiv_2301_08373
