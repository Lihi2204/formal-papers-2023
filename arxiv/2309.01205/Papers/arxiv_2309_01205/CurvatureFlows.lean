module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Rigidity and
   deformation of generalized sphere packings on 3-dimensional manifolds with boundary",
   arXiv:2309.01205, https://arxiv.org/abs/2309.01205. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01205.Rigidity

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Convex.Deriv

/-!
# Combinatorial Ricci and Calabi Flows for Generalized Sphere Packings

This module formalizes the combinatorial Ricci flow and combinatorial Calabi flow for generalized
sphere packing metrics on ideally triangulated compact 3-dimensional manifolds with boundary,
together with their local and global existence, uniqueness, and exponential convergence theory,
from Sections 1 and 5 of Xu Xu and Chao Zheng, *Rigidity and deformation of generalized sphere
packings on 3-dimensional manifolds with boundary*
(`tangential_sphere_packing.tex`).

## Main declarations

- `Papers.arxiv_2309_01205.ricciFlowField`, `Papers.arxiv_2309_01205.calabiFlowField`,
  `Papers.arxiv_2309_01205.IsRicciFlowSolutionOn`,
  `Papers.arxiv_2309_01205.IsCalabiFlowSolutionOn`,
  `Papers.arxiv_2309_01205.contDiffOn_ricciFlowField`,
  `Papers.arxiv_2309_01205.contDiffOn_calabiFlowField`,
  `Papers.arxiv_2309_01205.exists_maximal_ricciFlow`,
  `Papers.arxiv_2309_01205.exists_maximal_calabiFlow`,
  `Papers.arxiv_2309_01205.ricciFlow_unique_Ici`,
  `Papers.arxiv_2309_01205.calabiFlow_unique_Ici`: flow vector fields, solution predicates,
  $C^\infty$ smoothness on $\Omega$, maximal open-interval existence with compact escape, and
  forward uniqueness on $[0, \infty)$.
- `Papers.arxiv_2309_01205.exists_metric_of_ricciFlow_tendsto`,
  `Papers.arxiv_2309_01205.exists_metric_of_calabiFlow_tendsto`,
  `Papers.arxiv_2309_01205.hasFDerivAt_ricciFlowField`,
  `Papers.arxiv_2309_01205.hasFDerivAt_calabiFlowField_at_eq`,
  `Papers.arxiv_2309_01205.exists_delta_ricciFlow_global_expConv`,
  `Papers.arxiv_2309_01205.exists_delta_calabiFlow_global_expConv`,
  `Papers.arxiv_2309_01205.exists_delta_ricci_and_calabi_global_expConv`,
  `Papers.arxiv_2309_01205.exists_delta_ricci_and_calabi_global_expConv_l2`: asymptotic limit
  characterizations, equilibrium linearizations $\Lambda(\overline{r})$ and
  $-\Lambda(\overline{r})^2$, and local global-in-time exponential convergence.
- `Papers.arxiv_2309_01205.shiftedEnergyPotential`,
  `Papers.arxiv_2309_01205.contDiffOn_shiftedEnergyPotential`,
  `Papers.arxiv_2309_01205.hasFDerivAt_shiftedEnergyPotential`,
  `Papers.arxiv_2309_01205.strictConvexOn_shiftedEnergyPotential`,
  `Papers.arxiv_2309_01205.shiftedEnergyPotential_nonneg_and_bdd_sublevel`,
  `Papers.arxiv_2309_01205.hasDerivWithinAt_shiftedEnergyPotential_ricciFlow`,
  `Papers.arxiv_2309_01205.shiftedEnergyPotential_le_init_of_ricciFlow_Ico`,
  `Papers.arxiv_2309_01205.shiftedEnergyPotential_le_init_of_ricciFlow_Ici`,
  `Papers.arxiv_2309_01205.ricciFlow_le_of_sublevel_upperBound`,
  `Papers.arxiv_2309_01205.exists_upperBound_of_ricciFlow`,
  `Papers.arxiv_2309_01205.ricciLowerCurvatureBound`,
  `Papers.arxiv_2309_01205.ricciUpperCurvatureBound`,
  `Papers.arxiv_2309_01205.ricciLowerCurvatureBound_lt_ricciUpperCurvatureBound`,
  `Papers.arxiv_2309_01205.ricciLowerCurvatureBound_le_scalarCurvature`,
  `Papers.arxiv_2309_01205.ricciUpperCurvatureBound_lt_scalarCurvature_of_lt`,
  `Papers.arxiv_2309_01205.ricciFlow_global_expConv_of_curvature_le_collarBound`: shifted energy
  potential $\widetilde{G}$, uniform trajectory upper bounds, collar curvature bounds $C_1 < C_2$,
  and global Ricci flow existence, uniqueness, and exponential convergence.
- `not_isRicciFlowSolutionOn_const_two_standardFourSimplexBoundary`,
  `not_isCalabiFlowSolutionOn_const_two_standardFourSimplexBoundary`, and
  `exists_nonstationary_ricci_and_calabi_witness_standardFourSimplexBoundary`: negative and joint
  non-stationary positive witnesses on $\partial\Delta^4$ (`Fin 5`).

## Source correspondence

Read against `tangential_sphere_packing.tex`:
- `\label{Def: CCF}`, `\label{Eq: CRF}`, `\label{Eq: CCF}`, and Section 5 local existence
  (lines 193–210, 807–809): `ricciFlowField`, `calabiFlowField`, `IsRicciFlowSolutionOn`,
  `IsCalabiFlowSolutionOn`, `contDiffOn_ricciFlowField`, `contDiffOn_calabiFlowField`,
  `exists_maximal_ricciFlow`, `exists_maximal_calabiFlow`, `ricciFlow_unique_Ici`,
  `calabiFlow_unique_Ici`.
- `\label{Thm: local convergent}` and `\label{Thm: result 3}` (lines 223–227, 811–842):
  `exists_metric_of_ricciFlow_tendsto`, `exists_metric_of_calabiFlow_tendsto`,
  `hasFDerivAt_ricciFlowField`, `hasFDerivAt_calabiFlowField_at_eq`,
  `exists_delta_ricciFlow_global_expConv`, `exists_delta_calabiFlow_global_expConv`,
  `exists_delta_ricci_and_calabi_global_expConv`,
  `exists_delta_ricci_and_calabi_global_expConv_l2`.
- `\label{Thm: result 2}`(a) (lines 215–218, 907–930): `shiftedEnergyPotential`,
  `contDiffOn_shiftedEnergyPotential`, `hasFDerivAt_shiftedEnergyPotential`,
  `strictConvexOn_shiftedEnergyPotential`, `shiftedEnergyPotential_nonneg_and_bdd_sublevel`,
  `hasDerivWithinAt_shiftedEnergyPotential_ricciFlow`,
  `shiftedEnergyPotential_le_init_of_ricciFlow_Ico`,
  `shiftedEnergyPotential_le_init_of_ricciFlow_Ici`,
  `ricciFlow_le_of_sublevel_upperBound`, `exists_upperBound_of_ricciFlow`.
- `\label{Lem: key estimate}` (global scalar-curvature form) and `\label{Thm: result 2}`(b)
  (lines 219–221, 931–978): `ricciLowerCurvatureBound`, `ricciUpperCurvatureBound`,
  `ricciLowerCurvatureBound_lt_ricciUpperCurvatureBound`,
  `ricciLowerCurvatureBound_le_scalarCurvature`,
  `ricciUpperCurvatureBound_lt_scalarCurvature_of_lt`,
  `ricciFlow_global_expConv_of_curvature_le_collarBound`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2309_01205

/-! ### 1. Combinatorial Ricci Flow and Combinatorial Calabi Flow -/

section FlowHelpers

private lemma hasDerivWithinAt_Ico_iff_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {w : E} {T t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt γ w (Set.Ico 0 T) t ↔ HasDerivWithinAt γ w (Set.Ici 0) t :=
  ⟨fun hd ↦ hd.mono_of_mem_nhdsWithin (mem_of_superset
      (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds ht.2)) fun _ hr ↦ hr),
    fun hd ↦ hd.mono Set.Ico_subset_Ici_self⟩

private lemma exists_maximal_flow_admissibleSpace {V : Type*} [Fintype V]
    (K : AbstractSimplicialComplex V) {F : (V → ℝ) → (V → ℝ)}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (admissibleSpace K)) {r₀ : V → ℝ}
    (hr₀ : r₀ ∈ admissibleSpace K) :
    ∃ (J : Set ℝ) (γ : ℝ → V → ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
      (γ 0 = r₀ ∧ ∀ t ∈ J, γ t ∈ admissibleSpace K ∧ HasDerivWithinAt γ (F (γ t)) J t) ∧
      (∀ t ∈ J, HasDerivAt γ (F (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → V → ℝ), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I →
        (δ 0 = r₀ ∧ ∀ t ∈ I, δ t ∈ admissibleSpace K ∧ HasDerivWithinAt δ (F (δ t)) I t) →
        I ⊆ J ∧ Set.EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → V → ℝ), 0 < T →
        (δ 0 = r₀ ∧ ∀ t ∈ Set.Ico 0 T, δ t ∈ admissibleSpace K ∧
          HasDerivWithinAt δ (F (δ t)) (Set.Ico 0 T) t) →
        Set.Ico 0 T ⊆ J ∧ Set.EqOn δ γ (Set.Ico 0 T)) ∧
      (BddAbove J → ∀ C : Set (V → ℝ), IsCompact C → C ⊆ admissibleSpace K →
        ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ C) := by
  obtain ⟨J, γ, hJo, hJc, h0J, hγ0, hγ, huO, huI, hesc⟩ :=
    ODE.exists_maximalSolutionOn_open (isOpen_admissibleSpace K) (hF.of_le (by simp)) hr₀
  exact ⟨J, γ, hJo, hJc, h0J, ⟨hγ0, fun t ht ↦ ⟨(hγ t ht).1, (hγ t ht).2.hasDerivWithinAt⟩⟩,
    fun t ht ↦ (hγ t ht).2,
    fun I δ hIo hIc h0I hδ ↦ huO I δ hIo hIc h0I hδ.1
      (fun t ht ↦ ⟨(hδ.2 t ht).1, (hδ.2 t ht).2.hasDerivAt (hIo.mem_nhds ht)⟩),
    fun T δ hT hδ ↦ huI T δ hT hδ.1
      (fun t ht ↦ ⟨(hδ.2 t ht).1, (hasDerivWithinAt_Ico_iff_Ici ht).mp (hδ.2 t ht).2⟩), hesc⟩

end FlowHelpers

section FlowDefinitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **combinatorial Ricci flow vector field** $r \mapsto K(r) - \overline{K}$ on `V → ℝ` for
target scalar curvature `Kbar : V → ℝ` on a finite-vertex simplicial complex `K`. -/
noncomputable def ricciFlowField (K : AbstractSimplicialComplex V) (Kbar r : V → ℝ) : V → ℝ :=
  fun i ↦ scalarCurvature K r i - Kbar i

/-- Definitional equation for `ricciFlowField`. -/
theorem ricciFlowField_def (K : AbstractSimplicialComplex V) (Kbar r : V → ℝ) :
    ricciFlowField K Kbar r = fun i ↦ scalarCurvature K r i - Kbar i := rfl

/-- Coordinatewise evaluation of `ricciFlowField`. -/
@[simp, grind =]
theorem ricciFlowField_apply (K : AbstractSimplicialComplex V) (Kbar r : V → ℝ) (i : V) :
    ricciFlowField K Kbar r i = scalarCurvature K r i - Kbar i := rfl

/-- Pointwise subtraction representation of `ricciFlowField`. -/
theorem ricciFlowField_eq_sub (K : AbstractSimplicialComplex V) (Kbar r : V → ℝ) :
    ricciFlowField K Kbar r = scalarCurvature K r - Kbar := rfl

/-- The **combinatorial Calabi flow vector field** $r \mapsto -\Lambda(r)(K(r) - \overline{K})$ on
`V → ℝ` for target curvature `Kbar : V → ℝ`, where $\Lambda(r) = (\partial K_i / \partial r_j)$ is
the global curvature Jacobian (discrete Laplace operator) on `K`. -/
noncomputable def calabiFlowField (K : AbstractSimplicialComplex V) (Kbar r : V → ℝ) : V → ℝ :=
  -(curvatureJacobian K r *ᵥ (scalarCurvature K r - Kbar))

/-- Definitional equation for `calabiFlowField`. -/
theorem calabiFlowField_def (K : AbstractSimplicialComplex V) (Kbar r : V → ℝ) :
    calabiFlowField K Kbar r = -(curvatureJacobian K r *ᵥ (scalarCurvature K r - Kbar)) := rfl

/-- Coordinatewise evaluation of `calabiFlowField`. -/
@[simp, grind =]
theorem calabiFlowField_apply (K : AbstractSimplicialComplex V) (Kbar r : V → ℝ) (i : V) :
    calabiFlowField K Kbar r i =
      -∑ j : V, curvatureJacobian K r i j * (scalarCurvature K r j - Kbar j) := by
  simp [calabiFlowField_def, Matrix.mulVec, dotProduct]

/-- `IsRicciFlowSolutionOn K Kbar r₀ I γ` states that `γ : ℝ → V → ℝ` solves the combinatorial
Ricci flow $dr_i/dt = K_i(r) - \overline{K}_i$ on `I ⊆ ℝ` with `γ 0 = r₀` and
`γ t ∈ admissibleSpace K`. -/
def IsRicciFlowSolutionOn (K : AbstractSimplicialComplex V) (Kbar r₀ : V → ℝ) (I : Set ℝ)
    (γ : ℝ → V → ℝ) : Prop :=
  γ 0 = r₀ ∧ ∀ t ∈ I, γ t ∈ admissibleSpace K ∧
    HasDerivWithinAt γ (ricciFlowField K Kbar (γ t)) I t

/-- Definitional unfolding of `IsRicciFlowSolutionOn`. -/
theorem isRicciFlowSolutionOn_def (K : AbstractSimplicialComplex V) (Kbar r₀ : V → ℝ) (I : Set ℝ)
    (γ : ℝ → V → ℝ) :
    IsRicciFlowSolutionOn K Kbar r₀ I γ ↔
      γ 0 = r₀ ∧ ∀ t ∈ I, γ t ∈ admissibleSpace K ∧
        HasDerivWithinAt γ (ricciFlowField K Kbar (γ t)) I t := Iff.rfl

/-- Characterization of `IsRicciFlowSolutionOn K Kbar r₀ I γ`. -/
@[simp, grind =]
theorem isRicciFlowSolutionOn_iff {K : AbstractSimplicialComplex V} {Kbar r₀ : V → ℝ} {I : Set ℝ}
    {γ : ℝ → V → ℝ} :
    IsRicciFlowSolutionOn K Kbar r₀ I γ ↔
      γ 0 = r₀ ∧ ∀ t ∈ I, γ t ∈ admissibleSpace K ∧
        HasDerivWithinAt γ (ricciFlowField K Kbar (γ t)) I t := Iff.rfl

/-- `IsCalabiFlowSolutionOn K Kbar r₀ I γ` states that `γ : ℝ → V → ℝ` solves the combinatorial
Calabi flow $dr/dt = -\Lambda(r)(K(r) - \overline{K})$ on `I ⊆ ℝ` with `γ 0 = r₀` and
`γ t ∈ admissibleSpace K`. -/
def IsCalabiFlowSolutionOn (K : AbstractSimplicialComplex V) (Kbar r₀ : V → ℝ) (I : Set ℝ)
    (γ : ℝ → V → ℝ) : Prop :=
  γ 0 = r₀ ∧ ∀ t ∈ I, γ t ∈ admissibleSpace K ∧
    HasDerivWithinAt γ (calabiFlowField K Kbar (γ t)) I t

/-- Definitional unfolding of `IsCalabiFlowSolutionOn`. -/
theorem isCalabiFlowSolutionOn_def (K : AbstractSimplicialComplex V) (Kbar r₀ : V → ℝ) (I : Set ℝ)
    (γ : ℝ → V → ℝ) :
    IsCalabiFlowSolutionOn K Kbar r₀ I γ ↔
      γ 0 = r₀ ∧ ∀ t ∈ I, γ t ∈ admissibleSpace K ∧
        HasDerivWithinAt γ (calabiFlowField K Kbar (γ t)) I t := Iff.rfl

/-- Characterization of `IsCalabiFlowSolutionOn K Kbar r₀ I γ`. -/
@[simp, grind =]
theorem isCalabiFlowSolutionOn_iff {K : AbstractSimplicialComplex V} {Kbar r₀ : V → ℝ} {I : Set ℝ}
    {γ : ℝ → V → ℝ} :
    IsCalabiFlowSolutionOn K Kbar r₀ I γ ↔
      γ 0 = r₀ ∧ ∀ t ∈ I, γ t ∈ admissibleSpace K ∧
        HasDerivWithinAt γ (calabiFlowField K Kbar (γ t)) I t := Iff.rfl

/-- **$C^\infty$ smoothness of `ricciFlowField K Kbar` on `admissibleSpace K`**. -/
theorem contDiffOn_ricciFlowField (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] (Kbar : V → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ricciFlowField K Kbar) (admissibleSpace K) := by
  rw [funext (ricciFlowField_eq_sub K Kbar)]
  exact (contDiffOn_scalarCurvature K).sub contDiffOn_const

/-- **$C^\infty$ smoothness of `calabiFlowField K Kbar` on `admissibleSpace K`**. -/
theorem contDiffOn_calabiFlowField (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] (Kbar : V → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (calabiFlowField K Kbar) (admissibleSpace K) := by
  rw [contDiffOn_pi]; intro i
  rw [funext fun r ↦ calabiFlowField_apply K Kbar r i]
  refine ContDiffOn.neg (ContDiffOn.sum fun j _ ↦ (contDiffOn_curvatureJacobian_apply K i j).mul ?_)
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).contDiff.comp_contDiffOn
    (contDiffOn_scalarCurvature K)).sub contDiffOn_const

/-- **Local maximal open-interval existence, uniqueness, and compact escape for the combinatorial
Ricci flow** on an ideal 3-manifold triangulation `K`. -/
theorem exists_maximal_ricciFlow (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] (Kbar : V → ℝ) {r₀ : V → ℝ}
    (hr₀ : r₀ ∈ admissibleSpace K) :
    ∃ (J : Set ℝ) (γ : ℝ → V → ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ IsRicciFlowSolutionOn K Kbar r₀ J γ ∧
      (∀ t ∈ J, HasDerivAt γ (ricciFlowField K Kbar (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → V → ℝ), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I →
        IsRicciFlowSolutionOn K Kbar r₀ I δ → I ⊆ J ∧ Set.EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → V → ℝ), 0 < T → IsRicciFlowSolutionOn K Kbar r₀ (Set.Ico 0 T) δ →
        Set.Ico 0 T ⊆ J ∧ Set.EqOn δ γ (Set.Ico 0 T)) ∧
      (BddAbove J → ∀ C : Set (V → ℝ), IsCompact C → C ⊆ admissibleSpace K →
        ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ C) :=
  exists_maximal_flow_admissibleSpace K (contDiffOn_ricciFlowField K Kbar) hr₀

/-- **Local maximal open-interval existence, uniqueness, and compact escape for the combinatorial
Calabi flow** on an ideal 3-manifold triangulation `K`. -/
theorem exists_maximal_calabiFlow (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] (Kbar : V → ℝ) {r₀ : V → ℝ}
    (hr₀ : r₀ ∈ admissibleSpace K) :
    ∃ (J : Set ℝ) (γ : ℝ → V → ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ IsCalabiFlowSolutionOn K Kbar r₀ J γ ∧
      (∀ t ∈ J, HasDerivAt γ (calabiFlowField K Kbar (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → V → ℝ), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I →
        IsCalabiFlowSolutionOn K Kbar r₀ I δ → I ⊆ J ∧ Set.EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → V → ℝ), 0 < T → IsCalabiFlowSolutionOn K Kbar r₀ (Set.Ico 0 T) δ →
        Set.Ico 0 T ⊆ J ∧ Set.EqOn δ γ (Set.Ico 0 T)) ∧
      (BddAbove J → ∀ C : Set (V → ℝ), IsCompact C → C ⊆ admissibleSpace K →
        ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ C) :=
  exists_maximal_flow_admissibleSpace K (contDiffOn_calabiFlowField K Kbar) hr₀

/-- **Forward uniqueness on `[0, ∞)` for the combinatorial Ricci flow**. -/
theorem ricciFlow_unique_Ici (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {Kbar r₀ : V → ℝ} {γ₁ γ₂ : ℝ → V → ℝ} (hγ₁ : IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ₁)
    (hγ₂ : IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ₂) : Set.EqOn γ₁ γ₂ (Set.Ici 0) :=
  ODE.eqOn_Ici_of_contDiffOn_open (isOpen_admissibleSpace K)
    ((contDiffOn_ricciFlowField K Kbar).of_le (by simp)) hγ₁.2 hγ₂.2 (hγ₁.1.trans hγ₂.1.symm)

/-- **Forward uniqueness on `[0, ∞)` for the combinatorial Calabi flow**. -/
theorem calabiFlow_unique_Ici (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {Kbar r₀ : V → ℝ} {γ₁ γ₂ : ℝ → V → ℝ}
    (hγ₁ : IsCalabiFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ₁)
    (hγ₂ : IsCalabiFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ₂) : Set.EqOn γ₁ γ₂ (Set.Ici 0) :=
  ODE.eqOn_Ici_of_contDiffOn_open (isOpen_admissibleSpace K)
    ((contDiffOn_calabiFlowField K Kbar).of_le (by simp)) hγ₁.2 hγ₂.2 (hγ₁.1.trans hγ₂.1.symm)

end FlowDefinitions

/-! ### 2. Asymptotic Limit Characterization and Local Exponential Convergence -/

section LocalHelpers

private lemma tendsto_of_norm_sub_le_mul_exp_neg {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ → E} {xbar : E} {B α : ℝ} (hα : 0 < α)
    (hbound : ∀ t ∈ Set.Ici (0 : ℝ), ‖γ t - xbar‖ ≤ B * Real.exp (-α * t)) :
    Filter.Tendsto γ Filter.atTop (nhds xbar) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ B * Real.exp (-α * t)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono hbound) hexp

private lemma exists_ball_l2_globalForward_expConv_of_neg_posDef {V : Type*} [Fintype V]
    (K : AbstractSimplicialComplex V) {F : (V → ℝ) → (V → ℝ)}
    (hF : ContDiffOn ℝ 1 F (admissibleSpace K)) {rbar : V → ℝ} (hrbar : rbar ∈ admissibleSpace K)
    (hF0 : F rbar = 0) {M : Matrix V V ℝ}
    (hFM : HasFDerivAt F M.mulVecLin.toContinuousLinearMap rbar) (hM : (-M).PosDef) :
    ∃ δ_l2 > 0, ∃ α > 0, ∀ r₀ : V → ℝ, ‖WithLp.toLp 2 r₀ - WithLp.toLp 2 rbar‖ < δ_l2 →
      ∃ γ : ℝ → V → ℝ,
        (γ 0 = r₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ admissibleSpace K ∧ HasDerivAt γ (F (γ t)) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ‖WithLp.toLp 2 (γ t) - WithLp.toLp 2 rbar‖ ≤
          ‖WithLp.toLp 2 r₀ - WithLp.toLp 2 rbar‖ * Real.exp (-α * t)) ∧
        ∀ δγ : ℝ → V → ℝ, δγ 0 = r₀ →
          (∀ t ∈ Set.Ici (0 : ℝ), δγ t ∈ admissibleSpace K ∧
            HasDerivWithinAt δγ (F (δγ t)) (Set.Ici 0) t) → Set.EqOn δγ γ (Set.Ici 0) := by
  let e : EuclideanSpace ℝ V ≃L[ℝ] (V → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (V → ℝ)).toContinuousLinearEquiv
  let U : Set (EuclideanSpace ℝ V) := e ⁻¹' admissibleSpace K
  let xbar : EuclideanSpace ℝ V := e.symm rbar
  let v : EuclideanSpace ℝ V → EuclideanSpace ℝ V := fun u ↦ e.symm (F (e u))
  let A : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
    e.symm.toContinuousLinearMap.comp
      (M.mulVecLin.toContinuousLinearMap.comp e.toContinuousLinearMap)
  have hU_open : IsOpen U := (isOpen_admissibleSpace K).preimage e.continuous
  have hxbarU : xbar ∈ U := by simpa [U, xbar] using hrbar
  have hv_c1 : ContDiffOn ℝ 1 v U :=
    e.symm.contDiff.comp_contDiffOn (hF.comp e.contDiff.contDiffOn fun _ hu ↦ hu)
  have hv0 : v xbar = 0 := by simp [v, xbar, hF0]
  have hFM' : HasFDerivAt F M.mulVecLin.toContinuousLinearMap (e xbar) := by
    simpa [xbar] using hFM
  have hvA : HasFDerivAt v A xbar := e.symm.hasFDerivAt.comp xbar (hFM'.comp xbar e.hasFDerivAt)
  obtain ⟨c, hc, hray⟩ := exists_rayleigh_neg_bound_of_neg_posDef hM
  have hneg : ∀ h ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ V)), ⟪A h, h⟫ ≤ -c * ‖h‖ ^ 2 :=
    fun h _ ↦ hray h
  obtain ⟨δ_l2, hδ_l2, hexp⟩ :=
    ODE.existsUnique_globalForward_expConv_of_hasFDerivAt_negDef hU_open hv_c1 hxbarU hv0 hvA
      isClosed_univ (fun _ _ ↦ Submodule.mem_top) hc hneg
  refine ⟨δ_l2, hδ_l2, c / 2, half_pos hc, fun r₀ hr₀_lt ↦ ?_⟩
  obtain ⟨γ_l2, hγ0, hγ_sol, hγ_uniq⟩ :=
    hexp (e.symm r₀) Submodule.mem_top (by simpa [xbar, e] using hr₀_lt)
  refine ⟨fun t ↦ e (γ_l2 t), ⟨by simp [hγ0], fun t ht ↦ ⟨(hγ_sol t ht).1,
      (e.hasFDerivAt.comp_hasDerivAt t (hγ_sol t ht).2.2.1).congr_deriv (by simp [v])⟩⟩,
    fun t ht ↦ by simpa [xbar, e] using (hγ_sol t ht).2.2.2,
    fun δγ hδγ0 hδγ t ht ↦ ?_⟩
  have hδ_l2_sol : ∀ s ∈ Set.Ici (0 : ℝ), e.symm (δγ s) ∈ U ∧
      HasDerivWithinAt (fun τ ↦ e.symm (δγ τ)) (v (e.symm (δγ s))) (Set.Ici 0) s :=
    fun s hs ↦ ⟨by simpa [U] using (hδγ s hs).1,
      (e.symm.hasFDerivAt.comp_hasDerivWithinAt s (hδγ s hs).2).congr_deriv (by simp [v])⟩
  exact (e.apply_symm_apply (δγ t)).symm.trans
    (congrArg e (hγ_uniq (fun τ ↦ e.symm (δγ τ)) (by simp [hδγ0]) hδ_l2_sol ht))

end LocalHelpers

section LocalConvergence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Asymptotic limit characterization for the combinatorial Ricci flow**: if a global forward
Ricci flow solution `γ` converges as $t \to +\infty$ to `rbar ∈ admissibleSpace K`, then `rbar` is
a generalized sphere packing metric with combinatorial scalar curvature `Kbar`. -/
theorem exists_metric_of_ricciFlow_tendsto (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {Kbar r₀ rbar : V → ℝ} {γ : ℝ → V → ℝ}
    (hsol : IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ) (hrbar : rbar ∈ admissibleSpace K)
    (htend : Filter.Tendsto γ Filter.atTop (nhds rbar)) :
    IsGeneralizedSpherePackingMetric K rbar ∧ scalarCurvature K rbar = Kbar := by
  have hcont : ContinuousAt (ricciFlowField K Kbar) rbar :=
    (contDiffOn_ricciFlowField K Kbar).continuousOn.continuousAt
      ((isOpen_admissibleSpace K).mem_nhds hrbar)
  have hzero : ricciFlowField K Kbar rbar = 0 :=
    eq_zero_of_tendsto_of_hasDerivWithinAt_Ici (fun t ht ↦ (hsol.2 t ht).2) htend
      (hcont.tendsto.comp htend)
  refine ⟨mem_admissibleSpace_iff.mp hrbar, funext fun i ↦ ?_⟩
  have hi := congrFun hzero i
  rw [ricciFlowField_apply, Pi.zero_apply] at hi
  linarith

/-- **Asymptotic limit characterization for the combinatorial Calabi flow**: if a global forward
Calabi flow solution `γ` converges as $t \to +\infty$ to `rbar ∈ admissibleSpace K`, then `rbar` is
a generalized sphere packing metric with combinatorial scalar curvature `Kbar`. -/
theorem exists_metric_of_calabiFlow_tendsto (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {Kbar r₀ rbar : V → ℝ} {γ : ℝ → V → ℝ}
    (hsol : IsCalabiFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ) (hrbar : rbar ∈ admissibleSpace K)
    (htend : Filter.Tendsto γ Filter.atTop (nhds rbar)) :
    IsGeneralizedSpherePackingMetric K rbar ∧ scalarCurvature K rbar = Kbar := by
  have hcont : ContinuousAt (calabiFlowField K Kbar) rbar :=
    (contDiffOn_calabiFlowField K Kbar).continuousOn.continuousAt
      ((isOpen_admissibleSpace K).mem_nhds hrbar)
  have hzero : calabiFlowField K Kbar rbar = 0 :=
    eq_zero_of_tendsto_of_hasDerivWithinAt_Ici (fun t ht ↦ (hsol.2 t ht).2) htend
      (hcont.tendsto.comp htend)
  rw [calabiFlowField_def, neg_eq_zero] at hzero
  exact ⟨mem_admissibleSpace_iff.mp hrbar, sub_eq_zero.mp
    ((bijective_mulVec_of_neg_posDef (neg_curvatureJacobian_posDef K hrbar)).1
      (hzero.trans (Matrix.mulVec_zero _).symm))⟩

/-- **Fréchet derivative of `ricciFlowField K Kbar`**: at every `r ∈ admissibleSpace K`, the
linearization of `ricciFlowField K Kbar` is multiplication by `curvatureJacobian K r`. -/
theorem hasFDerivAt_ricciFlowField (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] (Kbar : V → ℝ) {r : V → ℝ} (hr : r ∈ admissibleSpace K) :
    HasFDerivAt (ricciFlowField K Kbar)
      (curvatureJacobian K r).mulVecLin.toContinuousLinearMap r := by
  rw [funext (ricciFlowField_eq_sub K Kbar)]
  exact (hasFDerivAt_scalarCurvature K hr).sub_const Kbar

/-- **Equilibrium Fréchet derivative of `calabiFlowField K Kbar`**: at `rbar ∈ admissibleSpace K`
with `scalarCurvature K rbar = Kbar`, the linearization of `calabiFlowField K Kbar` is
multiplication by `-(curvatureJacobian K rbar * curvatureJacobian K rbar)`. -/
theorem hasFDerivAt_calabiFlowField_at_eq (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {Kbar rbar : V → ℝ}
    (hrbar : rbar ∈ admissibleSpace K) (hKbar : scalarCurvature K rbar = Kbar) :
    HasFDerivAt (calabiFlowField K Kbar)
      (-(curvatureJacobian K rbar * curvatureJacobian K rbar)).mulVecLin.toContinuousLinearMap
      rbar := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  rw [funext fun r ↦ calabiFlowField_apply K Kbar r i]
  have hterm : ∀ j ∈ (Finset.univ : Finset V),
      HasFDerivAt (fun r ↦ curvatureJacobian K r i j * (scalarCurvature K r j - Kbar j))
        (curvatureJacobian K rbar i j •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).comp
            (curvatureJacobian K rbar).mulVecLin.toContinuousLinearMap)) rbar := by
    intro j _
    have hf : DifferentiableAt ℝ (fun r ↦ curvatureJacobian K r i j) rbar :=
      ((contDiffOn_curvatureJacobian_apply K i j).contDiffAt
        ((isOpen_admissibleSpace K).mem_nhds hrbar)).differentiableAt (by simp)
    have hg : HasFDerivAt (fun r ↦ scalarCurvature K r j - Kbar j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).comp
          (curvatureJacobian K rbar).mulVecLin.toContinuousLinearMap) rbar :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).hasFDerivAt.comp rbar
        (hasFDerivAt_scalarCurvature K hrbar)).sub_const (Kbar j)
    have hgz : scalarCurvature K rbar j - Kbar j = 0 := by rw [hKbar, sub_self]
    exact (hf.hasFDerivAt.mul hg).congr_fderiv (by ext v; simp [hgz])
  refine (HasFDerivAt.fun_sum hterm).neg.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_neg, Pi.neg_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_delta_sup_of_neg_posDef (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {F : (V → ℝ) → (V → ℝ)}
    (hF : ContDiffOn ℝ 1 F (admissibleSpace K)) {rbar : V → ℝ} (hrbar : rbar ∈ admissibleSpace K)
    (hF0 : F rbar = 0) {M : Matrix V V ℝ}
    (hFM : HasFDerivAt F M.mulVecLin.toContinuousLinearMap rbar) (hM : (-M).PosDef) :
    ∃ δ > 0, ∃ α > 0, ∃ C > 0, ∀ r₀ ∈ admissibleSpace K,
      ‖scalarCurvature K r₀ - scalarCurvature K rbar‖ < δ →
      ∃ γ : ℝ → V → ℝ,
        (γ 0 = r₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ admissibleSpace K ∧
          HasDerivWithinAt γ (F (γ t)) (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ‖γ t - rbar‖ ≤ C * ‖r₀ - rbar‖ * Real.exp (-α * t)) ∧
        Filter.Tendsto γ Filter.atTop (nhds rbar) ∧
        ∀ δγ : ℝ → V → ℝ, (δγ 0 = r₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ), δγ t ∈ admissibleSpace K ∧
          HasDerivWithinAt δγ (F (δγ t)) (Set.Ici 0) t) → Set.EqOn δγ γ (Set.Ici 0) := by
  let e : EuclideanSpace ℝ V ≃L[ℝ] (V → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (V → ℝ)).toContinuousLinearEquiv
  let eL : EuclideanSpace ℝ V →L[ℝ] (V → ℝ) := e.toContinuousLinearMap
  let eInv : (V → ℝ) →L[ℝ] EuclideanSpace ℝ V := e.symm.toContinuousLinearMap
  obtain ⟨δ_l2, hδ_l2, α, hα, hl2⟩ :=
    exists_ball_l2_globalForward_expConv_of_neg_posDef K hF hrbar hF0 hFM hM
  have hden_pos : 0 < ‖eInv‖ + 1 := by positivity
  obtain ⟨δ, hδ, hpre⟩ := exists_ball_scalarCurvature_preimage_lt K hrbar (div_pos hδ_l2 hden_pos)
  let C : ℝ := ‖eL‖ * ‖eInv‖ + 1
  refine ⟨δ, hδ, α, hα, C, by positivity, fun r₀ hr₀ hK_lt ↦ ?_⟩
  have hr₀_l2 : ‖WithLp.toLp 2 r₀ - WithLp.toLp 2 rbar‖ < δ_l2 := by
    have hle : ‖WithLp.toLp 2 r₀ - WithLp.toLp 2 rbar‖ ≤ ‖eInv‖ * ‖r₀ - rbar‖ := by
      simpa [eInv, e, WithLp.toLp_sub] using eInv.le_opNorm (r₀ - rbar)
    have hlt : (‖eInv‖ + 1) * ‖r₀ - rbar‖ < δ_l2 := (lt_div_iff₀' hden_pos).mp (hpre r₀ hr₀ hK_lt)
    nlinarith [norm_nonneg (r₀ - rbar)]
  obtain ⟨γ, hγ, hγ_exp_l2, hγ_uniq⟩ := hl2 r₀ hr₀_l2
  have hγ_exp : ∀ t ∈ Set.Ici (0 : ℝ), ‖γ t - rbar‖ ≤ C * ‖r₀ - rbar‖ * Real.exp (-α * t) := by
    intro t ht
    have h1 : ‖γ t - rbar‖ ≤ ‖eL‖ * ‖WithLp.toLp 2 (γ t) - WithLp.toLp 2 rbar‖ := by
      simpa [eL, e, WithLp.ofLp_sub] using eL.le_opNorm (WithLp.toLp 2 (γ t) - WithLp.toLp 2 rbar)
    have h2 : ‖WithLp.toLp 2 r₀ - WithLp.toLp 2 rbar‖ ≤ ‖eInv‖ * ‖r₀ - rbar‖ := by
      simpa [eInv, e, WithLp.toLp_sub] using eInv.le_opNorm (r₀ - rbar)
    have h3 := mul_le_mul_of_nonneg_left (hγ_exp_l2 t ht) (norm_nonneg eL)
    have hprod : ‖eL‖ * ‖WithLp.toLp 2 r₀ - WithLp.toLp 2 rbar‖ ≤ C * ‖r₀ - rbar‖ := by
      dsimp [C]; nlinarith [norm_nonneg eL, norm_nonneg (r₀ - rbar), h2]
    exact h1.trans (h3.trans ((by ring :
      ‖eL‖ * (‖WithLp.toLp 2 r₀ - WithLp.toLp 2 rbar‖ * Real.exp (-α * t)) =
      (‖eL‖ * ‖WithLp.toLp 2 r₀ - WithLp.toLp 2 rbar‖) * Real.exp (-α * t)) ▸
      mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le))
  exact ⟨γ, ⟨hγ.1, fun t ht ↦ ⟨(hγ.2 t ht).1, (hγ.2 t ht).2.hasDerivWithinAt⟩⟩, hγ_exp,
    tendsto_of_norm_sub_le_mul_exp_neg hα hγ_exp, fun δγ hδγ ↦ hγ_uniq δγ hδγ.1 hδγ.2⟩

/-- **Local global-in-time existence, uniqueness, and exponential convergence for the combinatorial
Ricci flow** when `‖scalarCurvature K r₀ - scalarCurvature K rbar‖ < δ`. -/
theorem exists_delta_ricciFlow_global_expConv (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {Kbar rbar : V → ℝ}
    (hrbar : IsGeneralizedSpherePackingMetric K rbar) (hKbar : scalarCurvature K rbar = Kbar) :
    ∃ δ > 0, ∃ α > 0, ∃ C > 0, ∀ r₀ ∈ admissibleSpace K,
      ‖scalarCurvature K r₀ - scalarCurvature K rbar‖ < δ →
      ∃ γ : ℝ → V → ℝ, IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ‖γ t - rbar‖ ≤ C * ‖r₀ - rbar‖ * Real.exp (-α * t)) ∧
        Filter.Tendsto γ Filter.atTop (nhds rbar) ∧
        ∀ δγ : ℝ → V → ℝ, IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) δγ →
          Set.EqOn δγ γ (Set.Ici 0) := by
  have hrbar_mem : rbar ∈ admissibleSpace K := mem_admissibleSpace_iff.mpr hrbar
  have hF0 : ricciFlowField K Kbar rbar = 0 := by rw [ricciFlowField_eq_sub, hKbar, sub_self]
  exact exists_delta_sup_of_neg_posDef K ((contDiffOn_ricciFlowField K Kbar).of_le (by simp))
    hrbar_mem hF0 (hasFDerivAt_ricciFlowField K Kbar hrbar_mem)
    (neg_curvatureJacobian_posDef K hrbar_mem)

/-- **Local global-in-time existence, uniqueness, and exponential convergence for the combinatorial
Calabi flow** when `‖scalarCurvature K r₀ - scalarCurvature K rbar‖ < δ`. -/
theorem exists_delta_calabiFlow_global_expConv (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {Kbar rbar : V → ℝ}
    (hrbar : IsGeneralizedSpherePackingMetric K rbar) (hKbar : scalarCurvature K rbar = Kbar) :
    ∃ δ > 0, ∃ α > 0, ∃ C > 0, ∀ r₀ ∈ admissibleSpace K,
      ‖scalarCurvature K r₀ - scalarCurvature K rbar‖ < δ →
      ∃ γ : ℝ → V → ℝ, IsCalabiFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ‖γ t - rbar‖ ≤ C * ‖r₀ - rbar‖ * Real.exp (-α * t)) ∧
        Filter.Tendsto γ Filter.atTop (nhds rbar) ∧
        ∀ δγ : ℝ → V → ℝ, IsCalabiFlowSolutionOn K Kbar r₀ (Set.Ici 0) δγ →
          Set.EqOn δγ γ (Set.Ici 0) := by
  have hrbar_mem : rbar ∈ admissibleSpace K := mem_admissibleSpace_iff.mpr hrbar
  have hF0 : calabiFlowField K Kbar rbar = 0 := by
    rw [calabiFlowField_def, hKbar, sub_self, Matrix.mulVec_zero, neg_zero]
  have hpos : (- -(curvatureJacobian K rbar * curvatureJacobian K rbar)).PosDef := by
    rw [neg_neg]
    exact posDef_sq_of_isSymm_neg_posDef (curvatureJacobian_isSymm K rbar)
      (neg_curvatureJacobian_posDef K hrbar_mem)
  exact exists_delta_sup_of_neg_posDef K ((contDiffOn_calabiFlowField K Kbar).of_le (by simp))
    hrbar_mem hF0 (hasFDerivAt_calabiFlowField_at_eq K hrbar_mem hKbar) hpos

/-- **Joint local global-in-time existence, uniqueness, and exponential convergence (sup-norm
form)** for both the combinatorial Ricci flow and the combinatorial Calabi flow. -/
theorem exists_delta_ricci_and_calabi_global_expConv (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {Kbar rbar : V → ℝ}
    (hrbar : IsGeneralizedSpherePackingMetric K rbar) (hKbar : scalarCurvature K rbar = Kbar) :
    ∃ δ > 0, ∃ α > 0, ∃ C > 0, ∀ r₀ ∈ admissibleSpace K,
      ‖scalarCurvature K r₀ - scalarCurvature K rbar‖ < δ →
      (∃ γ_R : ℝ → V → ℝ, IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ_R ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ‖γ_R t - rbar‖ ≤ C * ‖r₀ - rbar‖ * Real.exp (-α * t)) ∧
        Filter.Tendsto γ_R Filter.atTop (nhds rbar) ∧
        ∀ δγ : ℝ → V → ℝ, IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) δγ →
          Set.EqOn δγ γ_R (Set.Ici 0)) ∧
      (∃ γ_C : ℝ → V → ℝ, IsCalabiFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ_C ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ‖γ_C t - rbar‖ ≤ C * ‖r₀ - rbar‖ * Real.exp (-α * t)) ∧
        Filter.Tendsto γ_C Filter.atTop (nhds rbar) ∧
        ∀ δγ : ℝ → V → ℝ, IsCalabiFlowSolutionOn K Kbar r₀ (Set.Ici 0) δγ →
          Set.EqOn δγ γ_C (Set.Ici 0)) := by
  obtain ⟨δ₁, hδ₁, α₁, hα₁, C₁, hC₁, hR⟩ := exists_delta_ricciFlow_global_expConv K hrbar hKbar
  obtain ⟨δ₂, hδ₂, α₂, hα₂, C₂, _, hC⟩ := exists_delta_calabiFlow_global_expConv K hrbar hKbar
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, min α₁ α₂, lt_min hα₁ hα₂, max C₁ C₂,
    lt_of_lt_of_le hC₁ (le_max_left _ _), fun r₀ hr₀ hlt ↦ ?_⟩
  obtain ⟨γ_R, hγR, hexpR, htendR, huniqR⟩ := hR r₀ hr₀ (hlt.trans_le (min_le_left _ _))
  obtain ⟨γ_C, hγC, hexpC, htendC, huniqC⟩ := hC r₀ hr₀ (hlt.trans_le (min_le_right _ _))
  have hm (Cᵢ αᵢ t : ℝ) (hCl : Cᵢ ≤ max C₁ C₂) (hαl : min α₁ α₂ ≤ αᵢ) (ht : 0 ≤ t) :
      Cᵢ * ‖r₀ - rbar‖ * Real.exp (-αᵢ * t) ≤
        max C₁ C₂ * ‖r₀ - rbar‖ * Real.exp (-min α₁ α₂ * t) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hCl (norm_nonneg _))
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
      (mul_nonneg (lt_of_lt_of_le hC₁ (le_max_left _ _)).le (norm_nonneg _))
  exact ⟨⟨γ_R, hγR, fun t ht ↦ (hexpR t ht).trans
      (hm C₁ α₁ t (le_max_left _ _) (min_le_left _ _) ht), htendR, huniqR⟩,
    ⟨γ_C, hγC, fun t ht ↦ (hexpC t ht).trans
      (hm C₂ α₂ t (le_max_right _ _) (min_le_right _ _) ht), htendC, huniqC⟩⟩

/-- **Joint local global-in-time existence, uniqueness, and exponential convergence (Euclidean
$L^2$-norm form)** for both the combinatorial Ricci flow and the combinatorial Calabi flow. -/
theorem exists_delta_ricci_and_calabi_global_expConv_l2 (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {Kbar rbar : V → ℝ}
    (hrbar : IsGeneralizedSpherePackingMetric K rbar) (hKbar : scalarCurvature K rbar = Kbar) :
    ∃ δ > 0, ∃ α > 0, ∀ r₀ ∈ admissibleSpace K,
      ‖WithLp.toLp 2 (scalarCurvature K r₀) - WithLp.toLp 2 (scalarCurvature K rbar)‖ < δ →
      (∃ γ_R : ℝ → V → ℝ, IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ_R ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ‖WithLp.toLp 2 (γ_R t) - WithLp.toLp 2 rbar‖ ≤
          ‖WithLp.toLp 2 r₀ - WithLp.toLp 2 rbar‖ * Real.exp (-α * t)) ∧
        Filter.Tendsto γ_R Filter.atTop (nhds rbar) ∧
        ∀ δγ : ℝ → V → ℝ, IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) δγ →
          Set.EqOn δγ γ_R (Set.Ici 0)) ∧
      (∃ γ_C : ℝ → V → ℝ, IsCalabiFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ_C ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ‖WithLp.toLp 2 (γ_C t) - WithLp.toLp 2 rbar‖ ≤
          ‖WithLp.toLp 2 r₀ - WithLp.toLp 2 rbar‖ * Real.exp (-α * t)) ∧
        Filter.Tendsto γ_C Filter.atTop (nhds rbar) ∧
        ∀ δγ : ℝ → V → ℝ, IsCalabiFlowSolutionOn K Kbar r₀ (Set.Ici 0) δγ →
          Set.EqOn δγ γ_C (Set.Ici 0)) := by
  have hrbar_mem : rbar ∈ admissibleSpace K := mem_admissibleSpace_iff.mpr hrbar
  have hFR0 : ricciFlowField K Kbar rbar = 0 := by rw [ricciFlowField_eq_sub, hKbar, sub_self]
  have hFC0 : calabiFlowField K Kbar rbar = 0 := by
    rw [calabiFlowField_def, hKbar, sub_self, Matrix.mulVec_zero, neg_zero]
  have hpos_sq : (- -(curvatureJacobian K rbar * curvatureJacobian K rbar)).PosDef := by
    rw [neg_neg]
    exact posDef_sq_of_isSymm_neg_posDef (curvatureJacobian_isSymm K rbar)
      (neg_curvatureJacobian_posDef K hrbar_mem)
  obtain ⟨δR, hδR, αR, hαR, hl2R⟩ := exists_ball_l2_globalForward_expConv_of_neg_posDef K
    ((contDiffOn_ricciFlowField K Kbar).of_le (by simp)) hrbar_mem hFR0
    (hasFDerivAt_ricciFlowField K Kbar hrbar_mem) (neg_curvatureJacobian_posDef K hrbar_mem)
  obtain ⟨δC, hδC, αC, hαC, hl2C⟩ := exists_ball_l2_globalForward_expConv_of_neg_posDef K
    ((contDiffOn_calabiFlowField K Kbar).of_le (by simp)) hrbar_mem hFC0
    (hasFDerivAt_calabiFlowField_at_eq K hrbar_mem hKbar) hpos_sq
  obtain ⟨δ, hδ, hpre⟩ := exists_ball_curvature_preimage_lt K hrbar_mem (lt_min hδR hδC)
  let e : EuclideanSpace ℝ V ≃L[ℝ] (V → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (V → ℝ)).toContinuousLinearEquiv
  refine ⟨δ, hδ, min αR αC, lt_min hαR hαC, fun r₀ hr₀ hK_lt ↦ ?_⟩
  have hr₀_l2 : ‖WithLp.toLp 2 r₀ - WithLp.toLp 2 rbar‖ < min δR δC := hpre r₀ hr₀ hK_lt
  obtain ⟨γ_R, hγR, hexpR, huniqR⟩ := hl2R r₀ (hr₀_l2.trans_le (min_le_left _ _))
  obtain ⟨γ_C, hγC, hexpC, huniqC⟩ := hl2C r₀ (hr₀_l2.trans_le (min_le_right _ _))
  have htend_of_l2 (γ : ℝ → V → ℝ)
      (hexp : ∀ t ∈ Set.Ici (0 : ℝ), ‖WithLp.toLp 2 (γ t) - WithLp.toLp 2 rbar‖ ≤
        ‖WithLp.toLp 2 r₀ - WithLp.toLp 2 rbar‖ * Real.exp (-min αR αC * t)) :
      Filter.Tendsto γ Filter.atTop (nhds rbar) := by
    have hl2_tend := tendsto_of_norm_sub_le_mul_exp_neg (lt_min hαR hαC) hexp
    simpa [Function.comp_def, e] using (e.continuous.tendsto (WithLp.toLp 2 rbar)).comp hl2_tend
  have hRb : ∀ t ∈ Set.Ici (0 : ℝ), ‖WithLp.toLp 2 (γ_R t) - WithLp.toLp 2 rbar‖ ≤
      ‖WithLp.toLp 2 r₀ - WithLp.toLp 2 rbar‖ * Real.exp (-min αR αC * t) := fun t ht ↦
    (hexpR t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [min_le_left αR αC, show 0 ≤ t from ht]))
      (norm_nonneg _))
  have hCb : ∀ t ∈ Set.Ici (0 : ℝ), ‖WithLp.toLp 2 (γ_C t) - WithLp.toLp 2 rbar‖ ≤
      ‖WithLp.toLp 2 r₀ - WithLp.toLp 2 rbar‖ * Real.exp (-min αR αC * t) := fun t ht ↦
    (hexpC t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [min_le_right αR αC, show 0 ≤ t from ht]))
      (norm_nonneg _))
  exact ⟨⟨γ_R, ⟨hγR.1, fun t ht ↦ ⟨(hγR.2 t ht).1, (hγR.2 t ht).2.hasDerivWithinAt⟩⟩,
      hRb, htend_of_l2 γ_R hRb, fun δγ hδγ ↦ huniqR δγ hδγ.1 hδγ.2⟩,
    ⟨γ_C, ⟨hγC.1, fun t ht ↦ ⟨(hγC.2 t ht).1, (hγC.2 t ht).2.hasDerivWithinAt⟩⟩,
      hCb, htend_of_l2 γ_C hCb, fun δγ hδγ ↦ huniqC δγ hδγ.1 hδγ.2⟩⟩

end LocalConvergence

/-! ### 3. Shifted Energy Potential, Collar Curvature Bounds, and Global Ricci Flow -/

section GlobalRicciFlow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **shifted line-integral energy potential**
$\widetilde{G}(r) = -\int_{\overline{r}}^r \sum_{i \in V} (K_i(z) - \overline{K}_i)\,dz_i$ on
`V → ℝ` integrated along straight segments from `rbar`. -/
noncomputable def shiftedEnergyPotential (K : AbstractSimplicialComplex V)
    (Kbar rbar r : V → ℝ) : ℝ :=
  lineIntegralPotential (fun z ↦ -(scalarCurvature K z - Kbar)) rbar r

/-- Definitional equation for `shiftedEnergyPotential`. -/
theorem shiftedEnergyPotential_def (K : AbstractSimplicialComplex V) (Kbar rbar r : V → ℝ) :
    shiftedEnergyPotential K Kbar rbar r =
      lineIntegralPotential (fun z ↦ -(scalarCurvature K z - Kbar)) rbar r := rfl

/-- `shiftedEnergyPotential K Kbar rbar` vanishes at `rbar`. -/
@[simp, grind =]
theorem shiftedEnergyPotential_self (K : AbstractSimplicialComplex V) (Kbar rbar : V → ℝ) :
    shiftedEnergyPotential K Kbar rbar rbar = 0 := by
  rw [shiftedEnergyPotential_def, lineIntegralPotential_self]

private lemma hasFDerivAt_neg_ricciFlowField (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] (Kbar : V → ℝ) {r : V → ℝ} (hr : r ∈ admissibleSpace K) :
    HasFDerivAt (fun z ↦ -(scalarCurvature K z - Kbar))
      (-curvatureJacobian K r).mulVecLin.toContinuousLinearMap r :=
  (hasFDerivAt_ricciFlowField K Kbar hr).neg.congr_fderiv (by ext v i; simp)

/-- **$C^\infty$ smoothness of `shiftedEnergyPotential K Kbar rbar`** on `admissibleSpace K`. -/
theorem contDiffOn_shiftedEnergyPotential (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] (Kbar : V → ℝ) {rbar : V → ℝ}
    (hrbar : IsGeneralizedSpherePackingMetric K rbar) :
    ContDiffOn ℝ (⊤ : ℕ∞) (shiftedEnergyPotential K Kbar rbar) (admissibleSpace K) := by
  rw [funext (shiftedEnergyPotential_def K Kbar rbar)]
  exact contDiffOn_lineIntegralPotential (isOpen_admissibleSpace K) (convex_admissibleSpace K)
    (mem_admissibleSpace_iff.mpr hrbar) ((contDiffOn_scalarCurvature K).sub contDiffOn_const).neg

/-- **Fréchet derivative of `shiftedEnergyPotential K Kbar rbar`** on `admissibleSpace K`:
$\nabla \widetilde{G}(r) = -(K(r) - \overline{K})$ via `coordLinearForm`. -/
theorem hasFDerivAt_shiftedEnergyPotential (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] (Kbar : V → ℝ) {rbar r : V → ℝ}
    (hrbar : IsGeneralizedSpherePackingMetric K rbar) (hr : r ∈ admissibleSpace K) :
    HasFDerivAt (shiftedEnergyPotential K Kbar rbar)
      (coordLinearForm (-(scalarCurvature K r - Kbar))) r := by
  rw [funext (shiftedEnergyPotential_def K Kbar rbar)]
  exact hasFDerivAt_lineIntegralPotential (isOpen_admissibleSpace K) (convex_admissibleSpace K)
    (mem_admissibleSpace_iff.mpr hrbar)
    (((contDiffOn_scalarCurvature K).sub contDiffOn_const).neg.of_le (by simp))
    (fun z hz ↦ ⟨(curvatureJacobian_isSymm K z).neg, hasFDerivAt_neg_ricciFlowField K Kbar hz⟩) hr

/-- **Strict convexity of `shiftedEnergyPotential K Kbar rbar`** on `admissibleSpace K`. -/
theorem strictConvexOn_shiftedEnergyPotential (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] (Kbar : V → ℝ) {rbar : V → ℝ}
    (hrbar : IsGeneralizedSpherePackingMetric K rbar) :
    StrictConvexOn ℝ (admissibleSpace K) (shiftedEnergyPotential K Kbar rbar) :=
  strictConvexOn_of_matrix_hessian_posDef (convex_admissibleSpace K)
    (fun _ hx ↦ hasFDerivAt_shiftedEnergyPotential K Kbar hrbar hx)
    (fun _ hx ↦ hasFDerivAt_neg_ricciFlowField K Kbar hx)
    (fun _ hx ↦ neg_curvatureJacobian_posDef K hx)

/-- **Nonnegativity, unique equilibrium vanishing, and sublevel boundedness of
`shiftedEnergyPotential`** when `scalarCurvature K rbar = Kbar`. -/
theorem shiftedEnergyPotential_nonneg_and_bdd_sublevel (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {Kbar rbar : V → ℝ}
    (hrbar : IsGeneralizedSpherePackingMetric K rbar) (hKbar : scalarCurvature K rbar = Kbar) :
    (∀ r ∈ admissibleSpace K, 0 ≤ shiftedEnergyPotential K Kbar rbar r ∧
      (shiftedEnergyPotential K Kbar rbar r = 0 ↔ r = rbar)) ∧
    ∀ B : ℝ, Bornology.IsBounded {r ∈ admissibleSpace K |
        shiftedEnergyPotential K Kbar rbar r ≤ B} ∧
      ∃ M > 0, ∀ r ∈ admissibleSpace K, shiftedEnergyPotential K Kbar rbar r ≤ B → ‖r‖ ≤ M := by
  have hrbar_mem : rbar ∈ admissibleSpace K := mem_admissibleSpace_iff.mpr hrbar
  have hcrit : HasFDerivAt (shiftedEnergyPotential K Kbar rbar) (0 : (V → ℝ) →L[ℝ] ℝ) rbar := by
    have hfd := hasFDerivAt_shiftedEnergyPotential K Kbar hrbar hrbar_mem
    rwa [hKbar, sub_self, neg_zero, coordLinearForm_zero] at hfd
  exact bdd_sublevel_of_strictConvexOn_critical (isOpen_admissibleSpace K)
    (convex_admissibleSpace K) hrbar_mem
    (contDiffOn_shiftedEnergyPotential K Kbar hrbar).continuousOn
    (strictConvexOn_shiftedEnergyPotential K Kbar hrbar)
    (shiftedEnergyPotential_self K Kbar rbar) hcrit

/-- **Energy dissipation identity along the combinatorial Ricci flow**:
$\frac{d}{dt}\widetilde{G}(\gamma(t)) = -\sum_{i \in V} (K_i(\gamma(t)) - \overline{K}_i)^2$. -/
theorem hasDerivWithinAt_shiftedEnergyPotential_ricciFlow (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] (Kbar : V → ℝ) {rbar : V → ℝ}
    (hrbar : IsGeneralizedSpherePackingMetric K rbar) {I : Set ℝ} {γ : ℝ → V → ℝ} {t : ℝ}
    (hγt : γ t ∈ admissibleSpace K)
    (hγd : HasDerivWithinAt γ (ricciFlowField K Kbar (γ t)) I t) :
    HasDerivWithinAt (fun s ↦ shiftedEnergyPotential K Kbar rbar (γ s))
      (-∑ i : V, (scalarCurvature K (γ t) i - Kbar i) ^ 2) I t := by
  refine ((hasFDerivAt_shiftedEnergyPotential K Kbar hrbar hγt).comp_hasDerivWithinAt t
    hγd).congr_deriv ?_
  rw [coordLinearForm_apply]
  simp only [Pi.neg_apply, Pi.sub_apply, ricciFlowField_apply, neg_mul, Finset.sum_neg_distrib, sq]

/-- Along any Ricci flow solution on `[0, T)`, `shiftedEnergyPotential` is bounded by its initial
value at `r₀`. -/
theorem shiftedEnergyPotential_le_init_of_ricciFlow_Ico (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {Kbar rbar r₀ : V → ℝ}
    (hrbar : IsGeneralizedSpherePackingMetric K rbar) {T : ℝ} {γ : ℝ → V → ℝ}
    (hsol : IsRicciFlowSolutionOn K Kbar r₀ (Set.Ico 0 T) γ) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    shiftedEnergyPotential K Kbar rbar (γ t) ≤ shiftedEnergyPotential K Kbar rbar r₀ := by
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hanti : AntitoneOn (fun s ↦ shiftedEnergyPotential K Kbar rbar (γ s)) (Set.Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (f' := fun s ↦ -∑ i : V, (scalarCurvature K (γ s) i - Kbar i) ^ 2) ?_ ?_ ?_
    · exact fun s hs ↦ ((hasDerivWithinAt_shiftedEnergyPotential_ricciFlow K Kbar hrbar
        (hsol.2 s (hsub hs)).1 (hsol.2 s (hsub hs)).2).mono hsub).continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs_mem : s ∈ Set.Ico 0 T := hsub (Ioo_subset_Icc_self hs)
      exact ((hasDerivWithinAt_shiftedEnergyPotential_ricciFlow K Kbar hrbar (hsol.2 s hs_mem).1
        (hsol.2 s hs_mem).2).hasDerivAt
        (Ico_mem_nhds hs.1 (hs.2.trans ht.2))).hasDerivWithinAt
    · exact fun s _ ↦ neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simpa only [hsol.1] using hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1

/-- Along any Ricci flow solution on `[0, ∞)`, `shiftedEnergyPotential` is bounded by its initial
value at `r₀`. -/
theorem shiftedEnergyPotential_le_init_of_ricciFlow_Ici (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {Kbar rbar r₀ : V → ℝ}
    (hrbar : IsGeneralizedSpherePackingMetric K rbar) {γ : ℝ → V → ℝ}
    (hsol : IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    shiftedEnergyPotential K Kbar rbar (γ t) ≤ shiftedEnergyPotential K Kbar rbar r₀ :=
  shiftedEnergyPotential_le_init_of_ricciFlow_Ico K hrbar (T := t + 1)
    ⟨hsol.1, fun s hs ↦ ⟨(hsol.2 s hs.1).1, (hsol.2 s hs.1).2.mono Set.Ico_subset_Ici_self⟩⟩
    ⟨ht, lt_add_one t⟩

/-- **Sublevel trajectory upper bound for the combinatorial Ricci flow** on `[0, T)` and
`[0, ∞)`. -/
theorem ricciFlow_le_of_sublevel_upperBound (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {Kbar rbar r₀ : V → ℝ}
    (hrbar : IsGeneralizedSpherePackingMetric K rbar) {M : ℝ}
    (hsub : ∀ r ∈ admissibleSpace K,
      shiftedEnergyPotential K Kbar rbar r ≤ shiftedEnergyPotential K Kbar rbar r₀ →
      ∀ i : V, r i ≤ M) :
    (∀ (T : ℝ) (γ : ℝ → V → ℝ), IsRicciFlowSolutionOn K Kbar r₀ (Set.Ico 0 T) γ →
      ∀ t ∈ Set.Ico 0 T, ∀ i : V, γ t i ≤ M) ∧
    (∀ γ : ℝ → V → ℝ, IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ →
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : V, γ t i ≤ M) :=
  ⟨fun _ γ hsol t ht i ↦ hsub (γ t) (hsol.2 t ht).1
      (shiftedEnergyPotential_le_init_of_ricciFlow_Ico K hrbar hsol ht) i,
   fun γ hsol t ht i ↦ hsub (γ t) (hsol.2 t ht).1
      (shiftedEnergyPotential_le_init_of_ricciFlow_Ici K hrbar hsol ht) i⟩

/-- **Uniform upper bound along the combinatorial Ricci flow** whenever a generalized sphere packing
metric `rbar` realizes `scalarCurvature K rbar = Kbar`. -/
theorem exists_upperBound_of_ricciFlow (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {Kbar rbar : V → ℝ}
    (hrbar : IsGeneralizedSpherePackingMetric K rbar) (hKbar : scalarCurvature K rbar = Kbar)
    (r₀ : V → ℝ) :
    ∃ M > 0,
      (∀ r ∈ admissibleSpace K,
        shiftedEnergyPotential K Kbar rbar r ≤ shiftedEnergyPotential K Kbar rbar r₀ →
        ∀ i : V, r i ≤ M) ∧
      (∀ (T : ℝ) (γ : ℝ → V → ℝ), 0 < T → IsRicciFlowSolutionOn K Kbar r₀ (Set.Ico 0 T) γ →
        ∀ t ∈ Set.Ico 0 T, ∀ i : V, γ t i ≤ M) ∧
      (∀ γ : ℝ → V → ℝ, IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ →
        ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : V, γ t i ≤ M) := by
  obtain ⟨M, hM, hM_norm⟩ := ((shiftedEnergyPotential_nonneg_and_bdd_sublevel K hrbar hKbar).2
    (shiftedEnergyPotential K Kbar rbar r₀)).2
  have hsub : ∀ r ∈ admissibleSpace K,
      shiftedEnergyPotential K Kbar rbar r ≤ shiftedEnergyPotential K Kbar rbar r₀ →
      ∀ i : V, r i ≤ M := fun r hr hle i ↦
    (le_abs_self (r i)).trans ((Real.norm_eq_abs (r i)).symm ▸
      (norm_le_pi_norm r i).trans (hM_norm r hr hle))
  have htraj := ricciFlow_le_of_sublevel_upperBound K hrbar hsub
  exact ⟨M, hM, hsub, fun T γ _ hsol ↦ htraj.1 T γ hsol, htraj.2⟩

/-- Sharp lower scalar-curvature constant
$C_1(\chi, d, M) = 2\pi\chi + d \cdot \mathcal{C}_1^{\mathrm{sharp}}(M)$. -/
noncomputable def ricciLowerCurvatureBound (χ : ℤ) (d : ℕ) (M : ℝ) : ℝ :=
  2 * Real.pi * (χ : ℝ) + (d : ℝ) * areaLowerBoundSharp M

/-- Definitional equation for `ricciLowerCurvatureBound`. -/
theorem ricciLowerCurvatureBound_def (χ : ℤ) (d : ℕ) (M : ℝ) :
    ricciLowerCurvatureBound χ d M = 2 * Real.pi * (χ : ℝ) + (d : ℝ) * areaLowerBoundSharp M := rfl

/-- Evaluation of `ricciLowerCurvatureBound` at degree `0`. -/
@[simp, grind =]
theorem ricciLowerCurvatureBound_zero_deg (χ : ℤ) (M : ℝ) :
    ricciLowerCurvatureBound χ 0 M = 2 * Real.pi * (χ : ℝ) := by
  simp [ricciLowerCurvatureBound_def]

/-- Collar scalar-curvature barrier constant
$C_2(\chi, d, M, c) = 2\pi\chi + d \cdot \mathcal{C}_2(M, c)$. -/
noncomputable def ricciUpperCurvatureBound (χ : ℤ) (d : ℕ) (M c : ℝ) : ℝ :=
  2 * Real.pi * (χ : ℝ) + (d : ℝ) * areaLowerBoundCollar M c

/-- Definitional equation for `ricciUpperCurvatureBound`. -/
theorem ricciUpperCurvatureBound_def (χ : ℤ) (d : ℕ) (M c : ℝ) :
    ricciUpperCurvatureBound χ d M c =
      2 * Real.pi * (χ : ℝ) + (d : ℝ) * areaLowerBoundCollar M c := rfl

/-- Evaluation of `ricciUpperCurvatureBound` at degree `0`. -/
@[simp, grind =]
theorem ricciUpperCurvatureBound_zero_deg (χ : ℤ) (M c : ℝ) :
    ricciUpperCurvatureBound χ 0 M c = 2 * Real.pi * (χ : ℝ) := by
  simp [ricciUpperCurvatureBound_def]

/-- Strict gap `ricciLowerCurvatureBound χ d M < ricciUpperCurvatureBound χ d M c` for `0 < d` and
`0 < c < M`. -/
theorem ricciLowerCurvatureBound_lt_ricciUpperCurvatureBound (χ : ℤ) {d : ℕ} (hd : 0 < d)
    {M c : ℝ} (hc : 0 < c) (hcM : c < M) :
    ricciLowerCurvatureBound χ d M < ricciUpperCurvatureBound χ d M c := by
  rw [ricciLowerCurvatureBound_def, ricciUpperCurvatureBound_def]
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (areaLowerBoundSharp_lt_areaLowerBoundCollar hc hcM) (Nat.cast_pos.mpr hd)) _

/-- Strict gap `C₁ < C₂` at every vertex `i` of an ideal 3-manifold triangulation `K` for
`0 < c < M`. -/
theorem ricciLowerCurvatureBound_lt_ricciUpperCurvatureBound_vertex
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {M c : ℝ} (hc : 0 < c) (hcM : c < M) (i : V) :
    ricciLowerCurvatureBound (boundaryEulerChar K i) (vertexTetraDegree K i) M <
      ricciUpperCurvatureBound (boundaryEulerChar K i) (vertexTetraDegree K i) M c :=
  ricciLowerCurvatureBound_lt_ricciUpperCurvatureBound (boundaryEulerChar K i)
    (vertexTetraDegree_pos K i) hc hcM

private lemma exists_triple_vertexTriangleAreaOnTetra_eq {K : AbstractSimplicialComplex V}
    (r : V → ℝ) {σ : Finset V} (hσ : σ ∈ tetrahedra K) {i : V} (hi : i ∈ σ) :
    ∃ j k h : V,
      vertexTriangleAreaOnTetra r σ i = spVertexTriangleArea (r i) (r j) (r k) (r h) := by
  obtain ⟨j, k, h, hjk, hjh, hkh, herase⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_erase_of_mem hi, (mem_tetrahedra_iff.mp hσ).2])
  have hi_not : i ∉ ({j, k, h} : Finset V) := herase ▸ Finset.notMem_erase i σ
  have hσ_eq : σ = {i, j, k, h} := by rw [← Finset.insert_erase hi, herase]
  exact ⟨j, k, h, vertexTriangleAreaOnTetra_eq_spVertexTriangleArea r hσ_eq
    (fun e ↦ hi_not (e ▸ by simp)) (fun e ↦ hi_not (e ▸ by simp)) (fun e ↦ hi_not (e ▸ by simp))
    hjk hjh hkh⟩

/-- **Uniform lower bound on combinatorial scalar curvature** when `r ∈ admissibleSpace K` satisfies
`∀ j, r j ≤ M`. -/
theorem ricciLowerCurvatureBound_le_scalarCurvature (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {r : V → ℝ} (hr : r ∈ admissibleSpace K) {M : ℝ}
    (hM : ∀ j : V, r j ≤ M) (i : V) :
    ricciLowerCurvatureBound (boundaryEulerChar K i) (vertexTetraDegree K i) M ≤
      scalarCurvature K r i := by
  have hpos := isGeneralizedSpherePackingMetric_iff_forall_pos.mp (mem_admissibleSpace_iff.mp hr)
  rw [ricciLowerCurvatureBound_def, scalarCurvature_eq_two_pi_eulerChar_add_area, boundaryArea_def]
  refine add_le_add_right ?_ _
  have hle : ∀ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
      areaLowerBoundSharp M ≤ vertexTriangleAreaOnTetra r σ i := fun σ hσ ↦ by
    obtain ⟨hσt, hiσ⟩ := Finset.mem_filter.mp hσ
    obtain ⟨j, k, h, heq⟩ := exists_triple_vertexTriangleAreaOnTetra_eq r hσt hiσ
    exact heq ▸ spVertexTriangleArea_ge_areaLowerBoundSharp (hpos i) (hpos j) (hpos k) (hpos h)
      (hM i) (hM j) (hM k) (hM h)
  calc (vertexTetraDegree K i : ℝ) * areaLowerBoundSharp M
      = ∑ _σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ), areaLowerBoundSharp M := by
        rw [Finset.sum_const, nsmul_eq_mul, ← vertexTetraDegree_def]
    _ ≤ ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ), vertexTriangleAreaOnTetra r σ i :=
        Finset.sum_le_sum hle

/-- **Collar lower bound on combinatorial scalar curvature** when `r ∈ admissibleSpace K` satisfies
`∀ j, r j ≤ M` and `r i < c`. -/
theorem ricciUpperCurvatureBound_lt_scalarCurvature_of_lt (K : AbstractSimplicialComplex V)
    [IsIdealThreeManifoldTriangulation K] {r : V → ℝ} (hr : r ∈ admissibleSpace K) {M c : ℝ}
    (hM : ∀ j : V, r j ≤ M) {i : V} (hic : r i < c) :
    ricciUpperCurvatureBound (boundaryEulerChar K i) (vertexTetraDegree K i) M c <
      scalarCurvature K r i := by
  have hpos := isGeneralizedSpherePackingMetric_iff_forall_pos.mp (mem_admissibleSpace_iff.mp hr)
  obtain ⟨σ₀, hσ₀, hi₀⟩ := exists_mem_tetrahedra_of_vertex K i
  rw [ricciUpperCurvatureBound_def, scalarCurvature_eq_two_pi_eulerChar_add_area, boundaryArea_def]
  refine add_lt_add_right ?_ _
  have hlt : ∀ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
      areaLowerBoundCollar M c < vertexTriangleAreaOnTetra r σ i := fun σ hσ ↦ by
    obtain ⟨hσt, hiσ⟩ := Finset.mem_filter.mp hσ
    obtain ⟨j, k, h, heq⟩ := exists_triple_vertexTriangleAreaOnTetra_eq r hσt hiσ
    exact heq ▸ spVertexTriangleArea_gt_areaLowerBoundCollar (hpos i) (hpos j) (hpos k) (hpos h)
      hic (hM j) (hM k) (hM h)
  calc (vertexTetraDegree K i : ℝ) * areaLowerBoundCollar M c
      = ∑ _σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ), areaLowerBoundCollar M c := by
        rw [Finset.sum_const, nsmul_eq_mul, ← vertexTetraDegree_def]
    _ < ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ), vertexTriangleAreaOnTetra r σ i :=
        Finset.sum_lt_sum_of_nonempty ⟨σ₀, Finset.mem_filter.mpr ⟨hσ₀, hi₀⟩⟩ hlt

/-- **Global existence, uniqueness, and exponential convergence of the combinatorial Ricci flow
under the collar curvature bound**: if `IsGeneralizedSpherePackingMetric K rbar`,
`scalarCurvature K rbar = Kbar`, `r₀ ∈ admissibleSpace K`, `M` upper-bounds the initial
`shiftedEnergyPotential` sublevel set, `c ∈ Set.Ioo 0 M`, and `Kbar i` is at most
`ricciUpperCurvatureBound (boundaryEulerChar K i) (vertexTetraDegree K i) M c` at every vertex `i`,
then the strict gap and lower bound for `ricciLowerCurvatureBound` hold at every vertex `i`, and
the Ricci flow starting at `r₀` exists globally on `[0, ∞)` inside a compact positive box and
converges exponentially fast to `rbar`. -/
theorem ricciFlow_global_expConv_of_curvature_le_collarBound
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {Kbar rbar r₀ : V → ℝ} (hrbar : IsGeneralizedSpherePackingMetric K rbar)
    (hKbar : scalarCurvature K rbar = Kbar) (hr₀ : r₀ ∈ admissibleSpace K) {M c : ℝ}
    (hM_sub : ∀ r ∈ admissibleSpace K,
      shiftedEnergyPotential K Kbar rbar r ≤ shiftedEnergyPotential K Kbar rbar r₀ →
      ∀ i : V, r i ≤ M)
    (hc : c ∈ Set.Ioo 0 M)
    (hcollar : ∀ i : V, Kbar i ≤
      ricciUpperCurvatureBound (boundaryEulerChar K i) (vertexTetraDegree K i) M c) :
    (∀ i : V,
      ricciLowerCurvatureBound (boundaryEulerChar K i) (vertexTetraDegree K i) M <
        ricciUpperCurvatureBound (boundaryEulerChar K i) (vertexTetraDegree K i) M c ∧
      ricciLowerCurvatureBound (boundaryEulerChar K i) (vertexTetraDegree K i) M ≤ Kbar i) ∧
    ∃ γ : ℝ → V → ℝ, IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ ∧
      (∃ m > 0, ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : V, m ≤ γ t i ∧ γ t i ≤ M) ∧
      (∃ C > 0, ∃ α > 0, ∀ t ∈ Set.Ici (0 : ℝ), ‖γ t - rbar‖ ≤ C * Real.exp (-α * t)) ∧
      Filter.Tendsto γ Filter.atTop (nhds rbar) ∧
      ∀ δγ : ℝ → V → ℝ, IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) δγ →
        Set.EqOn δγ γ (Set.Ici 0) := by
  have hrbar_mem : rbar ∈ admissibleSpace K := mem_admissibleSpace_iff.mpr hrbar
  have hrbar_le_M : ∀ j : V, rbar j ≤ M :=
    hM_sub rbar hrbar_mem ((shiftedEnergyPotential_self K Kbar rbar).trans_le
      ((shiftedEnergyPotential_nonneg_and_bdd_sublevel K hrbar hKbar).1 r₀ hr₀).1)
  refine ⟨fun i ↦ ⟨ricciLowerCurvatureBound_lt_ricciUpperCurvatureBound_vertex K hc.1 hc.2 i,
    hKbar ▸ ricciLowerCurvatureBound_le_scalarCurvature K hrbar_mem hrbar_le_M i⟩, ?_⟩
  rcases isEmpty_or_nonempty V with hEmpty | hNE
  · refine ⟨fun _ ↦ rbar, ⟨Subsingleton.elim rbar r₀, fun t _ ↦ ⟨hrbar_mem,
        (hasDerivAt_const t rbar).hasDerivWithinAt.congr_deriv (Subsingleton.elim _ _)⟩⟩,
      ⟨c, hc.1, fun _ _ i ↦ IsEmpty.elim hEmpty i⟩,
      ⟨1, one_pos, 1, one_pos, fun t _ ↦ ?_⟩, tendsto_const_nhds,
      fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (rbar - rbar) 0, norm_zero]; positivity
  have hr₀_pos :=
    isGeneralizedSpherePackingMetric_iff_forall_pos.mp (mem_admissibleSpace_iff.mp hr₀)
  let mCoord : V → ℝ := fun i ↦ min (r₀ i / 2) (c / 2)
  have hm_pos : ∀ i : V, 0 < mCoord i := fun i ↦ lt_min (half_pos (hr₀_pos i)) (half_pos hc.1)
  let B : Set (V → ℝ) := Set.pi Set.univ fun i : V ↦ Set.Icc (mCoord i) M
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB_sub : B ⊆ admissibleSpace K := fun r hr ↦ by
    rw [admissibleSpace_eq_posOrthant]
    exact fun i ↦ (hm_pos i).trans_le (hr i (Set.mem_univ i)).1
  have htraj_M := (ricciFlow_le_of_sublevel_upperBound K hrbar hM_sub).1
  have htrap : ∀ (T : ℝ) (γ : ℝ → V → ℝ), 0 < T → γ 0 = r₀ →
      (∀ t ∈ Set.Ico 0 T, γ t ∈ admissibleSpace K ∧
        HasDerivWithinAt γ (ricciFlowField K Kbar (γ t)) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ico 0 T, γ t ∈ B := by
    intro T γ _ hγ0 hγ t ht i _
    have hupper := htraj_M T γ
      ⟨hγ0, fun s hs ↦ ⟨(hγ s hs).1, (hγ s hs).2.mono Set.Ico_subset_Ici_self⟩⟩
    refine ⟨?_, hupper t ht i⟩
    have hyd : ∀ s ∈ Set.Ico 0 T,
        HasDerivWithinAt (fun τ ↦ -γ τ i) (-ricciFlowField K Kbar (γ s) i) (Set.Ici 0) s :=
      fun s hs ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivWithinAt s (hγ s hs).2).neg
    have hle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt (T := T) (B := -mCoord i)
      (fun s hs ↦ (hyd s hs).continuousWithinAt.mono Set.Ico_subset_Ici_self)
      (fun s hs ↦ (hyd s hs).mono (Set.Ici_subset_Ici.mpr hs.1))
      (by simp only [hγ0, mCoord]; linarith [min_le_left (r₀ i / 2) (c / 2), hr₀_pos i])
      (fun s hs hgt ↦ by
        have hs_lt_c : γ s i < c := (by linarith : γ s i < mCoord i).trans
          (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hc.1))
        have hK_gt := ricciUpperCurvatureBound_lt_scalarCurvature_of_lt K (hγ s hs).1
          (hupper s hs) hs_lt_c
        rw [ricciFlowField_apply]; linarith [hcollar i]) t ht
    linarith
  obtain ⟨γ, hγ0, hγ, hγ_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    (isOpen_admissibleSpace K) ((contDiffOn_ricciFlowField K Kbar).of_le (by simp)) hr₀
    hB_compact hB_sub htrap
  have hγ_sol : IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ :=
    ⟨hγ0, fun t ht ↦ ⟨(hγ t ht).1, (hγ t ht).2.2.hasDerivWithinAt⟩⟩
  let φ : ℝ → ℝ := fun t ↦ ∑ i : V, (scalarCurvature K (γ t) i - Kbar i) ^ 2
  obtain ⟨ξ, hξ_mem, hφ_lim⟩ := exists_seq_tendsto_zero_of_hasDerivWithinAt_nonpos
    (W := fun t ↦ shiftedEnergyPotential K Kbar rbar (γ t)) (φ := φ)
    (fun t ht ↦ ((shiftedEnergyPotential_nonneg_and_bdd_sublevel K hrbar hKbar).1
      (γ t) (hγ t ht).1).1)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun t ht ↦ hasDerivWithinAt_shiftedEnergyPotential_ricciFlow K Kbar hrbar
      (hγ t ht).1 (hγ_sol.2 t ht).2)
  obtain ⟨δ_loc, hδ_loc, α, hα, C_loc, _, hloc⟩ :=
    exists_delta_ricciFlow_global_expConv K hrbar hKbar
  obtain ⟨n₀, hn₀⟩ := (hφ_lim.eventually (gt_mem_nhds (sq_pos_of_pos hδ_loc))).exists
  have hξ0_nn : 0 ≤ ξ n₀ := by linarith [(hξ_mem n₀).1, Nat.cast_nonneg (α := ℝ) n₀]
  have hK_lt_δ : ‖scalarCurvature K (γ (ξ n₀)) - scalarCurvature K rbar‖ < δ_loc := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_)
      ((Real.sqrt_lt' hδ_loc).mpr hn₀)
    rw [Pi.sub_apply, hKbar, Real.norm_eq_abs]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    exact Finset.single_le_sum
      (fun j _ ↦ sq_nonneg (scalarCurvature K (γ (ξ n₀)) j - Kbar j)) (Finset.mem_univ i)
  obtain ⟨γ_loc, -, hexp_loc, -, huniq_loc⟩ := hloc (γ (ξ n₀)) (hγ (ξ n₀) hξ0_nn).1 hK_lt_δ
  have hshift_eq : Set.EqOn (fun s ↦ γ (ξ n₀ + s)) γ_loc (Set.Ici 0) :=
    huniq_loc _ ⟨by simp, fun s hs ↦ ⟨(hγ (ξ n₀ + s) (add_nonneg hξ0_nn hs)).1,
      (((hγ (ξ n₀ + s) (add_nonneg hξ0_nn hs)).2.2.scomp s
        ((hasDerivAt_id' s).const_add (ξ n₀))).congr_deriv (by simp)).hasDerivWithinAt⟩⟩
  obtain ⟨R₀, hR₀⟩ := hB_compact.isBounded.subset_closedBall rbar
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C : ℝ := max (R * Real.exp (α * ξ n₀)) (C_loc * ‖γ (ξ n₀) - rbar‖ * Real.exp (α * ξ n₀) + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hR_pos (Real.exp_pos _)) (le_max_left _ _)
  have hexp_all : ∀ t ∈ Set.Ici (0 : ℝ), ‖γ t - rbar‖ ≤ C * Real.exp (-α * t) := by
    intro t ht
    rcases le_total t (ξ n₀) with ht_le | ht_ge
    · have hB_norm : ‖γ t - rbar‖ ≤ R := by
        have hd := Metric.mem_closedBall.mp (hR₀ (hγ t ht).2.1)
        exact (dist_eq_norm (γ t) rbar ▸ hd).trans (le_max_left _ _)
      have h1 : 1 ≤ Real.exp (α * ξ n₀) * Real.exp (-α * t) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
      calc ‖γ t - rbar‖ ≤ R * 1 := (mul_one R).symm ▸ hB_norm
        _ ≤ R * (Real.exp (α * ξ n₀) * Real.exp (-α * t)) := mul_le_mul_of_nonneg_left h1 hR_pos.le
        _ = (R * Real.exp (α * ξ n₀)) * Real.exp (-α * t) := by ring
        _ ≤ C * Real.exp (-α * t) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have hs_nn : 0 ≤ t - ξ n₀ := sub_nonneg.mpr ht_ge
      have heq_t : γ t = γ_loc (t - ξ n₀) := by
        have h := hshift_eq hs_nn; dsimp at h; rwa [add_sub_cancel] at h
      have hexp_eq : Real.exp (-α * (t - ξ n₀)) = Real.exp (α * ξ n₀) * Real.exp (-α * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq_t]
      calc ‖γ_loc (t - ξ n₀) - rbar‖
          ≤ C_loc * ‖γ (ξ n₀) - rbar‖ * Real.exp (-α * (t - ξ n₀)) := hexp_loc (t - ξ n₀) hs_nn
        _ = (C_loc * ‖γ (ξ n₀) - rbar‖ * Real.exp (α * ξ n₀)) * Real.exp (-α * t) := by
            rw [hexp_eq]; ring
        _ ≤ C * Real.exp (-α * t) :=
            mul_le_mul_of_nonneg_right ((lt_add_one _).le.trans (le_max_right _ _))
              (Real.exp_pos _).le
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty mCoord
  exact ⟨γ, hγ_sol, ⟨m, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hm_pos i,
      fun t ht i ↦ ⟨(Finset.inf'_le mCoord (Finset.mem_univ i)).trans
        ((hγ t ht).2.1 i (Set.mem_univ i)).1, ((hγ t ht).2.1 i (Set.mem_univ i)).2⟩⟩,
    ⟨C, hC_pos, α, hα, hexp_all⟩, tendsto_of_norm_sub_le_mul_exp_neg hα hexp_all,
    fun δγ hδγ ↦ hγ_uniq δγ hδγ.1 hδγ.2⟩

end GlobalRicciFlow

/-! ### 4. Concrete `[Nontrivial]` Witnesses on $\partial\Delta^4$ (`Fin 5`) -/

section Witnesses

/-- Negative witness on $\partial\Delta^4$: for `Kbar = scalarCurvature K₀ (fun _ ↦ 1)`, the
constant curve at radius `2` stays in `admissibleSpace K₀` but is not a Ricci flow solution. -/
theorem not_isRicciFlowSolutionOn_const_two_standardFourSimplexBoundary :
    let K₀ := AbstractSimplicialComplex.standardSuccSimplexBoundary 3
    let Kbar := scalarCurvature K₀ (fun _ : Fin 5 ↦ (1 : ℝ))
    let r₂ : Fin 5 → ℝ := fun _ ↦ 2
    ¬ IsRicciFlowSolutionOn K₀ Kbar r₂ (Set.Ici 0) (fun _ ↦ r₂) := by
  intro K₀ Kbar r₂ hsol
  have hK := (exists_metric_of_ricciFlow_tendsto K₀ hsol (const_mem_admissibleSpace K₀ zero_lt_two)
    tendsto_const_nhds).2
  exact scalarCurvature_standardFourSimplexBoundary_const_one_ne_const_two hK.symm

/-- Negative witness on $\partial\Delta^4$: for `Kbar = scalarCurvature K₀ (fun _ ↦ 1)`, the
constant curve at radius `2` stays in `admissibleSpace K₀` but is not a Calabi flow solution. -/
theorem not_isCalabiFlowSolutionOn_const_two_standardFourSimplexBoundary :
    let K₀ := AbstractSimplicialComplex.standardSuccSimplexBoundary 3
    let Kbar := scalarCurvature K₀ (fun _ : Fin 5 ↦ (1 : ℝ))
    let r₂ : Fin 5 → ℝ := fun _ ↦ 2
    ¬ IsCalabiFlowSolutionOn K₀ Kbar r₂ (Set.Ici 0) (fun _ ↦ r₂) := by
  intro K₀ Kbar r₂ hsol
  have hK := (exists_metric_of_calabiFlow_tendsto K₀ hsol (const_mem_admissibleSpace K₀ zero_lt_two)
    tendsto_const_nhds).2
  exact scalarCurvature_standardFourSimplexBoundary_const_one_ne_const_two hK.symm

/-- **Joint concrete non-stationary witness on $\partial\Delta^4$ (`Fin 5`)**: for
`rbar = (1, 1, 1, 1, 1)`, `Kbar = scalarCurvature K₀ rbar`, and collar threshold `c = 1 / 2`,
there exist `M > 1` and a non-equilibrium initial metric `r₀ ∈ admissibleSpace K₀`
(`r₀ ≠ rbar` and `scalarCurvature K₀ r₀ ≠ Kbar`) satisfying the sublevel bound `≤ M`, the strict
collar interval `Kbar i ∈ (C₁(M), C₂(M, 1/2)]`, and global exponential convergence to `rbar` for
both the combinatorial Ricci flow and the combinatorial Calabi flow. -/
theorem exists_nonstationary_ricci_and_calabi_witness_standardFourSimplexBoundary :
    let K₀ := AbstractSimplicialComplex.standardSuccSimplexBoundary 3
    let rbar : Fin 5 → ℝ := fun _ ↦ 1
    let Kbar : Fin 5 → ℝ := scalarCurvature K₀ rbar
    ∃ (M : ℝ) (r₀ : Fin 5 → ℝ),
      1 < M ∧ r₀ ∈ admissibleSpace K₀ ∧ r₀ ≠ rbar ∧ scalarCurvature K₀ r₀ ≠ Kbar ∧
      (∀ r ∈ admissibleSpace K₀,
        shiftedEnergyPotential K₀ Kbar rbar r ≤ shiftedEnergyPotential K₀ Kbar rbar r₀ →
        ∀ i : Fin 5, r i ≤ M) ∧
      (∀ i : Fin 5, Kbar i ∈ Set.Ioc
        (ricciLowerCurvatureBound (boundaryEulerChar K₀ i) (vertexTetraDegree K₀ i) M)
        (ricciUpperCurvatureBound (boundaryEulerChar K₀ i) (vertexTetraDegree K₀ i) M (1 / 2))) ∧
      (∃ γ_R : ℝ → Fin 5 → ℝ, IsRicciFlowSolutionOn K₀ Kbar r₀ (Set.Ici 0) γ_R ∧
        (∃ C > 0, ∃ α > 0, ∀ t ∈ Set.Ici (0 : ℝ), ‖γ_R t - rbar‖ ≤ C * Real.exp (-α * t)) ∧
        Filter.Tendsto γ_R Filter.atTop (nhds rbar)) ∧
      (∃ γ_C : ℝ → Fin 5 → ℝ, IsCalabiFlowSolutionOn K₀ Kbar r₀ (Set.Ici 0) γ_C ∧
        (∃ C > 0, ∃ α > 0, ∀ t ∈ Set.Ici (0 : ℝ), ‖γ_C t - rbar‖ ≤ C * Real.exp (-α * t)) ∧
        Filter.Tendsto γ_C Filter.atTop (nhds rbar)) := by
  intro K₀ rbar Kbar
  have hrbar : IsGeneralizedSpherePackingMetric K₀ rbar :=
    isGeneralizedSpherePackingMetric_const_one_standardFourSimplexBoundary
  have hrbar_mem : rbar ∈ admissibleSpace K₀ := const_one_mem_admissibleSpace K₀
  obtain ⟨ε₁, hε₁, hball_collar⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const (continuous_areaLowerBoundCollar (1 / 2))) 1
    (areaLowerBoundSharp_lt_areaLowerBoundCollar (by norm_num) (by norm_num))
  let ε : ℝ := min (ε₁ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₁) (by norm_num)
  let M : ℝ := 1 + ε
  have hM_gt_one : 1 < M := by dsimp [M]; linarith
  have hcollar_M : areaLowerBoundSharp 1 < areaLowerBoundCollar M (1 / 2) := by
    apply hball_collar
    rw [Metric.mem_ball, Real.dist_eq, show M - 1 = ε by dsimp [M]; ring, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁)
  have hsharp_M : areaLowerBoundSharp M < areaLowerBoundSharp 1 :=
    strictAntiOn_areaLowerBoundSharp (Set.mem_Ioi.mpr one_pos)
      (Set.mem_Ioi.mpr (one_pos.trans hM_gt_one)) hM_gt_one
  have hKbar_mem : ∀ i : Fin 5, Kbar i ∈ Set.Ioc
      (ricciLowerCurvatureBound (boundaryEulerChar K₀ i) (vertexTetraDegree K₀ i) M)
      (ricciUpperCurvatureBound (boundaryEulerChar K₀ i) (vertexTetraDegree K₀ i) M (1 / 2)) := by
    intro i
    have hd_pos : (0 : ℝ) < vertexTetraDegree K₀ i := Nat.cast_pos.mpr (vertexTetraDegree_pos K₀ i)
    rw [Set.mem_Ioc, ricciLowerCurvatureBound_def, ricciUpperCurvatureBound_def,
      show Kbar i = _ from scalarCurvature_const K₀ one_pos i]
    exact ⟨add_lt_add_right (mul_lt_mul_of_pos_left hsharp_M hd_pos) _,
      (add_lt_add_right (mul_lt_mul_of_pos_left hcollar_M hd_pos) _).le⟩
  let ρ : ℝ := ε / 2
  have hρ_pos : 0 < ρ := half_pos hε_pos
  have hρ_le : ρ ≤ 1 / 4 := by dsimp [ρ, ε]; linarith [min_le_right (ε₁ / 2) (1 / 2)]
  have hS_sub : Metric.sphere rbar ρ ⊆ admissibleSpace K₀ := fun y hy ↦ by
    rw [admissibleSpace_eq_posOrthant]; intro i
    have hd : ‖y - rbar‖ = ρ := by simpa [Metric.mem_sphere, dist_eq_norm] using hy
    have hi : |y i - 1| ≤ ρ := by
      simpa [rbar, Real.norm_eq_abs, hd] using norm_le_pi_norm (y - rbar) i
    linarith [(abs_le.mp hi).1]
  have hnt : Nontrivial (Fin 5 → ℝ) :=
    ⟨0, rbar, fun h ↦ by have h0 := congrFun h 0; norm_num [rbar] at h0⟩
  have hG_cont : ContinuousOn (shiftedEnergyPotential K₀ Kbar rbar) (admissibleSpace K₀) :=
    (contDiffOn_shiftedEnergyPotential K₀ Kbar hrbar).continuousOn
  obtain ⟨y₀, hy₀_S, hy₀_min⟩ := (isCompact_sphere rbar ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hρ_pos.le) (hG_cont.mono hS_sub)
  have hy₀_ne : y₀ ≠ rbar := fun heq ↦ hρ_pos.ne (by simpa [heq] using Metric.mem_sphere.mp hy₀_S)
  have hm_pos : 0 < shiftedEnergyPotential K₀ Kbar rbar y₀ := by
    have hnn := (shiftedEnergyPotential_nonneg_and_bdd_sublevel K₀ hrbar rfl).1 y₀ (hS_sub hy₀_S)
    exact lt_of_le_of_ne hnn.1 fun h0 ↦ hy₀_ne (hnn.2.mp h0.symm)
  have hsub_M : ∀ r ∈ admissibleSpace K₀,
      shiftedEnergyPotential K₀ Kbar rbar r < shiftedEnergyPotential K₀ Kbar rbar y₀ →
      ∀ i : Fin 5, r i ≤ M := by
    intro r hr hlt i
    have hnorm_lt : ‖r - rbar‖ < ρ := by
      by_contra hge
      have hρ_le_norm : ρ ≤ ‖r - rbar‖ := not_lt.mp hge
      have hnx_pos : 0 < ‖r - rbar‖ := hρ_pos.trans_le hρ_le_norm
      let θ : ℝ := ρ / ‖r - rbar‖
      have hθ_pos : 0 < θ := div_pos hρ_pos hnx_pos
      have hθ_le : θ ≤ 1 := (div_le_one hnx_pos).mpr hρ_le_norm
      let y : Fin 5 → ℝ := (1 - θ) • rbar + θ • r
      have hy_S : y ∈ Metric.sphere rbar ρ := by
        have hy_sub : y - rbar = θ • (r - rbar) := by
          dsimp [y]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [Metric.mem_sphere, dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg hθ_pos.le]
        simp [θ, div_mul_cancel₀ _ hnx_pos.ne']
      have hconv := (strictConvexOn_shiftedEnergyPotential K₀ Kbar hrbar).convexOn.2
        hrbar_mem hr (sub_nonneg.mpr hθ_le) hθ_pos.le (sub_add_cancel 1 θ)
      simp only [shiftedEnergyPotential_self, smul_eq_mul, mul_zero, zero_add] at hconv
      have hGr_nn := ((shiftedEnergyPotential_nonneg_and_bdd_sublevel K₀ hrbar rfl).1 r hr).1
      exact (not_le_of_gt hlt)
        ((hy₀_min hy_S).trans (hconv.trans (mul_le_of_le_one_left hGr_nn hθ_le)))
    have hi : |r i - 1| ≤ ‖r - rbar‖ := by
      simpa [rbar, Real.norm_eq_abs] using norm_le_pi_norm (r - rbar) i
    dsimp [M, ρ] at hnorm_lt ⊢; linarith [(abs_le.mp hi).2, hε_pos]
  obtain ⟨δ_loc, hδ_loc, α_C, hα_C, C_C, hC_C, hcalabi_loc⟩ :=
    exists_delta_calabiFlow_global_expConv K₀ hrbar rfl
  obtain ⟨η₁, hη₁, hball_G⟩ := Metric.continuousAt_iff.mp
    (hG_cont.continuousAt ((isOpen_admissibleSpace K₀).mem_nhds hrbar_mem)) _ hm_pos
  obtain ⟨η₂, hη₂, hball_K⟩ := Metric.continuousAt_iff.mp
    ((contDiffOn_scalarCurvature K₀).continuousOn.continuousAt
      ((isOpen_admissibleSpace K₀).mem_nhds hrbar_mem)) δ_loc hδ_loc
  let η : ℝ := min (min (η₁ / 2) (η₂ / 2)) (ρ / 2)
  have hη_pos : 0 < η := lt_min (lt_min (half_pos hη₁) (half_pos hη₂)) (half_pos hρ_pos)
  let r₀ : Fin 5 → ℝ := Function.update rbar 0 (1 + η)
  have hr₀_mem : r₀ ∈ admissibleSpace K₀ := by
    rw [admissibleSpace_eq_posOrthant]; intro i
    by_cases hi0 : i = 0
    · subst hi0; simp [r₀]; linarith
    · simp [r₀, hi0, rbar]
  have hr₀_ne : r₀ ≠ rbar := fun heq ↦ by have h0 := congrFun heq 0; simp [r₀, rbar] at h0; linarith
  have hKr₀_ne : scalarCurvature K₀ r₀ ≠ Kbar := fun heq ↦
    hr₀_ne (eq_of_scalarCurvature_eq (mem_admissibleSpace_iff.mp hr₀_mem) hrbar heq)
  have hr₀_dist : dist r₀ rbar ≤ η := by
    rw [dist_eq_norm]; refine (pi_norm_le_iff_of_nonneg hη_pos.le).mpr fun i ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0; simp [r₀, rbar, abs_of_pos hη_pos]
    · simp [r₀, hi0, rbar, hη_pos.le]
  have hGr₀_lt : shiftedEnergyPotential K₀ Kbar rbar r₀ <
      shiftedEnergyPotential K₀ Kbar rbar y₀ := by
    have hd := hball_G (hr₀_dist.trans_lt
      ((min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη₁))))
    rw [shiftedEnergyPotential_self, Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hKr₀_lt : ‖scalarCurvature K₀ r₀ - scalarCurvature K₀ rbar‖ < δ_loc := by
    have hd := hball_K (hr₀_dist.trans_lt
      ((min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη₂))))
    rwa [dist_eq_norm] at hd
  have hr₀_sub_M : ∀ r ∈ admissibleSpace K₀,
      shiftedEnergyPotential K₀ Kbar rbar r ≤ shiftedEnergyPotential K₀ Kbar rbar r₀ →
      ∀ i : Fin 5, r i ≤ M := fun r hr hle ↦ hsub_M r hr (hle.trans_lt hGr₀_lt)
  obtain ⟨-, γ_R, hγR_sol, -, hγR_exp, hγR_tend, -⟩ :=
    ricciFlow_global_expConv_of_curvature_le_collarBound K₀ hrbar rfl hr₀_mem hr₀_sub_M
      ⟨by norm_num, by linarith⟩ (fun i ↦ (hKbar_mem i).2)
  obtain ⟨γ_C, hγC_sol, hγC_exp, hγC_tend, -⟩ := hcalabi_loc r₀ hr₀_mem hKr₀_lt
  have hC_pos_witness : 0 < C_C * ‖r₀ - rbar‖ + 1 := by
    have hnn : 0 ≤ C_C * ‖r₀ - rbar‖ := mul_nonneg hC_C.le (norm_nonneg _)
    positivity
  refine ⟨M, r₀, hM_gt_one, hr₀_mem, hr₀_ne, hKr₀_ne, hr₀_sub_M, hKbar_mem,
    ⟨γ_R, hγR_sol, hγR_exp, hγR_tend⟩,
    ⟨γ_C, hγC_sol, ⟨C_C * ‖r₀ - rbar‖ + 1, hC_pos_witness, α_C, hα_C, fun t ht ↦
      (hγC_exp t ht).trans (by
        have hexp_nn : 0 ≤ Real.exp (-α_C * t) := (Real.exp_pos _).le
        nlinarith)⟩, hγC_tend⟩⟩

end Witnesses

end Papers.arxiv_2309_01205
