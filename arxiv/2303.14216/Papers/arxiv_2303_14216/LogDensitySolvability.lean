/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu, "Two
   Finite Element Approaches for the Porous Medium Equation That Are Positivity Preserving and
   Energy Stable", arXiv:2303.14216v1, https://arxiv.org/abs/2303.14216v1, DOI:
   https://doi.org/10.1007/s10915-024-02642-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2303_14216.LogDensityScheme

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous Galerkin Log-Density FEM Scheme: Unique Solvability & Newton Step

Nodal reformulation, strict convexity and coercivity of the discrete variational functional,
unique solvability for symmetric positive semidefinite stiffness operators, and Newton
linearization for the mass-lumped semi-implicit $P_1$ log-density scheme from Arjun Vijaywargiya
and Guosheng Fu, *Two Finite Element Approaches for the Porous Medium Equation that are Positivity
Preserving and Energy Stable* (`arXiv:2303.14216v1`, `main.tex`,
Section 2, lines 336–378 and Newton iteration remark, lines 446–458):

1. **Nodal matrix-vector system**:
   `SimplicialMesh.nodalStiffnessApply`,
   `SimplicialMesh.nodalLogDensityRes` ((17)), and the exact
   equivalence `isLogDensityStep_lumpedMass_iff_nodal`.
2. **Variational formulation, strict convexity & unique solvability**:
   `SimplicialMesh.discreteLogFunctional` ((19)),
   elementary coercivity bound `exp_sub_mul_ge_abs_sub`, strict convexity
   `strictConvexOn_discreteLogFunctional`, global minimizer existence
   `exists_isMinOn_discreteLogFunctional`, Euler–Lagrange equivalence
   `isLogDensityStep_iff_isMinOn_discreteLogFunctional`, general PSD unique
   solvability `existsUnique_logDensityStep_of_psd` /
   `existsUnique_logDensitySeq_of_psd`, and concrete specializations
   (`stiffness`, `lumpedStiffness`, `edgeStiffness`).
3. **Newton linearization**:
   `SimplicialMesh.newtonLogDensityResidual`, Fréchet derivative
   `hasFDerivAt_nodalLogDensityRes`, exact linearization identity
   `newtonLinearSystem_eq_fderiv`, and linear system unique solvability
   `existsUnique_newtonLogDensityStep`.

## Main declarations

- `SimplicialMesh.nodalStiffnessApply`,
  `SimplicialMesh.nodalLogDensityRes`,
  `isLogDensityStep_lumpedMass_iff_nodal`.
- `SimplicialMesh.discreteLogFunctional`,
  `exp_sub_mul_ge_abs_sub`,
  `strictConvexOn_discreteLogFunctional`,
  `exists_isMinOn_discreteLogFunctional`,
  `isLogDensityStep_of_isMinOn`,
  `isMinOn_of_isLogDensityStep`,
  `isLogDensityStep_iff_isMinOn_discreteLogFunctional`,
  `existsUnique_logDensityStep_of_psd`,
  `existsUnique_logDensityStep_stiffness`,
  `existsUnique_logDensityStep_lumpedStiffness`,
  `existsUnique_logDensityStep_edgeStiffness`,
  `existsUnique_logDensitySeq_of_psd`,
  `existsUnique_logDensitySeq_stiffness`,
  `existsUnique_logDensitySeq_lumpedStiffness`,
  `existsUnique_logDensitySeq_edgeStiffness`.
- `SimplicialMesh.newtonLogDensityResidual`,
  `hasFDerivAt_nodalLogDensityRes`,
  `fderiv_nodalLogDensityRes_apply`,
  `newtonLinearSystem_eq_fderiv`,
  `newtonLogDensityResidual_eq_zero_iff`,
  `existsUnique_newtonLogDensityStep`.

## Source correspondence

- `main.tex`, Section 2 ((17), (19), Theorem 2.2, lines 336–378; Newton iteration remark,
  lines 446–458).
-/

public section

namespace Papers.arxiv_2303_14216

open Filter MeasureTheory Topology

section NodalFormulation

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

namespace SimplicialMesh

/-- Action of the nodal stiffness matrix `(A^{n-1} c)_v = A(γ; u_c, φ_v)` on nodal coefficient
vectors `c : mesh.vertices → ℝ`. -/
noncomputable def nodalStiffnessApply [NeZero d] (mesh : SimplicialMesh Ω)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (γ : EuclideanSpace ℝ (Fin d) → ℝ) (c : mesh.vertices → ℝ) (v : mesh.vertices) : ℝ :=
  A γ (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ) (mesh.hatBasis v.1)

/-- Definitional unfolding of `SimplicialMesh.nodalStiffnessApply`. -/
theorem nodalStiffnessApply_def [NeZero d] (mesh : SimplicialMesh Ω)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (γ : EuclideanSpace ℝ (Fin d) → ℝ) (c : mesh.vertices → ℝ) (v : mesh.vertices) :
    mesh.nodalStiffnessApply A γ c v =
      A γ (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ) (mesh.hatBasis v.1) := by rfl

/-- Nodal matrix-vector residual `M (exp(c) - exp(u^{n-1})) + Δt A^{n-1} c` at vertex `v`. -/
noncomputable def nodalLogDensityRes [NeZero d] (mesh : SimplicialMesh Ω)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (m Δt : ℝ) (uPrev : EuclideanSpace ℝ (Fin d) → ℝ) (c : mesh.vertices → ℝ)
    (v : mesh.vertices) : ℝ :=
  mesh.lumpedMassDiag v * (Real.exp (c v) - Real.exp (uPrev v.1)) +
    Δt * mesh.nodalStiffnessApply A (fun x ↦ m * Real.exp (m * uPrev x)) c v

/-- Definitional unfolding of `SimplicialMesh.nodalLogDensityRes`. -/
theorem nodalLogDensityRes_def [NeZero d] (mesh : SimplicialMesh Ω)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (m Δt : ℝ) (uPrev : EuclideanSpace ℝ (Fin d) → ℝ) (c : mesh.vertices → ℝ)
    (v : mesh.vertices) :
    mesh.nodalLogDensityRes A m Δt uPrev c v =
      mesh.lumpedMassDiag v * (Real.exp (c v) - Real.exp (uPrev v.1)) +
        Δt * mesh.nodalStiffnessApply A (fun x ↦ m * Real.exp (m * uPrev x)) c v := by rfl

/-- Variational energy functional on nodal coefficient vectors `c : mesh.vertices → ℝ`:
$F(c) = \underline{1} \cdot M \exp(c) - c \cdot M \exp(u^{n-1})
+ \frac{\Delta t}{2} c \cdot A^{n-1} c$. -/
noncomputable def discreteLogFunctional [NeZero d] (mesh : SimplicialMesh Ω)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (m Δt : ℝ) (uPrev : EuclideanSpace ℝ (Fin d) → ℝ) (c : mesh.vertices → ℝ) : ℝ :=
  (∑ v : mesh.vertices, mesh.lumpedMassDiag v * Real.exp (c v)) -
    (∑ v : mesh.vertices, c v * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1))) +
    (Δt / 2) * A (fun x ↦ m * Real.exp (m * uPrev x))
      (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ)
      (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Definitional unfolding of `SimplicialMesh.discreteLogFunctional`. -/
theorem discreteLogFunctional_def [NeZero d] (mesh : SimplicialMesh Ω)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (m Δt : ℝ) (uPrev : EuclideanSpace ℝ (Fin d) → ℝ) (c : mesh.vertices → ℝ) :
    mesh.discreteLogFunctional A m Δt uPrev c =
      (∑ v : mesh.vertices, mesh.lumpedMassDiag v * Real.exp (c v)) -
        (∑ v : mesh.vertices, c v * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1))) +
        (Δt / 2) * A (fun x ↦ m * Real.exp (m * uPrev x))
          (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ)
          (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ) := by rfl

/-- Newton linearization residual
$(M D(c^{(k-1)}) + \Delta t A^{n-1}) c^{(k)} - M (D(c^{(k-1)}) c^{(k-1)} - \exp(c^{(k-1)})
+ \exp(u^{n-1}))$. -/
noncomputable def newtonLogDensityResidual [NeZero d] (mesh : SimplicialMesh Ω)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (m Δt : ℝ) (uPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (cPrev cNext : mesh.vertices → ℝ) (v : mesh.vertices) : ℝ :=
  ((mesh.lumpedMassDiag v * Real.exp (cPrev v)) * cNext v +
      Δt * mesh.nodalStiffnessApply A (fun x ↦ m * Real.exp (m * uPrev x)) cNext v) -
    mesh.lumpedMassDiag v *
      (Real.exp (cPrev v) * cPrev v - Real.exp (cPrev v) + Real.exp (uPrev v.1))

/-- Definitional unfolding of `SimplicialMesh.newtonLogDensityResidual`. -/
theorem newtonLogDensityResidual_def [NeZero d] (mesh : SimplicialMesh Ω)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (m Δt : ℝ) (uPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (cPrev cNext : mesh.vertices → ℝ) (v : mesh.vertices) :
    mesh.newtonLogDensityResidual A m Δt uPrev cPrev cNext v =
      ((mesh.lumpedMassDiag v * Real.exp (cPrev v)) * cNext v +
          Δt * mesh.nodalStiffnessApply A (fun x ↦ m * Real.exp (m * uPrev x)) cNext v) -
        mesh.lumpedMassDiag v *
          (Real.exp (cPrev v) * cPrev v - Real.exp (cPrev v) + Real.exp (uPrev v.1)) := by rfl

end SimplicialMesh

private lemma linear_sum_p1Space [NeZero d] (mesh : SimplicialMesh Ω)
    (B : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (hB_add : ∀ α₁ ∈ mesh.p1Space, ∀ α₂ ∈ mesh.p1Space, B (α₁ + α₂) = B α₁ + B α₂)
    (hB_smul : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, B (r • α) = r * B α)
    (c : mesh.vertices → ℝ) :
    B (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ) =
      ∑ v : mesh.vertices, c v * B (mesh.hatBasis v.1) := by
  rw [mesh.p1NodalEquiv_symm_apply]
  suffices h : ∀ s : Finset mesh.vertices,
      (∑ v ∈ s, c v • mesh.hatBasis v.1 ∈ mesh.p1Space) ∧
        B (∑ v ∈ s, c v • mesh.hatBasis v.1) = ∑ v ∈ s, c v * B (mesh.hatBasis v.1) from
    (h Finset.univ).2
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨mesh.p1Space.zero_mem, ?_⟩
    simpa using hB_smul 0 0 mesh.p1Space.zero_mem
  | @insert v s hvs ih =>
    have hv_mem : c v • mesh.hatBasis v.1 ∈ mesh.p1Space :=
      mesh.p1Space.smul_mem _ (mesh.hatBasis_mem_p1Space v.1)
    rw [Finset.sum_insert hvs, Finset.sum_insert hvs]
    exact ⟨mesh.p1Space.add_mem hv_mem ih.1, by
      rw [hB_add _ hv_mem _ ih.1, hB_smul _ _ (mesh.hatBasis_mem_p1Space v.1), ih.2]⟩

private lemma p1NodalEquiv_symm_eval [NeZero d] (mesh : SimplicialMesh Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ mesh.p1Space) :
    (mesh.p1NodalEquiv.symm (fun v : mesh.vertices ↦ u v.1) : EuclideanSpace ℝ (Fin d) → ℝ) =
      u := by
  have hfun : (fun v : mesh.vertices ↦ u v.1) = mesh.p1NodalEquiv ⟨u, hu⟩ := by
    ext v; exact (mesh.p1NodalEquiv_apply ⟨u, hu⟩ v).symm
  rw [hfun]
  exact congrArg (fun z : mesh.p1Space ↦ (z : EuclideanSpace ℝ (Fin d) → ℝ))
    (mesh.p1NodalEquiv.symm_apply_apply ⟨u, hu⟩)

/-- Equivalence between the variational step `IsLogDensityStep` with `mesh.lumpedMass` and the
nodal system `nodalLogDensityRes = 0` for `0 < Δt`. -/
theorem isLogDensityStep_lumpedMass_iff_nodal [NeZero d] (mesh : SimplicialMesh Ω)
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (huPrev : uPrev ∈ mesh.p1Space) (hdt : 0 < Δt)
    (hA_add : ∀ α ∈ mesh.p1Space, ∀ β₁ ∈ mesh.p1Space, ∀ β₂ ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (β₁ + β₂) =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α β₁ +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α β₂)
    (hA_smul : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (r • β) =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β) :
    IsLogDensityStep mesh mesh.lumpedMass A m Δt uPrev uNext ↔
      uNext ∈ mesh.p1Space ∧
        ∀ v : mesh.vertices,
          mesh.nodalLogDensityRes A m Δt uPrev (fun w ↦ uNext w.1) v = 0 := by
  let γ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ m * Real.exp (m * uPrev x)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (Real.exp (uNext x) - Real.exp (uPrev x)) / Δt
  refine ⟨fun hstep ↦ ?_, fun ⟨huNext, hnodal⟩ ↦ ?_⟩
  · rw [isLogDensityStep_iff] at hstep
    rcases hstep with ⟨_, huNext, heqs⟩
    refine ⟨huNext, fun v ↦ ?_⟩
    have heq := heqs (mesh.hatBasis v.1) (mesh.hatBasis_mem_p1Space v.1)
    rw [lumpedMass_hatBasis_eq] at heq
    have hmul := congrArg (Δt * ·) heq
    rw [mul_zero, mul_add] at hmul
    rw [mesh.nodalLogDensityRes_def, mesh.nodalStiffnessApply_def,
      p1NodalEquiv_symm_eval mesh huNext]
    have hsimp : Δt * (mesh.lumpedMassDiag v * f v.1) =
        mesh.lumpedMassDiag v * (Real.exp (uNext v.1) - Real.exp (uPrev v.1)) := by
      dsimp only [f]; field_simp [hdt.ne']
    linarith
  · rw [isLogDensityStep_iff]
    refine ⟨huPrev, huNext, fun w hw ↦ ?_⟩
    let B : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun β ↦ mesh.lumpedMass f β + A γ uNext β
    have hB_add : ∀ β₁ ∈ mesh.p1Space, ∀ β₂ ∈ mesh.p1Space, B (β₁ + β₂) = B β₁ + B β₂ :=
      fun β₁ h1 β₂ h2 ↦ by
        dsimp only [B]
        rw [mesh.lumpedMass_add_right, hA_add uNext huNext β₁ h1 β₂ h2]
        ring
    have hB_smul : ∀ (r : ℝ), ∀ β ∈ mesh.p1Space, B (r • β) = r * B β :=
      fun r β hβ ↦ by
        dsimp only [B]
        rw [mesh.lumpedMass_smul_right, hA_smul r uNext huNext β hβ]
        ring
    have hw_eq : (mesh.p1NodalEquiv.symm (fun v : mesh.vertices ↦ w v.1) :
        EuclideanSpace ℝ (Fin d) → ℝ) = w := p1NodalEquiv_symm_eval mesh hw
    change B w = 0
    rw [← hw_eq, linear_sum_p1Space mesh B hB_add hB_smul]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hres := hnodal v
    rw [mesh.nodalLogDensityRes_def, mesh.nodalStiffnessApply_def,
      p1NodalEquiv_symm_eval mesh huNext] at hres
    have hBv : Δt * B (mesh.hatBasis v.1) = 0 := by
      dsimp only [B]
      rw [lumpedMass_hatBasis_eq]
      have hsimp : Δt * (mesh.lumpedMassDiag v * f v.1) =
          mesh.lumpedMassDiag v * (Real.exp (uNext v.1) - Real.exp (uPrev v.1)) := by
        dsimp only [f]; field_simp [hdt.ne']
      linarith
    rw [(mul_eq_zero.mp hBv).resolve_left hdt.ne', mul_zero]

end NodalFormulation

section VariationalSolvability

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Elementary coercivity lower bound on `ℝ`: for `b > 0` and all `t : ℝ`,
`b * |t| - max 0 (-2 * b * (1 - Real.log (2 * b))) ≤ Real.exp t - b * t`. -/
theorem exp_sub_mul_ge_abs_sub {b : ℝ} (hb : 0 < b) (t : ℝ) :
    b * |t| - max 0 (-2 * b * (1 - Real.log (2 * b))) ≤ Real.exp t - b * t := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    have hexp := Real.add_one_le_exp (t - Real.log (2 * b))
    have h2b : (0 : ℝ) < 2 * b := by positivity
    have hmul : (2 * b) * (t - Real.log (2 * b) + 1) ≤
        (2 * b) * Real.exp (t - Real.log (2 * b)) :=
      mul_le_mul_of_nonneg_left hexp h2b.le
    rw [Real.exp_sub, Real.exp_log h2b, mul_div_cancel₀ _ h2b.ne'] at hmul
    have hmax : -2 * b * (1 - Real.log (2 * b)) ≤ max 0 (-2 * b * (1 - Real.log (2 * b))) :=
      le_max_right _ _
    linarith
  · push Not at ht
    rw [abs_of_neg ht]
    have hmax : 0 ≤ max 0 (-2 * b * (1 - Real.log (2 * b))) := le_max_left _ _
    have hexp : 0 < Real.exp t := Real.exp_pos t
    linarith

private lemma bilinear_combo_expand (mesh : SimplicialMesh Ω)
    (B : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (hB_symm : ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space, B α β = B β α)
    (hB_add : ∀ α ∈ mesh.p1Space, ∀ β₁ ∈ mesh.p1Space, ∀ β₂ ∈ mesh.p1Space,
      B α (β₁ + β₂) = B α β₁ + B α β₂)
    (hB_smul : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space, B α (r • β) = r * B α β)
    {u w : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ mesh.p1Space) (hw : w ∈ mesh.p1Space)
    (a b : ℝ) :
    B (a • u + b • w) (a • u + b • w) =
      a ^ 2 * B u u + 2 * a * b * B u w + b ^ 2 * B w w := by
  have hau : a • u ∈ mesh.p1Space := mesh.p1Space.smul_mem a hu
  have hbw : b • w ∈ mesh.p1Space := mesh.p1Space.smul_mem b hw
  have hsum : a • u + b • w ∈ mesh.p1Space := mesh.p1Space.add_mem hau hbw
  rw [hB_add _ hsum _ hau _ hbw, hB_symm _ hsum _ hau, hB_symm _ hsum _ hbw,
    hB_add _ hau _ hau _ hbw, hB_add _ hbw _ hau _ hbw,
    hB_smul a _ hau _ hu, hB_smul b _ hau _ hw, hB_symm _ hau _ hu, hB_symm _ hau _ hw,
    hB_smul a _ hu _ hu, hB_smul a _ hw _ hu,
    hB_smul a _ hbw _ hu, hB_smul b _ hbw _ hw, hB_symm _ hbw _ hu, hB_symm _ hbw _ hw,
    hB_smul b _ hu _ hw, hB_smul b _ hw _ hw, hB_symm _ hw _ hu]
  ring

private lemma discreteLogFunctional_continuous [NeZero d] (mesh : SimplicialMesh Ω)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (m Δt : ℝ) (uPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (hA_add_left : ∀ α₁ ∈ mesh.p1Space, ∀ α₂ ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) (α₁ + α₂) β =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α₁ β +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α₂ β)
    (hA_smul_left : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) (r • α) β =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β)
    (hA_add_right : ∀ α ∈ mesh.p1Space, ∀ β₁ ∈ mesh.p1Space, ∀ β₂ ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (β₁ + β₂) =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α β₁ +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α β₂)
    (hA_smul_right : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (r • β) =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β) :
    Continuous (mesh.discreteLogFunctional A m Δt uPrev) := by
  let γ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ m * Real.exp (m * uPrev x)
  have hquad : ∀ c : mesh.vertices → ℝ,
      A γ (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ)
          (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ) =
        ∑ v : mesh.vertices, c v *
          (∑ w : mesh.vertices, c w * A γ (mesh.hatBasis v.1) (mesh.hatBasis w.1)) := fun c ↦ by
    rw [linear_sum_p1Space mesh
      (fun α ↦ A γ α (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ))
      (fun α₁ h1 α₂ h2 ↦ hA_add_left α₁ h1 α₂ h2 _ (mesh.p1NodalEquiv.symm c).2)
      (fun r α hα ↦ hA_smul_left r α hα _ (mesh.p1NodalEquiv.symm c).2) c]
    refine Finset.sum_congr rfl fun v _ ↦ congrArg (c v * ·) ?_
    exact linear_sum_p1Space mesh (fun β ↦ A γ (mesh.hatBasis v.1) β)
      (fun β₁ h1 β₂ h2 ↦ hA_add_right _ (mesh.hatBasis_mem_p1Space v.1) β₁ h1 β₂ h2)
      (fun r β hβ ↦ hA_smul_right r _ (mesh.hatBasis_mem_p1Space v.1) β hβ) c
  have heq : mesh.discreteLogFunctional A m Δt uPrev = fun c ↦
      (∑ v : mesh.vertices, mesh.lumpedMassDiag v * Real.exp (c v)) -
        (∑ v : mesh.vertices, c v * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1))) +
        (Δt / 2) * ∑ v : mesh.vertices, c v *
          (∑ w : mesh.vertices, c w * A γ (mesh.hatBasis v.1) (mesh.hatBasis w.1)) := by
    ext c; rw [mesh.discreteLogFunctional_def, hquad c]
  rw [heq]
  fun_prop

/-- Strict convexity of `mesh.discreteLogFunctional A m Δt uPrev` on `Set.univ` whenever `0 ≤ Δt`
and `A` is symmetric positive semidefinite and bilinear on `mesh.p1Space`. -/
theorem strictConvexOn_discreteLogFunctional [NeZero d] (mesh : SimplicialMesh Ω)
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} (uPrev : EuclideanSpace ℝ (Fin d) → ℝ) (hdt : 0 ≤ Δt)
    (hA_symm : ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α β =
        A (fun x ↦ m * Real.exp (m * uPrev x)) β α)
    (hA_nonneg : ∀ α ∈ mesh.p1Space, 0 ≤ A (fun x ↦ m * Real.exp (m * uPrev x)) α α)
    (hA_add : ∀ α ∈ mesh.p1Space, ∀ β₁ ∈ mesh.p1Space, ∀ β₂ ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (β₁ + β₂) =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α β₁ +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α β₂)
    (hA_smul : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (r • β) =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β) :
    StrictConvexOn ℝ Set.univ (mesh.discreteLogFunctional A m Δt uPrev) := by
  let γ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ m * Real.exp (m * uPrev x)
  let F₁ : (mesh.vertices → ℝ) → ℝ := fun c ↦
    ∑ v : mesh.vertices, mesh.lumpedMassDiag v * Real.exp (c v)
  let F₂ : (mesh.vertices → ℝ) → ℝ := fun c ↦
    -(∑ v : mesh.vertices, c v * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1))) +
      (Δt / 2) * A γ (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ)
        (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ)
  have hF₁ : StrictConvexOn ℝ Set.univ F₁ := by
    refine ⟨convex_univ, fun c₁ _ c₂ _ hcne a b ha hb hab ↦ ?_⟩
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hcne
    have hle : ∀ v ∈ (Finset.univ : Finset mesh.vertices),
        mesh.lumpedMassDiag v * Real.exp ((a • c₁ + b • c₂) v) ≤
          a * (mesh.lumpedMassDiag v * Real.exp (c₁ v)) +
            b * (mesh.lumpedMassDiag v * Real.exp (c₂ v)) := fun v _ ↦ by
      have hexp := convexOn_exp.2 (Set.mem_univ (c₁ v)) (Set.mem_univ (c₂ v)) ha.le hb.le hab
      have hmul := mul_le_mul_of_nonneg_left hexp (mesh.lumpedMassDiag_pos v).le
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        hmul.trans_eq (by ring)
    have hlt : mesh.lumpedMassDiag v₀ * Real.exp ((a • c₁ + b • c₂) v₀) <
        a * (mesh.lumpedMassDiag v₀ * Real.exp (c₁ v₀)) +
          b * (mesh.lumpedMassDiag v₀ * Real.exp (c₂ v₀)) := by
      have hexp := strictConvexOn_exp.2 (Set.mem_univ (c₁ v₀)) (Set.mem_univ (c₂ v₀)) hv₀ ha hb hab
      have hmul := mul_lt_mul_of_pos_left hexp (mesh.lumpedMassDiag_pos v₀)
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        hmul.trans_eq (by ring)
    have hsum := Finset.sum_lt_sum hle ⟨v₀, Finset.mem_univ v₀, hlt⟩
    simpa only [F₁, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib] using hsum
  have hF₂ : ConvexOn ℝ Set.univ F₂ := by
    refine ⟨convex_univ, fun c₁ _ c₂ _ a b ha hb hab ↦ ?_⟩
    let u₁ : EuclideanSpace ℝ (Fin d) → ℝ := mesh.p1NodalEquiv.symm c₁
    let u₂ : EuclideanSpace ℝ (Fin d) → ℝ := mesh.p1NodalEquiv.symm c₂
    have hu₁ : u₁ ∈ mesh.p1Space := (mesh.p1NodalEquiv.symm c₁).2
    have hu₂ : u₂ ∈ mesh.p1Space := (mesh.p1NodalEquiv.symm c₂).2
    have heq_combo : (mesh.p1NodalEquiv.symm (a • c₁ + b • c₂) : EuclideanSpace ℝ (Fin d) → ℝ) =
        a • u₁ + b • u₂ := by
      simp [u₁, u₂, map_add, map_smul]
    have hcomb := bilinear_combo_expand mesh (A γ) hA_symm hA_add hA_smul hu₁ hu₂ a b
    have hsub : A γ (u₁ - u₂) (u₁ - u₂) = A γ u₁ u₁ - 2 * A γ u₁ u₂ + A γ u₂ u₂ := by
      have h1 := bilinear_combo_expand mesh (A γ) hA_symm hA_add hA_smul hu₁ hu₂ 1 (-1)
      simpa [sub_eq_add_neg, one_smul, neg_one_smul] using h1
    have hdiff_quad : 0 ≤ a * A γ u₁ u₁ + b * A γ u₂ u₂ -
        A γ (a • u₁ + b • u₂) (a • u₁ + b • u₂) := by
      have hid : a * A γ u₁ u₁ + b * A γ u₂ u₂ -
          (a ^ 2 * A γ u₁ u₁ + 2 * a * b * A γ u₁ u₂ + b ^ 2 * A γ u₂ u₂) =
          a * b * (A γ u₁ u₁ - 2 * A γ u₁ u₂ + A γ u₂ u₂) := by
        calc a * A γ u₁ u₁ + b * A γ u₂ u₂ -
              (a ^ 2 * A γ u₁ u₁ + 2 * a * b * A γ u₁ u₂ + b ^ 2 * A γ u₂ u₂)
            = a * (a + b) * A γ u₁ u₁ + b * (a + b) * A γ u₂ u₂ -
                (a ^ 2 * A γ u₁ u₁ + 2 * a * b * A γ u₁ u₂ + b ^ 2 * A γ u₂ u₂) := by rw [hab]; ring
          _ = a * b * (A γ u₁ u₁ - 2 * A γ u₁ u₂ + A γ u₂ u₂) := by ring
      rw [hcomb, hid, ← hsub]
      exact mul_nonneg (mul_nonneg ha hb) (hA_nonneg (u₁ - u₂) (mesh.p1Space.sub_mem hu₁ hu₂))
    have hlin :
        ∑ v : mesh.vertices, (a • c₁ + b • c₂) v * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1)) =
          a * ∑ v : mesh.vertices, c₁ v * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1)) +
            b * ∑ v : mesh.vertices, c₂ v * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    dsimp only [F₂]
    rw [heq_combo, hlin]
    have hdt2 : 0 ≤ Δt / 2 := by positivity
    have hq := mul_le_mul_of_nonneg_left hdiff_quad hdt2
    simp only [smul_eq_mul]
    linarith
  have heq : mesh.discreteLogFunctional A m Δt uPrev = F₁ + F₂ := by
    ext c
    dsimp only [Pi.add_apply, F₁, F₂]
    rw [mesh.discreteLogFunctional_def]
    ring
  rw [heq]
  exact hF₁.add_convexOn hF₂

/-- Existence of a global minimizer of `discreteLogFunctional` via compact-box coercivity. -/
theorem exists_isMinOn_discreteLogFunctional [NeZero d] (mesh : SimplicialMesh Ω)
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} (uPrev : EuclideanSpace ℝ (Fin d) → ℝ) (hdt : 0 < Δt)
    (hA_symm : ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α β =
        A (fun x ↦ m * Real.exp (m * uPrev x)) β α)
    (hA_nonneg : ∀ α ∈ mesh.p1Space, 0 ≤ A (fun x ↦ m * Real.exp (m * uPrev x)) α α)
    (hA_add : ∀ α ∈ mesh.p1Space, ∀ β₁ ∈ mesh.p1Space, ∀ β₂ ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (β₁ + β₂) =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α β₁ +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α β₂)
    (hA_smul : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (r • β) =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β) :
    ∃ cStar : mesh.vertices → ℝ,
      IsMinOn (mesh.discreteLogFunctional A m Δt uPrev) Set.univ cStar := by
  let F := mesh.discreteLogFunctional A m Δt uPrev
  let b : mesh.vertices → ℝ := fun v ↦ Real.exp (uPrev v.1)
  let C : mesh.vertices → ℝ := fun v ↦ max 0 (-2 * b v * (1 - Real.log (2 * b v)))
  let Kconst : ℝ := ∑ v : mesh.vertices, mesh.lumpedMassDiag v * C v
  let R : ℝ := 1 + ∑ v : mesh.vertices, max 0 ((F 0 + Kconst + 1) / (mesh.lumpedMassDiag v * b v))
  have hR_pos : 0 < R := by
    have hsum : 0 ≤ ∑ v : mesh.vertices,
        max 0 ((F 0 + Kconst + 1) / (mesh.lumpedMassDiag v * b v)) :=
      Finset.sum_nonneg fun v _ ↦ le_max_left _ _
    linarith
  have hF_coercive : ∀ c : mesh.vertices → ℝ,
      ∑ v : mesh.vertices, mesh.lumpedMassDiag v * (b v * |c v|) - Kconst ≤ F c := by
    intro c
    have hquad : 0 ≤ (Δt / 2) * A (fun x ↦ m * Real.exp (m * uPrev x))
        (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ)
        (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ) :=
      mul_nonneg (by positivity) (hA_nonneg _ (mesh.p1NodalEquiv.symm c).2)
    have hsum_lb : ∑ v : mesh.vertices, mesh.lumpedMassDiag v * (b v * |c v| - C v) ≤
        ∑ v : mesh.vertices, mesh.lumpedMassDiag v * Real.exp (c v) -
          ∑ v : mesh.vertices, c v * (mesh.lumpedMassDiag v * b v) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hsc := exp_sub_mul_ge_abs_sub (Real.exp_pos (uPrev v.1)) (c v)
      have hmul := mul_le_mul_of_nonneg_left hsc (mesh.lumpedMassDiag_pos v).le
      dsimp only [b, C] at hmul ⊢
      linarith
    have hsplit : ∑ v : mesh.vertices, mesh.lumpedMassDiag v * (b v * |c v| - C v) =
        (∑ v : mesh.vertices, mesh.lumpedMassDiag v * (b v * |c v|)) - Kconst := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; rfl
    rw [← hsplit]
    dsimp only [F]
    rw [mesh.discreteLogFunctional_def]
    linarith
  let box : Set (mesh.vertices → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hzero_box : (0 : mesh.vertices → ℝ) ∈ box := fun _ _ ↦ by
    change -R ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ R
    exact ⟨by linarith, by linarith⟩
  have hA_add_left : ∀ α₁ ∈ mesh.p1Space, ∀ α₂ ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) (α₁ + α₂) β =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α₁ β +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α₂ β := fun α₁ h1 α₂ h2 β hβ ↦ by
    rw [hA_symm _ (mesh.p1Space.add_mem h1 h2) _ hβ, hA_add β hβ α₁ h1 α₂ h2,
      hA_symm _ hβ _ h1, hA_symm _ hβ _ h2]
  have hA_smul_left : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) (r • α) β =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β := fun r α hα β hβ ↦ by
    rw [hA_symm _ (mesh.p1Space.smul_mem r hα) _ hβ, hA_smul r β hβ α hα, hA_symm _ hβ _ hα]
  have hF_cont : Continuous F :=
    discreteLogFunctional_continuous mesh A m Δt uPrev hA_add_left hA_smul_left hA_add hA_smul
  obtain ⟨cStar, -, hcStar⟩ := hbox_compact.exists_isMinOn ⟨0, hzero_box⟩ hF_cont.continuousOn
  refine ⟨cStar, fun c _ ↦ ?_⟩
  by_cases hc : c ∈ box
  · exact hcStar hc
  · have hnot : ∃ v₀ : mesh.vertices, R < |c v₀| := by
      by_contra h
      push Not at h
      exact hc fun v _ ↦ abs_le.mp (h v)
    obtain ⟨v₀, hv₀⟩ := hnot
    have hterm : mesh.lumpedMassDiag v₀ * (b v₀ * |c v₀|) ≤
        ∑ v : mesh.vertices, mesh.lumpedMassDiag v * (b v * |c v|) :=
      Finset.single_le_sum (f := fun v ↦ mesh.lumpedMassDiag v * (b v * |c v|))
        (fun v _ ↦ mul_nonneg (mesh.lumpedMassDiag_pos v).le
          (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)))
        (Finset.mem_univ v₀)
    have hcoeff_pos : 0 < mesh.lumpedMassDiag v₀ * b v₀ :=
      mul_pos (mesh.lumpedMassDiag_pos v₀) (Real.exp_pos _)
    have hR_ge : (F 0 + Kconst + 1) / (mesh.lumpedMassDiag v₀ * b v₀) < R := by
      have h1 : (F 0 + Kconst + 1) / (mesh.lumpedMassDiag v₀ * b v₀) ≤
          ∑ v : mesh.vertices, max 0 ((F 0 + Kconst + 1) / (mesh.lumpedMassDiag v * b v)) :=
        (le_max_right 0 _).trans (Finset.single_le_sum
          (f := fun v ↦ max 0 ((F 0 + Kconst + 1) / (mesh.lumpedMassDiag v * b v)))
          (fun v _ ↦ le_max_left 0 _) (Finset.mem_univ v₀))
      linarith
    have hmul_gt : F 0 + Kconst + 1 < mesh.lumpedMassDiag v₀ * (b v₀ * |c v₀|) := by
      rw [← mul_assoc]
      calc F 0 + Kconst + 1
          = (mesh.lumpedMassDiag v₀ * b v₀) *
              ((F 0 + Kconst + 1) / (mesh.lumpedMassDiag v₀ * b v₀)) :=
            (mul_div_cancel₀ _ hcoeff_pos.ne').symm
        _ < (mesh.lumpedMassDiag v₀ * b v₀) * |c v₀| :=
            mul_lt_mul_of_pos_left (hR_ge.trans hv₀) hcoeff_pos
    have h0_le : F cStar ≤ F 0 := hcStar hzero_box
    change F cStar ≤ F c
    linarith [hF_coercive c, hterm, hmul_gt, h0_le]

private lemma hasDerivAt_discreteLogFunctional_line [NeZero d] (mesh : SimplicialMesh Ω)
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    (m Δt : ℝ) (uPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (hA_symm : ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α β =
        A (fun x ↦ m * Real.exp (m * uPrev x)) β α)
    (hA_add : ∀ α ∈ mesh.p1Space, ∀ β₁ ∈ mesh.p1Space, ∀ β₂ ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (β₁ + β₂) =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α β₁ +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α β₂)
    (hA_smul : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (r • β) =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β)
    (c h : mesh.vertices → ℝ) :
    HasDerivAt (fun t : ℝ ↦ mesh.discreteLogFunctional A m Δt uPrev (c + t • h))
      (∑ v : mesh.vertices, h v * mesh.nodalLogDensityRes A m Δt uPrev c v) 0 := by
  let γ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ m * Real.exp (m * uPrev x)
  let u : EuclideanSpace ℝ (Fin d) → ℝ := mesh.p1NodalEquiv.symm c
  let w : EuclideanSpace ℝ (Fin d) → ℝ := mesh.p1NodalEquiv.symm h
  have hu_mem : u ∈ mesh.p1Space := (mesh.p1NodalEquiv.symm c).2
  have hw_mem : w ∈ mesh.p1Space := (mesh.p1NodalEquiv.symm h).2
  have hbilin : ∀ t : ℝ,
      A γ (mesh.p1NodalEquiv.symm (c + t • h) : EuclideanSpace ℝ (Fin d) → ℝ)
          (mesh.p1NodalEquiv.symm (c + t • h) : EuclideanSpace ℝ (Fin d) → ℝ) =
        A γ u u + 2 * t * A γ u w + t ^ 2 * A γ w w := fun t ↦ by
    have heq : (mesh.p1NodalEquiv.symm (c + t • h) : EuclideanSpace ℝ (Fin d) → ℝ) =
        (1 : ℝ) • u + t • w := by
      simp [u, w, map_add, map_smul, one_smul]
    rw [heq, bilinear_combo_expand mesh (A γ) hA_symm hA_add hA_smul hu_mem hw_mem 1 t]
    ring
  have hfun : (fun t : ℝ ↦ mesh.discreteLogFunctional A m Δt uPrev (c + t • h)) =
      fun t : ℝ ↦ (∑ v : mesh.vertices, mesh.lumpedMassDiag v * Real.exp (c v + t * h v)) -
        (∑ v : mesh.vertices, (c v + t * h v) * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1))) +
        (Δt / 2) * (A γ u u + 2 * t * A γ u w + t ^ 2 * A γ w w) := by
    ext t
    rw [mesh.discreteLogFunctional_def, hbilin t]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hd1 : HasDerivAt
      (fun t : ℝ ↦ ∑ v : mesh.vertices, mesh.lumpedMassDiag v * Real.exp (c v + t * h v))
      (∑ v : mesh.vertices, mesh.lumpedMassDiag v * (h v * Real.exp (c v))) 0 := by
    refine HasDerivAt.fun_sum fun v _ ↦ ?_
    have hinner : HasDerivAt (fun t : ℝ ↦ c v + t * h v) (h v) 0 := by
      simpa using ((hasDerivAt_id 0).mul_const (h v)).const_add (c v)
    have hexp := (Real.hasDerivAt_exp (c v + 0 * h v)).comp 0 hinner
    simpa [mul_comm (Real.exp _)] using hexp.const_mul (mesh.lumpedMassDiag v)
  have hd2 : HasDerivAt
      (fun t : ℝ ↦
        ∑ v : mesh.vertices, (c v + t * h v) * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1)))
      (∑ v : mesh.vertices, h v * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1))) 0 := by
    refine HasDerivAt.fun_sum fun v _ ↦ ?_
    have hinner : HasDerivAt (fun t : ℝ ↦ c v + t * h v) (h v) 0 := by
      simpa using ((hasDerivAt_id 0).mul_const (h v)).const_add (c v)
    exact hinner.mul_const _
  have hd3 : HasDerivAt (fun t : ℝ ↦ (Δt / 2) * (A γ u u + 2 * t * A γ u w + t ^ 2 * A γ w w))
      (Δt * A γ u w) 0 := by
    have ha : HasDerivAt (fun t : ℝ ↦ A γ u u + 2 * t * A γ u w) (2 * A γ u w) 0 := by
      simpa using (((hasDerivAt_id 0).const_mul 2).mul_const (A γ u w)).const_add (A γ u u)
    have hb : HasDerivAt (fun t : ℝ ↦ t ^ 2 * A γ w w) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (A γ w w)
    have hsum : HasDerivAt (fun t : ℝ ↦ A γ u u + 2 * t * A γ u w + t ^ 2 * A γ w w)
        (2 * A γ u w) 0 := by
      simpa only [add_zero] using ha.fun_add hb
    simpa using (hsum.const_mul (Δt / 2)).congr_deriv (by ring)
  have hstiff_sum : A γ u w = ∑ v : mesh.vertices, h v * mesh.nodalStiffnessApply A γ c v :=
    linear_sum_p1Space mesh (fun β ↦ A γ u β)
      (fun β₁ h1 β₂ h2 ↦ hA_add u hu_mem β₁ h1 β₂ h2)
      (fun r β hβ ↦ hA_smul r u hu_mem β hβ) h
  rw [hfun]
  refine ((hd1.sub hd2).add hd3).congr_deriv ?_
  rw [hstiff_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mesh.nodalLogDensityRes_def]
  change mesh.lumpedMassDiag v * (h v * Real.exp (c v)) -
      h v * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1)) +
      Δt * (h v * mesh.nodalStiffnessApply A γ c v) =
    h v * (mesh.lumpedMassDiag v * (Real.exp (c v) - Real.exp (uPrev v.1)) +
      Δt * mesh.nodalStiffnessApply A γ c v)
  ring

/-- Euler–Lagrange optimality: any global minimizer `cStar` of `discreteLogFunctional` produces
a solution `mesh.p1NodalEquiv.symm cStar` to `IsLogDensityStep` (`0 < Δt`). -/
theorem isLogDensityStep_of_isMinOn [NeZero d] (mesh : SimplicialMesh Ω)
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {uPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (huPrev : uPrev ∈ mesh.p1Space) (hdt : 0 < Δt)
    (hA_symm : ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α β =
        A (fun x ↦ m * Real.exp (m * uPrev x)) β α)
    (hA_add : ∀ α ∈ mesh.p1Space, ∀ β₁ ∈ mesh.p1Space, ∀ β₂ ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (β₁ + β₂) =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α β₁ +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α β₂)
    (hA_smul : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (r • β) =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β)
    {cStar : mesh.vertices → ℝ}
    (hmin : IsMinOn (mesh.discreteLogFunctional A m Δt uPrev) Set.univ cStar) :
    IsLogDensityStep mesh mesh.lumpedMass A m Δt uPrev
      (mesh.p1NodalEquiv.symm cStar : EuclideanSpace ℝ (Fin d) → ℝ) := by
  classical
  refine (isLogDensityStep_lumpedMass_iff_nodal mesh huPrev hdt hA_add hA_smul).mpr
    ⟨(mesh.p1NodalEquiv.symm cStar).2, fun v ↦ ?_⟩
  let h : mesh.vertices → ℝ := Pi.single v 1
  have hmin0 : IsLocalMin
      (fun t : ℝ ↦ mesh.discreteLogFunctional A m Δt uPrev (cStar + t • h)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hmin (Set.mem_univ (cStar + t • h))
  have hd0 := IsLocalMin.hasDerivAt_eq_zero hmin0
    (hasDerivAt_discreteLogFunctional_line mesh m Δt uPrev hA_symm hA_add hA_smul cStar h)
  have hsum : ∑ w : mesh.vertices, h w * mesh.nodalLogDensityRes A m Δt uPrev cStar w =
      mesh.nodalLogDensityRes A m Δt uPrev cStar v := by
    rw [Finset.sum_eq_single v]
    · simp [h]
    · intro w _ hne; simp [h, hne]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  rw [hsum] at hd0
  have hc : (fun w : mesh.vertices ↦
      (mesh.p1NodalEquiv.symm cStar : EuclideanSpace ℝ (Fin d) → ℝ) w.1) = cStar := by
    ext w; exact mesh.p1NodalEquiv_symm_apply_vertex cStar w
  rw [hc]
  exact hd0

/-- Converse variational property: any solution `uNext` to `IsLogDensityStep` minimizes
`discreteLogFunctional` globally (`0 < Δt`). -/
theorem isMinOn_of_isLogDensityStep [NeZero d] (mesh : SimplicialMesh Ω)
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass A m Δt uPrev uNext) (hdt : 0 < Δt)
    (hA_symm : ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α β =
        A (fun x ↦ m * Real.exp (m * uPrev x)) β α)
    (hA_nonneg : ∀ α ∈ mesh.p1Space, 0 ≤ A (fun x ↦ m * Real.exp (m * uPrev x)) α α)
    (hA_add : ∀ α ∈ mesh.p1Space, ∀ β₁ ∈ mesh.p1Space, ∀ β₂ ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (β₁ + β₂) =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α β₁ +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α β₂)
    (hA_smul : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (r • β) =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β) :
    IsMinOn (mesh.discreteLogFunctional A m Δt uPrev) Set.univ
      (fun v : mesh.vertices ↦ uNext v.1) := by
  let γ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ m * Real.exp (m * uPrev x)
  let cStar : mesh.vertices → ℝ := fun v ↦ uNext v.1
  have huPrev_mem : uPrev ∈ mesh.p1Space := by
    have h := hstep
    rw [isLogDensityStep_iff] at h
    exact h.1
  have hnodal :=
    ((isLogDensityStep_lumpedMass_iff_nodal mesh huPrev_mem hdt hA_add hA_smul).mp hstep).2
  intro c _
  let h : mesh.vertices → ℝ := c - cStar
  let u : EuclideanSpace ℝ (Fin d) → ℝ := mesh.p1NodalEquiv.symm cStar
  let w : EuclideanSpace ℝ (Fin d) → ℝ := mesh.p1NodalEquiv.symm h
  have hu_mem : u ∈ mesh.p1Space := (mesh.p1NodalEquiv.symm cStar).2
  have hw_mem : w ∈ mesh.p1Space := (mesh.p1NodalEquiv.symm h).2
  have hquad_diff :
      A γ (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ)
          (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ) - A γ u u =
        2 * A γ u w + A γ w w := by
    have hc_eq : (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ) =
        (1 : ℝ) • u + (1 : ℝ) • w := by
      simp [u, w, h, one_smul, map_sub]
    rw [hc_eq, bilinear_combo_expand mesh (A γ) hA_symm hA_add hA_smul hu_mem hw_mem 1 1]
    ring
  have hexp_conv : ∀ v : mesh.vertices,
      Real.exp (cStar v) * (1 + (c v - cStar v)) ≤ Real.exp (c v) := fun v ↦ by
    have h1 : 1 + (c v - cStar v) ≤ Real.exp (c v - cStar v) := by
      linarith [Real.add_one_le_exp (c v - cStar v)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (cStar v)).le
    rwa [← Real.exp_add, add_sub_cancel] at h2
  have hstiff_sum : A γ u w = ∑ v : mesh.vertices, h v * mesh.nodalStiffnessApply A γ cStar v :=
    linear_sum_p1Space mesh (fun β ↦ A γ u β)
      (fun β₁ h1 β₂ h2 ↦ hA_add u hu_mem β₁ h1 β₂ h2)
      (fun r β hβ ↦ hA_smul r u hu_mem β hβ) h
  have hzero : ∑ v : mesh.vertices, h v * mesh.nodalLogDensityRes A m Δt uPrev cStar v = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by rw [hnodal v, mul_zero]
  have hlin_id : ∑ v : mesh.vertices, h v * mesh.nodalLogDensityRes A m Δt uPrev cStar v =
      (∑ v : mesh.vertices, mesh.lumpedMassDiag v * ((c v - cStar v) * Real.exp (cStar v))) -
        (∑ v : mesh.vertices, (c v - cStar v) * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1))) +
        Δt * A γ u w := by
    rw [hstiff_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [mesh.nodalLogDensityRes_def]
    dsimp only [h, Pi.sub_apply]
    ring
  have hexp_sum :
      ∑ v : mesh.vertices, mesh.lumpedMassDiag v * ((c v - cStar v) * Real.exp (cStar v)) ≤
        ∑ v : mesh.vertices, mesh.lumpedMassDiag v * Real.exp (c v) -
          ∑ v : mesh.vertices, mesh.lumpedMassDiag v * Real.exp (cStar v) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hexp_conv v) (mesh.lumpedMassDiag_pos v).le
    linarith
  have hlin_sum :
      ∑ v : mesh.vertices, (c v - cStar v) * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1)) =
        ∑ v : mesh.vertices, c v * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1)) -
          ∑ v : mesh.vertices, cStar v * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hAww : 0 ≤ (Δt / 2) * A γ w w := mul_nonneg (by positivity) (hA_nonneg w hw_mem)
  have hq := congrArg ((Δt / 2) * ·) hquad_diff
  change mesh.discreteLogFunctional A m Δt uPrev cStar ≤
      mesh.discreteLogFunctional A m Δt uPrev c
  rw [mesh.discreteLogFunctional_def, mesh.discreteLogFunctional_def]
  change (∑ v : mesh.vertices, mesh.lumpedMassDiag v * Real.exp (cStar v)) -
      (∑ v : mesh.vertices, cStar v * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1))) +
      (Δt / 2) * A γ u u ≤
    (∑ v : mesh.vertices, mesh.lumpedMassDiag v * Real.exp (c v)) -
      (∑ v : mesh.vertices, c v * (mesh.lumpedMassDiag v * Real.exp (uPrev v.1))) +
      (Δt / 2) * A γ (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ)
        (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ)
  linarith [hq, hAww, hzero, hlin_id, hexp_sum, hlin_sum]

/-- Variational equivalence: for `uPrev ∈ mesh.p1Space`, `0 < Δt`, and symmetric PSD `A`,
`IsLogDensityStep` holds iff `uNext ∈ mesh.p1Space` and its nodal vector globally minimizes
`discreteLogFunctional`. -/
theorem isLogDensityStep_iff_isMinOn_discreteLogFunctional [NeZero d] (mesh : SimplicialMesh Ω)
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (huPrev : uPrev ∈ mesh.p1Space) (hdt : 0 < Δt)
    (hA_symm : ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α β =
        A (fun x ↦ m * Real.exp (m * uPrev x)) β α)
    (hA_nonneg : ∀ α ∈ mesh.p1Space, 0 ≤ A (fun x ↦ m * Real.exp (m * uPrev x)) α α)
    (hA_add : ∀ α ∈ mesh.p1Space, ∀ β₁ ∈ mesh.p1Space, ∀ β₂ ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (β₁ + β₂) =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α β₁ +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α β₂)
    (hA_smul : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (r • β) =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β) :
    IsLogDensityStep mesh mesh.lumpedMass A m Δt uPrev uNext ↔
      uNext ∈ mesh.p1Space ∧
        IsMinOn (mesh.discreteLogFunctional A m Δt uPrev) Set.univ
          (fun v : mesh.vertices ↦ uNext v.1) := by
  refine ⟨fun hstep ↦
    ⟨by rw [isLogDensityStep_iff] at hstep; exact hstep.2.1,
      isMinOn_of_isLogDensityStep mesh hstep hdt hA_symm hA_nonneg hA_add hA_smul⟩, ?_⟩
  rintro ⟨huNext, hmin⟩
  have hstep := isLogDensityStep_of_isMinOn mesh huPrev hdt hA_symm hA_add hA_smul hmin
  rwa [p1NodalEquiv_symm_eval mesh huNext] at hstep

/-- Unique solvability for any symmetric positive semidefinite bilinear stiffness operator `A` on
`mesh.p1Space` (`0 < Δt`, `uPrev ∈ mesh.p1Space`). -/
theorem existsUnique_logDensityStep_of_psd [NeZero d] (mesh : SimplicialMesh Ω)
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {uPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (huPrev : uPrev ∈ mesh.p1Space) (hdt : 0 < Δt)
    (hA_symm : ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α β =
        A (fun x ↦ m * Real.exp (m * uPrev x)) β α)
    (hA_nonneg : ∀ α ∈ mesh.p1Space, 0 ≤ A (fun x ↦ m * Real.exp (m * uPrev x)) α α)
    (hA_add : ∀ α ∈ mesh.p1Space, ∀ β₁ ∈ mesh.p1Space, ∀ β₂ ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (β₁ + β₂) =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α β₁ +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α β₂)
    (hA_smul : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (r • β) =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β) :
    ∃! uNext : EuclideanSpace ℝ (Fin d) → ℝ,
      IsLogDensityStep mesh mesh.lumpedMass A m Δt uPrev uNext := by
  obtain ⟨cStar, hcStar⟩ :=
    exists_isMinOn_discreteLogFunctional mesh uPrev hdt hA_symm hA_nonneg hA_add hA_smul
  have hsc :=
    strictConvexOn_discreteLogFunctional mesh uPrev hdt.le hA_symm hA_nonneg hA_add hA_smul
  refine ⟨(mesh.p1NodalEquiv.symm cStar : EuclideanSpace ℝ (Fin d) → ℝ),
    isLogDensityStep_of_isMinOn mesh huPrev hdt hA_symm hA_add hA_smul hcStar,
    fun u₁ hu₁ ↦ ?_⟩
  let c₁ : mesh.vertices → ℝ := fun v ↦ u₁ v.1
  have hc₁ : IsMinOn (mesh.discreteLogFunctional A m Δt uPrev) Set.univ c₁ :=
    isMinOn_of_isLogDensityStep mesh hu₁ hdt hA_symm hA_nonneg hA_add hA_smul
  have hc_eq : c₁ = cStar := by
    by_contra hne
    have hlt := hsc.2 (Set.mem_univ c₁) (Set.mem_univ cStar) hne
      (half_pos zero_lt_one) (half_pos zero_lt_one) (add_halves 1)
    have h1 : mesh.discreteLogFunctional A m Δt uPrev cStar ≤
        mesh.discreteLogFunctional A m Δt uPrev ((1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • cStar) :=
      hcStar (Set.mem_univ _)
    have h2 : mesh.discreteLogFunctional A m Δt uPrev c₁ ≤
        mesh.discreteLogFunctional A m Δt uPrev cStar := hc₁ (Set.mem_univ cStar)
    simp only [smul_eq_mul] at hlt
    linarith
  have hu₁_mem : u₁ ∈ mesh.p1Space := by
    dsimp only at hu₁
    rw [isLogDensityStep_iff] at hu₁
    exact hu₁.2.1
  rw [← p1NodalEquiv_symm_eval mesh hu₁_mem]
  exact congrArg (fun c ↦ (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ)) hc_eq

/-- Unique solvability for the mass-lumped log-density scheme with exact stiffness
`mesh.stiffness` (`0 ≤ m`, `0 < Δt`, `uPrev ∈ mesh.p1Space`). -/
theorem existsUnique_logDensityStep_stiffness [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt) {uPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (huPrev : uPrev ∈ mesh.p1Space) :
    ∃! uNext : EuclideanSpace ℝ (Fin d) → ℝ,
      IsLogDensityStep mesh mesh.lumpedMass mesh.stiffness m Δt uPrev uNext := by
  have hγ : IntegrableOn (fun x ↦ m * Real.exp (m * uPrev x)) (closure Ω) :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (mesh.continuousOn_of_mem_p1Space huPrev)))).integrableOn_compact
      mesh.compact_closure
  exact existsUnique_logDensityStep_of_psd mesh huPrev hdt
    (fun α _ β _ ↦ mesh.stiffness_comm _ α β)
    (fun α _ ↦ mesh.stiffness_self_nonneg (fun _ _ ↦ mul_nonneg hm (Real.exp_pos _).le) α)
    (fun α hα β₁ h1 β₂ h2 ↦ mesh.stiffness_add_right hγ hα h1 h2)
    (fun r α _ β _ ↦ mesh.stiffness_smul_right r _ α β)

/-- Unique solvability for the fully mass-lumped log-density scheme with `mesh.lumpedStiffness`
(`0 ≤ m`, `0 < Δt`, `uPrev ∈ mesh.p1Space`). -/
theorem existsUnique_logDensityStep_lumpedStiffness [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt) {uPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (huPrev : uPrev ∈ mesh.p1Space) :
    ∃! uNext : EuclideanSpace ℝ (Fin d) → ℝ,
      IsLogDensityStep mesh mesh.lumpedMass mesh.lumpedStiffness m Δt uPrev uNext :=
  existsUnique_logDensityStep_of_psd mesh huPrev hdt
    (fun α _ β _ ↦ mesh.lumpedStiffness_comm _ α β)
    (fun α _ ↦ mesh.lumpedStiffness_self_nonneg (fun _ _ ↦ mul_nonneg hm (Real.exp_pos _).le) α)
    (fun α _ β₁ _ β₂ _ ↦ mesh.lumpedStiffness_add_right _ α β₁ β₂)
    (fun r α _ β _ ↦ mesh.lumpedStiffness_smul_right r _ α β)

/-- Unique solvability for the mass-lumped, edge-stiffness log-density scheme (`0 ≤ m`,
`0 < Δt`, nonnegative assembled edge weights, `uPrev ∈ mesh.p1Space`). -/
theorem existsUnique_logDensityStep_edgeStiffness [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {uPrev : EuclideanSpace ℝ (Fin d) → ℝ} (huPrev : uPrev ∈ mesh.p1Space) :
    ∃! uNext : EuclideanSpace ℝ (Fin d) → ℝ,
      IsLogDensityStep mesh mesh.lumpedMass mesh.edgeStiffness m Δt uPrev uNext :=
  existsUnique_logDensityStep_of_psd mesh huPrev hdt
    (fun α _ β _ ↦ mesh.edgeStiffness_comm _ α β)
    (fun α _ ↦ mesh.edgeStiffness_self_nonneg_of_nonneg_weights hw
      (fun _ he ↦ edgeHarmonicAvg_nonneg_of_mem_p1Space mesh hm huPrev he) α)
    (fun α _ β₁ _ β₂ _ ↦ mesh.edgeStiffness_add_right _ α β₁ β₂)
    (fun r α _ β _ ↦ mesh.edgeStiffness_smul_right r _ α β)

private lemma existsUnique_logDensitySeq_of_step {mesh : SimplicialMesh Ω}
    {M : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : u₀ ∈ mesh.p1Space)
    (hstep : ∀ w ∈ mesh.p1Space, ∃! wNext, IsLogDensityStep mesh M A m Δt w wNext) :
    ∃! u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ, u 0 = u₀ ∧ IsLogDensitySeq mesh M A m Δt u := by
  classical
  let next : {w // w ∈ mesh.p1Space} → {w // w ∈ mesh.p1Space} := fun ⟨w, hw⟩ ↦
    ⟨Classical.choose (hstep w hw), by
      have h := (Classical.choose_spec (hstep w hw)).1
      dsimp only at h
      rw [isLogDensityStep_iff] at h
      exact h.2.1⟩
  let seqSub : ℕ → {w // w ∈ mesh.p1Space} := Nat.rec ⟨u₀, hu₀⟩ (fun _ cur ↦ next cur)
  refine ⟨fun n ↦ (seqSub n).1, ⟨rfl, ?_⟩, fun u' ⟨hu'0, hseq'⟩ ↦ ?_⟩
  · rw [isLogDensitySeq_iff]
    exact ⟨hu₀, fun n ↦ (Classical.choose_spec (hstep (seqSub n).1 (seqSub n).2)).1⟩
  · ext n x
    suffices h : u' n = (seqSub n).1 by rw [h]
    induction n with
    | zero => exact hu'0
    | succ k hk =>
      rw [isLogDensitySeq_iff] at hseq'
      have hk' := hseq'.2 k
      rw [hk] at hk'
      exact (hstep (seqSub k).1 (seqSub k).2).unique hk'
        (Classical.choose_spec (hstep (seqSub k).1 (seqSub k).2)).1

/-- **Unique solvability of the discrete trajectory (Theorem 2.2):** for any `u₀ ∈ mesh.p1Space`,
`0 < Δt`, and symmetric PSD bilinear stiffness operator `A` on `mesh.p1Space`, there exists a
unique `ℕ`-indexed sequence `u` starting at `u 0 = u₀` and solving `IsLogDensitySeq`. -/
theorem existsUnique_logDensitySeq_of_psd [NeZero d] (mesh : SimplicialMesh Ω)
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : u₀ ∈ mesh.p1Space) (hdt : 0 < Δt)
    (hA_symm : ∀ w ∈ mesh.p1Space, ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * w x)) α β =
        A (fun x ↦ m * Real.exp (m * w x)) β α)
    (hA_nonneg : ∀ w ∈ mesh.p1Space, ∀ α ∈ mesh.p1Space,
      0 ≤ A (fun x ↦ m * Real.exp (m * w x)) α α)
    (hA_add : ∀ w ∈ mesh.p1Space, ∀ α ∈ mesh.p1Space, ∀ β₁ ∈ mesh.p1Space, ∀ β₂ ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * w x)) α (β₁ + β₂) =
        A (fun x ↦ m * Real.exp (m * w x)) α β₁ +
          A (fun x ↦ m * Real.exp (m * w x)) α β₂)
    (hA_smul : ∀ w ∈ mesh.p1Space, ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * w x)) α (r • β) =
        r * A (fun x ↦ m * Real.exp (m * w x)) α β) :
    ∃! u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      u 0 = u₀ ∧ IsLogDensitySeq mesh mesh.lumpedMass A m Δt u :=
  existsUnique_logDensitySeq_of_step hu₀ fun w hw ↦
    existsUnique_logDensityStep_of_psd mesh hw hdt
      (hA_symm w hw) (hA_nonneg w hw) (hA_add w hw) (hA_smul w hw)

/-- Unique trajectory solvability for `(mesh.lumpedMass, mesh.stiffness)` (`0 ≤ m`, `0 < Δt`). -/
theorem existsUnique_logDensitySeq_stiffness [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : u₀ ∈ mesh.p1Space) :
    ∃! u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      u 0 = u₀ ∧ IsLogDensitySeq mesh mesh.lumpedMass mesh.stiffness m Δt u :=
  existsUnique_logDensitySeq_of_step hu₀ fun _ hw ↦
    existsUnique_logDensityStep_stiffness mesh hm hdt hw

/-- Unique trajectory solvability for `(mesh.lumpedMass, mesh.lumpedStiffness)`
(`0 ≤ m`, `0 < Δt`). -/
theorem existsUnique_logDensitySeq_lumpedStiffness [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : u₀ ∈ mesh.p1Space) :
    ∃! u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      u 0 = u₀ ∧ IsLogDensitySeq mesh mesh.lumpedMass mesh.lumpedStiffness m Δt u :=
  existsUnique_logDensitySeq_of_step hu₀ fun _ hw ↦
    existsUnique_logDensityStep_lumpedStiffness mesh hm hdt hw

/-- Unique trajectory solvability for `(mesh.lumpedMass, mesh.edgeStiffness)`
(`0 ≤ m`, `0 < Δt`, nonnegative assembled edge weights). -/
theorem existsUnique_logDensitySeq_edgeStiffness [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : u₀ ∈ mesh.p1Space) :
    ∃! u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      u 0 = u₀ ∧ IsLogDensitySeq mesh mesh.lumpedMass mesh.edgeStiffness m Δt u :=
  existsUnique_logDensitySeq_of_step hu₀ fun _ hw' ↦
    existsUnique_logDensityStep_edgeStiffness mesh hm hdt hw hw'

end VariationalSolvability

section NewtonLinearization

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private noncomputable def nodalStiffnessCLM [NeZero d] (mesh : SimplicialMesh Ω)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hA_add_left : ∀ α₁ ∈ mesh.p1Space, ∀ α₂ ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A γ (α₁ + α₂) β = A γ α₁ β + A γ α₂ β)
    (hA_smul_left : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A γ (r • α) β = r * A γ α β) :
    (mesh.vertices → ℝ) →L[ℝ] (mesh.vertices → ℝ) :=
  { toFun := fun c v ↦ mesh.nodalStiffnessApply A γ c v
    map_add' := fun c₁ c₂ ↦ by
      ext v
      simp only [mesh.nodalStiffnessApply_def, Pi.add_apply, map_add, Submodule.coe_add]
      exact hA_add_left _ (mesh.p1NodalEquiv.symm c₁).2 _ (mesh.p1NodalEquiv.symm c₂).2 _
        (mesh.hatBasis_mem_p1Space v.1)
    map_smul' := fun r c ↦ by
      ext v
      simp only [mesh.nodalStiffnessApply_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        map_smul, SetLike.val_smul]
      exact hA_smul_left r _ (mesh.p1NodalEquiv.symm c).2 _ (mesh.hatBasis_mem_p1Space v.1)
    cont := by
      refine continuous_pi fun v ↦ ?_
      have heq : (fun c : mesh.vertices → ℝ ↦ mesh.nodalStiffnessApply A γ c v) =
          fun c ↦ ∑ w : mesh.vertices, c w * A γ (mesh.hatBasis w.1) (mesh.hatBasis v.1) := by
        ext c
        rw [mesh.nodalStiffnessApply_def]
        exact linear_sum_p1Space mesh (fun α ↦ A γ α (mesh.hatBasis v.1))
          (fun α₁ h1 α₂ h2 ↦ hA_add_left α₁ h1 α₂ h2 _ (mesh.hatBasis_mem_p1Space v.1))
          (fun r α hα ↦ hA_smul_left r α hα _ (mesh.hatBasis_mem_p1Space v.1)) c
      rw [heq]
      fun_prop }

/-- Fréchet derivative of the nodal residual `nodalLogDensityRes`. -/
theorem hasFDerivAt_nodalLogDensityRes [NeZero d] (mesh : SimplicialMesh Ω)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (m Δt : ℝ) (uPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (hA_add_left : ∀ α₁ ∈ mesh.p1Space, ∀ α₂ ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) (α₁ + α₂) β =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α₁ β +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α₂ β)
    (hA_smul_left : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) (r • α) β =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β)
    (c₀ : mesh.vertices → ℝ) :
    HasFDerivAt (mesh.nodalLogDensityRes A m Δt uPrev)
      (ContinuousLinearMap.pi fun v : mesh.vertices ↦
        (mesh.lumpedMassDiag v * Real.exp (c₀ v)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mesh.vertices ↦ ℝ) v +
          ∑ w : mesh.vertices,
            (Δt * A (fun x ↦ m * Real.exp (m * uPrev x))
              (mesh.hatBasis w.1) (mesh.hatBasis v.1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mesh.vertices ↦ ℝ) w)
      c₀ := by
  let γ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ m * Real.exp (m * uPrev x)
  let L₁ : (mesh.vertices → ℝ) →L[ℝ] (mesh.vertices → ℝ) :=
    ContinuousLinearMap.pi fun v : mesh.vertices ↦
      (mesh.lumpedMassDiag v * Real.exp (c₀ v)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mesh.vertices ↦ ℝ) v
  let L₂ : (mesh.vertices → ℝ) →L[ℝ] (mesh.vertices → ℝ) :=
    Δt • nodalStiffnessCLM mesh A γ hA_add_left hA_smul_left
  have h1 : HasFDerivAt
      (fun c : mesh.vertices → ℝ ↦ fun v : mesh.vertices ↦
        mesh.lumpedMassDiag v * (Real.exp (c v) - Real.exp (uPrev v.1))) L₁ c₀ := by
    refine hasFDerivAt_pi.mpr fun v ↦ ?_
    have hp := (ContinuousLinearMap.proj
      (R := ℝ) (φ := fun _ : mesh.vertices ↦ ℝ) v).hasFDerivAt (x := c₀)
    have hexp : HasFDerivAt (fun c : mesh.vertices → ℝ ↦ Real.exp (c v))
        (Real.exp (c₀ v) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mesh.vertices ↦ ℝ) v)
        c₀ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (c₀ v)).comp_hasFDerivAt c₀ hp
    exact ((hexp.sub_const _).const_mul (mesh.lumpedMassDiag v)).congr_fderiv
      (by ext x; simp [smul_smul, mul_comm])
  have h2 : HasFDerivAt (fun c : mesh.vertices → ℝ ↦ L₂ c) L₂ c₀ := L₂.hasFDerivAt
  have hL_eq : L₁ + L₂ = ContinuousLinearMap.pi fun v : mesh.vertices ↦
      (mesh.lumpedMassDiag v * Real.exp (c₀ v)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mesh.vertices ↦ ℝ) v +
        ∑ w : mesh.vertices,
          (Δt * A γ (mesh.hatBasis w.1) (mesh.hatBasis v.1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mesh.vertices ↦ ℝ) w := by
    ext δ v
    change (L₁ δ) v + (L₂ δ) v = _
    have hL₁v : (L₁ δ) v = mesh.lumpedMassDiag v * Real.exp (c₀ v) * δ v := by
      simp [L₁]
    have hL₂v : (L₂ δ) v = Δt * mesh.nodalStiffnessApply A γ δ v := rfl
    have hR : (ContinuousLinearMap.pi (fun v : mesh.vertices ↦
        (mesh.lumpedMassDiag v * Real.exp (c₀ v)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mesh.vertices ↦ ℝ) v +
          ∑ w : mesh.vertices,
            (Δt * A γ (mesh.hatBasis w.1) (mesh.hatBasis v.1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mesh.vertices ↦ ℝ) w) δ) v =
        mesh.lumpedMassDiag v * Real.exp (c₀ v) * δ v +
          ∑ w : mesh.vertices, Δt * A γ (mesh.hatBasis w.1) (mesh.hatBasis v.1) * δ w := by
      simp [add_apply, smul_apply, sum_apply]
    rw [hL₁v, hL₂v, hR, mesh.nodalStiffnessApply_def,
      linear_sum_p1Space mesh (fun α ↦ A γ α (mesh.hatBasis v.1))
        (fun α₁ h1 α₂ h2 ↦ hA_add_left α₁ h1 α₂ h2 _ (mesh.hatBasis_mem_p1Space v.1))
        (fun r α hα ↦ hA_smul_left r α hα _ (mesh.hatBasis_mem_p1Space v.1)) δ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  rw [← hL_eq]
  refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun c ↦ ?_)
  ext v
  change mesh.nodalLogDensityRes A m Δt uPrev c v =
    mesh.lumpedMassDiag v * (Real.exp (c v) - Real.exp (uPrev v.1)) +
      Δt * mesh.nodalStiffnessApply A γ c v
  rw [mesh.nodalLogDensityRes_def]

/-- Componentwise evaluation of `fderiv ℝ (mesh.nodalLogDensityRes A m Δt uPrev) c₀ δ v`. -/
theorem fderiv_nodalLogDensityRes_apply [NeZero d] (mesh : SimplicialMesh Ω)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (m Δt : ℝ) (uPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (hA_add_left : ∀ α₁ ∈ mesh.p1Space, ∀ α₂ ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) (α₁ + α₂) β =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α₁ β +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α₂ β)
    (hA_smul_left : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) (r • α) β =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β)
    (c₀ δ : mesh.vertices → ℝ) (v : mesh.vertices) :
    fderiv ℝ (mesh.nodalLogDensityRes A m Δt uPrev) c₀ δ v =
      (mesh.lumpedMassDiag v * Real.exp (c₀ v)) * δ v +
        Δt * mesh.nodalStiffnessApply A (fun x ↦ m * Real.exp (m * uPrev x)) δ v := by
  let γ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ m * Real.exp (m * uPrev x)
  rw [(hasFDerivAt_nodalLogDensityRes mesh A m Δt uPrev hA_add_left hA_smul_left c₀).fderiv]
  have hL : (ContinuousLinearMap.pi (fun v : mesh.vertices ↦
      (mesh.lumpedMassDiag v * Real.exp (c₀ v)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mesh.vertices ↦ ℝ) v +
        ∑ w : mesh.vertices,
          (Δt * A γ (mesh.hatBasis w.1) (mesh.hatBasis v.1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mesh.vertices ↦ ℝ) w) δ) v =
      mesh.lumpedMassDiag v * Real.exp (c₀ v) * δ v +
        ∑ w : mesh.vertices, Δt * A γ (mesh.hatBasis w.1) (mesh.hatBasis v.1) * δ w := by
    simp [add_apply, smul_apply, sum_apply]
  change (ContinuousLinearMap.pi (fun v : mesh.vertices ↦
      (mesh.lumpedMassDiag v * Real.exp (c₀ v)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mesh.vertices ↦ ℝ) v +
        ∑ w : mesh.vertices,
          (Δt * A γ (mesh.hatBasis w.1) (mesh.hatBasis v.1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mesh.vertices ↦ ℝ) w) δ) v = _
  rw [hL, mesh.nodalStiffnessApply_def, linear_sum_p1Space mesh (fun α ↦ A γ α (mesh.hatBasis v.1))
    (fun α₁ h1 α₂ h2 ↦ hA_add_left α₁ h1 α₂ h2 _ (mesh.hatBasis_mem_p1Space v.1))
    (fun r α hα ↦ hA_smul_left r α hα _ (mesh.hatBasis_mem_p1Space v.1)) δ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ by ring

/-- Exact Newton linearization identity: `newtonLogDensityResidual` equals the first-order Taylor
expansion `G(cPrev) + fderiv ℝ G cPrev (cNext - cPrev)` of `G = nodalLogDensityRes`. -/
theorem newtonLinearSystem_eq_fderiv [NeZero d] (mesh : SimplicialMesh Ω)
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {uPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA_add_left : ∀ α₁ ∈ mesh.p1Space, ∀ α₂ ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) (α₁ + α₂) β =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α₁ β +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α₂ β)
    (hA_smul_left : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) (r • α) β =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β)
    (cPrev cNext : mesh.vertices → ℝ) :
    mesh.newtonLogDensityResidual A m Δt uPrev cPrev cNext =
      mesh.nodalLogDensityRes A m Δt uPrev cPrev +
        fderiv ℝ (mesh.nodalLogDensityRes A m Δt uPrev) cPrev (cNext - cPrev) := by
  let γ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ m * Real.exp (m * uPrev x)
  ext v
  rw [Pi.add_apply, fderiv_nodalLogDensityRes_apply mesh A m Δt uPrev hA_add_left hA_smul_left]
  have hstiff : mesh.nodalStiffnessApply A γ (cNext - cPrev) v =
      mesh.nodalStiffnessApply A γ cNext v - mesh.nodalStiffnessApply A γ cPrev v := by
    have hL := (nodalStiffnessCLM mesh A γ hA_add_left hA_smul_left).map_sub cNext cPrev
    exact congr_fun hL v
  rw [hstiff, Pi.sub_apply, mesh.newtonLogDensityResidual_def, mesh.nodalLogDensityRes_def]
  ring

/-- Characterization of the Newton linear system `newtonLogDensityResidual = 0` in matrix-vector
form `(M D(cPrev) + Δt A^{n-1}) cNext = M (D(cPrev) cPrev - exp(cPrev) + exp(u^{n-1}))`. -/
theorem newtonLogDensityResidual_eq_zero_iff [NeZero d] (mesh : SimplicialMesh Ω)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (m Δt : ℝ) (uPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (cPrev cNext : mesh.vertices → ℝ) :
    mesh.newtonLogDensityResidual A m Δt uPrev cPrev cNext = 0 ↔
      ∀ v : mesh.vertices,
        (mesh.lumpedMassDiag v * Real.exp (cPrev v)) * cNext v +
            Δt * mesh.nodalStiffnessApply A (fun x ↦ m * Real.exp (m * uPrev x)) cNext v =
          mesh.lumpedMassDiag v *
            (Real.exp (cPrev v) * cPrev v - Real.exp (cPrev v) + Real.exp (uPrev v.1)) := by
  rw [funext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [mesh.newtonLogDensityResidual_def, Pi.zero_apply, sub_eq_zero]

/-- Unique solvability of each Newton linear system when `0 < Δt` and `A` is positive semidefinite
and bilinear on `mesh.p1Space`. -/
theorem existsUnique_newtonLogDensityStep [NeZero d] (mesh : SimplicialMesh Ω)
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} (hdt : 0 < Δt) {uPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA_nonneg : ∀ α ∈ mesh.p1Space, 0 ≤ A (fun x ↦ m * Real.exp (m * uPrev x)) α α)
    (hA_add_left : ∀ α₁ ∈ mesh.p1Space, ∀ α₂ ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) (α₁ + α₂) β =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α₁ β +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α₂ β)
    (hA_smul_left : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) (r • α) β =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β)
    (hA_add_right : ∀ α ∈ mesh.p1Space, ∀ β₁ ∈ mesh.p1Space, ∀ β₂ ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (β₁ + β₂) =
        A (fun x ↦ m * Real.exp (m * uPrev x)) α β₁ +
          A (fun x ↦ m * Real.exp (m * uPrev x)) α β₂)
    (hA_smul_right : ∀ (r : ℝ), ∀ α ∈ mesh.p1Space, ∀ β ∈ mesh.p1Space,
      A (fun x ↦ m * Real.exp (m * uPrev x)) α (r • β) =
        r * A (fun x ↦ m * Real.exp (m * uPrev x)) α β)
    (cPrev : mesh.vertices → ℝ) :
    ∃! cNext : mesh.vertices → ℝ,
      mesh.newtonLogDensityResidual A m Δt uPrev cPrev cNext = 0 := by
  let γ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ m * Real.exp (m * uPrev x)
  let L : (mesh.vertices → ℝ) →ₗ[ℝ] (mesh.vertices → ℝ) :=
    ((ContinuousLinearMap.pi fun v : mesh.vertices ↦
        (mesh.lumpedMassDiag v * Real.exp (cPrev v)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mesh.vertices ↦ ℝ) v) +
      Δt • nodalStiffnessCLM mesh A γ hA_add_left hA_smul_left).toLinearMap
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro δ hδ
    have hsum : ∑ v : mesh.vertices, δ v * L δ v = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [hδ, Pi.zero_apply, mul_zero]
    have hAw : A γ (mesh.p1NodalEquiv.symm δ : EuclideanSpace ℝ (Fin d) → ℝ)
        (mesh.p1NodalEquiv.symm δ : EuclideanSpace ℝ (Fin d) → ℝ) =
        ∑ v : mesh.vertices, δ v * mesh.nodalStiffnessApply A γ δ v :=
      linear_sum_p1Space mesh
        (fun β ↦ A γ (mesh.p1NodalEquiv.symm δ : EuclideanSpace ℝ (Fin d) → ℝ) β)
        (fun β₁ h1 β₂ h2 ↦ hA_add_right _ (mesh.p1NodalEquiv.symm δ).2 β₁ h1 β₂ h2)
        (fun r β hβ ↦ hA_smul_right r _ (mesh.p1NodalEquiv.symm δ).2 β hβ) δ
    have hquad : (∑ v : mesh.vertices, mesh.lumpedMassDiag v * Real.exp (cPrev v) * (δ v) ^ 2) +
        Δt * A γ (mesh.p1NodalEquiv.symm δ : EuclideanSpace ℝ (Fin d) → ℝ)
          (mesh.p1NodalEquiv.symm δ : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
      rw [hAw, Finset.mul_sum, ← Finset.sum_add_distrib, ← hsum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      change mesh.lumpedMassDiag v * Real.exp (cPrev v) * δ v ^ 2 +
          Δt * (δ v * mesh.nodalStiffnessApply A γ δ v) =
        δ v * ((mesh.lumpedMassDiag v * Real.exp (cPrev v)) * δ v +
          Δt * mesh.nodalStiffnessApply A γ δ v)
      ring
    have hterm : ∀ v : mesh.vertices,
        0 ≤ mesh.lumpedMassDiag v * Real.exp (cPrev v) * (δ v) ^ 2 := fun v ↦
      mul_nonneg (mul_nonneg (mesh.lumpedMassDiag_pos v).le (Real.exp_pos _).le) (sq_nonneg _)
    have hsum0 : ∑ v : mesh.vertices, mesh.lumpedMassDiag v * Real.exp (cPrev v) * (δ v) ^ 2 = 0 :=
      le_antisymm
        (by have := mul_nonneg hdt.le (hA_nonneg _ (mesh.p1NodalEquiv.symm δ).2); linarith)
        (Finset.sum_nonneg fun v _ ↦ hterm v)
    ext v
    have hv := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hterm w).mp hsum0 v (Finset.mem_univ v)
    have hcoeff : mesh.lumpedMassDiag v * Real.exp (cPrev v) ≠ 0 :=
      (mul_pos (mesh.lumpedMassDiag_pos v) (Real.exp_pos _)).ne'
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hv).resolve_left hcoeff)
  have hbij : Function.Bijective L := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let rhs : mesh.vertices → ℝ := fun v ↦
    mesh.lumpedMassDiag v *
      (Real.exp (cPrev v) * cPrev v - Real.exp (cPrev v) + Real.exp (uPrev v.1))
  obtain ⟨cNext, hcNext, huniq⟩ := hbij.existsUnique rhs
  refine ⟨cNext, ?_, fun c hc ↦ huniq c ?_⟩
  · change mesh.newtonLogDensityResidual A m Δt uPrev cPrev cNext = 0
    rw [newtonLogDensityResidual_eq_zero_iff]
    intro v
    have := congr_fun hcNext v
    simpa [L, rhs, nodalStiffnessCLM] using this
  · change mesh.newtonLogDensityResidual A m Δt uPrev cPrev c = 0 at hc
    rw [newtonLogDensityResidual_eq_zero_iff] at hc
    ext v
    simpa [L, rhs, nodalStiffnessCLM] using hc v

end NewtonLinearization

end Papers.arxiv_2303_14216
