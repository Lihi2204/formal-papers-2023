module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Hong, Baohui Hou, Liying Sun,
   Xiaojing Zhang, "Novel structure-preserving schemes for stochastic
   Klein--Gordon--Schr\"odinger equations with additive noise", arXiv:2305.05117,
   https://arxiv.org/abs/2305.05117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multi-Symplectic Semi-Discretization and Fully-Discrete Schemes for Stochastic KGS

This module formalizes the multi-symplectic semi-discretization `MSSD` (`\eqref{MSSD}`), the
multi-symplectic fully-discrete Runge--Kutta scheme `MSFD` (`\eqref{MSFD}`), and Theorem 4.3
(local discrete multi-symplectic conservation law) of Section 4 of Hong, Hou, Sun, and Zhang,
*Novel structure-preserving schemes for stochastic Klein--Gordon--Schr\"odinger equations with
additive noise* (`arXiv:2305.05117`, lines 946--1023), built on `PaperLib`'s `ButcherTableau`
and `ButcherTableau.IsSymplecticTableau` under standard Lean axioms.

## Main declarations

- **Spatial difference operators and local multi-symplectic 2-forms**:
  - `fwdDiff`, `fwdDiffLinearMap`: forward spatial difference operator
    `(\delta_x Z)_i = (Z_{i+1} - Z_i) / h` on a grid `Fin (M + 1) → ℝ`.
  - `centralDiff1`, `IsDirichletGrid`, `interiorNodes`, `IsSkewAdjointInterior`,
    `centralDiff1_isSkewAdjointInterior`: first-order central spatial difference operator and
    its skew-adjointness on interior nodes under homogeneous Dirichlet boundary conditions.
  - `msLocalSymplecticForm`, `msSpatialFlux`, `msSpatialFluxWedge`: local temporal
    multi-symplectic 2-form `\omega_{\mathrm{MS},i}` and spatial difference flux
    `\kappa_{\mathrm{MS},i}`.
- **Multi-symplectic semi-discretization `MSSD` (`\eqref{MSSD}`)**:
  - `IsMSSDSemiDiscrete`, `IsMSSDVariation`, `mssd_local_multi_symplectic_conservation`:
    semi-discrete system in space and its pathwise local multi-symplectic conservation law.
- **Multi-symplectic fully-discrete scheme `MSFD` (`\eqref{MSFD}`) and Theorem 4.3**:
  - `IsMSFDStep`, `IsMSFDVariation`, `IsMSFDStep.hasDerivAt_isMSFDVariation`: `s`-stage
    Runge--Kutta + spatial finite-difference step, its linearized variational system with
    respect to initial data, and rigorous differentiation of smooth families of `IsMSFDStep`
    solutions.
  - `msfd_local_multi_symplectic_conservation`: **Theorem 4.3**, proving exact discrete local
    multi-symplectic conservation at every interior spatial node `i = 1, \dots, M - 1` for any
    symplectic Butcher tableau.
  - `not_msfd_temporal_symplectic_alone`: non-degenerate concrete witness showing that omitting
    the spatial difference flux term violates single-node conservation.
  - `msfd_global_symplectic_conservation`, `centralDiff1_msfd_global_symplectic_conservation`:
    global conservation of `\sum_{i=1}^{M-1} \omega_{\mathrm{MS},i}` when summed over interior
    nodes under homogeneous Dirichlet boundary conditions and skew-adjoint spatial differences.
-/

namespace Papers.arxiv_2305_05117

public section

noncomputable section

/-! ### 1. Spatial Difference Operators and Local Multi-Symplectic 2-Forms -/

/-- Forward spatial difference operator `(\delta_x Z)_i = (Z_{i+1} - Z_i) / h` on a spatial grid
`Z : Fin (M + 1) → ℝ` for `0 ≤ i < M`, totalized to `0` at `i = M`. -/
@[expose] def fwdDiff {M : ℕ} (h : ℝ) (Z : Fin (M + 1) → ℝ) (i : Fin (M + 1)) : ℝ :=
  if hlt : i.1 < M then (Z ⟨i.1 + 1, Nat.succ_lt_succ hlt⟩ - Z i) / h else 0

/-- Definitional unfolding of `fwdDiff`. -/
theorem fwdDiff_def {M : ℕ} (h : ℝ) (Z : Fin (M + 1) → ℝ) :
    fwdDiff h Z = fun i ↦
      if hlt : i.1 < M then (Z ⟨i.1 + 1, Nat.succ_lt_succ hlt⟩ - Z i) / h else 0 := rfl

/-- Evaluation of `fwdDiff` at any node `i` with `i.1 < M`. -/
@[simp, grind =] theorem fwdDiff_apply_of_lt {M : ℕ} (h : ℝ) (Z : Fin (M + 1) → ℝ)
    {i : Fin (M + 1)} (hlt : i.1 < M) :
    fwdDiff h Z i = (Z ⟨i.1 + 1, Nat.succ_lt_succ hlt⟩ - Z i) / h := by simp [fwdDiff, hlt]

/-- Totalized value of `fwdDiff` at the right boundary node `Fin.last M`. -/
@[simp, grind =] theorem fwdDiff_last {M : ℕ} (h : ℝ) (Z : Fin (M + 1) → ℝ) :
    fwdDiff h Z (Fin.last M) = 0 := by simp [fwdDiff]

/-- Additivity of `fwdDiff`. -/
theorem fwdDiff_add {M : ℕ} (h : ℝ) (Z₁ Z₂ : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    fwdDiff h (Z₁ + Z₂) i = fwdDiff h Z₁ i + fwdDiff h Z₂ i := by
  by_cases hlt : i.1 < M
  · simp only [fwdDiff_apply_of_lt h _ hlt, Pi.add_apply]; ring
  · simp [fwdDiff, hlt]

/-- Scalar homogeneity of `fwdDiff`. -/
theorem fwdDiff_smul {M : ℕ} (h c : ℝ) (Z : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    fwdDiff h (c • Z) i = c * fwdDiff h Z i := by
  by_cases hlt : i.1 < M
  · simp only [fwdDiff_apply_of_lt h _ hlt, Pi.smul_apply, smul_eq_mul]; ring
  · simp [fwdDiff, hlt]

/-- `fwdDiff h` bundled as an `ℝ`-linear map `(Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ)`. -/
def fwdDiffLinearMap {M : ℕ} (h : ℝ) : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ) where
  toFun := fwdDiff h
  map_add' Z₁ Z₂ := funext fun i ↦ fwdDiff_add h Z₁ Z₂ i
  map_smul' c Z := funext fun i ↦ fwdDiff_smul h c Z i

/-- First-order central spatial difference operator
`(\delta_x^{\mathrm{cd}} Z)_i = (Z_{i+1} - Z_{i-1}) / (2h)` at interior nodes `0 < i < M`,
totalized to `0` at the endpoints `i = 0` and `i = M`. -/
@[expose] def centralDiff1 {M : ℕ} (h : ℝ) (Z : Fin (M + 1) → ℝ) (i : Fin (M + 1)) : ℝ :=
  if hlt : 0 < i.1 ∧ i.1 < M then
    (Z ⟨i.1 + 1, Nat.succ_lt_succ hlt.2⟩ - Z ⟨i.1 - 1, by omega⟩) / (2 * h)
  else 0

/-- Definitional unfolding of `centralDiff1`. -/
theorem centralDiff1_def {M : ℕ} (h : ℝ) (Z : Fin (M + 1) → ℝ) :
    centralDiff1 h Z = fun i ↦
      if hlt : 0 < i.1 ∧ i.1 < M then
        (Z ⟨i.1 + 1, Nat.succ_lt_succ hlt.2⟩ - Z ⟨i.1 - 1, by omega⟩) / (2 * h)
      else 0 := rfl

/-- Evaluation of `centralDiff1` at any interior node `0 < i.1 < M`. -/
@[simp, grind =] theorem centralDiff1_apply {M : ℕ} (h : ℝ) (Z : Fin (M + 1) → ℝ)
    {i : Fin (M + 1)} (h0 : 0 < i.1) (hM : i.1 < M) :
    centralDiff1 h Z i =
      (Z ⟨i.1 + 1, Nat.succ_lt_succ hM⟩ - Z ⟨i.1 - 1, by omega⟩) / (2 * h) := by
  simp [centralDiff1, h0, hM]

/-- Homogeneous Dirichlet boundary conditions `Z_0 = 0` and `Z_M = 0` on `Z : Fin (M + 1) → ℝ`. -/
@[expose] def IsDirichletGrid {M : ℕ} (Z : Fin (M + 1) → ℝ) : Prop :=
  Z 0 = 0 ∧ Z (Fin.last M) = 0

/-- Definitional unfolding of `IsDirichletGrid`. -/
theorem isDirichletGrid_def {M : ℕ} (Z : Fin (M + 1) → ℝ) :
    IsDirichletGrid Z = (Z 0 = 0 ∧ Z (Fin.last M) = 0) := rfl

/-- Characterization of `IsDirichletGrid`. -/
@[simp, grind =] theorem isDirichletGrid_iff {M : ℕ} {Z : Fin (M + 1) → ℝ} :
    IsDirichletGrid Z ↔ Z 0 = 0 ∧ Z (Fin.last M) = 0 := Iff.rfl

/-- Finset of interior spatial grid indices `i ∈ {1, …, M - 1}` in `Fin (M + 1)`. -/
def interiorNodes (M : ℕ) : Finset (Fin (M + 1)) :=
  Finset.univ.filter fun i : Fin (M + 1) ↦ 0 < i.1 ∧ i.1 < M

/-- Membership characterization for `interiorNodes M`. -/
@[simp, grind =] theorem mem_interiorNodes {M : ℕ} {i : Fin (M + 1)} :
    i ∈ interiorNodes M ↔ 0 < i.1 ∧ i.1 < M := by simp [interiorNodes]

/-- A spatial difference operator `δx` is skew-adjoint on interior nodes under homogeneous
Dirichlet boundary conditions if `∑_{i=1}^{M-1} ((δx X)_i Y_i + X_i (δx Y)_i) = 0` whenever
`X_0 = X_M = Y_0 = Y_M = 0`. -/
def IsSkewAdjointInterior {M : ℕ} (δx : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ)) : Prop :=
  ∀ X Y : Fin (M + 1) → ℝ, IsDirichletGrid X → IsDirichletGrid Y →
    ∑ i ∈ interiorNodes M, (δx X i * Y i + X i * δx Y i) = 0

/-- The first-order central difference operator `centralDiff1 h` is skew-adjoint on interior
nodes under homogeneous Dirichlet boundary conditions. -/
theorem centralDiff1_isSkewAdjointInterior {M : ℕ} (h : ℝ) :
    IsSkewAdjointInterior (centralDiff1 (M := M) h) := by
  intro X Y hX hY
  let extVal : (Fin (M + 1) → ℝ) → ℕ → ℝ := fun Z k ↦
    if hk : k < M + 1 then Z ⟨k, hk⟩ else 0
  let g : ℕ → ℝ := fun j ↦ extVal X (j + 1) * extVal Y j + extVal X j * extVal Y (j + 1)
  have hnbij : ∑ i ∈ interiorNodes M, (centralDiff1 h X i * Y i + X i * centralDiff1 h Y i) =
      ∑ k ∈ Finset.Ico 1 M, (g k - g (k - 1)) / (2 * h) := by
    refine Finset.sum_nbij (fun i : Fin (M + 1) ↦ i.1)
      (fun _ hi ↦ Finset.mem_Ico.mpr (mem_interiorNodes.mp hi))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hk).2⟩, by
        have := Finset.mem_Ico.mp hk; simp [show 0 < k by omega, this.2], rfl⟩)
      (fun i hi ↦ ?_)
    obtain ⟨h0, hM⟩ := mem_interiorNodes.mp hi
    rw [centralDiff1_apply h X h0 hM, centralDiff1_apply h Y h0 hM]
    dsimp only [g, extVal]
    have hi0 : i.1 < M + 1 := by omega
    have hi1 : i.1 + 1 < M + 1 := by omega
    have him : i.1 - 1 < M + 1 := by omega
    have hisub : i.1 - 1 + 1 = i.1 := by omega
    simp only [hi0, hi1, him, hisub, ↓reduceDIte]; ring
  rw [hnbij]
  rcases Nat.eq_zero_or_pos M with rfl | _
  · simp
  · have hIco : Finset.Ico 1 M = Finset.image (fun j ↦ j + 1) (Finset.range (M - 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨hk1, hkM⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
    rw [hIco, Finset.sum_image (fun _ _ _ _ hab ↦ by omega)]
    simp only [Nat.add_sub_cancel, ← Finset.sum_div, Finset.sum_range_sub g (M - 1)]
    have hg0 : g 0 = 0 := by
      dsimp only [g, extVal]
      have h0 : (0 : ℕ) < M + 1 := by omega
      have h1 : (1 : ℕ) < M + 1 := by omega
      simp only [zero_add, h0, h1, ↓reduceDIte]
      change X ⟨1, h1⟩ * Y 0 + X 0 * Y ⟨1, h1⟩ = 0; rw [hX.1, hY.1]; ring
    have hgM : g (M - 1) = 0 := by
      dsimp only [g, extVal]
      have h0 : M - 1 < M + 1 := by omega
      have h1 : M - 1 + 1 < M + 1 := by omega
      have hsub : M - 1 + 1 = M := by omega
      simp only [h0, h1, ↓reduceDIte]
      have hlastX : X ⟨M - 1 + 1, h1⟩ = 0 := by convert hX.2 using 2; exact Fin.ext hsub
      have hlastY : Y ⟨M - 1 + 1, h1⟩ = 0 := by convert hY.2 using 2; exact Fin.ext hsub
      rw [hlastX, hlastY]; ring
    rw [hg0, hgM]; simp

/-- Local multi-symplectic 2-form evaluated at node `i` on two tangent variations:
`\omega_{\mathrm{MS},i}(\xi_1, \xi_2) = 2(\mathrm{d}Q_i(\xi_1)\mathrm{d}P_i(\xi_2) -`
`\mathrm{d}Q_i(\xi_2)\mathrm{d}P_i(\xi_1)) + (\mathrm{d}R_i(\xi_1)\mathrm{d}U_i(\xi_2) -`
`\mathrm{d}R_i(\xi_2)\mathrm{d}U_i(\xi_1))`. -/
@[expose] def msLocalSymplecticForm (dQ₁ dP₁ dR₁ dU₁ dQ₂ dP₂ dR₂ dU₂ : ℝ) : ℝ :=
  2 * (dQ₁ * dP₂ - dQ₂ * dP₁) + (dR₁ * dU₂ - dR₂ * dU₁)

/-- Definitional unfolding of `msLocalSymplecticForm`. -/
theorem msLocalSymplecticForm_def :
    msLocalSymplecticForm = fun dQ₁ dP₁ dR₁ dU₁ dQ₂ dP₂ dR₂ dU₂ ↦
      2 * (dQ₁ * dP₂ - dQ₂ * dP₁) + (dR₁ * dU₂ - dR₂ * dU₁) := rfl

/-- Evaluation of `msLocalSymplecticForm`. -/
@[simp, grind =] theorem msLocalSymplecticForm_apply (dQ₁ dP₁ dR₁ dU₁ dQ₂ dP₂ dR₂ dU₂ : ℝ) :
    msLocalSymplecticForm dQ₁ dP₁ dR₁ dU₁ dQ₂ dP₂ dR₂ dU₂ =
      2 * (dQ₁ * dP₂ - dQ₂ * dP₁) + (dR₁ * dU₂ - dR₂ * dU₁) := rfl

/-- Local spatial difference multi-symplectic flux
`\kappa_{\mathrm{MS},i}(\xi_1, \xi_2) = 2(\mathrm{d}\delta_x F_i(\xi_1)\mathrm{d}P_i(\xi_2) -`
`\mathrm{d}\delta_x F_i(\xi_2)\mathrm{d}P_i(\xi_1)) + 2(\mathrm{d}\delta_x G_i(\xi_1)`
`\mathrm{d}Q_i(\xi_2) - \mathrm{d}\delta_x G_i(\xi_2)\mathrm{d}Q_i(\xi_1)) +`
`(\mathrm{d}\delta_x O_i(\xi_1)\mathrm{d}U_i(\xi_2) - \mathrm{d}\delta_x O_i(\xi_2)`
`\mathrm{d}U_i(\xi_1))`. -/
@[expose] def msSpatialFlux
    (dδF₁ dP₁ dδG₁ dQ₁ dδO₁ dU₁ dδF₂ dP₂ dδG₂ dQ₂ dδO₂ dU₂ : ℝ) : ℝ :=
  2 * (dδF₁ * dP₂ - dδF₂ * dP₁) + 2 * (dδG₁ * dQ₂ - dδG₂ * dQ₁) +
    (dδO₁ * dU₂ - dδO₂ * dU₁)

/-- Definitional unfolding of `msSpatialFlux`. -/
theorem msSpatialFlux_def :
    msSpatialFlux = fun dδF₁ dP₁ dδG₁ dQ₁ dδO₁ dU₁ dδF₂ dP₂ dδG₂ dQ₂ dδO₂ dU₂ ↦
      2 * (dδF₁ * dP₂ - dδF₂ * dP₁) + 2 * (dδG₁ * dQ₂ - dδG₂ * dQ₁) +
        (dδO₁ * dU₂ - dδO₂ * dU₁) := rfl

/-- Evaluation of `msSpatialFlux`. -/
@[simp, grind =] theorem msSpatialFlux_apply
    (dδF₁ dP₁ dδG₁ dQ₁ dδO₁ dU₁ dδF₂ dP₂ dδG₂ dQ₂ dδO₂ dU₂ : ℝ) :
    msSpatialFlux dδF₁ dP₁ dδG₁ dQ₁ dδO₁ dU₁ dδF₂ dP₂ dδG₂ dQ₂ dδO₂ dU₂ =
      2 * (dδF₁ * dP₂ - dδF₂ * dP₁) + 2 * (dδG₁ * dQ₂ - dδG₂ * dQ₁) +
        (dδO₁ * dU₂ - dδO₂ * dU₁) := rfl

/-- Opposite-orientation spatial difference flux
`2(\mathrm{d}P_i \wedge \mathrm{d}\delta_x F_i) + 2(\mathrm{d}Q_i \wedge \mathrm{d}\delta_x G_i)`
`+ (\mathrm{d}U_i \wedge \mathrm{d}\delta_x O_i) = -\kappa_{\mathrm{MS},i}`. -/
@[expose] def msSpatialFluxWedge
    (dP₁ dδF₁ dQ₁ dδG₁ dU₁ dδO₁ dP₂ dδF₂ dQ₂ dδG₂ dU₂ dδO₂ : ℝ) : ℝ :=
  2 * (dP₁ * dδF₂ - dP₂ * dδF₁) + 2 * (dQ₁ * dδG₂ - dQ₂ * dδG₁) +
    (dU₁ * dδO₂ - dU₂ * dδO₁)

/-- `msSpatialFluxWedge` is the negation of `msSpatialFlux`. -/
theorem msSpatialFluxWedge_eq_neg_msSpatialFlux
    (dP₁ dδF₁ dQ₁ dδG₁ dU₁ dδO₁ dP₂ dδF₂ dQ₂ dδG₂ dU₂ dδO₂ : ℝ) :
    msSpatialFluxWedge dP₁ dδF₁ dQ₁ dδG₁ dU₁ dδO₁ dP₂ dδF₂ dQ₂ dδG₂ dU₂ dδO₂ =
      -msSpatialFlux dδF₁ dP₁ dδG₁ dQ₁ dδO₁ dU₁ dδF₂ dP₂ dδG₂ dQ₂ dδO₂ dU₂ := by
  simp only [msSpatialFluxWedge, msSpatialFlux]; ring

/-! ### 2. Multi-Symplectic Semi-Discretization `MSSD` (`\eqref{MSSD}`) -/

/-- Pathwise solution predicate for the multi-symplectic spatial semi-discretization `MSSD`
(`\eqref{MSSD}`, lines 947--960 of `SKGSAdd.tex`) on interior spatial nodes `i = 1, \dots, M - 1`
driven by sample paths `(B₀, B₁, B₂)` and spatial difference operator `δx`. -/
structure IsMSSDSemiDiscrete {M : ℕ}
    (δx : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ)) (C₁ C₂ : ℝ)
    (η₁ η₂ : Fin (M + 1) → ℝ) (B₀ B₁ B₂ : ℝ → ℝ)
    (P Q F G U R O : ℝ → Fin (M + 1) → ℝ) : Prop where
  p_eq : ∀ t : ℝ, ∀ i ∈ interiorNodes M,
    P t i = P 0 i - (∫ s in (0 : ℝ)..t, (δx (G s) i + U s i * Q s i)) +
      C₁ * η₁ i * (B₁ t - B₁ 0)
  q_eq : ∀ t : ℝ, ∀ i ∈ interiorNodes M,
    Q t i = Q 0 i + (∫ s in (0 : ℝ)..t, (δx (F s) i + U s i * P s i)) -
      C₁ * η₁ i * (B₀ t - B₀ 0)
  f_eq : ∀ t : ℝ, ∀ i ∈ interiorNodes M, δx (P t) i = F t i
  g_eq : ∀ t : ℝ, ∀ i ∈ interiorNodes M, δx (Q t) i = G t i
  u_eq : ∀ t : ℝ, ∀ i ∈ interiorNodes M, U t i = U 0 i + ∫ s in (0 : ℝ)..t, R s i
  r_eq : ∀ t : ℝ, ∀ i ∈ interiorNodes M,
    R t i = R 0 i + (∫ s in (0 : ℝ)..t, (δx (O s) i - U s i + P s i ^ 2 + Q s i ^ 2)) +
      C₂ * η₂ i * (B₂ t - B₂ 0)
  o_eq : ∀ t : ℝ, ∀ i ∈ interiorNodes M, δx (U t) i = O t i

/-- First variation of the multi-symplectic semi-discretization `MSSD` (`\eqref{MSSD}`) with
respect to initial data along a base trajectory `(P, Q, U)`. Since the noise in `\eqref{MSSD}` is
additive, its variation with respect to initial data vanishes pathwise. -/
structure IsMSSDVariation {M : ℕ}
    (δx : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ)) (P Q U : ℝ → Fin (M + 1) → ℝ)
    (dP dQ dF dG dU dR dO : ℝ → Fin (M + 1) → ℝ) : Prop where
  dp_deriv : ∀ t : ℝ, ∀ i ∈ interiorNodes M,
    HasDerivAt (fun s ↦ dP s i) (-(δx (dG t) i + Q t i * dU t i + U t i * dQ t i)) t
  dq_deriv : ∀ t : ℝ, ∀ i ∈ interiorNodes M,
    HasDerivAt (fun s ↦ dQ s i) (δx (dF t) i + P t i * dU t i + U t i * dP t i) t
  df_eq : ∀ t : ℝ, ∀ i ∈ interiorNodes M, δx (dP t) i = dF t i
  dg_eq : ∀ t : ℝ, ∀ i ∈ interiorNodes M, δx (dQ t) i = dG t i
  du_deriv : ∀ t : ℝ, ∀ i ∈ interiorNodes M, HasDerivAt (fun s ↦ dU s i) (dR t i) t
  dr_deriv : ∀ t : ℝ, ∀ i ∈ interiorNodes M,
    HasDerivAt (fun s ↦ dR s i)
      (δx (dO t) i - dU t i + 2 * (P t i * dP t i) + 2 * (Q t i * dQ t i)) t
  do_eq : ∀ t : ℝ, ∀ i ∈ interiorNodes M, δx (dU t) i = dO t i

/-- **Pathwise Semi-Discrete Local Multi-Symplectic Conservation Law**: along any trajectory of
`MSSD` (`\eqref{MSSD}`), at every interior spatial node `i = 1, \dots, M - 1` and for any two
tangent variations `\xi_1, \xi_2` satisfying `IsMSSDVariation`,
`\frac{d}{dt} \omega_{\mathrm{MS},i}(\xi_1, \xi_2) + \kappa_{\mathrm{MS},i}^{\mathrm{wedge}}`
`(\xi_1, \xi_2) = 0` pathwise (a.s.). -/
theorem mssd_local_multi_symplectic_conservation {M : ℕ}
    (δx : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ)) (P Q U : ℝ → Fin (M + 1) → ℝ)
    (dP₁ dQ₁ dF₁ dG₁ dU₁ dR₁ dO₁ dP₂ dQ₂ dF₂ dG₂ dU₂ dR₂ dO₂ : ℝ → Fin (M + 1) → ℝ)
    (hvar₁ : IsMSSDVariation δx P Q U dP₁ dQ₁ dF₁ dG₁ dU₁ dR₁ dO₁)
    (hvar₂ : IsMSSDVariation δx P Q U dP₂ dQ₂ dF₂ dG₂ dU₂ dR₂ dO₂)
    (t : ℝ) {i : Fin (M + 1)} (hi : i ∈ interiorNodes M) :
    HasDerivAt
      (fun s ↦ msLocalSymplecticForm (dQ₁ s i) (dP₁ s i) (dR₁ s i) (dU₁ s i)
        (dQ₂ s i) (dP₂ s i) (dR₂ s i) (dU₂ s i))
      (-msSpatialFluxWedge (dP₁ t i) (δx (dF₁ t) i) (dQ₁ t i) (δx (dG₁ t) i)
        (dU₁ t i) (δx (dO₁ t) i) (dP₂ t i) (δx (dF₂ t) i) (dQ₂ t i) (δx (dG₂ t) i)
        (dU₂ t i) (δx (dO₂ t) i)) t ∧
    deriv
      (fun s ↦ msLocalSymplecticForm (dQ₁ s i) (dP₁ s i) (dR₁ s i) (dU₁ s i)
        (dQ₂ s i) (dP₂ s i) (dR₂ s i) (dU₂ s i)) t +
      msSpatialFluxWedge (dP₁ t i) (δx (dF₁ t) i) (dQ₁ t i) (δx (dG₁ t) i)
        (dU₁ t i) (δx (dO₁ t) i) (dP₂ t i) (δx (dF₂ t) i) (dQ₂ t i) (δx (dG₂ t) i)
        (dU₂ t i) (δx (dO₂ t) i) = 0 := by
  have hd1 := ((hvar₁.dq_deriv t i hi).mul (hvar₂.dp_deriv t i hi)).sub
    ((hvar₂.dq_deriv t i hi).mul (hvar₁.dp_deriv t i hi))
  have hd2 := ((hvar₁.dr_deriv t i hi).mul (hvar₂.du_deriv t i hi)).sub
    ((hvar₂.dr_deriv t i hi).mul (hvar₁.du_deriv t i hi))
  have hd : HasDerivAt
      (fun s ↦ msLocalSymplecticForm (dQ₁ s i) (dP₁ s i) (dR₁ s i) (dU₁ s i)
        (dQ₂ s i) (dP₂ s i) (dR₂ s i) (dU₂ s i))
      (-msSpatialFluxWedge (dP₁ t i) (δx (dF₁ t) i) (dQ₁ t i) (δx (dG₁ t) i)
        (dU₁ t i) (δx (dO₁ t) i) (dP₂ t i) (δx (dF₂ t) i) (dQ₂ t i) (δx (dG₂ t) i)
        (dU₂ t i) (δx (dO₂ t) i)) t := by
    convert (hd1.const_mul 2).add hd2 using 1
    · ext s; simp [msLocalSymplecticForm]
    · simp only [msSpatialFluxWedge]; ring
  exact ⟨hd, by rw [hd.deriv]; ring⟩

/-! ### 3. Multi-Symplectic Fully-Discrete Scheme `MSFD` (`\eqref{MSFD}`) and Theorem 4.3 -/

/-- One time step of the multi-symplectic fully-discrete scheme `MSFD` (`\eqref{MSFD}`,
lines 962--984 of `SKGSAdd.tex`) combining an `s`-stage Runge--Kutta tableau `T` with spatial
difference operator `δx` on interior grid nodes `i = 1, \dots, M - 1`. -/
structure IsMSFDStep {s M : ℕ}
    (T : ButcherTableau s) (δx : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ))
    (Δt C₁ C₂ : ℝ) (η₁ η₂ : Fin (M + 1) → ℝ) (ΔB₀ ΔB₁ ΔB₂ : ℝ)
    (P₀ Q₀ F₀ G₀ U₀ R₀ O₀ P₁ Q₁ F₁ G₁ U₁ R₁ O₁ : Fin (M + 1) → ℝ)
    (Pstage Qstage Fstage Gstage Ustage Rstage Ostage : Fin s → Fin (M + 1) → ℝ) : Prop where
  p_stage : ∀ m : Fin s, ∀ i ∈ interiorNodes M,
    Pstage m i = P₀ i - ∑ l : Fin s, T.matrix m l *
      (δx (Gstage l) i * Δt + Ustage l i * Qstage l i * Δt + C₁ * η₁ i * ΔB₁)
  p_step : ∀ i ∈ interiorNodes M,
    P₁ i = P₀ i - ∑ m : Fin s, T.weights m *
      (δx (Gstage m) i * Δt + Ustage m i * Qstage m i * Δt + C₁ * η₁ i * ΔB₁)
  q_stage : ∀ m : Fin s, ∀ i ∈ interiorNodes M,
    Qstage m i = Q₀ i + ∑ l : Fin s, T.matrix m l *
      (δx (Fstage l) i * Δt + Ustage l i * Pstage l i * Δt - C₁ * η₁ i * ΔB₀)
  q_step : ∀ i ∈ interiorNodes M,
    Q₁ i = Q₀ i + ∑ m : Fin s, T.weights m *
      (δx (Fstage m) i * Δt + Ustage m i * Pstage m i * Δt - C₁ * η₁ i * ΔB₀)
  f_stage : ∀ m : Fin s, ∀ i ∈ interiorNodes M, δx (Pstage m) i = Fstage m i
  g_stage : ∀ m : Fin s, ∀ i ∈ interiorNodes M, δx (Qstage m) i = Gstage m i
  f_step : ∀ i ∈ interiorNodes M, δx P₁ i = F₁ i
  g_step : ∀ i ∈ interiorNodes M, δx Q₁ i = G₁ i
  u_stage : ∀ m : Fin s, ∀ i ∈ interiorNodes M,
    Ustage m i = U₀ i + Δt * ∑ l : Fin s, T.matrix m l * Rstage l i
  u_step : ∀ i ∈ interiorNodes M,
    U₁ i = U₀ i + Δt * ∑ m : Fin s, T.weights m * Rstage m i
  r_stage : ∀ m : Fin s, ∀ i ∈ interiorNodes M,
    Rstage m i = R₀ i + ∑ l : Fin s, T.matrix m l *
      (δx (Ostage l) i * Δt - Ustage l i * Δt + Pstage l i ^ 2 * Δt +
        Qstage l i ^ 2 * Δt + C₂ * η₂ i * ΔB₂)
  r_step : ∀ i ∈ interiorNodes M,
    R₁ i = R₀ i + ∑ m : Fin s, T.weights m *
      (δx (Ostage m) i * Δt - Ustage m i * Δt + Pstage m i ^ 2 * Δt +
        Qstage m i ^ 2 * Δt + C₂ * η₂ i * ΔB₂)
  o_stage : ∀ m : Fin s, ∀ i ∈ interiorNodes M, δx (Ustage m) i = Ostage m i
  o_step : ∀ i ∈ interiorNodes M, δx U₁ i = O₁ i

/-- Linearized variational equations with respect to initial data for one step of the
multi-symplectic fully-discrete scheme `MSFD` (`\eqref{MSFD}`) along stage values
`(Pstage, Qstage, Ustage)`. Because the Brownian increments in `\eqref{MSFD}` are additive,
their variations with respect to initial data vanish. -/
structure IsMSFDVariation {s M : ℕ}
    (T : ButcherTableau s) (δx : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ)) (Δt : ℝ)
    (Pstage Qstage Ustage : Fin s → Fin (M + 1) → ℝ)
    (dP₀ dQ₀ dF₀ dG₀ dU₀ dR₀ dO₀ dP₁ dQ₁ dF₁ dG₁ dU₁ dR₁ dO₁ : Fin (M + 1) → ℝ)
    (dPstage dQstage dFstage dGstage dUstage dRstage dOstage : Fin s → Fin (M + 1) → ℝ) :
    Prop where
  dp_stage : ∀ m : Fin s, ∀ i ∈ interiorNodes M,
    dPstage m i = dP₀ i - Δt * ∑ l : Fin s, T.matrix m l *
      (δx (dGstage l) i + Qstage l i * dUstage l i + Ustage l i * dQstage l i)
  dp_step : ∀ i ∈ interiorNodes M,
    dP₁ i = dP₀ i - Δt * ∑ m : Fin s, T.weights m *
      (δx (dGstage m) i + Qstage m i * dUstage m i + Ustage m i * dQstage m i)
  dq_stage : ∀ m : Fin s, ∀ i ∈ interiorNodes M,
    dQstage m i = dQ₀ i + Δt * ∑ l : Fin s, T.matrix m l *
      (δx (dFstage l) i + Pstage l i * dUstage l i + Ustage l i * dPstage l i)
  dq_step : ∀ i ∈ interiorNodes M,
    dQ₁ i = dQ₀ i + Δt * ∑ m : Fin s, T.weights m *
      (δx (dFstage m) i + Pstage m i * dUstage m i + Ustage m i * dPstage m i)
  df_stage : ∀ m : Fin s, ∀ i ∈ interiorNodes M, δx (dPstage m) i = dFstage m i
  dg_stage : ∀ m : Fin s, ∀ i ∈ interiorNodes M, δx (dQstage m) i = dGstage m i
  df_step : ∀ i ∈ interiorNodes M, δx dP₁ i = dF₁ i
  dg_step : ∀ i ∈ interiorNodes M, δx dQ₁ i = dG₁ i
  du_stage : ∀ m : Fin s, ∀ i ∈ interiorNodes M,
    dUstage m i = dU₀ i + Δt * ∑ l : Fin s, T.matrix m l * dRstage l i
  du_step : ∀ i ∈ interiorNodes M,
    dU₁ i = dU₀ i + Δt * ∑ m : Fin s, T.weights m * dRstage m i
  dr_stage : ∀ m : Fin s, ∀ i ∈ interiorNodes M,
    dRstage m i = dR₀ i + Δt * ∑ l : Fin s, T.matrix m l *
      (δx (dOstage l) i - dUstage l i + 2 * (Pstage l i * dPstage l i) +
        2 * (Qstage l i * dQstage l i))
  dr_step : ∀ i ∈ interiorNodes M,
    dR₁ i = dR₀ i + Δt * ∑ m : Fin s, T.weights m *
      (δx (dOstage m) i - dUstage m i + 2 * (Pstage m i * dPstage m i) +
        2 * (Qstage m i * dQstage m i))
  do_stage : ∀ m : Fin s, ∀ i ∈ interiorNodes M, δx (dUstage m) i = dOstage m i
  do_step : ∀ i ∈ interiorNodes M, δx dU₁ i = dO₁ i

/-- Differentiating any differentiable family of `IsMSFDStep` trajectories with respect to
initial data (with fixed additive noise increments and linear spatial difference `δx`) yields a
solution of `IsMSFDVariation`. -/
theorem IsMSFDStep.hasDerivAt_isMSFDVariation {s M : ℕ}
    (T : ButcherTableau s) (δx : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ))
    (Δt C₁ C₂ : ℝ) (η₁ η₂ : Fin (M + 1) → ℝ) (ΔB₀ ΔB₁ ΔB₂ : ℝ)
    {P₀ Q₀ F₀ G₀ U₀ R₀ O₀ P₁ Q₁ F₁ G₁ U₁ R₁ O₁ : ℝ → Fin (M + 1) → ℝ}
    {Pstage Qstage Fstage Gstage Ustage Rstage Ostage : ℝ → Fin s → Fin (M + 1) → ℝ}
    {dP₀ dQ₀ dF₀ dG₀ dU₀ dR₀ dO₀ dP₁ dQ₁ dF₁ dG₁ dU₁ dR₁ dO₁ : Fin (M + 1) → ℝ}
    {dPstage dQstage dFstage dGstage dUstage dRstage dOstage : Fin s → Fin (M + 1) → ℝ}
    (hstep : ∀ r : ℝ, IsMSFDStep T δx Δt C₁ C₂ η₁ η₂ ΔB₀ ΔB₁ ΔB₂
      (P₀ r) (Q₀ r) (F₀ r) (G₀ r) (U₀ r) (R₀ r) (O₀ r)
      (P₁ r) (Q₁ r) (F₁ r) (G₁ r) (U₁ r) (R₁ r) (O₁ r)
      (Pstage r) (Qstage r) (Fstage r) (Gstage r) (Ustage r) (Rstage r) (Ostage r))
    (hP₀ : HasDerivAt P₀ dP₀ 0) (hQ₀ : HasDerivAt Q₀ dQ₀ 0)
    (hU₀ : HasDerivAt U₀ dU₀ 0) (hR₀ : HasDerivAt R₀ dR₀ 0)
    (hP₁ : HasDerivAt P₁ dP₁ 0) (hQ₁ : HasDerivAt Q₁ dQ₁ 0)
    (hF₁ : HasDerivAt F₁ dF₁ 0) (hG₁ : HasDerivAt G₁ dG₁ 0)
    (hU₁ : HasDerivAt U₁ dU₁ 0) (hR₁ : HasDerivAt R₁ dR₁ 0) (hO₁ : HasDerivAt O₁ dO₁ 0)
    (hPs : ∀ l : Fin s, HasDerivAt (fun r ↦ Pstage r l) (dPstage l) 0)
    (hQs : ∀ l : Fin s, HasDerivAt (fun r ↦ Qstage r l) (dQstage l) 0)
    (hFs : ∀ l : Fin s, HasDerivAt (fun r ↦ Fstage r l) (dFstage l) 0)
    (hGs : ∀ l : Fin s, HasDerivAt (fun r ↦ Gstage r l) (dGstage l) 0)
    (hUs : ∀ l : Fin s, HasDerivAt (fun r ↦ Ustage r l) (dUstage l) 0)
    (hRs : ∀ l : Fin s, HasDerivAt (fun r ↦ Rstage r l) (dRstage l) 0)
    (hOs : ∀ l : Fin s, HasDerivAt (fun r ↦ Ostage r l) (dOstage l) 0) :
    IsMSFDVariation T δx Δt (Pstage 0) (Qstage 0) (Ustage 0)
      dP₀ dQ₀ dF₀ dG₀ dU₀ dR₀ dO₀ dP₁ dQ₁ dF₁ dG₁ dU₁ dR₁ dO₁
      dPstage dQstage dFstage dGstage dUstage dRstage dOstage := by
  have projD : ∀ {f : ℝ → Fin (M + 1) → ℝ} {df : Fin (M + 1) → ℝ},
      HasDerivAt f df 0 → ∀ i : Fin (M + 1), HasDerivAt (fun r ↦ f r i) (df i) 0 :=
    fun hf i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M + 1) ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivAt 0 hf
  have linD : ∀ {f : ℝ → Fin (M + 1) → ℝ} {df : Fin (M + 1) → ℝ},
      HasDerivAt f df 0 → ∀ i : Fin (M + 1), HasDerivAt (fun r ↦ δx (f r) i) (δx df i) 0 :=
    fun hf i ↦ projD (δx.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hf) i
  have hsumD : ∀ (w : Fin s → ℝ) {F : Fin s → ℝ → ℝ} {dF : Fin s → ℝ} (c : ℝ),
      (∀ l : Fin s, HasDerivAt (F l) (dF l) 0) →
      HasDerivAt (fun r ↦ ∑ l : Fin s, w l * (F l r + c)) (∑ l : Fin s, w l * dF l) 0 := by
    intro w F dF c hF
    convert HasDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦
      ((hF l).add_const c).const_mul (w l) using 1
    ext r; simp [Finset.sum_apply]
  have hadd : ∀ {y₀ y₁ : ℝ → ℝ} {dy₀ dy₁ : ℝ}
      (w : Fin s → ℝ) {F : Fin s → ℝ → ℝ} {dF : Fin s → ℝ} (c : ℝ),
      (∀ r : ℝ, y₁ r = y₀ r + ∑ l : Fin s, w l * (F l r + c)) →
      HasDerivAt y₀ dy₀ 0 → HasDerivAt y₁ dy₁ 0 →
      (∀ l : Fin s, HasDerivAt (F l) (dF l * Δt) 0) →
      dy₁ = dy₀ + Δt * ∑ l : Fin s, w l * dF l := by
    intro y₀ y₁ dy₀ dy₁ w F dF c heq hy₀ hy₁ hF
    rw [funext heq] at hy₁
    have hd := hy₁.unique (hy₀.add (hsumD w c hF))
    rw [hd, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsub : ∀ {y₀ y₁ : ℝ → ℝ} {dy₀ dy₁ : ℝ}
      (w : Fin s → ℝ) {F : Fin s → ℝ → ℝ} {dF : Fin s → ℝ} (c : ℝ),
      (∀ r : ℝ, y₁ r = y₀ r - ∑ l : Fin s, w l * (F l r + c)) →
      HasDerivAt y₀ dy₀ 0 → HasDerivAt y₁ dy₁ 0 →
      (∀ l : Fin s, HasDerivAt (F l) (dF l * Δt) 0) →
      dy₁ = dy₀ - Δt * ∑ l : Fin s, w l * dF l := by
    intro y₀ y₁ dy₀ dy₁ w F dF c heq hy₀ hy₁ hF
    rw [funext heq] at hy₁
    have hd := hy₁.unique (hy₀.sub (hsumD w c hF))
    rw [hd, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have halg : ∀ {lhs rhs : ℝ → ℝ} {dlhs drhs : ℝ},
      (∀ r : ℝ, lhs r = rhs r) → HasDerivAt lhs dlhs 0 → HasDerivAt rhs drhs 0 → dlhs = drhs :=
    fun heq hl hr ↦ (funext heq ▸ hl).unique hr
  have hFp : ∀ l i, HasDerivAt
      (fun r ↦ (δx (Gstage r l) i + Ustage r l i * Qstage r l i) * Δt)
      ((δx (dGstage l) i + Qstage 0 l i * dUstage l i + Ustage 0 l i * dQstage l i) * Δt) 0 :=
    fun l i ↦ by
      convert ((linD (hGs l) i).add ((projD (hUs l) i).mul (projD (hQs l) i))).mul_const Δt
        using 2; ring
  have hFq : ∀ l i, HasDerivAt
      (fun r ↦ (δx (Fstage r l) i + Ustage r l i * Pstage r l i) * Δt)
      ((δx (dFstage l) i + Pstage 0 l i * dUstage l i + Ustage 0 l i * dPstage l i) * Δt) 0 :=
    fun l i ↦ by
      convert ((linD (hFs l) i).add ((projD (hUs l) i).mul (projD (hPs l) i))).mul_const Δt
        using 2; ring
  have hFr : ∀ l i, HasDerivAt
      (fun r ↦ (δx (Ostage r l) i - Ustage r l i + Pstage r l i ^ 2 + Qstage r l i ^ 2) * Δt)
      ((δx (dOstage l) i - dUstage l i + 2 * (Pstage 0 l i * dPstage l i) +
        2 * (Qstage 0 l i * dQstage l i)) * Δt) 0 := fun l i ↦ by
    have hpsq : HasDerivAt (fun r ↦ Pstage r l i ^ 2) (2 * (Pstage 0 l i * dPstage l i)) 0 := by
      convert (projD (hPs l) i).mul (projD (hPs l) i) using 1
      · funext r; simp only [Pi.mul_apply]; ring
      · ring
    have hqsq : HasDerivAt (fun r ↦ Qstage r l i ^ 2) (2 * (Qstage 0 l i * dQstage l i)) 0 := by
      convert (projD (hQs l) i).mul (projD (hQs l) i) using 1
      · funext r; simp only [Pi.mul_apply]; ring
      · ring
    exact ((((linD (hOs l) i).sub (projD (hUs l) i)).add hpsq).add hqsq).mul_const Δt
  exact
    { dp_stage := fun m i hi ↦ hsub (T.matrix m) (C₁ * η₁ i * ΔB₁)
        (fun r ↦ (hstep r).p_stage m i hi |>.trans (by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring))
        (projD hP₀ i) (projD (hPs m) i) (fun l ↦ hFp l i),
      dp_step := fun i hi ↦ hsub T.weights (C₁ * η₁ i * ΔB₁)
        (fun r ↦ (hstep r).p_step i hi |>.trans (by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring))
        (projD hP₀ i) (projD hP₁ i) (fun l ↦ hFp l i),
      dq_stage := fun m i hi ↦ hadd (T.matrix m) (-(C₁ * η₁ i * ΔB₀))
        (fun r ↦ (hstep r).q_stage m i hi |>.trans (by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring))
        (projD hQ₀ i) (projD (hQs m) i) (fun l ↦ hFq l i),
      dq_step := fun i hi ↦ hadd T.weights (-(C₁ * η₁ i * ΔB₀))
        (fun r ↦ (hstep r).q_step i hi |>.trans (by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring))
        (projD hQ₀ i) (projD hQ₁ i) (fun l ↦ hFq l i),
      df_stage := fun m i hi ↦
        halg (fun r ↦ (hstep r).f_stage m i hi) (linD (hPs m) i) (projD (hFs m) i),
      dg_stage := fun m i hi ↦
        halg (fun r ↦ (hstep r).g_stage m i hi) (linD (hQs m) i) (projD (hGs m) i),
      df_step := fun i hi ↦ halg (fun r ↦ (hstep r).f_step i hi) (linD hP₁ i) (projD hF₁ i),
      dg_step := fun i hi ↦ halg (fun r ↦ (hstep r).g_step i hi) (linD hQ₁ i) (projD hG₁ i),
      du_stage := fun m i hi ↦ hadd (T.matrix m) 0
        (fun r ↦ (hstep r).u_stage m i hi |>.trans (by
          rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring))
        (projD hU₀ i) (projD (hUs m) i) (fun l ↦ (projD (hRs l) i).mul_const Δt),
      du_step := fun i hi ↦ hadd T.weights 0
        (fun r ↦ (hstep r).u_step i hi |>.trans (by
          rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring))
        (projD hU₀ i) (projD hU₁ i) (fun l ↦ (projD (hRs l) i).mul_const Δt),
      dr_stage := fun m i hi ↦ hadd (T.matrix m) (C₂ * η₂ i * ΔB₂)
        (fun r ↦ (hstep r).r_stage m i hi |>.trans (by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring))
        (projD hR₀ i) (projD (hRs m) i) (fun l ↦ hFr l i),
      dr_step := fun i hi ↦ hadd T.weights (C₂ * η₂ i * ΔB₂)
        (fun r ↦ (hstep r).r_step i hi |>.trans (by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring))
        (projD hR₀ i) (projD hR₁ i) (fun l ↦ hFr l i),
      do_stage := fun m i hi ↦
        halg (fun r ↦ (hstep r).o_stage m i hi) (linD (hUs m) i) (projD (hOs m) i),
      do_step := fun i hi ↦ halg (fun r ↦ (hstep r).o_step i hi) (linD hU₁ i) (projD hO₁ i) }

private theorem scalar_rk_bilinear_step_identity {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsSymplecticTableau)
    (X₀₁ X₀₂ X₁₁ X₁₂ Y₀₁ Y₀₂ Y₁₁ Y₁₂ : ℝ) (Xs₁ Xs₂ Ys₁ Ys₂ KX₁ KX₂ KY₁ KY₂ : Fin s → ℝ)
    (hX₁_step : X₁₁ = X₀₁ + ∑ m : Fin s, T.weights m * KX₁ m)
    (hX₂_step : X₁₂ = X₀₂ + ∑ m : Fin s, T.weights m * KX₂ m)
    (hY₁_step : Y₁₁ = Y₀₁ + ∑ m : Fin s, T.weights m * KY₁ m)
    (hY₂_step : Y₁₂ = Y₀₂ + ∑ m : Fin s, T.weights m * KY₂ m)
    (hX₁_stage : ∀ m : Fin s, Xs₁ m = X₀₁ + ∑ l : Fin s, T.matrix m l * KX₁ l)
    (hX₂_stage : ∀ m : Fin s, Xs₂ m = X₀₂ + ∑ l : Fin s, T.matrix m l * KX₂ l)
    (hY₁_stage : ∀ m : Fin s, Ys₁ m = Y₀₁ + ∑ l : Fin s, T.matrix m l * KY₁ l)
    (hY₂_stage : ∀ m : Fin s, Ys₂ m = Y₀₂ + ∑ l : Fin s, T.matrix m l * KY₂ l) :
    (X₁₁ * Y₁₂ - X₁₂ * Y₁₁) - (X₀₁ * Y₀₂ - X₀₂ * Y₀₁) =
      ∑ m : Fin s, T.weights m *
        (Xs₁ m * KY₂ m - Xs₂ m * KY₁ m + KX₁ m * Ys₂ m - KX₂ m * Ys₁ m) := by
  have hsymp := ButcherTableau.isSymplecticTableau_iff_forall.mp hT
  have hpair : ∀ (Z₀₁ Z₀₂ Z₁₁ Z₁₂ : ℝ) (Zs₁ Zs₂ KZ₁ KZ₂ : Fin s → ℝ),
      Z₁₁ = Z₀₁ + ∑ m : Fin s, T.weights m * KZ₁ m →
      Z₁₂ = Z₀₂ + ∑ m : Fin s, T.weights m * KZ₂ m →
      (∀ m : Fin s, Zs₁ m = Z₀₁ + ∑ l : Fin s, T.matrix m l * KZ₁ l) →
      (∀ m : Fin s, Zs₂ m = Z₀₂ + ∑ l : Fin s, T.matrix m l * KZ₂ l) →
      Z₁₁ * Z₁₂ - Z₀₁ * Z₀₂ =
        ∑ m : Fin s, T.weights m * (Zs₁ m * KZ₂ m + KZ₁ m * Zs₂ m) := by
    intro Z₀₁ Z₀₂ Z₁₁ Z₁₂ Zs₁ Zs₂ KZ₁ KZ₂ h1 h2 hs1 hs2
    have hswap :
        ∑ m : Fin s, T.weights m * ∑ l : Fin s, T.matrix m l * (KZ₁ l * KZ₂ m) =
          ∑ m : Fin s, ∑ l : Fin s, T.weights l * T.matrix l m * (KZ₁ m * KZ₂ l) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdouble :
        ∑ m : Fin s, T.weights m * ∑ l : Fin s, T.weights l * (KZ₁ m * KZ₂ l) -
          (∑ m : Fin s, T.weights m * ∑ l : Fin s, T.matrix m l * (KZ₁ l * KZ₂ m) +
            ∑ m : Fin s, T.weights m * ∑ l : Fin s, T.matrix m l * (KZ₁ m * KZ₂ l)) = 0 := by
      rw [hswap]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have hsl := hsymp m l
      calc T.weights m * (T.weights l * (KZ₁ m * KZ₂ l)) -
            (T.weights l * T.matrix l m * (KZ₁ m * KZ₂ l) +
              T.weights m * (T.matrix m l * (KZ₁ m * KZ₂ l)))
          = -(T.weights m * T.matrix m l + T.weights l * T.matrix l m -
              T.weights m * T.weights l) * (KZ₁ m * KZ₂ l) := by ring
        _ = 0 := by rw [hsl]; ring
    rw [h1, h2, add_mul, mul_add, mul_add]
    have ht1 : Z₀₁ * ∑ m : Fin s, T.weights m * KZ₂ m =
        ∑ m : Fin s, T.weights m * (Zs₁ m * KZ₂ m) -
          ∑ m : Fin s, T.weights m * ∑ l : Fin s, T.matrix m l * (KZ₁ l * KZ₂ m) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [eq_sub_of_add_eq (hs1 m).symm, sub_mul, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have ht2 : (∑ m : Fin s, T.weights m * KZ₁ m) * Z₀₂ =
        ∑ m : Fin s, T.weights m * (KZ₁ m * Zs₂ m) -
          ∑ m : Fin s, T.weights m * ∑ l : Fin s, T.matrix m l * (KZ₁ m * KZ₂ l) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [eq_sub_of_add_eq (hs2 m).symm, mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have ht3 : (∑ m : Fin s, T.weights m * KZ₁ m) * ∑ l : Fin s, T.weights l * KZ₂ l =
        ∑ m : Fin s, T.weights m * ∑ l : Fin s, T.weights l * (KZ₁ m * KZ₂ l) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [ht1, ht2, ht3]
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  have h12 := hpair X₀₁ Y₀₂ X₁₁ Y₁₂ Xs₁ Ys₂ KX₁ KY₂ hX₁_step hY₂_step hX₁_stage hY₂_stage
  have h21 := hpair X₀₂ Y₀₁ X₁₂ Y₁₁ Xs₂ Ys₁ KX₂ KY₁ hX₂_step hY₁_step hX₂_stage hY₁_stage
  rw [show (X₁₁ * Y₁₂ - X₁₂ * Y₁₁) - (X₀₁ * Y₀₂ - X₀₂ * Y₀₁) =
      (X₁₁ * Y₁₂ - X₀₁ * Y₀₂) - (X₁₂ * Y₁₁ - X₀₂ * Y₀₁) by ring, h12, h21,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Theorem 4.3 (Discrete local multi-symplectic conservation law for `MSFD`)**:
for any symplectic Butcher tableau `T` (`b_i a_{ij} + b_j a_{ji} = b_i b_j`) and any two tangent
variations `\xi_1, \xi_2` satisfying `IsMSFDVariation` of `\eqref{MSFD}`, at every interior
spatial node `i = 1, \dots, M - 1`:
`\omega_{\mathrm{MS},i}^1(\xi_1, \xi_2) - \omega_{\mathrm{MS},i}^0(\xi_1, \xi_2) =`
`\Delta t \sum_{m=1}^s b_m \kappa_{\mathrm{MS},i}^m(\xi_1, \xi_2)`, and for `\Delta t \ne 0`:
`\frac{1}{\Delta t}(\omega_{\mathrm{MS},i}^1 - \omega_{\mathrm{MS},i}^0) +`
`\sum_{m=1}^s b_m \kappa_{\mathrm{MS},i}^{\mathrm{wedge},m} = 0`. -/
theorem msfd_local_multi_symplectic_conservation {s M : ℕ}
    (T : ButcherTableau s) (hT : T.IsSymplecticTableau)
    (δx : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ)) (Δt : ℝ)
    (Pstage Qstage Ustage : Fin s → Fin (M + 1) → ℝ)
    (dP₀₁ dQ₀₁ dF₀₁ dG₀₁ dU₀₁ dR₀₁ dO₀₁ dP₁₁ dQ₁₁ dF₁₁ dG₁₁ dU₁₁ dR₁₁ dO₁₁ : Fin (M + 1) → ℝ)
    (dPstage₁ dQstage₁ dFstage₁ dGstage₁ dUstage₁ dRstage₁ dOstage₁ : Fin s → Fin (M + 1) → ℝ)
    (dP₀₂ dQ₀₂ dF₀₂ dG₀₂ dU₀₂ dR₀₂ dO₀₂ dP₁₂ dQ₁₂ dF₁₂ dG₁₂ dU₁₂ dR₁₂ dO₁₂ : Fin (M + 1) → ℝ)
    (dPstage₂ dQstage₂ dFstage₂ dGstage₂ dUstage₂ dRstage₂ dOstage₂ : Fin s → Fin (M + 1) → ℝ)
    (hvar₁ : IsMSFDVariation T δx Δt Pstage Qstage Ustage
      dP₀₁ dQ₀₁ dF₀₁ dG₀₁ dU₀₁ dR₀₁ dO₀₁ dP₁₁ dQ₁₁ dF₁₁ dG₁₁ dU₁₁ dR₁₁ dO₁₁
      dPstage₁ dQstage₁ dFstage₁ dGstage₁ dUstage₁ dRstage₁ dOstage₁)
    (hvar₂ : IsMSFDVariation T δx Δt Pstage Qstage Ustage
      dP₀₂ dQ₀₂ dF₀₂ dG₀₂ dU₀₂ dR₀₂ dO₀₂ dP₁₂ dQ₁₂ dF₁₂ dG₁₂ dU₁₂ dR₁₂ dO₁₂
      dPstage₂ dQstage₂ dFstage₂ dGstage₂ dUstage₂ dRstage₂ dOstage₂)
    {i : Fin (M + 1)} (hi : i ∈ interiorNodes M) :
    msLocalSymplecticForm (dQ₁₁ i) (dP₁₁ i) (dR₁₁ i) (dU₁₁ i)
        (dQ₁₂ i) (dP₁₂ i) (dR₁₂ i) (dU₁₂ i) -
      msLocalSymplecticForm (dQ₀₁ i) (dP₀₁ i) (dR₀₁ i) (dU₀₁ i)
        (dQ₀₂ i) (dP₀₂ i) (dR₀₂ i) (dU₀₂ i) =
      Δt * ∑ m : Fin s, T.weights m *
        msSpatialFlux (δx (dFstage₁ m) i) (dPstage₁ m i) (δx (dGstage₁ m) i) (dQstage₁ m i)
          (δx (dOstage₁ m) i) (dUstage₁ m i) (δx (dFstage₂ m) i) (dPstage₂ m i)
          (δx (dGstage₂ m) i) (dQstage₂ m i) (δx (dOstage₂ m) i) (dUstage₂ m i) ∧
    (Δt ≠ 0 →
      (1 / Δt) *
        (msLocalSymplecticForm (dQ₁₁ i) (dP₁₁ i) (dR₁₁ i) (dU₁₁ i)
            (dQ₁₂ i) (dP₁₂ i) (dR₁₂ i) (dU₁₂ i) -
          msLocalSymplecticForm (dQ₀₁ i) (dP₀₁ i) (dR₀₁ i) (dU₀₁ i)
            (dQ₀₂ i) (dP₀₂ i) (dR₀₂ i) (dU₀₂ i)) +
        ∑ m : Fin s, T.weights m *
          msSpatialFluxWedge (dPstage₁ m i) (δx (dFstage₁ m) i) (dQstage₁ m i) (δx (dGstage₁ m) i)
            (dUstage₁ m i) (δx (dOstage₁ m) i) (dPstage₂ m i) (δx (dFstage₂ m) i)
            (dQstage₂ m i) (δx (dGstage₂ m) i) (dUstage₂ m i) (δx (dOstage₂ m) i) = 0) := by
  let KQ₁ : Fin s → ℝ := fun m ↦
    Δt * (δx (dFstage₁ m) i + Pstage m i * dUstage₁ m i + Ustage m i * dPstage₁ m i)
  let KQ₂ : Fin s → ℝ := fun m ↦
    Δt * (δx (dFstage₂ m) i + Pstage m i * dUstage₂ m i + Ustage m i * dPstage₂ m i)
  let KP₁ : Fin s → ℝ := fun m ↦
    -(Δt * (δx (dGstage₁ m) i + Qstage m i * dUstage₁ m i + Ustage m i * dQstage₁ m i))
  let KP₂ : Fin s → ℝ := fun m ↦
    -(Δt * (δx (dGstage₂ m) i + Qstage m i * dUstage₂ m i + Ustage m i * dQstage₂ m i))
  let KR₁ : Fin s → ℝ := fun m ↦
    Δt * (δx (dOstage₁ m) i - dUstage₁ m i + 2 * (Pstage m i * dPstage₁ m i) +
      2 * (Qstage m i * dQstage₁ m i))
  let KR₂ : Fin s → ℝ := fun m ↦
    Δt * (δx (dOstage₂ m) i - dUstage₂ m i + 2 * (Pstage m i * dPstage₂ m i) +
      2 * (Qstage m i * dQstage₂ m i))
  have hadd_eq : ∀ (c z₀ : ℝ) (w F : Fin s → ℝ),
      z₀ + c * ∑ m : Fin s, w m * F m = z₀ + ∑ m : Fin s, w m * (c * F m) := fun c z₀ w F ↦ by
    rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsub_eq : ∀ (c z₀ : ℝ) (w F : Fin s → ℝ),
      z₀ - c * ∑ m : Fin s, w m * F m = z₀ + ∑ m : Fin s, w m * (-(c * F m)) := fun c z₀ w F ↦ by
    rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hQP := scalar_rk_bilinear_step_identity T hT
    (dQ₀₁ i) (dQ₀₂ i) (dQ₁₁ i) (dQ₁₂ i) (dP₀₁ i) (dP₀₂ i) (dP₁₁ i) (dP₁₂ i)
    (fun m ↦ dQstage₁ m i) (fun m ↦ dQstage₂ m i) (fun m ↦ dPstage₁ m i) (fun m ↦ dPstage₂ m i)
    KQ₁ KQ₂ KP₁ KP₂
    ((hvar₁.dq_step i hi).trans (hadd_eq _ _ _ _)) ((hvar₂.dq_step i hi).trans (hadd_eq _ _ _ _))
    ((hvar₁.dp_step i hi).trans (hsub_eq _ _ _ _)) ((hvar₂.dp_step i hi).trans (hsub_eq _ _ _ _))
    (fun m ↦ (hvar₁.dq_stage m i hi).trans (hadd_eq _ _ _ _))
    (fun m ↦ (hvar₂.dq_stage m i hi).trans (hadd_eq _ _ _ _))
    (fun m ↦ (hvar₁.dp_stage m i hi).trans (hsub_eq _ _ _ _))
    (fun m ↦ (hvar₂.dp_stage m i hi).trans (hsub_eq _ _ _ _))
  have hRU := scalar_rk_bilinear_step_identity T hT
    (dR₀₁ i) (dR₀₂ i) (dR₁₁ i) (dR₁₂ i) (dU₀₁ i) (dU₀₂ i) (dU₁₁ i) (dU₁₂ i)
    (fun m ↦ dRstage₁ m i) (fun m ↦ dRstage₂ m i) (fun m ↦ dUstage₁ m i) (fun m ↦ dUstage₂ m i)
    KR₁ KR₂ (fun m ↦ Δt * dRstage₁ m i) (fun m ↦ Δt * dRstage₂ m i)
    ((hvar₁.dr_step i hi).trans (hadd_eq _ _ _ _)) ((hvar₂.dr_step i hi).trans (hadd_eq _ _ _ _))
    ((hvar₁.du_step i hi).trans (hadd_eq _ _ _ _)) ((hvar₂.du_step i hi).trans (hadd_eq _ _ _ _))
    (fun m ↦ (hvar₁.dr_stage m i hi).trans (hadd_eq _ _ _ _))
    (fun m ↦ (hvar₂.dr_stage m i hi).trans (hadd_eq _ _ _ _))
    (fun m ↦ (hvar₁.du_stage m i hi).trans (hadd_eq _ _ _ _))
    (fun m ↦ (hvar₂.du_stage m i hi).trans (hadd_eq _ _ _ _))
  have hmain :
      msLocalSymplecticForm (dQ₁₁ i) (dP₁₁ i) (dR₁₁ i) (dU₁₁ i)
          (dQ₁₂ i) (dP₁₂ i) (dR₁₂ i) (dU₁₂ i) -
        msLocalSymplecticForm (dQ₀₁ i) (dP₀₁ i) (dR₀₁ i) (dU₀₁ i)
          (dQ₀₂ i) (dP₀₂ i) (dR₀₂ i) (dU₀₂ i) =
      Δt * ∑ m : Fin s, T.weights m *
        msSpatialFlux (δx (dFstage₁ m) i) (dPstage₁ m i) (δx (dGstage₁ m) i) (dQstage₁ m i)
          (δx (dOstage₁ m) i) (dUstage₁ m i) (δx (dFstage₂ m) i) (dPstage₂ m i)
          (δx (dGstage₂ m) i) (dQstage₂ m i) (δx (dOstage₂ m) i) (dUstage₂ m i) := by
    rw [show msLocalSymplecticForm (dQ₁₁ i) (dP₁₁ i) (dR₁₁ i) (dU₁₁ i)
          (dQ₁₂ i) (dP₁₂ i) (dR₁₂ i) (dU₁₂ i) -
        msLocalSymplecticForm (dQ₀₁ i) (dP₀₁ i) (dR₀₁ i) (dU₀₁ i)
          (dQ₀₂ i) (dP₀₂ i) (dR₀₂ i) (dU₀₂ i) =
        2 * ((dQ₁₁ i * dP₁₂ i - dQ₁₂ i * dP₁₁ i) - (dQ₀₁ i * dP₀₂ i - dQ₀₂ i * dP₀₁ i)) +
          ((dR₁₁ i * dU₁₂ i - dR₁₂ i * dU₁₁ i) - (dR₀₁ i * dU₀₂ i - dR₀₂ i * dU₀₁ i)) by
      simp only [msLocalSymplecticForm]; ring,
      hQP, hRU, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [KQ₁, KQ₂, KP₁, KP₂, KR₁, KR₂, msSpatialFlux]; ring
  refine ⟨hmain, fun hΔt ↦ ?_⟩
  rw [hmain]; simp_rw [msSpatialFluxWedge_eq_neg_msSpatialFlux, mul_neg, Finset.sum_neg_distrib]
  field_simp [hΔt]; ring

/-! ### 4. Spatial Flux Non-Triviality Counterexample and Global Conservation -/

private theorem isMSFDVariation_midpoint_pq_only
    (dP₀ dP₁ dQ₁ dF₀ dF₁ dG₁ dPs dQs dFs dGs : Fin 4 → ℝ)
    (hp_s : ∀ i ∈ interiorNodes 3, dPs i = dP₀ i - (1 / 2 : ℝ) * fwdDiff 1 dGs i)
    (hp_1 : ∀ i ∈ interiorNodes 3, dP₁ i = dP₀ i - fwdDiff 1 dGs i)
    (hq_s : ∀ i ∈ interiorNodes 3, dQs i = (1 / 2 : ℝ) * fwdDiff 1 dFs i)
    (hq_1 : ∀ i ∈ interiorNodes 3, dQ₁ i = fwdDiff 1 dFs i)
    (hf_s : ∀ i ∈ interiorNodes 3, fwdDiff 1 dPs i = dFs i)
    (hg_s : ∀ i ∈ interiorNodes 3, fwdDiff 1 dQs i = dGs i)
    (hf_1 : ∀ i ∈ interiorNodes 3, fwdDiff 1 dP₁ i = dF₁ i)
    (hg_1 : ∀ i ∈ interiorNodes 3, fwdDiff 1 dQ₁ i = dG₁ i) :
    IsMSFDVariation implicitMidpointTableau (fwdDiff 1) 1 0 0 0
      dP₀ 0 dF₀ 0 0 0 0 dP₁ dQ₁ dF₁ dG₁ 0 0 0
      (fun _ ↦ dPs) (fun _ ↦ dQs) (fun _ ↦ dFs) (fun _ ↦ dGs) 0 0 0 :=
  { dp_stage := fun m i hi ↦ by fin_cases m; simp [hp_s i hi]
    dp_step := fun i hi ↦ by simp [hp_1 i hi]
    dq_stage := fun m i hi ↦ by fin_cases m; simp [hq_s i hi]
    dq_step := fun i hi ↦ by simp [hq_1 i hi]
    df_stage := fun _ i hi ↦ hf_s i hi, dg_stage := fun _ i hi ↦ hg_s i hi
    df_step := hf_1, dg_step := hg_1
    du_stage := fun m _ _ ↦ by fin_cases m; simp
    du_step := fun _ _ ↦ by simp
    dr_stage := fun m _ _ ↦ by fin_cases m; simp [fwdDiff]
    dr_step := fun _ _ ↦ by simp [fwdDiff]
    do_stage := fun m _ _ ↦ by fin_cases m; simp [fwdDiff]
    do_step := fun _ _ ↦ by simp [fwdDiff] }

/-- **Non-triviality of the spatial difference flux in Theorem 4.3**: on the 3-interval grid
`M = 3` (`h = 1`, `δx = fwdDiff 1`) with the 1-stage symplectic implicit midpoint tableau
(`Δt = 1`), there exist a valid `IsMSFDStep` trajectory and two `IsMSFDVariation` tangent
variations satisfying homogeneous Dirichlet boundary conditions at `i = 0` and `i = 3` for which
`ω_{MS,1}^0 = 0` while `ω_{MS,1}^1 = 16 / 5 ≠ 0`. Hence at an individual spatial node `i`,
`\frac{1}{\Delta t}(\omega_{\mathrm{MS},i}^1 - \omega_{\mathrm{MS},i}^0) \ne 0` when the spatial
difference flux term is omitted. -/
theorem not_msfd_temporal_symplectic_alone :
    ∃ (dP₀₁ dQ₀₁ dF₀₁ dG₀₁ dU₀₁ dR₀₁ dO₀₁ dP₁₁ dQ₁₁ dF₁₁ dG₁₁ dU₁₁ dR₁₁ dO₁₁ : Fin 4 → ℝ)
      (dPstage₁ dQstage₁ dFstage₁ dGstage₁ dUstage₁ dRstage₁ dOstage₁ : Fin 1 → Fin 4 → ℝ)
      (dP₀₂ dQ₀₂ dF₀₂ dG₀₂ dU₀₂ dR₀₂ dO₀₂ dP₁₂ dQ₁₂ dF₁₂ dG₁₂ dU₁₂ dR₁₂ dO₁₂ : Fin 4 → ℝ)
      (dPstage₂ dQstage₂ dFstage₂ dGstage₂ dUstage₂ dRstage₂ dOstage₂ : Fin 1 → Fin 4 → ℝ),
      implicitMidpointTableau.IsSymplecticTableau ∧
      IsMSFDStep implicitMidpointTableau (fwdDiff (M := 3) 1) 1 0 0 0 0 0 0 0
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 ∧
      IsMSFDVariation implicitMidpointTableau (fwdDiff 1) 1 0 0 0
        dP₀₁ dQ₀₁ dF₀₁ dG₀₁ dU₀₁ dR₀₁ dO₀₁ dP₁₁ dQ₁₁ dF₁₁ dG₁₁ dU₁₁ dR₁₁ dO₁₁
        dPstage₁ dQstage₁ dFstage₁ dGstage₁ dUstage₁ dRstage₁ dOstage₁ ∧
      IsMSFDVariation implicitMidpointTableau (fwdDiff 1) 1 0 0 0
        dP₀₂ dQ₀₂ dF₀₂ dG₀₂ dU₀₂ dR₀₂ dO₀₂ dP₁₂ dQ₁₂ dF₁₂ dG₁₂ dU₁₂ dR₁₂ dO₁₂
        dPstage₂ dQstage₂ dFstage₂ dGstage₂ dUstage₂ dRstage₂ dOstage₂ ∧
      IsDirichletGrid dP₀₁ ∧ IsDirichletGrid dQ₀₁ ∧
      IsDirichletGrid dP₁₁ ∧ IsDirichletGrid dQ₁₁ ∧
      IsDirichletGrid dP₀₂ ∧ IsDirichletGrid dQ₀₂ ∧
      IsDirichletGrid dP₁₂ ∧ IsDirichletGrid dQ₁₂ ∧
      (1 / (1 : ℝ)) *
        (msLocalSymplecticForm (dQ₁₁ 1) (dP₁₁ 1) (dR₁₁ 1) (dU₁₁ 1)
            (dQ₁₂ 1) (dP₁₂ 1) (dR₁₂ 1) (dU₁₂ 1) -
          msLocalSymplecticForm (dQ₀₁ 1) (dP₀₁ 1) (dR₀₁ 1) (dU₀₁ 1)
            (dQ₀₂ 1) (dP₀₂ 1) (dR₀₂ 1) (dU₀₂ 1)) ≠ 0 := by
  let dP₀₁ : Fin 4 → ℝ := ![0, 1, 0, 0]; let dP₁₁ : Fin 4 → ℝ := ![0, 3 / 5, 0, 0]
  let dQ₁₁ : Fin 4 → ℝ := ![0, 4 / 5, 0, 0]; let dF₀₁ : Fin 4 → ℝ := ![0, -1, 0, 0]
  let dF₁₁ : Fin 4 → ℝ := ![0, -3 / 5, 0, 0]; let dG₁₁ : Fin 4 → ℝ := ![0, -4 / 5, 0, 0]
  let dPs₁ : Fin 4 → ℝ := ![0, 4 / 5, 0, 0]; let dQs₁ : Fin 4 → ℝ := ![0, 2 / 5, 0, 0]
  let dFs₁ : Fin 4 → ℝ := ![0, -4 / 5, 0, 0]; let dGs₁ : Fin 4 → ℝ := ![0, -2 / 5, 0, 0]
  let dP₀₂ : Fin 4 → ℝ := ![0, 0, 1, 0]; let dP₁₂ : Fin 4 → ℝ := ![0, 32 / 25, 3 / 5, 0]
  let dQ₁₂ : Fin 4 → ℝ := ![0, -24 / 25, 4 / 5, 0]; let dF₀₂ : Fin 4 → ℝ := ![0, 1, -1, 0]
  let dF₁₂ : Fin 4 → ℝ := ![0, -17 / 25, -3 / 5, 0]
  let dG₁₂ : Fin 4 → ℝ := ![0, 44 / 25, -4 / 5, 0]
  let dPs₂ : Fin 4 → ℝ := ![0, 16 / 25, 4 / 5, 0]
  let dQs₂ : Fin 4 → ℝ := ![0, -12 / 25, 2 / 5, 0]
  let dFs₂ : Fin 4 → ℝ := ![0, 4 / 25, -4 / 5, 0]
  let dGs₂ : Fin 4 → ℝ := ![0, 22 / 25, -2 / 5, 0]
  have hstep0 : IsMSFDStep implicitMidpointTableau (fwdDiff (M := 3) 1) 1 0 0 0 0 0 0 0
      0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 :=
    { p_stage := fun m _ _ ↦ by fin_cases m; simp [fwdDiff]
      p_step := fun _ _ ↦ by simp [fwdDiff]
      q_stage := fun m _ _ ↦ by fin_cases m; simp [fwdDiff]
      q_step := fun _ _ ↦ by simp [fwdDiff]
      f_stage := fun m _ _ ↦ by fin_cases m; simp [fwdDiff]
      g_stage := fun m _ _ ↦ by fin_cases m; simp [fwdDiff]
      f_step := fun _ _ ↦ by simp [fwdDiff]
      g_step := fun _ _ ↦ by simp [fwdDiff]
      u_stage := fun m _ _ ↦ by fin_cases m; simp
      u_step := fun _ _ ↦ by simp
      r_stage := fun m _ _ ↦ by fin_cases m; simp [fwdDiff]
      r_step := fun _ _ ↦ by simp [fwdDiff]
      o_stage := fun m _ _ ↦ by fin_cases m; simp [fwdDiff]
      o_step := fun _ _ ↦ by simp [fwdDiff] }
  have hvar1 := isMSFDVariation_midpoint_pq_only dP₀₁ dP₁₁ dQ₁₁ dF₀₁ dF₁₁ dG₁₁ dPs₁ dQs₁ dFs₁ dGs₁
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dP₀₁, dPs₁, dGs₁, fwdDiff])
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dP₀₁, dP₁₁, dGs₁, fwdDiff])
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dQs₁, dFs₁, fwdDiff])
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dQ₁₁, dFs₁, fwdDiff])
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dPs₁, dFs₁, fwdDiff])
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dQs₁, dGs₁, fwdDiff])
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dP₁₁, dF₁₁, fwdDiff])
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dQ₁₁, dG₁₁, fwdDiff])
  have hvar2 := isMSFDVariation_midpoint_pq_only dP₀₂ dP₁₂ dQ₁₂ dF₀₂ dF₁₂ dG₁₂ dPs₂ dQs₂ dFs₂ dGs₂
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dP₀₂, dPs₂, dGs₂, fwdDiff])
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dP₀₂, dP₁₂, dGs₂, fwdDiff])
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dQs₂, dFs₂, fwdDiff])
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dQ₁₂, dFs₂, fwdDiff])
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dPs₂, dFs₂, fwdDiff])
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dQs₂, dGs₂, fwdDiff])
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dP₁₂, dF₁₂, fwdDiff])
    (fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [dQ₁₂, dG₁₂, fwdDiff])
  refine ⟨dP₀₁, 0, dF₀₁, 0, 0, 0, 0, dP₁₁, dQ₁₁, dF₁₁, dG₁₁, 0, 0, 0,
    (fun _ ↦ dPs₁), (fun _ ↦ dQs₁), (fun _ ↦ dFs₁), (fun _ ↦ dGs₁), 0, 0, 0,
    dP₀₂, 0, dF₀₂, 0, 0, 0, 0, dP₁₂, dQ₁₂, dF₁₂, dG₁₂, 0, 0, 0,
    (fun _ ↦ dPs₂), (fun _ ↦ dQs₂), (fun _ ↦ dFs₂), (fun _ ↦ dGs₂), 0, 0, 0,
    implicitMidpointTableau_isSymplecticTableau, hstep0, hvar1, hvar2,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  norm_num [msLocalSymplecticForm, dP₀₁, dP₁₁, dQ₁₁, dP₀₂, dP₁₂, dQ₁₂]

/-- **Global Discrete Symplectic Conservation Law for `MSFD`**: when Theorem 4.3 is summed
over all interior spatial nodes `i = 1, \dots, M - 1` with a skew-adjoint spatial difference
operator `δx` (`IsSkewAdjointInterior δx`) and homogeneous Dirichlet boundary conditions on the
stage variations, the spatial difference flux sum vanishes identically, so the globally summed
symplectic 2-form `\sum_{i=1}^{M-1} \omega_{\mathrm{MS},i}` is conserved across the step. -/
theorem msfd_global_symplectic_conservation {s M : ℕ}
    (T : ButcherTableau s) (hT : T.IsSymplecticTableau)
    (δx : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ)) (hδx : IsSkewAdjointInterior δx) (Δt : ℝ)
    (Pstage Qstage Ustage : Fin s → Fin (M + 1) → ℝ)
    (dP₀₁ dQ₀₁ dF₀₁ dG₀₁ dU₀₁ dR₀₁ dO₀₁ dP₁₁ dQ₁₁ dF₁₁ dG₁₁ dU₁₁ dR₁₁ dO₁₁ : Fin (M + 1) → ℝ)
    (dPstage₁ dQstage₁ dFstage₁ dGstage₁ dUstage₁ dRstage₁ dOstage₁ : Fin s → Fin (M + 1) → ℝ)
    (dP₀₂ dQ₀₂ dF₀₂ dG₀₂ dU₀₂ dR₀₂ dO₀₂ dP₁₂ dQ₁₂ dF₁₂ dG₁₂ dU₁₂ dR₁₂ dO₁₂ : Fin (M + 1) → ℝ)
    (dPstage₂ dQstage₂ dFstage₂ dGstage₂ dUstage₂ dRstage₂ dOstage₂ : Fin s → Fin (M + 1) → ℝ)
    (hvar₁ : IsMSFDVariation T δx Δt Pstage Qstage Ustage
      dP₀₁ dQ₀₁ dF₀₁ dG₀₁ dU₀₁ dR₀₁ dO₀₁ dP₁₁ dQ₁₁ dF₁₁ dG₁₁ dU₁₁ dR₁₁ dO₁₁
      dPstage₁ dQstage₁ dFstage₁ dGstage₁ dUstage₁ dRstage₁ dOstage₁)
    (hvar₂ : IsMSFDVariation T δx Δt Pstage Qstage Ustage
      dP₀₂ dQ₀₂ dF₀₂ dG₀₂ dU₀₂ dR₀₂ dO₀₂ dP₁₂ dQ₁₂ dF₁₂ dG₁₂ dU₁₂ dR₁₂ dO₁₂
      dPstage₂ dQstage₂ dFstage₂ dGstage₂ dUstage₂ dRstage₂ dOstage₂)
    (hbc₁ : ∀ m : Fin s, IsDirichletGrid (dPstage₁ m) ∧ IsDirichletGrid (dQstage₁ m) ∧
      IsDirichletGrid (dUstage₁ m) ∧ IsDirichletGrid (dFstage₁ m) ∧
      IsDirichletGrid (dGstage₁ m) ∧ IsDirichletGrid (dOstage₁ m))
    (hbc₂ : ∀ m : Fin s, IsDirichletGrid (dPstage₂ m) ∧ IsDirichletGrid (dQstage₂ m) ∧
      IsDirichletGrid (dUstage₂ m) ∧ IsDirichletGrid (dFstage₂ m) ∧
      IsDirichletGrid (dGstage₂ m) ∧ IsDirichletGrid (dOstage₂ m)) :
    ∑ i ∈ interiorNodes M,
        msLocalSymplecticForm (dQ₁₁ i) (dP₁₁ i) (dR₁₁ i) (dU₁₁ i)
          (dQ₁₂ i) (dP₁₂ i) (dR₁₂ i) (dU₁₂ i) =
      ∑ i ∈ interiorNodes M,
        msLocalSymplecticForm (dQ₀₁ i) (dP₀₁ i) (dR₀₁ i) (dU₀₁ i)
          (dQ₀₂ i) (dP₀₂ i) (dR₀₂ i) (dU₀₂ i) := by
  have hskew_pair : ∀ (F₁ F₂ P₁ P₂ : Fin (M + 1) → ℝ),
      IsDirichletGrid F₁ → IsDirichletGrid F₂ → IsDirichletGrid P₁ → IsDirichletGrid P₂ →
      (∀ i ∈ interiorNodes M, δx P₁ i = F₁ i) → (∀ i ∈ interiorNodes M, δx P₂ i = F₂ i) →
      ∑ i ∈ interiorNodes M, (δx F₁ i * P₂ i - δx F₂ i * P₁ i) = 0 := by
    intro F₁ F₂ P₁ P₂ hF₁d hF₂d hP₁d hP₂d hFP₁ hFP₂
    have hs1 := hδx F₁ P₂ hF₁d hP₂d
    have hs2 := hδx F₂ P₁ hF₂d hP₁d
    rw [Finset.sum_add_distrib] at hs1 hs2
    have hcross : ∑ i ∈ interiorNodes M, F₁ i * δx P₂ i =
        ∑ i ∈ interiorNodes M, F₂ i * δx P₁ i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hFP₁ i hi, hFP₂ i hi, mul_comm]
    rw [Finset.sum_sub_distrib]; linarith
  have hflux_zero : ∀ m : Fin s,
      ∑ i ∈ interiorNodes M,
        msSpatialFlux (δx (dFstage₁ m) i) (dPstage₁ m i) (δx (dGstage₁ m) i) (dQstage₁ m i)
          (δx (dOstage₁ m) i) (dUstage₁ m i) (δx (dFstage₂ m) i) (dPstage₂ m i)
          (δx (dGstage₂ m) i) (dQstage₂ m i) (δx (dOstage₂ m) i) (dUstage₂ m i) = 0 := by
    intro m
    obtain ⟨hP₁, hQ₁, hU₁, hF₁, hG₁, hO₁⟩ := hbc₁ m
    obtain ⟨hP₂, hQ₂, hU₂, hF₂, hG₂, hO₂⟩ := hbc₂ m
    have hFP := hskew_pair _ _ _ _ hF₁ hF₂ hP₁ hP₂ (hvar₁.df_stage m) (hvar₂.df_stage m)
    have hGQ := hskew_pair _ _ _ _ hG₁ hG₂ hQ₁ hQ₂ (hvar₁.dg_stage m) (hvar₂.dg_stage m)
    have hOU := hskew_pair _ _ _ _ hO₁ hO₂ hU₁ hU₂ (hvar₁.do_stage m) (hvar₂.do_stage m)
    simp only [msSpatialFlux, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      at hFP hGQ hOU ⊢
    linarith
  have hsub :
      (∑ i ∈ interiorNodes M,
        msLocalSymplecticForm (dQ₁₁ i) (dP₁₁ i) (dR₁₁ i) (dU₁₁ i)
          (dQ₁₂ i) (dP₁₂ i) (dR₁₂ i) (dU₁₂ i)) -
      (∑ i ∈ interiorNodes M,
        msLocalSymplecticForm (dQ₀₁ i) (dP₀₁ i) (dR₀₁ i) (dU₀₁ i)
          (dQ₀₂ i) (dP₀₂ i) (dR₀₂ i) (dU₀₂ i)) = 0 := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i hi ↦
        (msfd_local_multi_symplectic_conservation T hT δx Δt Pstage Qstage Ustage
          dP₀₁ dQ₀₁ dF₀₁ dG₀₁ dU₀₁ dR₀₁ dO₀₁ dP₁₁ dQ₁₁ dF₁₁ dG₁₁ dU₁₁ dR₁₁ dO₁₁
          dPstage₁ dQstage₁ dFstage₁ dGstage₁ dUstage₁ dRstage₁ dOstage₁
          dP₀₂ dQ₀₂ dF₀₂ dG₀₂ dU₀₂ dR₀₂ dO₀₂ dP₁₂ dQ₁₂ dF₁₂ dG₁₂ dU₁₂ dR₁₂ dO₁₂
          dPstage₂ dQstage₂ dFstage₂ dGstage₂ dUstage₂ dRstage₂ dOstage₂ hvar₁ hvar₂ hi).1,
      ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hflux_zero]; simp
  linarith

/-- Concrete instantiation of `msfd_global_symplectic_conservation` for the first-order central
spatial difference operator `centralDiff1 h`. -/
theorem centralDiff1_msfd_global_symplectic_conservation {s M : ℕ}
    (T : ButcherTableau s) (hT : T.IsSymplecticTableau) (h Δt : ℝ)
    (Pstage Qstage Ustage : Fin s → Fin (M + 1) → ℝ)
    (dP₀₁ dQ₀₁ dF₀₁ dG₀₁ dU₀₁ dR₀₁ dO₀₁ dP₁₁ dQ₁₁ dF₁₁ dG₁₁ dU₁₁ dR₁₁ dO₁₁ : Fin (M + 1) → ℝ)
    (dPstage₁ dQstage₁ dFstage₁ dGstage₁ dUstage₁ dRstage₁ dOstage₁ : Fin s → Fin (M + 1) → ℝ)
    (dP₀₂ dQ₀₂ dF₀₂ dG₀₂ dU₀₂ dR₀₂ dO₀₂ dP₁₂ dQ₁₂ dF₁₂ dG₁₂ dU₁₂ dR₁₂ dO₁₂ : Fin (M + 1) → ℝ)
    (dPstage₂ dQstage₂ dFstage₂ dGstage₂ dUstage₂ dRstage₂ dOstage₂ : Fin s → Fin (M + 1) → ℝ)
    (hvar₁ : IsMSFDVariation T (centralDiff1 h) Δt Pstage Qstage Ustage
      dP₀₁ dQ₀₁ dF₀₁ dG₀₁ dU₀₁ dR₀₁ dO₀₁ dP₁₁ dQ₁₁ dF₁₁ dG₁₁ dU₁₁ dR₁₁ dO₁₁
      dPstage₁ dQstage₁ dFstage₁ dGstage₁ dUstage₁ dRstage₁ dOstage₁)
    (hvar₂ : IsMSFDVariation T (centralDiff1 h) Δt Pstage Qstage Ustage
      dP₀₂ dQ₀₂ dF₀₂ dG₀₂ dU₀₂ dR₀₂ dO₀₂ dP₁₂ dQ₁₂ dF₁₂ dG₁₂ dU₁₂ dR₁₂ dO₁₂
      dPstage₂ dQstage₂ dFstage₂ dGstage₂ dUstage₂ dRstage₂ dOstage₂)
    (hbc₁ : ∀ m : Fin s, IsDirichletGrid (dPstage₁ m) ∧ IsDirichletGrid (dQstage₁ m) ∧
      IsDirichletGrid (dUstage₁ m) ∧ IsDirichletGrid (dFstage₁ m) ∧
      IsDirichletGrid (dGstage₁ m) ∧ IsDirichletGrid (dOstage₁ m))
    (hbc₂ : ∀ m : Fin s, IsDirichletGrid (dPstage₂ m) ∧ IsDirichletGrid (dQstage₂ m) ∧
      IsDirichletGrid (dUstage₂ m) ∧ IsDirichletGrid (dFstage₂ m) ∧
      IsDirichletGrid (dGstage₂ m) ∧ IsDirichletGrid (dOstage₂ m)) :
    ∑ i ∈ interiorNodes M,
        msLocalSymplecticForm (dQ₁₁ i) (dP₁₁ i) (dR₁₁ i) (dU₁₁ i)
          (dQ₁₂ i) (dP₁₂ i) (dR₁₂ i) (dU₁₂ i) =
      ∑ i ∈ interiorNodes M,
        msLocalSymplecticForm (dQ₀₁ i) (dP₀₁ i) (dR₀₁ i) (dU₀₁ i)
          (dQ₀₂ i) (dP₀₂ i) (dR₀₂ i) (dU₀₂ i) :=
  msfd_global_symplectic_conservation T hT (centralDiff1 h)
    (centralDiff1_isSkewAdjointInterior h) Δt Pstage Qstage Ustage
    dP₀₁ dQ₀₁ dF₀₁ dG₀₁ dU₀₁ dR₀₁ dO₀₁ dP₁₁ dQ₁₁ dF₁₁ dG₁₁ dU₁₁ dR₁₁ dO₁₁
    dPstage₁ dQstage₁ dFstage₁ dGstage₁ dUstage₁ dRstage₁ dOstage₁
    dP₀₂ dQ₀₂ dF₀₂ dG₀₂ dU₀₂ dR₀₂ dO₀₂ dP₁₂ dQ₁₂ dF₁₂ dG₁₂ dU₁₂ dR₁₂ dO₁₂
    dPstage₂ dQstage₂ dFstage₂ dGstage₂ dUstage₂ dRstage₂ dOstage₂ hvar₁ hvar₂ hbc₁ hbc₂

end

end

end Papers.arxiv_2305_05117
