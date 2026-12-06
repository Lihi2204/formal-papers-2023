module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Janus, Bogumil Ulanicki, and
   Kegong Diao, "Optimal Scheduling of Variable Speed Pumps using Mixed Integer Linear
   Programming - Towards an Automated Approach", arXiv:2309.04715 (v1),
   https://arxiv.org/abs/2309.04715v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.BigM.IndicatorEq
public import PaperLib.Optimization.BigM.MultipleChoice
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2309_04715.NetworkHydraulics

/-!
# Polyhedral Linearization of Variable-Speed Pump Characteristics

This module formalizes Section 2.2.3 (`Linearized pump characteristic`, Eqs. (24)–(30)) and
Appendix Section 5.2 (`Derivation of linearized pump characteristics`, Eqs. (36)–(37)) of Janus,
Ulanicki, and Diao (`arXiv:2309.04715v1`), constructing the five-vertex polyhedral approximation
of the quadratic Ulanicki variable-speed pump (VSP) head characteristic, its cross-product facet
normals and plane equations, its four triangular `(q, s)` domain half-space systems, and its
binary multiple-choice MILP formulation.

## Main declarations

- **Five-vertex VSP polyhedral geometry (Section 2.2.3, Fig. 3)**:
  `pumpInterceptFlow_strictMono`, `VSPGeometry`, `VSPGeometry.IsWellFormed`, `VSPGeometry.qMax`,
  `vspBoundaryVertex`, `vspNomVertex`, `vspBoundaryVertex_on_surface`, `vspNomVertex_on_surface`,
  `nextSeg`, `vspBoundaryProj`, `vspNomProj`.
- **Cross-product facet normals and plane equations (Appendix 5.2 & Eq. (29))**:
  `vspPlaneNormal`, `vspImplicitPlaneRhs`, `vspPlaneNormal_dot_sub_eq_zero_iff`,
  `vspPlaneNormal_third_pos`, `vspPlaneNormal_third_ne_zero`, `vspPlaneSpeedCoeff`,
  `vspPlaneFlowCoeff`, `vspPlaneInterceptCoeff`, `vspPlaneHead`,
  `implicit_plane_eq_iff_vspPlaneHead`, `vspPlaneHead_nom`, `vspPlaneHead_boundary_left`,
  `vspPlaneHead_boundary_right`, `vspPlaneHead_shared_edge`,
  `vspPlaneHead_le_singlePumpHead_sMax`, `vspPlaneHead_le_singlePumpHead_sMin`,
  `vspPlaneHead_eq_zero_on_intercept`, `singlePumpHead_le_vspPlaneHead_shutoff`.
- **Triangular `(q, s)` domains, trapezoid partition, and perspective homogenization (Eq. (30))**:
  `vspTriDomainMat`, `vspTriDomainOffset`, `vspTriDomainMat_mulVec_add_offset_le_zero_iff`,
  `mem_iUnion_vspTriDomain_iff`, `vspPlaneHead_eq_of_mem_inter`, `IsLiteralPrintedVSPDomain`,
  `origin_notMem_vspTriDomain`, `IsVSPSegmentBox`, `not_exists_literal_vsp_constraints`,
  `IsHomogenizedVSPDomain`, `IsVSPHeadBigM`, `IsLinearizedVSPStep`,
  `exists_isLinearizedVSPStep_iff`.
- **Intended-domain Ulanicki VSP benchmark**:
  `ulanickiVSPBenchmark`, `isWellFormed_ulanickiVSPBenchmark`,
  `ulanickiVSPBenchmark_plane_coeffs`, `ulanickiVSPBenchmark_witness`.

## Source correspondence

Corresponds to `milp_scheduling_manuscript.tex`
(`arXiv:2309.04715v1`):
- Section 2.2.3 (`Linearized pump characteristic`, lines 488–583), Fig. 3, and Eqs. (24)–(30).
- Appendix Section 5.2 (`Derivation of linearized pump characteristics`, lines 921–981,
  Eqs. (36)–(37)).

## Formalization Notes

1. **Implicit vs. explicit facet plane coefficients (Eq. (29) vs. Appendix 5.2)**: Appendix 5.2
   (line 980) writes `dd_{j,i} s_{j,i} + ee_{j,i} q_{j,i} + ff_{j,i} H_{j,i} = gg_{j,i}` with
   `(dd, ee, ff) = n_{A_i}` and `gg_{j,i} = n_{A_i} ⬝ p_n`, whereas Eq. (29) writes the
   solved-for-`H` residual. Because
   `0 < vspPlaneNormal g i 2` (`vspPlaneNormal_third_pos`), dividing by `n₂` gives
   `(-n₀ / n₂, -n₁ / n₂, (n ⬝ p_n) / n₂)` (`implicit_plane_eq_iff_vspPlaneHead`).
2. **Perspective homogenization of Eq. (30)**: Eq. (30)
   writes `[m_{qq}, m_{ss}, c] [qq_{j,i}, ss_{j,i}, 1]ᵀ ≤ 0` with constant `1`. Since `0 < s_{min}`,
   `(0, 0) ∉ Δ_i` (`origin_notMem_vspTriDomain`), making Eqs. (24)–(28) with literal Eq. (30)
   infeasible for all `(n, s, q)` (`not_exists_literal_vsp_constraints`). Replacing `1` by
   `AA_{j,i}(k)` (`IsHomogenizedVSPDomain`) restores exactness (`exists_isLinearizedVSPStep_iff`).
-/

public section

open Matrix

namespace Papers.arxiv_2309_04715

/-! ### 1. Five-Vertex Polyhedral VSP Geometry (Section 2.2.3, Fig. 3) -/

section Geometry

/-- When `A < 0` and `0 < C`, the pump intercept flow `s ↦ pumpInterceptFlow A B C s` is strictly
increasing on `ℝ`. -/
theorem pumpInterceptFlow_strictMono {A B C : ℝ} (hA : A < 0) (hC : 0 < C) :
    StrictMono (pumpInterceptFlow A B C) := by
  intro s₁ s₂ hlt
  have h1 : 0 < pumpInterceptFlow A B C 1 := pumpInterceptFlow_pos hA hC zero_lt_one
  have heq₁ : pumpInterceptFlow A B C s₁ = s₁ * pumpInterceptFlow A B C 1 := by
    simpa using pumpInterceptFlow_smul A B C s₁ 1
  have heq₂ : pumpInterceptFlow A B C s₂ = s₂ * pumpInterceptFlow A B C 1 := by
    simpa using pumpInterceptFlow_smul A B C s₂ 1
  rw [heq₁, heq₂]
  exact mul_lt_mul_of_pos_right hlt h1

/-- Geometric and hydraulic parameter record defining the five-vertex polyhedral variable-speed
pump approximation (Section 2.2.3, Fig. 3): quadratic curve
coefficients `(A, B, C)`, speed bounds `[sMin, sMax]`, and nominal point `(sNom, qNom)`. -/
@[ext]
structure VSPGeometry where
  /-- Quadratic flow-curvature coefficient `A` (`A < 0` for concave head-flow curves). -/
  A : ℝ
  /-- Bilinear flow-speed coefficient `B`. -/
  B : ℝ
  /-- Shutoff speed-squared head coefficient `C` (`0 < C`). -/
  C : ℝ
  /-- Minimum allowed relative pump speed `s_{min}`. -/
  sMin : ℝ
  /-- Maximum allowed relative pump speed `s_{max}`. -/
  sMax : ℝ
  /-- Nominal relative pump speed `s_n`. -/
  sNom : ℝ
  /-- Nominal (maximum-efficiency) pump flow `q_n` at speed `s_n`. -/
  qNom : ℝ

namespace VSPGeometry

/-- Physical well-formedness predicate for a five-vertex VSP polyhedral approximation: concave
flow curvature `A < 0`, positive shutoff coefficient `0 < C`, ordered positive speeds
`0 < sMin < sNom < sMax`, interior nominal flow `0 < qNom < pumpInterceptFlow A B C sNom`, and
ordered intercept flows `pumpInterceptFlow A B C sMin < pumpInterceptFlow A B C sMax`. -/
@[expose] def IsWellFormed (g : VSPGeometry) : Prop :=
  g.A < 0 ∧ 0 < g.C ∧ 0 < g.sMin ∧ g.sMin < g.sNom ∧ g.sNom < g.sMax ∧
    0 < g.qNom ∧ g.qNom < pumpInterceptFlow g.A g.B g.C g.sNom ∧
    pumpInterceptFlow g.A g.B g.C g.sMin < pumpInterceptFlow g.A g.B g.C g.sMax

lemma isWellFormed_def (g : VSPGeometry) :
    g.IsWellFormed = (g.A < 0 ∧ 0 < g.C ∧ 0 < g.sMin ∧ g.sMin < g.sNom ∧ g.sNom < g.sMax ∧
      0 < g.qNom ∧ g.qNom < pumpInterceptFlow g.A g.B g.C g.sNom ∧
      pumpInterceptFlow g.A g.B g.C g.sMin < pumpInterceptFlow g.A g.B g.C g.sMax) := rfl

@[simp, grind =] lemma isWellFormed_iff {g : VSPGeometry} :
    g.IsWellFormed ↔ g.A < 0 ∧ 0 < g.C ∧ 0 < g.sMin ∧ g.sMin < g.sNom ∧ g.sNom < g.sMax ∧
      0 < g.qNom ∧ g.qNom < pumpInterceptFlow g.A g.B g.C g.sNom ∧
      pumpInterceptFlow g.A g.B g.C g.sMin < pumpInterceptFlow g.A g.B g.C g.sMax := Iff.rfl

/-- Because `pumpInterceptFlow g.A g.B g.C` is strictly increasing when `g.A < 0` and `0 < g.C`,
the intercept-flow ordering `q_{int}(sMin) < q_{int}(sMax)` is automatic from the first seven
conditions of `VSPGeometry.IsWellFormed`. -/
theorem isWellFormed_iff_reduced {g : VSPGeometry} :
    g.IsWellFormed ↔ g.A < 0 ∧ 0 < g.C ∧ 0 < g.sMin ∧ g.sMin < g.sNom ∧ g.sNom < g.sMax ∧
      0 < g.qNom ∧ g.qNom < pumpInterceptFlow g.A g.B g.C g.sNom := by
  rw [isWellFormed_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7,
      pumpInterceptFlow_strictMono h1 h2 (h4.trans h5)⟩⟩

section Accessors
variable {g : VSPGeometry}

theorem IsWellFormed.a_neg (hg : g.IsWellFormed) : g.A < 0 := hg.1
theorem IsWellFormed.c_pos (hg : g.IsWellFormed) : 0 < g.C := hg.2.1
theorem IsWellFormed.sMin_pos (hg : g.IsWellFormed) : 0 < g.sMin := hg.2.2.1
theorem IsWellFormed.sMin_lt_sNom (hg : g.IsWellFormed) : g.sMin < g.sNom := hg.2.2.2.1
theorem IsWellFormed.sNom_lt_sMax (hg : g.IsWellFormed) : g.sNom < g.sMax := hg.2.2.2.2.1
theorem IsWellFormed.sMin_lt_sMax (hg : g.IsWellFormed) : g.sMin < g.sMax :=
  hg.sMin_lt_sNom.trans hg.sNom_lt_sMax
theorem IsWellFormed.sNom_pos (hg : g.IsWellFormed) : 0 < g.sNom :=
  hg.sMin_pos.trans hg.sMin_lt_sNom
theorem IsWellFormed.sMax_pos (hg : g.IsWellFormed) : 0 < g.sMax :=
  hg.sMin_pos.trans hg.sMin_lt_sMax
theorem IsWellFormed.qNom_pos (hg : g.IsWellFormed) : 0 < g.qNom := hg.2.2.2.2.2.1
theorem IsWellFormed.qNom_lt_intercept_sNom (hg : g.IsWellFormed) :
    g.qNom < pumpInterceptFlow g.A g.B g.C g.sNom := hg.2.2.2.2.2.2.1
theorem IsWellFormed.intercept_sMin_lt_sMax (hg : g.IsWellFormed) :
    pumpInterceptFlow g.A g.B g.C g.sMin < pumpInterceptFlow g.A g.B g.C g.sMax := hg.2.2.2.2.2.2.2

end Accessors

/-- Maximum pump flow bound `q_{j,max} = q_{int}^{s_{max}}` at maximum relative speed `g.sMax`
(Section 2.2.3, line 555). -/
@[expose] noncomputable def qMax (g : VSPGeometry) : ℝ := pumpInterceptFlow g.A g.B g.C g.sMax
lemma qMax_def (g : VSPGeometry) : g.qMax = pumpInterceptFlow g.A g.B g.C g.sMax := rfl
@[simp, grind =] lemma qMax_apply (g : VSPGeometry) :
    g.qMax = pumpInterceptFlow g.A g.B g.C g.sMax := rfl

/-- For any well-formed VSP geometry `g`, `0 < g.qMax`. -/
theorem IsWellFormed.qMax_pos {g : VSPGeometry} (hg : g.IsWellFormed) : 0 < g.qMax :=
  pumpInterceptFlow_pos hg.a_neg hg.c_pos hg.sMax_pos

end VSPGeometry

/-- The four boundary vertices `p₁, p₂, p₃, p₄` of the VSP polyhedron in `(s, q, H)`-space
(`Fin 3 → ℝ`, indexed by `i : Fin 4`, Section 2.2.3 line 492):
- `i = 0` (`p₁`): `![sMin, 0, H(0, sMin)]`
- `i = 1` (`p₂`): `![sMax, 0, H(0, sMax)]`
- `i = 2` (`p₃`): `![sMax, q_{int}(sMax), 0]`
- `i = 3` (`p₄`): `![sMin, q_{int}(sMin), 0]`. -/
@[expose] noncomputable def vspBoundaryVertex (g : VSPGeometry) : Fin 4 → Fin 3 → ℝ
  | 0 => ![g.sMin, 0, singlePumpHead g.A g.B g.C 0 g.sMin]
  | 1 => ![g.sMax, 0, singlePumpHead g.A g.B g.C 0 g.sMax]
  | 2 => ![g.sMax, pumpInterceptFlow g.A g.B g.C g.sMax, 0]
  | 3 => ![g.sMin, pumpInterceptFlow g.A g.B g.C g.sMin, 0]

lemma vspBoundaryVertex_def (g : VSPGeometry) (i : Fin 4) :
    vspBoundaryVertex g i = match i with
      | 0 => ![g.sMin, 0, singlePumpHead g.A g.B g.C 0 g.sMin]
      | 1 => ![g.sMax, 0, singlePumpHead g.A g.B g.C 0 g.sMax]
      | 2 => ![g.sMax, pumpInterceptFlow g.A g.B g.C g.sMax, 0]
      | 3 => ![g.sMin, pumpInterceptFlow g.A g.B g.C g.sMin, 0] := rfl

@[simp, grind =] lemma vspBoundaryVertex_zero (g : VSPGeometry) :
    vspBoundaryVertex g 0 = ![g.sMin, 0, singlePumpHead g.A g.B g.C 0 g.sMin] := rfl
@[simp, grind =] lemma vspBoundaryVertex_one (g : VSPGeometry) :
    vspBoundaryVertex g 1 = ![g.sMax, 0, singlePumpHead g.A g.B g.C 0 g.sMax] := rfl
@[simp, grind =] lemma vspBoundaryVertex_two (g : VSPGeometry) :
    vspBoundaryVertex g 2 = ![g.sMax, pumpInterceptFlow g.A g.B g.C g.sMax, 0] := rfl
@[simp, grind =] lemma vspBoundaryVertex_three (g : VSPGeometry) :
    vspBoundaryVertex g 3 = ![g.sMin, pumpInterceptFlow g.A g.B g.C g.sMin, 0] := rfl

/-- The nominal operating vertex `p_n = ![sNom, qNom, H(qNom, sNom)]` in `(s, q, H)`-space
(Section 2.2.3, lines 492–493). -/
@[expose] def vspNomVertex (g : VSPGeometry) : Fin 3 → ℝ :=
  ![g.sNom, g.qNom, singlePumpHead g.A g.B g.C g.qNom g.sNom]

lemma vspNomVertex_def (g : VSPGeometry) :
    vspNomVertex g = ![g.sNom, g.qNom, singlePumpHead g.A g.B g.C g.qNom g.sNom] := rfl
@[simp, grind =] lemma vspNomVertex_zero (g : VSPGeometry) : vspNomVertex g 0 = g.sNom := rfl
@[simp, grind =] lemma vspNomVertex_one (g : VSPGeometry) : vspNomVertex g 1 = g.qNom := rfl
@[simp, grind =] lemma vspNomVertex_two (g : VSPGeometry) :
    vspNomVertex g 2 = singlePumpHead g.A g.B g.C g.qNom g.sNom := rfl

/-- Every boundary vertex `p_i = vspBoundaryVertex g i` (`i : Fin 4`) lies on the exact quadratic
pump characteristic surface `H = singlePumpHead g.A g.B g.C q s` when `g.A < 0` and `0 < g.C`. -/
theorem vspBoundaryVertex_on_surface {g : VSPGeometry} (hA : g.A < 0) (hC : 0 < g.C)
    (i : Fin 4) :
    vspBoundaryVertex g i 2 =
      singlePumpHead g.A g.B g.C (vspBoundaryVertex g i 1) (vspBoundaryVertex g i 0) := by
  fin_cases i
  · rfl
  · rfl
  · exact (singlePumpHead_pumpInterceptFlow hA hC g.sMax).symm
  · exact (singlePumpHead_pumpInterceptFlow hA hC g.sMin).symm

/-- The nominal vertex `p_n = vspNomVertex g` lies on the exact quadratic pump characteristic
surface `H = singlePumpHead g.A g.B g.C q s`. -/
theorem vspNomVertex_on_surface (g : VSPGeometry) :
    vspNomVertex g 2 = singlePumpHead g.A g.B g.C (vspNomVertex g 1) (vspNomVertex g 0) := rfl

/-- Cyclic successor `(i + 1) mod 4` on `Fin 4` indexing the second boundary vertex `p_{nextSeg i}`
of facet `A_{i+1}`. -/
@[expose] def nextSeg (i : Fin 4) : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
lemma nextSeg_def (i : Fin 4) : nextSeg i = ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ := rfl
@[simp, grind =] lemma nextSeg_zero : nextSeg 0 = 1 := rfl
@[simp, grind =] lemma nextSeg_one : nextSeg 1 = 2 := rfl
@[simp, grind =] lemma nextSeg_two : nextSeg 2 = 3 := rfl
@[simp, grind =] lemma nextSeg_three : nextSeg 3 = 0 := rfl

private lemma nextSeg_injective : Function.Injective nextSeg := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [nextSeg]

private lemma nextSeg_nextSeg_ne (i : Fin 4) : nextSeg (nextSeg i) ≠ i := by
  fin_cases i <;> decide

/-- Projection `p'_i = ![q_i, s_i]` of `vspBoundaryVertex g i` onto the 2D `(q, s)` operating plane
(Section 2.2.3, line 509 and Fig. 3 right). -/
@[expose] noncomputable def vspBoundaryProj (g : VSPGeometry) (i : Fin 4) : Fin 2 → ℝ :=
  ![vspBoundaryVertex g i 1, vspBoundaryVertex g i 0]

lemma vspBoundaryProj_def (g : VSPGeometry) (i : Fin 4) :
    vspBoundaryProj g i = ![vspBoundaryVertex g i 1, vspBoundaryVertex g i 0] := rfl
@[simp, grind =] lemma vspBoundaryProj_zero_coord (g : VSPGeometry) (i : Fin 4) :
    vspBoundaryProj g i 0 = vspBoundaryVertex g i 1 := rfl
@[simp, grind =] lemma vspBoundaryProj_one_coord (g : VSPGeometry) (i : Fin 4) :
    vspBoundaryProj g i 1 = vspBoundaryVertex g i 0 := rfl

/-- Projection `p'_n = ![qNom, sNom]` of `vspNomVertex g` onto the 2D `(q, s)` operating plane
(Section 2.2.3, line 509). -/
@[expose] def vspNomProj (g : VSPGeometry) : Fin 2 → ℝ := ![g.qNom, g.sNom]
lemma vspNomProj_def (g : VSPGeometry) : vspNomProj g = ![g.qNom, g.sNom] := rfl
@[simp, grind =] lemma vspNomProj_zero_coord (g : VSPGeometry) : vspNomProj g 0 = g.qNom := rfl
@[simp, grind =] lemma vspNomProj_one_coord (g : VSPGeometry) : vspNomProj g 1 = g.sNom := rfl

end Geometry

/-! ### 2. Cross-Product Plane Normals and Facet Plane Equations (Appendix 5.2 & Eq. (29)) -/

section PlaneDerivation

/-- Cross-product normal vector `n_{A_i} = (p_n - p_i) ⨯₃ (p_n - p_{nextSeg i})` to the `i`-th
triangular VSP facet in `(s, q, H)`-space (Appendix 5.2, Eq. (36), lines 972–975). -/
@[expose] noncomputable def vspPlaneNormal (g : VSPGeometry) (i : Fin 4) : Fin 3 → ℝ :=
  (vspNomVertex g - vspBoundaryVertex g i) ⨯₃ (vspNomVertex g - vspBoundaryVertex g (nextSeg i))

lemma vspPlaneNormal_def (g : VSPGeometry) (i : Fin 4) :
    vspPlaneNormal g i =
      (vspNomVertex g - vspBoundaryVertex g i) ⨯₃
        (vspNomVertex g - vspBoundaryVertex g (nextSeg i)) := rfl

lemma vspPlaneNormal_third (g : VSPGeometry) (i : Fin 4) :
    vspPlaneNormal g i 2 =
      (g.sNom - vspBoundaryVertex g i 0) * (g.qNom - vspBoundaryVertex g (nextSeg i) 1) -
        (g.qNom - vspBoundaryVertex g i 1) * (g.sNom - vspBoundaryVertex g (nextSeg i) 0) :=
  rfl

/-- Implicit plane right-hand side `gg_{j,i} = n_{A_i} ⬝ᵥ p_n` in Appendix 5.2 (line 980). -/
@[expose] noncomputable def vspImplicitPlaneRhs (g : VSPGeometry) (i : Fin 4) : ℝ :=
  vspPlaneNormal g i ⬝ᵥ vspNomVertex g
lemma vspImplicitPlaneRhs_def (g : VSPGeometry) (i : Fin 4) :
    vspImplicitPlaneRhs g i = vspPlaneNormal g i ⬝ᵥ vspNomVertex g := rfl
@[simp, grind =] lemma vspImplicitPlaneRhs_apply (g : VSPGeometry) (i : Fin 4) :
    vspImplicitPlaneRhs g i = vspPlaneNormal g i ⬝ᵥ vspNomVertex g := rfl

/-- **Orthogonality characterization of the implicit facet plane (Appendix 5.2, Eq. (37) and
line 980).** A point `![s, q, H]` satisfies `n_{A_i} ⬝ᵥ (![s, q, H] - p_n) = 0` if and only if
`n₀ * s + n₁ * q + n₂ * H = gg_i`. -/
theorem vspPlaneNormal_dot_sub_eq_zero_iff (g : VSPGeometry) (i : Fin 4) (s q H : ℝ) :
    vspPlaneNormal g i ⬝ᵥ (![s, q, H] - vspNomVertex g) = 0 ↔
      vspPlaneNormal g i 0 * s + vspPlaneNormal g i 1 * q + vspPlaneNormal g i 2 * H =
        vspImplicitPlaneRhs g i := by
  rw [dotProduct_sub, sub_eq_zero, vspImplicitPlaneRhs_apply]
  have hdot : vspPlaneNormal g i ⬝ᵥ ![s, q, H] =
      vspPlaneNormal g i 0 * s + vspPlaneNormal g i 1 * q + vspPlaneNormal g i 2 * H := by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  rw [hdot]

/-- Explicit signed-area formula for the third component `(vspPlaneNormal g i) 2` on each of the
four facets `i : Fin 4`. -/
theorem vspPlaneNormal_third_eq (g : VSPGeometry) (i : Fin 4) :
    vspPlaneNormal g i 2 = match i with
      | 0 => g.qNom * (g.sMax - g.sMin)
      | 1 => (g.sMax - g.sNom) * pumpInterceptFlow g.A g.B g.C g.sMax
      | 2 => (g.sMax - g.sMin) * (pumpInterceptFlow g.A g.B g.C g.sNom - g.qNom)
      | 3 => (g.sNom - g.sMin) * pumpInterceptFlow g.A g.B g.C g.sMin := by
  rw [vspPlaneNormal_third]
  fin_cases i
  · dsimp [vspBoundaryVertex, nextSeg]; ring
  · dsimp [vspBoundaryVertex, nextSeg]; ring
  · dsimp [vspBoundaryVertex, nextSeg]
    have hMax := pumpInterceptFlow_smul g.A g.B g.C g.sMax 1
    have hMin := pumpInterceptFlow_smul g.A g.B g.C g.sMin 1
    have hNom := pumpInterceptFlow_smul g.A g.B g.C g.sNom 1
    rw [mul_one] at hMax hMin hNom
    rw [hMax, hMin, hNom]; ring
  · dsimp [vspBoundaryVertex, nextSeg]; ring

/-- For every well-formed VSP geometry `g` and every facet `i : Fin 4`, the vertical normal
component `vspPlaneNormal g i 2` (twice the signed `(s, q)`-area of `Δ_i`) is strictly positive. -/
theorem vspPlaneNormal_third_pos {g : VSPGeometry} (hg : g.IsWellFormed) (i : Fin 4) :
    0 < vspPlaneNormal g i 2 := by
  rw [vspPlaneNormal_third_eq]
  fin_cases i
  · exact mul_pos hg.qNom_pos (sub_pos.mpr hg.sMin_lt_sMax)
  · exact mul_pos (sub_pos.mpr hg.sNom_lt_sMax)
      (pumpInterceptFlow_pos hg.a_neg hg.c_pos hg.sMax_pos)
  · exact mul_pos (sub_pos.mpr hg.sMin_lt_sMax) (sub_pos.mpr hg.qNom_lt_intercept_sNom)
  · exact mul_pos (sub_pos.mpr hg.sMin_lt_sNom)
      (pumpInterceptFlow_pos hg.a_neg hg.c_pos hg.sMin_pos)

/-- Nonvanishing of the vertical normal component `vspPlaneNormal g i 2 ≠ 0` across all four facets
`i : Fin 4` of a well-formed VSP geometry, guaranteeing that each plane is a graph over `(q, s)`. -/
theorem vspPlaneNormal_third_ne_zero {g : VSPGeometry} (hg : g.IsWellFormed) (i : Fin 4) :
    vspPlaneNormal g i 2 ≠ 0 :=
  (vspPlaneNormal_third_pos hg i).ne'

/-- Solved-for-`H` speed slope `dd'_{j,i} = -n₀ / n₂` in Section 2.2.3 Eq. (29). -/
@[expose] noncomputable def vspPlaneSpeedCoeff (g : VSPGeometry) (i : Fin 4) : ℝ :=
  -vspPlaneNormal g i 0 / vspPlaneNormal g i 2
lemma vspPlaneSpeedCoeff_def (g : VSPGeometry) (i : Fin 4) :
    vspPlaneSpeedCoeff g i = -vspPlaneNormal g i 0 / vspPlaneNormal g i 2 := rfl
@[simp, grind =] lemma vspPlaneSpeedCoeff_apply (g : VSPGeometry) (i : Fin 4) :
    vspPlaneSpeedCoeff g i = -vspPlaneNormal g i 0 / vspPlaneNormal g i 2 := rfl

/-- Solved-for-`H` flow slope `ee'_{j,i} = -n₁ / n₂` in Section 2.2.3 Eq. (29). -/
@[expose] noncomputable def vspPlaneFlowCoeff (g : VSPGeometry) (i : Fin 4) : ℝ :=
  -vspPlaneNormal g i 1 / vspPlaneNormal g i 2
lemma vspPlaneFlowCoeff_def (g : VSPGeometry) (i : Fin 4) :
    vspPlaneFlowCoeff g i = -vspPlaneNormal g i 1 / vspPlaneNormal g i 2 := rfl
@[simp, grind =] lemma vspPlaneFlowCoeff_apply (g : VSPGeometry) (i : Fin 4) :
    vspPlaneFlowCoeff g i = -vspPlaneNormal g i 1 / vspPlaneNormal g i 2 := rfl

/-- Solved-for-`H` affine intercept `ff'_{j,i} = (n ⬝ᵥ p_n) / n₂` in Section 2.2.3 Eq. (29). -/
@[expose] noncomputable def vspPlaneInterceptCoeff (g : VSPGeometry) (i : Fin 4) : ℝ :=
  (vspPlaneNormal g i ⬝ᵥ vspNomVertex g) / vspPlaneNormal g i 2
lemma vspPlaneInterceptCoeff_def (g : VSPGeometry) (i : Fin 4) :
    vspPlaneInterceptCoeff g i =
      (vspPlaneNormal g i ⬝ᵥ vspNomVertex g) / vspPlaneNormal g i 2 := rfl
@[simp, grind =] lemma vspPlaneInterceptCoeff_apply (g : VSPGeometry) (i : Fin 4) :
    vspPlaneInterceptCoeff g i =
      (vspPlaneNormal g i ⬝ᵥ vspNomVertex g) / vspPlaneNormal g i 2 := rfl

/-- Affine head-gain function `(s, q) ↦ dd'_i * s + ee'_i * q + ff'_i` of the `i`-th VSP facet. -/
@[expose] noncomputable def vspPlaneHead (g : VSPGeometry) (i : Fin 4) (s q : ℝ) : ℝ :=
  vspPlaneSpeedCoeff g i * s + vspPlaneFlowCoeff g i * q + vspPlaneInterceptCoeff g i
lemma vspPlaneHead_def (g : VSPGeometry) (i : Fin 4) (s q : ℝ) :
    vspPlaneHead g i s q =
      vspPlaneSpeedCoeff g i * s + vspPlaneFlowCoeff g i * q + vspPlaneInterceptCoeff g i := rfl
@[simp, grind =] lemma vspPlaneHead_apply (g : VSPGeometry) (i : Fin 4) (s q : ℝ) :
    vspPlaneHead g i s q =
      vspPlaneSpeedCoeff g i * s + vspPlaneFlowCoeff g i * q + vspPlaneInterceptCoeff g i := rfl

/-- **Equivalence between Appendix 5.2's implicit plane equation and Section 2.2.3 Eq. (29)'s
solved-for-`H` plane equation.** Under `g.IsWellFormed`, `n₀ s + n₁ q + n₂ H = gg_i` holds iff
`H = vspPlaneSpeedCoeff g i * s + vspPlaneFlowCoeff g i * q + vspPlaneInterceptCoeff g i`. -/
theorem implicit_plane_eq_iff_vspPlaneHead {g : VSPGeometry} (hg : g.IsWellFormed)
    (i : Fin 4) (s q H : ℝ) :
    vspPlaneNormal g i 0 * s + vspPlaneNormal g i 1 * q + vspPlaneNormal g i 2 * H =
        vspImplicitPlaneRhs g i ↔
      H = vspPlaneSpeedCoeff g i * s + vspPlaneFlowCoeff g i * q +
        vspPlaneInterceptCoeff g i := by
  have hn₂ : vspPlaneNormal g i 2 ≠ 0 := vspPlaneNormal_third_ne_zero hg i
  rw [vspImplicitPlaneRhs_apply, vspPlaneSpeedCoeff_apply, vspPlaneFlowCoeff_apply,
    vspPlaneInterceptCoeff_apply]
  refine ⟨fun h ↦ eq_of_sub_eq_zero (by field_simp [hn₂]; linarith), fun h ↦ ?_⟩
  subst h; field_simp [hn₂]; ring

/-- Orthogonality `n_{A_i} ⬝ᵥ (![s, q, H] - p_n) = 0` holds if and only if
`H = vspPlaneHead g i s q`. -/
theorem vspPlaneNormal_dot_sub_eq_zero_iff_vspPlaneHead {g : VSPGeometry} (hg : g.IsWellFormed)
    (i : Fin 4) (s q H : ℝ) :
    vspPlaneNormal g i ⬝ᵥ (![s, q, H] - vspNomVertex g) = 0 ↔ H = vspPlaneHead g i s q := by
  rw [vspPlaneNormal_dot_sub_eq_zero_iff, implicit_plane_eq_iff_vspPlaneHead hg,
    vspPlaneHead_apply]

/-- Affine linearity of `vspPlaneHead` along any line `(1 - t) • (s₀, q₀) + t • (s₁, q₁)`. -/
theorem vspPlaneHead_affine_comb (g : VSPGeometry) (i : Fin 4) (s₀ q₀ s₁ q₁ t : ℝ) :
    vspPlaneHead g i ((1 - t) * s₀ + t * s₁) ((1 - t) * q₀ + t * q₁) =
      (1 - t) * vspPlaneHead g i s₀ q₀ + t * vspPlaneHead g i s₁ q₁ := by
  simp only [vspPlaneHead_apply g]; ring

/-- **Exact vertex interpolation at the nominal point `p_n`.** Every facet plane `i : Fin 4` agrees
with `singlePumpHead g.A g.B g.C g.qNom g.sNom` at `(g.sNom, g.qNom)`. -/
theorem vspPlaneHead_nom {g : VSPGeometry} (hg : g.IsWellFormed) (i : Fin 4) :
    vspPlaneHead g i g.sNom g.qNom = singlePumpHead g.A g.B g.C g.qNom g.sNom := by
  symm; rw [← vspPlaneNormal_dot_sub_eq_zero_iff_vspPlaneHead hg]
  have hsub : ![g.sNom, g.qNom, singlePumpHead g.A g.B g.C g.qNom g.sNom] - vspNomVertex g = 0 :=
    sub_self _
  rw [hsub, dotProduct_zero]

/-- **Exact vertex interpolation at the first boundary vertex `p_i`.** Facet `i` agrees with
`singlePumpHead` at `(vspBoundaryVertex g i 0, vspBoundaryVertex g i 1)`. -/
theorem vspPlaneHead_boundary_left {g : VSPGeometry} (hg : g.IsWellFormed) (i : Fin 4) :
    vspPlaneHead g i (vspBoundaryVertex g i 0) (vspBoundaryVertex g i 1) =
      singlePumpHead g.A g.B g.C (vspBoundaryVertex g i 1) (vspBoundaryVertex g i 0) := by
  rw [← vspBoundaryVertex_on_surface hg.a_neg hg.c_pos i]
  symm; rw [← vspPlaneNormal_dot_sub_eq_zero_iff_vspPlaneHead hg]
  have heta : ![vspBoundaryVertex g i 0, vspBoundaryVertex g i 1, vspBoundaryVertex g i 2] =
      vspBoundaryVertex g i := by ext k; fin_cases k <;> rfl
  rw [heta, vspPlaneNormal_def, dotProduct_comm, ← neg_sub (vspNomVertex g),
    neg_dotProduct, dot_self_cross, neg_zero]

/-- **Exact vertex interpolation at the second boundary vertex `p_{nextSeg i}`.** Facet `i` agrees
with `singlePumpHead` at `(vspBoundaryVertex g (nextSeg i) 0, vspBoundaryVertex g (nextSeg i) 1)`.
-/
theorem vspPlaneHead_boundary_right {g : VSPGeometry} (hg : g.IsWellFormed) (i : Fin 4) :
    vspPlaneHead g i (vspBoundaryVertex g (nextSeg i) 0) (vspBoundaryVertex g (nextSeg i) 1) =
      singlePumpHead g.A g.B g.C
        (vspBoundaryVertex g (nextSeg i) 1) (vspBoundaryVertex g (nextSeg i) 0) := by
  rw [← vspBoundaryVertex_on_surface hg.a_neg hg.c_pos (nextSeg i)]
  symm; rw [← vspPlaneNormal_dot_sub_eq_zero_iff_vspPlaneHead hg]
  have heta :
      ![vspBoundaryVertex g (nextSeg i) 0, vspBoundaryVertex g (nextSeg i) 1,
        vspBoundaryVertex g (nextSeg i) 2] = vspBoundaryVertex g (nextSeg i) := by
    ext k; fin_cases k <;> rfl
  rw [heta, vspPlaneNormal_def, dotProduct_comm, ← neg_sub (vspNomVertex g),
    neg_dotProduct, dot_cross_self, neg_zero]

/-- **Shared interior-edge continuity.** Along the interior segment `segment ℝ p'_n p'_{nextSeg i}`
shared by facets `i` and `nextSeg i`, both facet planes evaluate to the exact same head. -/
theorem vspPlaneHead_shared_edge {g : VSPGeometry} (hg : g.IsWellFormed) (i : Fin 4)
    {qs : Fin 2 → ℝ}
    (hqs : qs ∈ segment ℝ (vspNomProj g) (vspBoundaryProj g (nextSeg i))) :
    vspPlaneHead g i (qs 1) (qs 0) = vspPlaneHead g (nextSeg i) (qs 1) (qs 0) := by
  rcases hqs with ⟨a, b, _, _, hab, rfl⟩
  have hb : b = 1 - a := by linarith
  subst hb
  have hqs0 : (a • vspNomProj g + (1 - a) • vspBoundaryProj g (nextSeg i)) 0 =
      (1 - (1 - a)) * g.qNom + (1 - a) * vspBoundaryVertex g (nextSeg i) 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vspNomProj_zero_coord,
      vspBoundaryProj_zero_coord]; ring
  have hqs1 : (a • vspNomProj g + (1 - a) • vspBoundaryProj g (nextSeg i)) 1 =
      (1 - (1 - a)) * g.sNom + (1 - a) * vspBoundaryVertex g (nextSeg i) 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vspNomProj_one_coord,
      vspBoundaryProj_one_coord]; ring
  rw [hqs0, hqs1, vspPlaneHead_affine_comb, vspPlaneHead_affine_comb,
    vspPlaneHead_nom hg i, vspPlaneHead_nom hg (nextSeg i),
    vspPlaneHead_boundary_right hg i, vspPlaneHead_boundary_left hg (nextSeg i)]

private lemma concave_secant_le_singlePumpHead {g : VSPGeometry} (hg : g.IsWellFormed)
    {s q : ℝ} (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ pumpInterceptFlow g.A g.B g.C s) :
    (1 - q / pumpInterceptFlow g.A g.B g.C s) * singlePumpHead g.A g.B g.C 0 s +
        (q / pumpInterceptFlow g.A g.B g.C s) *
          singlePumpHead g.A g.B g.C (pumpInterceptFlow g.A g.B g.C s) s ≤
      singlePumpHead g.A g.B g.C q s := by
  have hqI := pumpInterceptFlow_pos (B := g.B) hg.a_neg hg.c_pos hs
  have hq_eq : (1 - q / pumpInterceptFlow g.A g.B g.C s) * 0 +
      q / pumpInterceptFlow g.A g.B g.C s * pumpInterceptFlow g.A g.B g.C s = q := by
    field_simp [hqI.ne']; ring
  have hsec := (strictConcaveOn_singlePumpHead hg.a_neg g.B g.C s).concaveOn.2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (pumpInterceptFlow g.A g.B g.C s))
    (sub_nonneg.mpr ((div_le_one hqI).mpr hq1)) (div_nonneg hq0 hqI.le) (by ring)
  simpa only [smul_eq_mul, hq_eq] using hsec

/-- **Concave secant lower bound at maximum speed (`i = 1`, `[p'₂, p'₃]`).** For any flow
`q ∈ [0, g.qMax]` at `g.sMax`, `vspPlaneHead g 1 g.sMax q ≤ singlePumpHead g.A g.B g.C q g.sMax`. -/
theorem vspPlaneHead_le_singlePumpHead_sMax {g : VSPGeometry} (hg : g.IsWellFormed)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ g.qMax) :
    vspPlaneHead g 1 g.sMax q ≤ singlePumpHead g.A g.B g.C q g.sMax := by
  have hqMax_pos : 0 < pumpInterceptFlow g.A g.B g.C g.sMax := hg.qMax_pos
  let t : ℝ := q / pumpInterceptFlow g.A g.B g.C g.sMax
  have hq_eq : q = (1 - t) * 0 + t * pumpInterceptFlow g.A g.B g.C g.sMax := by
    dsimp [t]; field_simp [hqMax_pos.ne']; ring
  have hs_eq : g.sMax = (1 - t) * g.sMax + t * g.sMax := by ring
  have hL := vspPlaneHead_boundary_left hg 1; have hR := vspPlaneHead_boundary_right hg 1
  simp only [vspBoundaryVertex_one, nextSeg_one, vspBoundaryVertex_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hL hR
  calc vspPlaneHead g 1 g.sMax q
    _ = (1 - t) * singlePumpHead g.A g.B g.C 0 g.sMax +
          t * singlePumpHead g.A g.B g.C (pumpInterceptFlow g.A g.B g.C g.sMax) g.sMax := by
        (conv_lhs => rw [hs_eq, hq_eq]); rw [vspPlaneHead_affine_comb, hL, hR]
    _ ≤ singlePumpHead g.A g.B g.C q g.sMax :=
        concave_secant_le_singlePumpHead hg hg.sMax_pos hq0 hq1

/-- **Concave secant lower bound at minimum speed (`i = 3`, `[p'₄, p'₁]`).** For any flow
`q ∈ [0, pumpInterceptFlow g.A g.B g.C g.sMin]` at speed `g.sMin`, `vspPlaneHead g 3` underestimates
`singlePumpHead g.A g.B g.C q g.sMin`. -/
theorem vspPlaneHead_le_singlePumpHead_sMin {g : VSPGeometry} (hg : g.IsWellFormed)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ pumpInterceptFlow g.A g.B g.C g.sMin) :
    vspPlaneHead g 3 g.sMin q ≤ singlePumpHead g.A g.B g.C q g.sMin := by
  have hqMin_pos := pumpInterceptFlow_pos (B := g.B) hg.a_neg hg.c_pos hg.sMin_pos
  let t : ℝ := q / pumpInterceptFlow g.A g.B g.C g.sMin
  have hq_eq : q = (1 - (1 - t)) * pumpInterceptFlow g.A g.B g.C g.sMin + (1 - t) * 0 := by
    dsimp [t]; field_simp [hqMin_pos.ne']; ring
  have hs_eq : g.sMin = (1 - (1 - t)) * g.sMin + (1 - t) * g.sMin := by ring
  have hL := vspPlaneHead_boundary_left hg 3; have hR := vspPlaneHead_boundary_right hg 3
  simp only [vspBoundaryVertex_three, nextSeg_three, vspBoundaryVertex_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hL hR
  calc vspPlaneHead g 3 g.sMin q
    _ = (1 - t) * singlePumpHead g.A g.B g.C 0 g.sMin +
          t * singlePumpHead g.A g.B g.C (pumpInterceptFlow g.A g.B g.C g.sMin) g.sMin := by
        (conv_lhs => rw [hs_eq, hq_eq]); rw [vspPlaneHead_affine_comb, hL, hR]; ring
    _ ≤ singlePumpHead g.A g.B g.C q g.sMin :=
        concave_secant_le_singlePumpHead hg hg.sMin_pos hq0 hq1

/-- **Exact zero-head agreement along the intercept line (`i = 2`, `[p'₃, p'₄]`).** Along the
intercept line `q = pumpInterceptFlow g.A g.B g.C s`, both `vspPlaneHead g 2 s q` and
`singlePumpHead g.A g.B g.C q s` vanish identically. -/
theorem vspPlaneHead_eq_zero_on_intercept {g : VSPGeometry} (hg : g.IsWellFormed) (s : ℝ) :
    vspPlaneHead g 2 s (pumpInterceptFlow g.A g.B g.C s) = 0 ∧
      singlePumpHead g.A g.B g.C (pumpInterceptFlow g.A g.B g.C s) s = 0 := by
  refine ⟨?_, singlePumpHead_pumpInterceptFlow hg.a_neg hg.c_pos s⟩
  have hds : g.sMin - g.sMax ≠ 0 := sub_ne_zero.mpr hg.sMin_lt_sMax.ne
  let t : ℝ := (s - g.sMax) / (g.sMin - g.sMax)
  have hs_eq : s = (1 - t) * g.sMax + t * g.sMin := by dsimp [t]; field_simp [hds]; ring
  have hq_eq : pumpInterceptFlow g.A g.B g.C s =
      (1 - t) * pumpInterceptFlow g.A g.B g.C g.sMax +
        t * pumpInterceptFlow g.A g.B g.C g.sMin := by
    have h1 := pumpInterceptFlow_smul g.A g.B g.C s 1
    have h2 := pumpInterceptFlow_smul g.A g.B g.C g.sMax 1
    have h3 := pumpInterceptFlow_smul g.A g.B g.C g.sMin 1
    rw [mul_one] at h1 h2 h3; rw [h1, h2, h3, hs_eq]; ring
  have hL := vspPlaneHead_boundary_left hg 2; have hR := vspPlaneHead_boundary_right hg 2
  simp only [vspBoundaryVertex_two, nextSeg_two, vspBoundaryVertex_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, singlePumpHead_pumpInterceptFlow hg.a_neg hg.c_pos] at hL hR
  calc vspPlaneHead g 2 s (pumpInterceptFlow g.A g.B g.C s)
    _ = vspPlaneHead g 2 ((1 - t) * g.sMax + t * g.sMin)
          ((1 - t) * pumpInterceptFlow g.A g.B g.C g.sMax +
            t * pumpInterceptFlow g.A g.B g.C g.sMin) := by rw [hq_eq]; nth_rw 1 [hs_eq]
    _ = (1 - t) * vspPlaneHead g 2 g.sMax (pumpInterceptFlow g.A g.B g.C g.sMax) +
          t * vspPlaneHead g 2 g.sMin (pumpInterceptFlow g.A g.B g.C g.sMin) :=
        vspPlaneHead_affine_comb _ _ _ _ _ _ _
    _ = 0 := by rw [hL, hR]; ring

/-- **Convex secant upper bound at shutoff flow (`i = 0`, `[p'₁, p'₂]`).** Because shutoff head
`s ↦ singlePumpHead g.A g.B g.C 0 s = g.C * s ^ 2` is convex (`0 < g.C`), for every
`s ∈ [g.sMin, g.sMax]` at `q = 0`, `singlePumpHead g.A g.B g.C 0 s ≤ vspPlaneHead g 0 s 0`. -/
theorem singlePumpHead_le_vspPlaneHead_shutoff {g : VSPGeometry} (hg : g.IsWellFormed)
    {s : ℝ} (hs0 : g.sMin ≤ s) (hs1 : s ≤ g.sMax) :
    singlePumpHead g.A g.B g.C 0 s ≤ vspPlaneHead g 0 s 0 := by
  have hds : 0 < g.sMax - g.sMin := sub_pos.mpr hg.sMin_lt_sMax
  let t : ℝ := (s - g.sMin) / (g.sMax - g.sMin)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs0) hds.le
  have ht1 : t ≤ 1 := (div_le_one hds).mpr (by linarith)
  have hs_eq : s = (1 - t) * g.sMin + t * g.sMax := by dsimp [t]; field_simp [hds.ne']; ring
  have hq_eq : (0 : ℝ) = (1 - t) * 0 + t * 0 := by ring
  have hL := vspPlaneHead_boundary_left hg 0; have hR := vspPlaneHead_boundary_right hg 0
  simp only [vspBoundaryVertex_zero, nextSeg_zero, vspBoundaryVertex_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, singlePumpHead_zero_left] at hL hR
  have hlin : vspPlaneHead g 0 s 0 = (1 - t) * (g.C * g.sMin ^ 2) + t * (g.C * g.sMax ^ 2) := by
    (conv_lhs => rw [hs_eq, hq_eq]); rw [vspPlaneHead_affine_comb, hL, hR]
  rw [hlin, singlePumpHead_zero_left]
  have hdiff : (1 - t) * (g.C * g.sMin ^ 2) + t * (g.C * g.sMax ^ 2) - g.C * s ^ 2 =
      g.C * t * (1 - t) * (g.sMax - g.sMin) ^ 2 := by rw [hs_eq]; ring
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hg.c_pos.le ht0) (sub_nonneg.mpr ht1))
    (sq_nonneg (g.sMax - g.sMin))]

end PlaneDerivation

/-! ### 3. Triangular Domain Half-Spaces, Trapezoid Cover, and Perspective Homogenization -/

section TriangularDomains

/-- Concrete `3 × 2` linear coefficient matrix `[m_{qq}^{(r)}, m_{ss}^{(r)}]` for the three oriented
edges `p'_i → p'_{nextSeg i}`, `p'_{nextSeg i} → p'_n`, and `p'_n → p'_i` of the `i`-th triangular
operating domain `Δ_i` in `(q, s)`-space (Section 2.2.3, Eq. (30), lines 564–582). -/
@[expose]
noncomputable def vspTriDomainMat (g : VSPGeometry) (i : Fin 4) : Matrix (Fin 3) (Fin 2) ℝ :=
  let v₀ := vspNomProj g; let v₁ := vspBoundaryProj g i; let v₂ := vspBoundaryProj g (nextSeg i)
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => v₁ 1 - v₂ 1 | 0, 1 => v₂ 0 - v₁ 0
    | 1, 0 => v₂ 1 - v₀ 1 | 1, 1 => v₀ 0 - v₂ 0
    | 2, 0 => v₀ 1 - v₁ 1 | 2, 1 => v₁ 0 - v₀ 0

lemma vspTriDomainMat_def (g : VSPGeometry) (i : Fin 4) :
    vspTriDomainMat g i =
      let v₀ := vspNomProj g; let v₁ := vspBoundaryProj g i; let v₂ := vspBoundaryProj g (nextSeg i)
      Matrix.of fun r c ↦ match r, c with
        | 0, 0 => v₁ 1 - v₂ 1 | 0, 1 => v₂ 0 - v₁ 0
        | 1, 0 => v₂ 1 - v₀ 1 | 1, 1 => v₀ 0 - v₂ 0
        | 2, 0 => v₀ 1 - v₁ 1 | 2, 1 => v₁ 0 - v₀ 0 := rfl

/-- Constant offset vector `![c^{(1)}, c^{(2)}, c^{(3)}]` of the three oriented boundary lines of
triangle `Δ_i` in `(q, s)`-space (Section 2.2.3, Eq. (30), lines 564–582). -/
@[expose] noncomputable def vspTriDomainOffset (g : VSPGeometry) (i : Fin 4) : Fin 3 → ℝ :=
  let v₀ := vspNomProj g; let v₁ := vspBoundaryProj g i; let v₂ := vspBoundaryProj g (nextSeg i)
  ![v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1, v₂ 0 * v₀ 1 - v₀ 0 * v₂ 1, v₀ 0 * v₁ 1 - v₁ 0 * v₀ 1]

lemma vspTriDomainOffset_def (g : VSPGeometry) (i : Fin 4) :
    vspTriDomainOffset g i =
      let v₀ := vspNomProj g; let v₁ := vspBoundaryProj g i; let v₂ := vspBoundaryProj g (nextSeg i)
      ![v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1, v₂ 0 * v₀ 1 - v₀ 0 * v₂ 1, v₀ 0 * v₁ 1 - v₁ 0 * v₀ 1] := rfl

private lemma vspTriDomainRow_zero (g : VSPGeometry) (i : Fin 4) (qs : Fin 2 → ℝ) :
    (vspTriDomainMat g i *ᵥ qs) 0 + vspTriDomainOffset g i 0 =
      (vspBoundaryProj g i 1 - vspBoundaryProj g (nextSeg i) 1) * qs 0 +
        (vspBoundaryProj g (nextSeg i) 0 - vspBoundaryProj g i 0) * qs 1 +
        (vspBoundaryProj g i 0 * vspBoundaryProj g (nextSeg i) 1 -
          vspBoundaryProj g (nextSeg i) 0 * vspBoundaryProj g i 1) := by
  simp [vspTriDomainMat_def, vspTriDomainOffset_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma vspTriDomainRow_one (g : VSPGeometry) (i : Fin 4) (qs : Fin 2 → ℝ) :
    (vspTriDomainMat g i *ᵥ qs) 1 + vspTriDomainOffset g i 1 =
      (vspBoundaryProj g (nextSeg i) 1 - vspNomProj g 1) * qs 0 +
        (vspNomProj g 0 - vspBoundaryProj g (nextSeg i) 0) * qs 1 +
        (vspBoundaryProj g (nextSeg i) 0 * vspNomProj g 1 -
          vspNomProj g 0 * vspBoundaryProj g (nextSeg i) 1) := by
  simp [vspTriDomainMat_def, vspTriDomainOffset_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma vspTriDomainRow_two (g : VSPGeometry) (i : Fin 4) (qs : Fin 2 → ℝ) :
    (vspTriDomainMat g i *ᵥ qs) 2 + vspTriDomainOffset g i 2 =
      (vspNomProj g 1 - vspBoundaryProj g i 1) * qs 0 +
        (vspBoundaryProj g i 0 - vspNomProj g 0) * qs 1 +
        (vspNomProj g 0 * vspBoundaryProj g i 1 - vspBoundaryProj g i 0 * vspNomProj g 1) := by
  simp [vspTriDomainMat_def, vspTriDomainOffset_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma vspPlaneNormal_third_eq_proj_det (g : VSPGeometry) (i : Fin 4) :
    vspPlaneNormal g i 2 =
      vspNomProj g 0 * (vspBoundaryProj g (nextSeg i) 1 - vspBoundaryProj g i 1) +
        vspBoundaryProj g i 0 * (vspNomProj g 1 - vspBoundaryProj g (nextSeg i) 1) +
        vspBoundaryProj g (nextSeg i) 0 * (vspBoundaryProj g i 1 - vspNomProj g 1) := by
  rw [vspPlaneNormal_third]
  simp only [vspNomProj_zero_coord, vspNomProj_one_coord, vspBoundaryProj_zero_coord,
    vspBoundaryProj_one_coord]; ring

private lemma barycentric_of_vspTriDomain_le {g : VSPGeometry} (hg : g.IsWellFormed)
    {i : Fin 4} {qs : Fin 2 → ℝ}
    (hle : ∀ r : Fin 3, (vspTriDomainMat g i *ᵥ qs) r + vspTriDomainOffset g i r ≤ 0) :
    ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      qs = w₀ • vspNomProj g + w₁ • vspBoundaryProj g i + w₂ • vspBoundaryProj g (nextSeg i) := by
  let v₀ := vspNomProj g; let v₁ := vspBoundaryProj g i; let v₂ := vspBoundaryProj g (nextSeg i)
  let D := vspPlaneNormal g i 2
  have hD_pos : 0 < D := vspPlaneNormal_third_pos hg i
  have hD_eq : D = v₀ 0 * (v₂ 1 - v₁ 1) + v₁ 0 * (v₀ 1 - v₂ 1) + v₂ 0 * (v₁ 1 - v₀ 1) :=
    vspPlaneNormal_third_eq_proj_det g i
  let L : Fin 3 → ℝ := fun r ↦ (vspTriDomainMat g i *ᵥ qs) r + vspTriDomainOffset g i r
  let w₀ := -L 0 / D; let w₁ := -L 1 / D; let w₂ := -L 2 / D
  have hL0 : L 0 = (v₁ 1 - v₂ 1) * qs 0 + (v₂ 0 - v₁ 0) * qs 1 +
      (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) := vspTriDomainRow_zero g i qs
  have hL1 : L 1 = (v₂ 1 - v₀ 1) * qs 0 + (v₀ 0 - v₂ 0) * qs 1 +
      (v₂ 0 * v₀ 1 - v₀ 0 * v₂ 1) := vspTriDomainRow_one g i qs
  have hL2 : L 2 = (v₀ 1 - v₁ 1) * qs 0 + (v₁ 0 - v₀ 0) * qs 1 +
      (v₀ 0 * v₁ 1 - v₁ 0 * v₀ 1) := vspTriDomainRow_two g i qs
  refine ⟨w₀, w₁, w₂, div_nonneg (neg_nonneg.mpr (hle 0)) hD_pos.le,
    div_nonneg (neg_nonneg.mpr (hle 1)) hD_pos.le,
    div_nonneg (neg_nonneg.mpr (hle 2)) hD_pos.le, ?_, ?_⟩
  · dsimp only [w₀, w₁, w₂]; field_simp [hD_pos.ne']; rw [hL0, hL1, hL2, hD_eq]; ring
  · ext c; fin_cases c
    · change qs 0 = w₀ * v₀ 0 + w₁ * v₁ 0 + w₂ * v₂ 0
      dsimp only [w₀, w₁, w₂]; field_simp [hD_pos.ne']; rw [hL0, hL1, hL2, hD_eq]; ring
    · change qs 1 = w₀ * v₀ 1 + w₁ * v₁ 1 + w₂ * v₂ 1
      dsimp only [w₀, w₁, w₂]; field_simp [hD_pos.ne']; rw [hL0, hL1, hL2, hD_eq]; ring

/-- **Exact half-space characterization of the triangular VSP domain `Δ_i` (Eq. (30)).** For any
well-formed VSP geometry `g` and segment `i : Fin 4`, a 2D operating point `qs = ![q, s]` satisfies
all three linear inequalities `(vspTriDomainMat g i *ᵥ qs) r + vspTriDomainOffset g i r ≤ 0` if and
only if `qs ∈ convexHull ℝ {vspNomProj g, vspBoundaryProj g i, vspBoundaryProj g (nextSeg i)}`. -/
theorem vspTriDomainMat_mulVec_add_offset_le_zero_iff {g : VSPGeometry}
    (hg : g.IsWellFormed) (i : Fin 4) (qs : Fin 2 → ℝ) :
    (∀ r : Fin 3, (vspTriDomainMat g i *ᵥ qs) r + vspTriDomainOffset g i r ≤ 0) ↔
      qs ∈ convexHull ℝ {vspNomProj g, vspBoundaryProj g i, vspBoundaryProj g (nextSeg i)} := by
  let v₀ := vspNomProj g
  let v₁ := vspBoundaryProj g i
  let v₂ := vspBoundaryProj g (nextSeg i)
  have hD_pos : 0 < vspPlaneNormal g i 2 := vspPlaneNormal_third_pos hg i
  have hD_eq := vspPlaneNormal_third_eq_proj_det g i
  constructor
  · intro hle
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hqs⟩ := barycentric_of_vspTriDomain_le hg hle
    refine mem_convexHull_of_exists_fintype ![w₀, w₁, w₂] ![v₀, v₁, v₂]
      (fun r ↦ by fin_cases r <;> assumption)
      (by rw [Fin.sum_univ_three]; exact hsum)
      (fun r ↦ by fin_cases r <;> simp [v₀, v₁, v₂]) ?_
    rw [Fin.sum_univ_three]; exact hqs.symm
  · intro hmem
    have hpoly : {x : Fin 2 → ℝ | ∀ r : Fin 3,
        (vspTriDomainMat g i *ᵥ x) r + vspTriDomainOffset g i r ≤ 0} =
        (vspTriDomainMat g i).halfspacePolyhedron (-vspTriDomainOffset g i) := by
      ext x
      simp only [Set.mem_ofPred_eq, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.neg_apply]
      exact forall_congr' fun r ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hconv : Convex ℝ {x : Fin 2 → ℝ | ∀ r : Fin 3,
        (vspTriDomainMat g i *ᵥ x) r + vspTriDomainOffset g i r ≤ 0} := by
      rw [hpoly]
      exact (vspTriDomainMat g i).convex_halfspacePolyhedron (-vspTriDomainOffset g i)
    refine convexHull_min ?_ hconv hmem
    rintro x (rfl | rfl | rfl) r <;> fin_cases r <;>
      first
      | (change (vspTriDomainMat g i *ᵥ _) 0 + vspTriDomainOffset g i 0 ≤ 0;
         rw [vspTriDomainRow_zero]; linarith [hD_pos, hD_eq])
      | (change (vspTriDomainMat g i *ᵥ _) 1 + vspTriDomainOffset g i 1 ≤ 0;
         rw [vspTriDomainRow_one]; linarith [hD_pos, hD_eq])
      | (change (vspTriDomainMat g i *ᵥ _) 2 + vspTriDomainOffset g i 2 ≤ 0;
         rw [vspTriDomainRow_two]; linarith [hD_pos, hD_eq])

private noncomputable def trapResidual (g : VSPGeometry) (i : Fin 4) (qs : Fin 2 → ℝ) : ℝ :=
  match i with
  | 0 => -qs 0
  | 1 => qs 1 - g.sMax
  | 2 => qs 0 - qs 1 * pumpInterceptFlow g.A g.B g.C 1
  | 3 => g.sMin - qs 1

private lemma trapResidual_affine (g : VSPGeometry) (i : Fin 4) (x y : Fin 2 → ℝ) (a b : ℝ)
    (hab : a + b = 1) :
    trapResidual g i (a • x + b • y) = a * trapResidual g i x + b * trapResidual g i y := by
  have hb : b = 1 - a := by linarith
  subst hb; fin_cases i <;> (dsimp [trapResidual]; ring)

private lemma trapResidual_affine_three (g : VSPGeometry) (i : Fin 4) (x y z : Fin 2 → ℝ)
    (a b c : ℝ) (habc : a + b + c = 1) :
    trapResidual g i (a • x + b • y + c • z) =
      a * trapResidual g i x + b * trapResidual g i y + c * trapResidual g i z := by
  have hc : c = 1 - a - b := by linarith
  subst hc; fin_cases i <;> (dsimp [trapResidual]; ring)

private lemma trapResidual_nom_neg {g : VSPGeometry} (hg : g.IsWellFormed) (i : Fin 4) :
    trapResidual g i (vspNomProj g) < 0 := by
  fin_cases i
  · dsimp [trapResidual, vspNomProj]; linarith [hg.qNom_pos]
  · dsimp [trapResidual, vspNomProj]; linarith [hg.sNom_lt_sMax]
  · dsimp [trapResidual, vspNomProj]
    have hNom := pumpInterceptFlow_smul g.A g.B g.C g.sNom 1
    rw [mul_one] at hNom
    linarith [hg.qNom_lt_intercept_sNom]
  · dsimp [trapResidual, vspNomProj]; linarith [hg.sMin_lt_sNom]

private lemma trapResidual_boundary_self (g : VSPGeometry) (i : Fin 4) :
    trapResidual g i (vspBoundaryProj g i) = 0 ∧
      trapResidual g i (vspBoundaryProj g (nextSeg i)) = 0 := by
  have hMax_sm := pumpInterceptFlow_smul g.A g.B g.C g.sMax 1
  have hMin_sm := pumpInterceptFlow_smul g.A g.B g.C g.sMin 1
  rw [mul_one] at hMax_sm hMin_sm
  fin_cases i <;> dsimp [trapResidual, vspBoundaryProj, vspBoundaryVertex, nextSeg]
  · exact ⟨by ring, by ring⟩
  · exact ⟨by ring, by ring⟩
  · rw [hMax_sm, hMin_sm]; exact ⟨by ring, by ring⟩
  · exact ⟨by ring, by ring⟩

private lemma trapResidual_boundary_neg_of_ne {g : VSPGeometry} (hg : g.IsWellFormed)
    {i j : Fin 4} (hne₁ : j ≠ i) (hne₂ : j ≠ nextSeg i) :
    trapResidual g i (vspBoundaryProj g j) < 0 := by
  have hMax_pos : 0 < pumpInterceptFlow g.A g.B g.C g.sMax := hg.qMax_pos
  have hMin_pos : 0 < pumpInterceptFlow g.A g.B g.C g.sMin :=
    pumpInterceptFlow_pos hg.a_neg hg.c_pos hg.sMin_pos
  have hMax_sm := pumpInterceptFlow_smul g.A g.B g.C g.sMax 1
  have hMin_sm := pumpInterceptFlow_smul g.A g.B g.C g.sMin 1
  rw [mul_one] at hMax_sm hMin_sm
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hne₁
    | exact absurd rfl hne₂
    | (dsimp [trapResidual, vspBoundaryProj, vspBoundaryVertex];
       linarith [hg.sMin_lt_sMax, hMax_pos, hMin_pos, hMax_sm, hMin_sm])

private lemma trapResidual_boundary_nonpos {g : VSPGeometry} (hg : g.IsWellFormed)
    (i j : Fin 4) :
    trapResidual g i (vspBoundaryProj g j) ≤ 0 := by
  by_cases h1 : j = i
  · subst h1; exact (trapResidual_boundary_self g j).1.le
  · by_cases h2 : j = nextSeg i
    · subst h2; exact (trapResidual_boundary_self g i).2.le
    · exact (trapResidual_boundary_neg_of_ne hg h1 h2).le

private lemma mem_segment_boundary_of_trapResidual_eq_zero {g : VSPGeometry}
    (hg : g.IsWellFormed) (i : Fin 4) {y : Fin 2 → ℝ}
    (htrap : ∀ k : Fin 4, trapResidual g k y ≤ 0) (hi : trapResidual g i y = 0) :
    y ∈ segment ℝ (vspBoundaryProj g i) (vspBoundaryProj g (nextSeg i)) := by
  have h0 := htrap 0; have h1 := htrap 1; have h2 := htrap 2; have h3 := htrap 3
  dsimp [trapResidual] at h0 h1 h2 h3
  have hMax_sm := pumpInterceptFlow_smul g.A g.B g.C g.sMax 1
  have hMin_sm := pumpInterceptFlow_smul g.A g.B g.C g.sMin 1
  rw [mul_one] at hMax_sm hMin_sm
  have hds : 0 < g.sMax - g.sMin := sub_pos.mpr hg.sMin_lt_sMax
  fin_cases i <;> dsimp [trapResidual] at hi
  · let t : ℝ := (y 1 - g.sMin) / (g.sMax - g.sMin)
    refine ⟨1 - t, t, sub_nonneg.mpr ((div_le_one hds).mpr (by linarith)),
      div_nonneg (by linarith) hds.le, by ring, by ext c; fin_cases c <;>
        [ (dsimp [vspBoundaryProj, vspBoundaryVertex, nextSeg]; linarith);
          (dsimp [vspBoundaryProj, vspBoundaryVertex, nextSeg, t]; field_simp [hds.ne']; ring) ]⟩
  · have hy1 : y 1 = g.sMax := by linarith
    rw [hy1, ← hMax_sm] at h2
    have hqM : 0 < pumpInterceptFlow g.A g.B g.C g.sMax := hg.qMax_pos
    let t : ℝ := y 0 / pumpInterceptFlow g.A g.B g.C g.sMax
    refine ⟨1 - t, t, sub_nonneg.mpr ((div_le_one hqM).mpr (by linarith)),
      div_nonneg (by linarith) hqM.le, by ring, by ext c; fin_cases c <;>
        [ (dsimp [vspBoundaryProj, vspBoundaryVertex, nextSeg, t]; field_simp [hqM.ne']; ring);
          (dsimp [vspBoundaryProj, vspBoundaryVertex, nextSeg]; rw [hy1]; ring) ]⟩
  · have hy0 : y 0 = y 1 * pumpInterceptFlow g.A g.B g.C 1 := by linarith
    let t : ℝ := (g.sMax - y 1) / (g.sMax - g.sMin)
    refine ⟨1 - t, t, sub_nonneg.mpr ((div_le_one hds).mpr (by linarith)),
      div_nonneg (by linarith) hds.le, by ring, by ext c; fin_cases c <;>
        [ (dsimp [vspBoundaryProj, vspBoundaryVertex, nextSeg, t];
           rw [hMax_sm, hMin_sm, hy0]; field_simp [hds.ne']; ring);
          (dsimp [vspBoundaryProj, vspBoundaryVertex, nextSeg, t]; field_simp [hds.ne']; ring) ]⟩
  · have hy1 : y 1 = g.sMin := by linarith
    have hqm := pumpInterceptFlow_pos (B := g.B) hg.a_neg hg.c_pos hg.sMin_pos
    let t : ℝ := 1 - y 0 / pumpInterceptFlow g.A g.B g.C g.sMin
    refine ⟨1 - t, t, by dsimp [t]; linarith [div_nonneg (by linarith : 0 ≤ y 0) hqm.le],
      sub_nonneg.mpr ((div_le_one hqm).mpr (by rw [hy1, ← hMin_sm] at h2; linarith)),
      by ring, by ext c; fin_cases c <;>
        [ (dsimp [vspBoundaryProj, vspBoundaryVertex, nextSeg, t]; field_simp [hqm.ne']; ring);
          (dsimp [vspBoundaryProj, vspBoundaryVertex, nextSeg]; rw [hy1]; ring) ]⟩

/-- **Operating trapezoid partition theorem (`Fig. 3 right`).** Under `g.IsWellFormed`, the union of
the four triangular domains `Δ_i = convexHull ℝ {p'_n, p'_i, p'_{nextSeg i}}` (`i : Fin 4`) is
precisely the physical operating trapezoid
`{qs | g.sMin ≤ qs 1 ∧ qs 1 ≤ g.sMax ∧ 0 ≤ qs 0 ∧ qs 0 ≤ pumpInterceptFlow g.A g.B g.C (qs 1)}`. -/
theorem mem_iUnion_vspTriDomain_iff {g : VSPGeometry} (hg : g.IsWellFormed)
    (qs : Fin 2 → ℝ) :
    (qs ∈ ⋃ i : Fin 4,
      convexHull ℝ {vspNomProj g, vspBoundaryProj g i, vspBoundaryProj g (nextSeg i)}) ↔
      g.sMin ≤ qs 1 ∧ qs 1 ≤ g.sMax ∧ 0 ≤ qs 0 ∧
        qs 0 ≤ pumpInterceptFlow g.A g.B g.C (qs 1) := by
  have htrap_iff : ∀ x : Fin 2 → ℝ,
      (g.sMin ≤ x 1 ∧ x 1 ≤ g.sMax ∧ 0 ≤ x 0 ∧
        x 0 ≤ pumpInterceptFlow g.A g.B g.C (x 1)) ↔
      ∀ k : Fin 4, trapResidual g k x ≤ 0 := by
    intro x
    have hx_sm := pumpInterceptFlow_smul g.A g.B g.C (x 1) 1
    rw [mul_one] at hx_sm; rw [hx_sm]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ k ↦ by fin_cases k <;> dsimp [trapResidual] <;> linarith,
      fun hk ↦ ?_⟩
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3
    dsimp [trapResidual] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [htrap_iff]
  constructor
  · rw [Set.mem_iUnion]
    rintro ⟨i, hmem⟩ k
    have hconv : Convex ℝ {x : Fin 2 → ℝ | trapResidual g k x ≤ 0} := by
      intro x hx y hy a b ha hb hab
      change trapResidual g k (a • x + b • y) ≤ 0
      rw [trapResidual_affine g k x y a b hab]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
        (mul_nonpos_of_nonneg_of_nonpos hb hy)
    refine convexHull_min ?_ hconv hmem
    rintro x (rfl | rfl | rfl)
    · exact (trapResidual_nom_neg hg k).le
    · exact trapResidual_boundary_nonpos hg k i
    · exact trapResidual_boundary_nonpos hg k (nextSeg i)
  · intro htrap
    rw [Set.mem_iUnion]
    by_cases heq : qs = vspNomProj g
    · subst heq; exact ⟨0, subset_convexHull ℝ _ (Or.inl rfl)⟩
    · let r : Fin 4 → ℝ := fun k ↦
        (trapResidual g k qs - trapResidual g k (vspNomProj g)) /
          (-trapResidual g k (vspNomProj g))
      have hr_le_one : ∀ k : Fin 4, r k ≤ 1 := fun k ↦
        (div_le_one (neg_pos.mpr (trapResidual_nom_neg hg k))).mpr (by linarith [htrap k])
      obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
      have hri_pos : 0 < r i := by
        by_contra hle
        push Not at hle
        have hnum : ∀ k : Fin 4,
            trapResidual g k qs ≤ trapResidual g k (vspNomProj g) := fun k ↦ by
          have hpos : 0 < -trapResidual g k (vspNomProj g) :=
            neg_pos.mpr (trapResidual_nom_neg hg k)
          have hdiv : r k ≤ 0 := (hi_max k (Finset.mem_univ k)).trans hle
          have hm := mul_nonpos_of_nonpos_of_nonneg hdiv hpos.le
          dsimp [r] at hm
          rw [div_mul_cancel₀ _ hpos.ne'] at hm
          linarith
        have n0 := hnum 0; have n1 := hnum 1; have n2 := hnum 2; have n3 := hnum 3
        dsimp [trapResidual, vspNomProj] at n0 n1 n2 n3
        have hqs1 : qs 1 = g.sNom := by linarith
        rw [hqs1] at n2
        have hqs0 : qs 0 = g.qNom := by linarith
        exact heq (by ext c; fin_cases c <;> simp [hqs0, hqs1])
      let t : ℝ := r i
      let y : Fin 2 → ℝ := vspNomProj g + t⁻¹ • (qs - vspNomProj g)
      have hy_comb : y = (1 - t⁻¹) • vspNomProj g + t⁻¹ • qs := by
        ext c; simp only [y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hy_trap : ∀ k : Fin 4, trapResidual g k y ≤ 0 := fun k ↦ by
        rw [hy_comb, trapResidual_affine g k (vspNomProj g) qs (1 - t⁻¹) t⁻¹ (by ring)]
        have hk_le : r k ≤ t := hi_max k (Finset.mem_univ k)
        have hpos_k : 0 < -trapResidual g k (vspNomProj g) :=
          neg_pos.mpr (trapResidual_nom_neg hg k)
        have hdiff_k : trapResidual g k qs - trapResidual g k (vspNomProj g) ≤
            t * (-trapResidual g k (vspNomProj g)) := by
          have := (div_le_iff₀ hpos_k).mp hk_le; linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff_k (inv_pos.mpr hri_pos).le
        have hcancel : (r i)⁻¹ * (t * -trapResidual g k (vspNomProj g)) =
            -trapResidual g k (vspNomProj g) := inv_mul_cancel_left₀ hri_pos.ne' _
        linarith
      have hy_zero : trapResidual g i y = 0 := by
        rw [hy_comb, trapResidual_affine g i (vspNomProj g) qs (1 - t⁻¹) t⁻¹ (by ring)]
        have hpos_i : 0 < -trapResidual g i (vspNomProj g) :=
          neg_pos.mpr (trapResidual_nom_neg hg i)
        have ht_eq : trapResidual g i qs - trapResidual g i (vspNomProj g) =
            t * (-trapResidual g i (vspNomProj g)) := (div_mul_cancel₀ _ hpos_i.ne').symm
        have hcancel : t⁻¹ * (trapResidual g i qs - trapResidual g i (vspNomProj g)) =
            -trapResidual g i (vspNomProj g) := by
          rw [ht_eq, inv_mul_cancel_left₀ hri_pos.ne']
        linarith
      rcases mem_segment_boundary_of_trapResidual_eq_zero hg i hy_trap hy_zero with
        ⟨a, b, ha, hb, hab, hy_eq⟩
      refine ⟨i, mem_convexHull_of_exists_fintype ![1 - t, t * a, t * b]
        ![vspNomProj g, vspBoundaryProj g i, vspBoundaryProj g (nextSeg i)] ?_ ?_ ?_ ?_⟩
      · intro m; fin_cases m
        · exact sub_nonneg.mpr (hr_le_one i)
        · exact mul_nonneg hri_pos.le ha
        · exact mul_nonneg hri_pos.le hb
      · rw [Fin.sum_univ_three]; dsimp; linear_combination t * hab
      · intro m; fin_cases m <;> simp
      · ext c
        have hqs_y : (1 - t) * vspNomProj g c + t * y c = qs c := by
          simp only [y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hri_pos.ne', one_mul]; ring
        have hy_c : y c = a * vspBoundaryProj g i c + b * vspBoundaryProj g (nextSeg i) c := by
          rw [← hy_eq]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hy_c] at hqs_y
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination hqs_y

/-- Every point `qs` in any triangular VSP domain `Δ_i` lies in the box
`[0, g.qMax] × [g.sMin, g.sMax]`. -/
theorem vspTriDomain_subset_box {g : VSPGeometry} (hg : g.IsWellFormed) (i : Fin 4)
    {qs : Fin 2 → ℝ}
    (hqs : qs ∈ convexHull ℝ {vspNomProj g, vspBoundaryProj g i, vspBoundaryProj g (nextSeg i)}) :
    0 ≤ qs 0 ∧ qs 0 ≤ g.qMax ∧ g.sMin ≤ qs 1 ∧ qs 1 ≤ g.sMax := by
  have hmem : qs ∈ ⋃ j : Fin 4,
      convexHull ℝ {vspNomProj g, vspBoundaryProj g j, vspBoundaryProj g (nextSeg j)} :=
    Set.mem_iUnion.mpr ⟨i, hqs⟩
  obtain ⟨hs0, hs1, hq0, hq1⟩ := (mem_iUnion_vspTriDomain_iff hg qs).mp hmem
  have hqMax : pumpInterceptFlow g.A g.B g.C (qs 1) ≤ g.qMax :=
    (pumpInterceptFlow_strictMono hg.a_neg hg.c_pos).monotone hs1
  exact ⟨hq0, hq1.trans hqMax, hs0, hs1⟩

private lemma barycentric_mem_vspTriDomain {g : VSPGeometry} (hg : g.IsWellFormed)
    {i : Fin 4} {qs : Fin 2 → ℝ}
    (hqs : qs ∈ convexHull ℝ {vspNomProj g, vspBoundaryProj g i, vspBoundaryProj g (nextSeg i)}) :
    ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      qs = w₀ • vspNomProj g + w₁ • vspBoundaryProj g i + w₂ • vspBoundaryProj g (nextSeg i) ∧
      vspPlaneHead g i (qs 1) (qs 0) =
        w₀ * vspNomVertex g 2 + w₁ * vspBoundaryVertex g i 2 +
          w₂ * vspBoundaryVertex g (nextSeg i) 2 := by
  obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hqs_eq⟩ :=
    barycentric_of_vspTriDomain_le hg
      ((vspTriDomainMat_mulVec_add_offset_le_zero_iff hg i qs).mpr hqs)
  refine ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hqs_eq, ?_⟩
  have hH0 : vspPlaneHead g i (vspNomProj g 1) (vspNomProj g 0) = vspNomVertex g 2 :=
    vspPlaneHead_nom hg i
  have hH1 : vspPlaneHead g i (vspBoundaryProj g i 1) (vspBoundaryProj g i 0) =
      vspBoundaryVertex g i 2 := by
    rw [vspBoundaryProj_one_coord, vspBoundaryProj_zero_coord, vspPlaneHead_boundary_left hg i,
      vspBoundaryVertex_on_surface hg.a_neg hg.c_pos i]
  have hH2 : vspPlaneHead g i (vspBoundaryProj g (nextSeg i) 1) (vspBoundaryProj g (nextSeg i) 0) =
      vspBoundaryVertex g (nextSeg i) 2 := by
    rw [vspBoundaryProj_one_coord, vspBoundaryProj_zero_coord, vspPlaneHead_boundary_right hg i,
      vspBoundaryVertex_on_surface hg.a_neg hg.c_pos (nextSeg i)]
  have hc0 : qs 0 = w₀ * vspNomProj g 0 + w₁ * vspBoundaryProj g i 0 +
      w₂ * vspBoundaryProj g (nextSeg i) 0 := congr_fun hqs_eq 0
  have hc1 : qs 1 = w₀ * vspNomProj g 1 + w₁ * vspBoundaryProj g i 1 +
      w₂ * vspBoundaryProj g (nextSeg i) 1 := congr_fun hqs_eq 1
  rw [← hH0, ← hH1, ← hH2, hc0, hc1]
  simp only [vspPlaneHead_apply]
  linear_combination -vspPlaneInterceptCoeff g i * hw_sum

/-- **Global continuity across overlapping triangular domains.** If `qs` belongs to both `Δ_i` and
`Δ_j`, then `vspPlaneHead g i (qs 1) (qs 0) = vspPlaneHead g j (qs 1) (qs 0)`. -/
theorem vspPlaneHead_eq_of_mem_inter {g : VSPGeometry} (hg : g.IsWellFormed) {i j : Fin 4}
    {qs : Fin 2 → ℝ}
    (hi : qs ∈ convexHull ℝ {vspNomProj g, vspBoundaryProj g i, vspBoundaryProj g (nextSeg i)})
    (hj : qs ∈ convexHull ℝ {vspNomProj g, vspBoundaryProj g j, vspBoundaryProj g (nextSeg j)}) :
    vspPlaneHead g i (qs 1) (qs 0) = vspPlaneHead g j (qs 1) (qs 0) := by
  obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hqs_i, hH_i⟩ := barycentric_mem_vspTriDomain hg hi
  obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hu_sum, hqs_j, hH_j⟩ := barycentric_mem_vspTriDomain hg hj
  have hres_i : trapResidual g i qs = w₀ * trapResidual g i (vspNomProj g) := by
    rw [hqs_i, trapResidual_affine_three _ _ _ _ _ _ _ _ hw_sum,
      (trapResidual_boundary_self g i).1, (trapResidual_boundary_self g i).2]; ring
  have hres_j : trapResidual g j qs = u₀ * trapResidual g j (vspNomProj g) := by
    rw [hqs_j, trapResidual_affine_three _ _ _ _ _ _ _ _ hu_sum,
      (trapResidual_boundary_self g j).1, (trapResidual_boundary_self g j).2]; ring
  have hres_ij : trapResidual g i qs =
      u₀ * trapResidual g i (vspNomProj g) + u₁ * trapResidual g i (vspBoundaryProj g j) +
        u₂ * trapResidual g i (vspBoundaryProj g (nextSeg j)) := by
    rw [hqs_j, trapResidual_affine_three _ _ _ _ _ _ _ _ hu_sum]
  have hres_ji : trapResidual g j qs =
      w₀ * trapResidual g j (vspNomProj g) + w₁ * trapResidual g j (vspBoundaryProj g i) +
        w₂ * trapResidual g j (vspBoundaryProj g (nextSeg i)) := by
    rw [hqs_i, trapResidual_affine_three _ _ _ _ _ _ _ _ hw_sum]
  have hle_wu : w₀ ≤ u₀ := by
    have ht_neg := trapResidual_nom_neg hg j
    have ht1 := mul_nonpos_of_nonneg_of_nonpos hw₁ (trapResidual_boundary_nonpos hg j i)
    have ht2 := mul_nonpos_of_nonneg_of_nonpos hw₂ (trapResidual_boundary_nonpos hg j (nextSeg i))
    have hineq : u₀ * trapResidual g j (vspNomProj g) ≤
        w₀ * trapResidual g j (vspNomProj g) := by linarith
    nlinarith
  have hle_uw : u₀ ≤ w₀ := by
    have ht_neg := trapResidual_nom_neg hg i
    have ht1 := mul_nonpos_of_nonneg_of_nonpos hu₁ (trapResidual_boundary_nonpos hg i j)
    have ht2 := mul_nonpos_of_nonneg_of_nonpos hu₂ (trapResidual_boundary_nonpos hg i (nextSeg j))
    have hineq : w₀ * trapResidual g i (vspNomProj g) ≤
        u₀ * trapResidual g i (vspNomProj g) := by linarith
    nlinarith
  have hw₀_eq : u₀ = w₀ := le_antisymm hle_uw hle_wu
  rw [hw₀_eq] at hres_j hres_ij
  have hzero_w :
      w₁ * trapResidual g j (vspBoundaryProj g i) = 0 ∧
        w₂ * trapResidual g j (vspBoundaryProj g (nextSeg i)) = 0 := by
    have ht1 := mul_nonpos_of_nonneg_of_nonpos hw₁ (trapResidual_boundary_nonpos hg j i)
    have ht2 := mul_nonpos_of_nonneg_of_nonpos hw₂ (trapResidual_boundary_nonpos hg j (nextSeg i))
    exact ⟨by linarith, by linarith⟩
  have hzero_u :
      u₁ * trapResidual g i (vspBoundaryProj g j) = 0 ∧
        u₂ * trapResidual g i (vspBoundaryProj g (nextSeg j)) = 0 := by
    have ht1 := mul_nonpos_of_nonneg_of_nonpos hu₁ (trapResidual_boundary_nonpos hg i j)
    have ht2 := mul_nonpos_of_nonneg_of_nonpos hu₂ (trapResidual_boundary_nonpos hg i (nextSeg j))
    exact ⟨by linarith, by linarith⟩
  have zero_of_ne : ∀ {α : ℝ} {k m : Fin 4}, α * trapResidual g k (vspBoundaryProj g m) = 0 →
      m ≠ k → m ≠ nextSeg k → α = 0 := fun h0 h1 h2 ↦
    (mul_eq_zero.mp h0).resolve_right (trapResidual_boundary_neg_of_ne hg h1 h2).ne
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hnext_ij : j = nextSeg i
    · have hi_ne_nj : i ≠ nextSeg j := hnext_ij ▸ (nextSeg_nextSeg_ne i).symm
      have hnj_ne_ni : nextSeg j ≠ nextSeg i := fun h ↦ Ne.symm hij (nextSeg_injective h)
      have hw₁_zero := zero_of_ne hzero_w.1 hij hi_ne_nj
      have hu₂_zero := zero_of_ne hzero_u.2 (Ne.symm hi_ne_nj) hnj_ne_ni
      have hw₂_eq : u₁ = w₂ := by linarith [hw_sum, hu_sum, hw₀_eq, hw₁_zero, hu₂_zero]
      rw [hH_i, hH_j, hw₀_eq, hw₁_zero, hu₂_zero, hw₂_eq, hnext_ij]; ring
    · by_cases hnext_ji : i = nextSeg j
      · have hj_ne_ni : j ≠ nextSeg i := hnext_ji ▸ (nextSeg_nextSeg_ne j).symm
        have hni_ne_nj : nextSeg i ≠ nextSeg j := fun h ↦ hij (nextSeg_injective h)
        have hw₂_zero := zero_of_ne hzero_w.2 (Ne.symm hj_ne_ni) hni_ne_nj
        have hu₁_zero := zero_of_ne hzero_u.1 (Ne.symm hij) hj_ne_ni
        have hw₁_eq : u₂ = w₁ := by linarith [hw_sum, hu_sum, hw₀_eq, hw₂_zero, hu₁_zero]
        rw [hH_i, hH_j, hw₀_eq, hw₂_zero, hu₁_zero, hw₁_eq, hnext_ji]; ring
      · have hni_ne_nj : nextSeg i ≠ nextSeg j := fun h ↦ hij (nextSeg_injective h)
        have hw₁_zero := zero_of_ne hzero_w.1 hij hnext_ji
        have hw₂_zero := zero_of_ne hzero_w.2 (Ne.symm hnext_ij) hni_ne_nj
        have hu₁_zero := zero_of_ne hzero_u.1 (Ne.symm hij) hnext_ij
        have hu₂_zero := zero_of_ne hzero_u.2 (Ne.symm hnext_ji) (Ne.symm hni_ne_nj)
        rw [hH_i, hH_j, hw₀_eq, hw₁_zero, hw₂_zero, hu₁_zero, hu₂_zero]; ring

/-! ### 4. Literal Printed Eq. (30) vs. Perspective-Homogenized MILP Step -/

/-- Literal unhomogenized domain constraint system as printed in Section 2.2.3 Eq. (30)
(lines 564–582), evaluating
`[m_{qq}, m_{ss}, c] [qq_{j,i}, ss_{j,i}, 1]ᵀ ≤ 0` with unscaled constant `1` on all four
segments `i : Fin 4`. -/
@[expose] def IsLiteralPrintedVSPDomain (g : VSPGeometry) (qq ss : Fin 4 → ℝ) : Prop :=
  ∀ i : Fin 4, ∀ r : Fin 3,
    (vspTriDomainMat g i *ᵥ ![qq i, ss i]) r + vspTriDomainOffset g i r ≤ 0

lemma isLiteralPrintedVSPDomain_def (g : VSPGeometry) (qq ss : Fin 4 → ℝ) :
    IsLiteralPrintedVSPDomain g qq ss =
      (∀ i : Fin 4, ∀ r : Fin 3,
        (vspTriDomainMat g i *ᵥ ![qq i, ss i]) r + vspTriDomainOffset g i r ≤ 0) := rfl

@[simp, grind =] lemma isLiteralPrintedVSPDomain_iff {g : VSPGeometry} {qq ss : Fin 4 → ℝ} :
    IsLiteralPrintedVSPDomain g qq ss ↔
      ∀ i : Fin 4, ∀ r : Fin 3,
        (vspTriDomainMat g i *ᵥ ![qq i, ss i]) r + vspTriDomainOffset g i r ≤ 0 := Iff.rfl

/-- **Origin exclusion across all four VSP triangles.** For every well-formed VSP geometry `g` and
every segment `i : Fin 4`, `(0, 0) ∉ Δ_i` because every point in `Δ_i` has `s ≥ g.sMin > 0`. -/
theorem origin_notMem_vspTriDomain {g : VSPGeometry} (hg : g.IsWellFormed) (i : Fin 4) :
    ![(0 : ℝ), 0] ∉
      convexHull ℝ {vspNomProj g, vspBoundaryProj g i, vspBoundaryProj g (nextSeg i)} := by
  intro hmem
  have hbox := vspTriDomain_subset_box hg i hmem
  have hsMin_pos : 0 < g.sMin := hg.sMin_pos
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hbox
  linarith

/-- For every well-formed VSP geometry `g` and every segment `i : Fin 4`, at least one row
`r : Fin 3` of `vspTriDomainOffset g i` is strictly positive (`0 < vspTriDomainOffset g i r`). -/
theorem exists_pos_vspTriDomainOffset {g : VSPGeometry} (hg : g.IsWellFormed) (i : Fin 4) :
    ∃ r : Fin 3, 0 < vspTriDomainOffset g i r := by
  by_contra hno
  push Not at hno
  have hle : ∀ r : Fin 3,
      (vspTriDomainMat g i *ᵥ ![(0 : ℝ), 0]) r + vspTriDomainOffset g i r ≤ 0 := by
    intro r
    have hzero : ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext c; fin_cases c <;> rfl
    rw [hzero, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
    exact hno r
  exact origin_notMem_vspTriDomain hg i
    ((vspTriDomainMat_mulVec_add_offset_le_zero_iff hg i ![0, 0]).mp hle)

/-- Segment disaggregation and variable-bound linking system from Section 2.2.3 Eqs. (24)–(28)
together with binary integrality (Eq. (35)):
- `IsBinary n` and `IsBinaryVec aa`
- `s - ∑ i, ss i = 0` (Eq. (24))
- `q - ∑ i, qq i = 0` (Eq. (25))
- `(∑ i, aa i) - n = 0` (Eq. (26))
- `aa i * g.sMin ≤ ss i ≤ aa i * g.sMax` (Eq. (27))
- `0 ≤ qq i ≤ aa i * g.qMax` (Eq. (28)). -/
@[expose] def IsVSPSegmentBox (g : VSPGeometry) (n s q : ℝ) (aa ss qq : Fin 4 → ℝ) : Prop :=
  Optimization.IsBinary n ∧ Optimization.IsBinaryVec aa ∧
    s - ∑ i : Fin 4, ss i = 0 ∧ q - ∑ i : Fin 4, qq i = 0 ∧ (∑ i : Fin 4, aa i) - n = 0 ∧
    (∀ i : Fin 4, aa i * g.sMin ≤ ss i ∧ ss i ≤ aa i * g.sMax) ∧
    (∀ i : Fin 4, 0 ≤ qq i ∧ qq i ≤ aa i * g.qMax)

lemma isVSPSegmentBox_def (g : VSPGeometry) (n s q : ℝ) (aa ss qq : Fin 4 → ℝ) :
    IsVSPSegmentBox g n s q aa ss qq =
      (Optimization.IsBinary n ∧ Optimization.IsBinaryVec aa ∧
        s - ∑ i : Fin 4, ss i = 0 ∧ q - ∑ i : Fin 4, qq i = 0 ∧ (∑ i : Fin 4, aa i) - n = 0 ∧
        (∀ i : Fin 4, aa i * g.sMin ≤ ss i ∧ ss i ≤ aa i * g.sMax) ∧
        (∀ i : Fin 4, 0 ≤ qq i ∧ qq i ≤ aa i * g.qMax)) := rfl

@[simp, grind =] lemma isVSPSegmentBox_iff {g : VSPGeometry} {n s q : ℝ} {aa ss qq : Fin 4 → ℝ} :
    IsVSPSegmentBox g n s q aa ss qq ↔
      Optimization.IsBinary n ∧ Optimization.IsBinaryVec aa ∧
        s - ∑ i : Fin 4, ss i = 0 ∧ q - ∑ i : Fin 4, qq i = 0 ∧ (∑ i : Fin 4, aa i) - n = 0 ∧
        (∀ i : Fin 4, aa i * g.sMin ≤ ss i ∧ ss i ≤ aa i * g.sMax) ∧
        (∀ i : Fin 4, 0 ≤ qq i ∧ qq i ≤ aa i * g.qMax) := Iff.rfl

/-- Exact equivalence between `IsVSPSegmentBox` (Eqs. (24)–(28)) and
`Optimization.IsMultipleChoiceBox` on `Fin 4` and `Fin 2`. -/
theorem isVSPSegmentBox_iff_isMultipleChoiceBox (g : VSPGeometry) (n s q : ℝ)
    (aa ss qq : Fin 4 → ℝ) :
    IsVSPSegmentBox g n s q aa ss qq ↔
      Optimization.IsMultipleChoiceBox n (fun _ ↦ ![0, g.sMin]) (fun _ ↦ ![g.qMax, g.sMax])
        aa (fun i ↦ ![qq i, ss i]) ![q, s] := by
  rw [isVSPSegmentBox_iff, Optimization.isMultipleChoiceBox_iff]
  constructor
  · rintro ⟨hn, haa, hs, hq, hsel, hb_ss, hb_qq⟩
    refine ⟨hn, haa, by linarith, fun k ↦ by fin_cases k <;> (dsimp; linarith), fun i k ↦ ?_⟩
    fin_cases k
    · dsimp; rw [mul_zero]; exact hb_qq i
    · dsimp; exact hb_ss i
  · rintro ⟨hn, haa, hsel, hsum, hbox⟩
    have hq := hsum 0; have hs := hsum 1; dsimp at hq hs
    refine ⟨hn, haa, by linarith, by linarith, by linarith,
      fun i ↦ by simpa using hbox i 1, fun i ↦ ?_⟩
    have h0 := hbox i 0; dsimp at h0; rwa [mul_zero] at h0

/-- **Universal infeasibility of the literal printed Eq. (30) (Formalization Notes, Item 2).**
For *every* well-formed VSP geometry `g` and *every* `(n, s, q) ∈ ℝ³` (including both `n = 0` and
`n = 1`), there do not exist `(aa, ss, qq)` satisfying Eqs. (24)–(28) (`IsVSPSegmentBox`) together
with the unhomogenized triangular domain constraint `IsLiteralPrintedVSPDomain g qq ss`. -/
theorem not_exists_literal_vsp_constraints {g : VSPGeometry} (hg : g.IsWellFormed)
    (n s q : ℝ) :
    ¬ ∃ aa ss qq : Fin 4 → ℝ,
      IsVSPSegmentBox g n s q aa ss qq ∧ IsLiteralPrintedVSPDomain g qq ss := by
  rintro ⟨aa, ss, qq, hbox, hlit⟩
  have hMC := (isVSPSegmentBox_iff_isMultipleChoiceBox g n s q aa ss qq).mp hbox
  exact Optimization.not_exists_inhomogeneous_of_all_origin_excluded
    (ℓ := fun _ : Fin 4 ↦ ![0, g.sMin]) (r := fun _ : Fin 4 ↦ ![g.qMax, g.sMax])
    (A := vspTriDomainMat g) (c := vspTriDomainOffset g)
    (by decide : 2 ≤ Fintype.card (Fin 4)) (exists_pos_vspTriDomainOffset hg) n
    ⟨aa, fun i ↦ ![qq i, ss i], ![q, s], hMC, isLiteralPrintedVSPDomain_iff.mp hlit⟩

/-- Perspective-homogenized VSP triangular domain constraint replacing the constant `1` in
Eq. (30) by the binary segment selector `aa i` (`AA_{j,i}(k)`):
`∀ i r, (vspTriDomainMat g i *ᵥ ![qq i, ss i]) r + aa i * vspTriDomainOffset g i r ≤ 0`. -/
@[expose] def IsHomogenizedVSPDomain (g : VSPGeometry) (aa qq ss : Fin 4 → ℝ) : Prop :=
  Optimization.IsHomogenizedPolytope (vspTriDomainMat g) (vspTriDomainOffset g)
    aa (fun i ↦ ![qq i, ss i])

lemma isHomogenizedVSPDomain_def (g : VSPGeometry) (aa qq ss : Fin 4 → ℝ) :
    IsHomogenizedVSPDomain g aa qq ss =
      Optimization.IsHomogenizedPolytope (vspTriDomainMat g) (vspTriDomainOffset g)
        aa (fun i ↦ ![qq i, ss i]) := rfl

@[simp, grind =] lemma isHomogenizedVSPDomain_iff {g : VSPGeometry} {aa qq ss : Fin 4 → ℝ} :
    IsHomogenizedVSPDomain g aa qq ss ↔
      ∀ i : Fin 4, ∀ r : Fin 3,
        (vspTriDomainMat g i *ᵥ ![qq i, ss i]) r + aa i * vspTriDomainOffset g i r ≤ 0 := by
  rw [isHomogenizedVSPDomain_def, Optimization.isHomogenizedPolytope_iff]

/-- Big-`U` linearized VSP head-gain constraint from Section 2.2.3 Eq. (29):
`-(1 - n) * uPump ≤ dh - ∑ i, (dd'_i * ss_i + ee'_i * qq_i + ff'_i * aa_i) ≤ (1 - n) * uPump`. -/
@[expose] def IsVSPHeadBigM (g : VSPGeometry) (uPump n dh : ℝ) (aa ss qq : Fin 4 → ℝ) : Prop :=
  -(1 - n) * uPump ≤
      dh - ∑ i : Fin 4, (vspPlaneSpeedCoeff g i * ss i + vspPlaneFlowCoeff g i * qq i +
        vspPlaneInterceptCoeff g i * aa i) ∧
    dh - ∑ i : Fin 4, (vspPlaneSpeedCoeff g i * ss i + vspPlaneFlowCoeff g i * qq i +
        vspPlaneInterceptCoeff g i * aa i) ≤ (1 - n) * uPump

lemma isVSPHeadBigM_def (g : VSPGeometry) (uPump n dh : ℝ) (aa ss qq : Fin 4 → ℝ) :
    IsVSPHeadBigM g uPump n dh aa ss qq =
      (-(1 - n) * uPump ≤
          dh - ∑ i : Fin 4, (vspPlaneSpeedCoeff g i * ss i + vspPlaneFlowCoeff g i * qq i +
            vspPlaneInterceptCoeff g i * aa i) ∧
        dh - ∑ i : Fin 4, (vspPlaneSpeedCoeff g i * ss i + vspPlaneFlowCoeff g i * qq i +
            vspPlaneInterceptCoeff g i * aa i) ≤ (1 - n) * uPump) := rfl

@[simp, grind =] lemma isVSPHeadBigM_iff {g : VSPGeometry} {uPump n dh : ℝ} {aa ss qq : Fin 4 → ℝ} :
    IsVSPHeadBigM g uPump n dh aa ss qq ↔
      -(1 - n) * uPump ≤
          dh - ∑ i : Fin 4, (vspPlaneSpeedCoeff g i * ss i + vspPlaneFlowCoeff g i * qq i +
            vspPlaneInterceptCoeff g i * aa i) ∧
        dh - ∑ i : Fin 4, (vspPlaneSpeedCoeff g i * ss i + vspPlaneFlowCoeff g i * qq i +
            vspPlaneInterceptCoeff g i * aa i) ≤ (1 - n) * uPump := Iff.rfl

private lemma sum_vspPlane_eq_disaggAffineEval (g : VSPGeometry) (aa ss qq : Fin 4 → ℝ) :
    (∑ i : Fin 4,
      (vspPlaneSpeedCoeff g i * ss i + vspPlaneFlowCoeff g i * qq i +
        vspPlaneInterceptCoeff g i * aa i)) =
      Optimization.disaggAffineEval
        (fun i ↦ ![vspPlaneFlowCoeff g i, vspPlaneSpeedCoeff g i])
        (vspPlaneInterceptCoeff g) aa (fun i ↦ ![qq i, ss i]) := by
  rw [Optimization.disaggAffineEval_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Equivalence between `IsBinary n ∧ IsVSPHeadBigM` and `Optimization.IsTwoSidedBigM` on the
head-gain residual `dh - disaggAffineEval ...`. -/
theorem isBinary_and_isVSPHeadBigM_iff_isTwoSidedBigM (g : VSPGeometry)
    (uPump n dh : ℝ) (aa ss qq : Fin 4 → ℝ) :
    (Optimization.IsBinary n ∧ IsVSPHeadBigM g uPump n dh aa ss qq) ↔
      Optimization.IsTwoSidedBigM uPump
        (dh - Optimization.disaggAffineEval
          (fun i ↦ ![vspPlaneFlowCoeff g i, vspPlaneSpeedCoeff g i])
          (vspPlaneInterceptCoeff g) aa (fun i ↦ ![qq i, ss i])) n := by
  rw [isVSPHeadBigM_iff, sum_vspPlane_eq_disaggAffineEval, Optimization.isTwoSidedBigM_iff]

/-- Complete perspective-repaired single-step VSP MILP constraint predicate combining Eqs. (24)–(28)
(`IsVSPSegmentBox`), Eq. (29) (`IsVSPHeadBigM`), and perspective-homogenized Eq. (30)
(`IsHomogenizedVSPDomain`). -/
@[expose]
def IsLinearizedVSPStep (g : VSPGeometry) (uPump n s q dh : ℝ) (aa ss qq : Fin 4 → ℝ) : Prop :=
  IsVSPSegmentBox g n s q aa ss qq ∧
    IsVSPHeadBigM g uPump n dh aa ss qq ∧
    IsHomogenizedVSPDomain g aa qq ss

lemma isLinearizedVSPStep_def (g : VSPGeometry) (uPump n s q dh : ℝ) (aa ss qq : Fin 4 → ℝ) :
    IsLinearizedVSPStep g uPump n s q dh aa ss qq =
      (IsVSPSegmentBox g n s q aa ss qq ∧ IsVSPHeadBigM g uPump n dh aa ss qq ∧
        IsHomogenizedVSPDomain g aa qq ss) := rfl

@[simp, grind =]
lemma isLinearizedVSPStep_iff {g : VSPGeometry} {uPump n s q dh : ℝ} {aa ss qq : Fin 4 → ℝ} :
    IsLinearizedVSPStep g uPump n s q dh aa ss qq ↔
      IsVSPSegmentBox g n s q aa ss qq ∧ IsVSPHeadBigM g uPump n dh aa ss qq ∧
        IsHomogenizedVSPDomain g aa qq ss := Iff.rfl

/-- **Exactness of the perspective-homogenized VSP MILP step (`exists_isLinearizedVSPStep_iff`).**
For any well-formed VSP geometry `g`, `(n, s, q, dh)` admits auxiliary variables `(aa, ss, qq)`
satisfying `IsLinearizedVSPStep g uPump n s q dh aa ss qq` if and only if either:
1. the pump is OFF (`n = 0`), speed and flow vanish (`s = 0 ∧ q = 0`), and `|dh| ≤ uPump`; or
2. the pump is ON (`n = 1`), `![q, s]` belongs to one of the four triangular facets `Δ_i`, and `dh`
   equals the corresponding facet plane value
   `vspPlaneSpeedCoeff g i * s + vspPlaneFlowCoeff g i * q + vspPlaneInterceptCoeff g i`. -/
theorem exists_isLinearizedVSPStep_iff {g : VSPGeometry} (hg : g.IsWellFormed)
    (uPump n s q dh : ℝ) :
    (∃ aa ss qq : Fin 4 → ℝ, IsLinearizedVSPStep g uPump n s q dh aa ss qq) ↔
      (n = 0 ∧ s = 0 ∧ q = 0 ∧ |dh| ≤ uPump) ∨
        (n = 1 ∧ ∃ i : Fin 4,
          ![q, s] ∈ convexHull ℝ
            {vspNomProj g, vspBoundaryProj g i, vspBoundaryProj g (nextSeg i)} ∧
          dh = vspPlaneSpeedCoeff g i * s + vspPlaneFlowCoeff g i * q +
            vspPlaneInterceptCoeff g i) := by
  let aSlope : Fin 4 → Fin 2 → ℝ := fun i ↦ ![vspPlaneFlowCoeff g i, vspPlaneSpeedCoeff g i]
  let bInt : Fin 4 → ℝ := vspPlaneInterceptCoeff g
  have hw0 : (fun _ : Fin 4 ↦ ![(0 : ℝ), 0]) = 0 := by ext j c; fin_cases c <;> rfl
  have hx0 : ![(0 : ℝ), 0] = 0 := by ext c; fin_cases c <;> rfl
  have hdot : ∀ i : Fin 4, aSlope i ⬝ᵥ ![q, s] + bInt i =
      vspPlaneSpeedCoeff g i * s + vspPlaneFlowCoeff g i * q + vspPlaneInterceptCoeff g i := by
    intro i; simp only [aSlope, bInt, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  constructor
  · rintro ⟨aa, ss, qq, hbox, hhead, hdom⟩
    have hMC := (isVSPSegmentBox_iff_isMultipleChoiceBox g n s q aa ss qq).mp hbox
    have hBigM : Optimization.IsTwoSidedBigM uPump
        (dh - Optimization.disaggAffineEval aSlope bInt aa (fun i ↦ ![qq i, ss i])) n :=
      (isBinary_and_isVSPHeadBigM_iff_isTwoSidedBigM g uPump n dh aa ss qq).mp ⟨hbox.1, hhead⟩
    rcases (Optimization.isBinary_iff n).mp hbox.1 with rfl | rfl
    · obtain ⟨_, _, hqs, heval⟩ := hMC.eq_zero_of_gate_zero aSlope bInt
      rw [heval, sub_zero] at hBigM
      exact Or.inl ⟨rfl, congr_fun hqs 1, congr_fun hqs 0, hBigM.abs_le_of_zero⟩
    · obtain ⟨i, ⟨hi, _, _, _⟩, _⟩ := hMC.existsUnique_active_of_gate_one
      have hpoly := (isHomogenizedVSPDomain_def g aa qq ss ▸ hdom).active_le_of_eq_one hMC hi
      have hmem := (vspTriDomainMat_mulVec_add_offset_le_zero_iff hg i ![q, s]).mp hpoly
      have heval := hMC.disaggAffineEval_eq_of_active hi aSlope bInt
      have hres := hBigM.eq_zero_of_one
      rw [heval, hdot i] at hres
      exact Or.inr ⟨rfl, i, hmem, by linarith⟩
  · rintro (⟨rfl, rfl, rfl, habs⟩ | ⟨rfl, i, hmem, hdh⟩)
    · refine ⟨0, 0, 0, ?_, ?_, ?_⟩
      · rw [isVSPSegmentBox_iff_isMultipleChoiceBox]; simp only [Pi.zero_apply, hx0]
        exact Optimization.isMultipleChoiceBox_zero _ _
      · have hBigM : Optimization.IsTwoSidedBigM uPump
            (dh - Optimization.disaggAffineEval aSlope bInt 0
              (fun _ : Fin 4 ↦ ![(0 : ℝ), 0])) 0 := by
          rw [hw0, Optimization.disaggAffineEval_zero, sub_zero]
          exact Optimization.isTwoSidedBigM_zero_iff_abs.mpr habs
        exact ((isBinary_and_isVSPHeadBigM_iff_isTwoSidedBigM g uPump 0 dh 0 0 0).mpr hBigM).2
      · rw [isHomogenizedVSPDomain_def]; simp only [Pi.zero_apply, hw0]
        exact Optimization.isHomogenizedPolytope_zero _ _
    · obtain ⟨hq0, hqMax, hsMin, hsMax⟩ := vspTriDomain_subset_box hg i hmem
      have hbox_i : ∀ k : Fin 2,
          (![0, g.sMin] : Fin 2 → ℝ) k ≤ (![q, s] : Fin 2 → ℝ) k ∧
            (![q, s] : Fin 2 → ℝ) k ≤ (![g.qMax, g.sMax] : Fin 2 → ℝ) k := by
        intro k; fin_cases k <;> [exact ⟨hq0, hqMax⟩; exact ⟨hsMin, hsMax⟩]
      have hpoly_i := (vspTriDomainMat_mulVec_add_offset_le_zero_iff hg i ![q, s]).mpr hmem
      obtain ⟨z, w, _, hMC, hP, heval⟩ :=
        Optimization.exists_isMultipleChoice_of_active
          (ℓ := fun _ : Fin 4 ↦ ![0, g.sMin]) (r := fun _ : Fin 4 ↦ ![g.qMax, g.sMax])
          (A := vspTriDomainMat g) (c := vspTriDomainOffset g)
          aSlope bInt hbox_i hpoly_i
      let qq : Fin 4 → ℝ := fun j ↦ w j 0
      let ss : Fin 4 → ℝ := fun j ↦ w j 1
      have hw_eta : (fun j : Fin 4 ↦ ![qq j, ss j]) = w := by ext j c; fin_cases c <;> rfl
      refine ⟨z, ss, qq, ?_, ?_, ?_⟩
      · rw [isVSPSegmentBox_iff_isMultipleChoiceBox, hw_eta]; exact hMC
      · have hBigM : Optimization.IsTwoSidedBigM uPump
            (dh - Optimization.disaggAffineEval aSlope bInt z (fun j ↦ ![qq j, ss j])) 1 := by
          rw [hw_eta, heval, hdot i, ← hdh, sub_self]
          exact Optimization.isTwoSidedBigM_one_iff.mpr rfl
        exact ((isBinary_and_isVSPHeadBigM_iff_isTwoSidedBigM g uPump 1 dh z ss qq).mpr hBigM).2
      · rw [isHomogenizedVSPDomain_def, hw_eta]; exact hP

end TriangularDomains

/-! ### 5. Intended-Domain Ulanicki VSP Benchmark -/

section Benchmark

/-- Concrete Ulanicki variable-speed pump benchmark (`H(q, s) = -q² + 100 s²`, `sMin = 1/2`,
`sMax = 6/5`, `sNom = 1`, `qNom = 5`) on the paper's physical VSP domain. -/
@[expose] noncomputable def ulanickiVSPBenchmark : VSPGeometry where
  A := -1
  B := 0
  C := 100
  sMin := 1 / 2
  sMax := 6 / 5
  sNom := 1
  qNom := 5

lemma ulanickiVSPBenchmark_def :
    ulanickiVSPBenchmark =
      { A := -1, B := 0, C := 100, sMin := 1 / 2, sMax := 6 / 5, sNom := 1, qNom := 5 } := rfl
@[simp, grind =] lemma ulanickiVSPBenchmark_sMin : ulanickiVSPBenchmark.sMin = 1 / 2 := rfl
@[simp, grind =] lemma ulanickiVSPBenchmark_sMax : ulanickiVSPBenchmark.sMax = 6 / 5 := rfl

private lemma pumpInterceptFlow_bench (s : ℝ) :
    pumpInterceptFlow (-1) 0 100 s = 10 * s := by
  rw [pumpInterceptFlow_def,
    show (0 : ℝ) ^ 2 - 4 * (-1) * 100 = (20 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  ring

/-- `ulanickiVSPBenchmark` satisfies `VSPGeometry.IsWellFormed`. -/
theorem isWellFormed_ulanickiVSPBenchmark : ulanickiVSPBenchmark.IsWellFormed := by
  rw [VSPGeometry.isWellFormed_iff]; dsimp [ulanickiVSPBenchmark]
  simp only [pumpInterceptFlow_bench]; norm_num

/-- Exact closed-form evaluation of `qMax` and all four solved-for-`H` plane coefficient triples
`(dd'_i, ee'_i, ff'_i)` on `ulanickiVSPBenchmark` (`H = 170 s - 7 q - 60`, `45 s - 12 q + 90`,
`150 s - 15 q`, `150 s - 5 q - 50`). -/
theorem ulanickiVSPBenchmark_plane_coeffs :
    ulanickiVSPBenchmark.qMax = 12 ∧
      (∀ i : Fin 4,
        vspPlaneSpeedCoeff ulanickiVSPBenchmark i = (![170, 45, 150, 150] : Fin 4 → ℝ) i) ∧
      (∀ i : Fin 4,
        vspPlaneFlowCoeff ulanickiVSPBenchmark i = (![-7, -12, -15, -5] : Fin 4 → ℝ) i) ∧
      (∀ i : Fin 4,
        vspPlaneInterceptCoeff ulanickiVSPBenchmark i = (![-60, 90, 0, -50] : Fin 4 → ℝ) i) := by
  have hhead : ∀ q s : ℝ, singlePumpHead (-1) 0 100 q s = -q ^ 2 + 100 * s ^ 2 := fun q s ↦ by
    rw [singlePumpHead_def]; ring
  have hq : ulanickiVSPBenchmark.qMax = 12 := by
    rw [VSPGeometry.qMax_apply]; dsimp [ulanickiVSPBenchmark]
    rw [pumpInterceptFlow_bench]; norm_num
  refine ⟨hq, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;>
    · rw [vspPlaneSpeedCoeff_apply]
      dsimp [vspPlaneNormal, cross_apply, vspNomVertex, vspBoundaryVertex, nextSeg,
        ulanickiVSPBenchmark]
      simp only [pumpInterceptFlow_bench, hhead]; norm_num
  · intro i; fin_cases i <;>
    · rw [vspPlaneFlowCoeff_apply]
      dsimp [vspPlaneNormal, cross_apply, vspNomVertex, vspBoundaryVertex, nextSeg,
        ulanickiVSPBenchmark]
      simp only [pumpInterceptFlow_bench, hhead]; norm_num
  · intro i; fin_cases i <;>
    · rw [vspPlaneInterceptCoeff_apply]
      dsimp [vspPlaneNormal, cross_apply, vspNomVertex, vspBoundaryVertex, nextSeg, dotProduct,
        ulanickiVSPBenchmark]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        pumpInterceptFlow_bench, hhead]; norm_num

/-- Closed-form 2D `(q, s)` projections of the five polyhedral vertices for
`ulanickiVSPBenchmark`. -/
theorem ulanickiVSPBenchmark_vertices :
    vspNomProj ulanickiVSPBenchmark = ![5, 1] ∧
      vspBoundaryProj ulanickiVSPBenchmark 0 = ![0, 1 / 2] ∧
      vspBoundaryProj ulanickiVSPBenchmark 1 = ![0, 6 / 5] ∧
      vspBoundaryProj ulanickiVSPBenchmark 2 = ![12, 6 / 5] ∧
      vspBoundaryProj ulanickiVSPBenchmark 3 = ![5, 1 / 2] := by
  have h12 : pumpInterceptFlow (-1) 0 100 (6 / 5) = 12 := by rw [pumpInterceptFlow_bench]; norm_num
  have h5 : pumpInterceptFlow (-1) 0 100 2⁻¹ = 5 := by rw [pumpInterceptFlow_bench]; norm_num
  refine ⟨by ext c; fin_cases c <;> simp [ulanickiVSPBenchmark],
    by ext c; fin_cases c <;> simp [ulanickiVSPBenchmark],
    by ext c; fin_cases c <;> simp [ulanickiVSPBenchmark],
    by ext c; fin_cases c <;> simp [ulanickiVSPBenchmark, h12],
    by ext c; fin_cases c <;> simp [ulanickiVSPBenchmark, h5]⟩

/-- **Intended-domain Ulanicki VSP benchmark theorem.** Simultaneously verifies on
`ulanickiVSPBenchmark`:
1. `ulanickiVSPBenchmark.IsWellFormed`;
2. universal infeasibility of the literal printed Eq. (30) across all `(n, s, q) ∈ ℝ³`;
3. explicit inactive (`n = 0`) feasibility of `IsLinearizedVSPStep` at `(s, q, dh) = (0, 0, -30)`
   with `(aa, ss, qq) = (0, 0, 0)` and `uPump = 200`; and
4. explicit active (`n = 1`) feasibility of `IsLinearizedVSPStep` at the strict interior point
   `(s, q, dh) = (9 / 10, 2, 79)` of facet `0` (`aa = ![1, 0, 0, 0]`, `ss = ![9 / 10, 0, 0, 0]`,
   `qq = ![2, 0, 0, 0]`) and at the nominal vertex `(s, q, dh) = (1, 5, 75)`. -/
theorem ulanickiVSPBenchmark_witness :
    ulanickiVSPBenchmark.IsWellFormed ∧
      (∀ n s q : ℝ, ¬ ∃ aa ss qq : Fin 4 → ℝ,
        IsVSPSegmentBox ulanickiVSPBenchmark n s q aa ss qq ∧
          IsLiteralPrintedVSPDomain ulanickiVSPBenchmark qq ss) ∧
      IsLinearizedVSPStep ulanickiVSPBenchmark 200 0 0 0 (-30) 0 0 0 ∧
      IsLinearizedVSPStep ulanickiVSPBenchmark 200 1 (9 / 10) 2 79
        ![1, 0, 0, 0] ![9 / 10, 0, 0, 0] ![2, 0, 0, 0] ∧
      (∃ aa ss qq : Fin 4 → ℝ,
        IsLinearizedVSPStep ulanickiVSPBenchmark 200 1 1 5 75 aa ss qq) := by
  obtain ⟨hqMax, hdd, hee, hff⟩ := ulanickiVSPBenchmark_plane_coeffs
  have hv0 : ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext c; fin_cases c <;> rfl
  refine ⟨isWellFormed_ulanickiVSPBenchmark,
    not_exists_literal_vsp_constraints isWellFormed_ulanickiVSPBenchmark, ?_, ?_, ?_⟩
  · rw [isLinearizedVSPStep_iff, isVSPSegmentBox_iff, isVSPHeadBigM_iff,
      isHomogenizedVSPDomain_iff]
    refine ⟨⟨Optimization.isBinary_zero, Optimization.isBinaryVec_zero, by simp, by simp,
      by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩, ?_, fun i r ↦ ?_⟩
    · simp only [Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero, sub_zero]; norm_num
    · simp only [Pi.zero_apply, hv0, Matrix.mulVec_zero, zero_mul, add_zero, le_refl]
  · rw [isLinearizedVSPStep_iff, isVSPSegmentBox_iff, isVSPHeadBigM_iff,
      isHomogenizedVSPDomain_iff]
    refine ⟨⟨Optimization.isBinary_one, ?_, by rw [Fin.sum_univ_four]; norm_num,
      by rw [Fin.sum_univ_four]; norm_num, by rw [Fin.sum_univ_four]; norm_num,
      fun i ↦ by fin_cases i <;> norm_num [ulanickiVSPBenchmark],
      fun i ↦ by rw [hqMax]; fin_cases i <;> norm_num⟩, ?_, fun i r ↦ ?_⟩
    · rw [Optimization.isBinaryVec_iff]
      intro i; rw [Optimization.isBinary_iff]; fin_cases i <;> simp
    · rw [Fin.sum_univ_four]
      simp only [hdd, hee, hff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · by_cases hi0 : i = 0
      · subst hi0
        fin_cases r <;>
          first
          | (change (vspTriDomainMat ulanickiVSPBenchmark 0 *ᵥ ![2, 9 / 10]) 0 +
               1 * vspTriDomainOffset ulanickiVSPBenchmark 0 0 ≤ 0;
             rw [one_mul, vspTriDomainRow_zero];
             dsimp [vspBoundaryProj, vspBoundaryVertex, nextSeg, ulanickiVSPBenchmark]; norm_num)
          | (change (vspTriDomainMat ulanickiVSPBenchmark 0 *ᵥ ![2, 9 / 10]) 1 +
               1 * vspTriDomainOffset ulanickiVSPBenchmark 0 1 ≤ 0;
             rw [one_mul, vspTriDomainRow_one];
             dsimp [vspNomProj, vspBoundaryProj, vspBoundaryVertex, nextSeg, ulanickiVSPBenchmark];
             norm_num)
          | (change (vspTriDomainMat ulanickiVSPBenchmark 0 *ᵥ ![2, 9 / 10]) 2 +
               1 * vspTriDomainOffset ulanickiVSPBenchmark 0 2 ≤ 0;
             rw [one_mul, vspTriDomainRow_two];
             dsimp [vspNomProj, vspBoundaryProj, vspBoundaryVertex, ulanickiVSPBenchmark]; norm_num)
      · have hai : (![1, 0, 0, 0] : Fin 4 → ℝ) i = 0 := by fin_cases i <;> simp_all
        have hqi : (![2, 0, 0, 0] : Fin 4 → ℝ) i = 0 := by fin_cases i <;> simp_all
        have hsi : (![9 / 10, 0, 0, 0] : Fin 4 → ℝ) i = 0 := by fin_cases i <;> simp_all
        rw [hai, hqi, hsi, hv0, Matrix.mulVec_zero, Pi.zero_apply, zero_mul, add_zero]
  · rw [exists_isLinearizedVSPStep_iff isWellFormed_ulanickiVSPBenchmark]
    exact Or.inr ⟨rfl, 0, subset_convexHull ℝ _ (Or.inl rfl), by rw [hdd 0, hee 0, hff 0]; norm_num⟩
end Benchmark

end Papers.arxiv_2309_04715
