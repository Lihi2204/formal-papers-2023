module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinten A. Graham, Frederic Marazzato,
   Peter R. Wolenski, "A Bisection Method to Solve The Elvis Problem With Convex Bounded
   Velocity Sets", arXiv:2303.08281v1, https://arxiv.org/abs/2303.08281v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08281.Problem

import PaperLib.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bisection Method and Linear Convergence for the Generalized Elvis Problem

Formalization of Section 3 of Graham–Marazzato–Wolenski (*A bisection method to solve the Elvis
problem with convex bounded velocity sets*, `arXiv:2303.08281`): 1D reduction along the $x$-axis
interface $\Sigma$, existence of normal-cone/polar-gauge subgradients at every iterate, the
repaired bisection step and Remark 3.1 inverted-bracket rule, linear $O(2^{-k})$ convergence, and
universal coercivity as well as $Y$-axis reflection symmetry enclosing-bracket guarantees.

## Main declarations

- `Papers.arxiv_2303_08281.xAxisProj`, `Papers.arxiv_2303_08281.xAxisPoint`,
  `Papers.arxiv_2303_08281.elvisObj1D`: horizontal projection $\Pi_\Sigma$, embedding
  $y \mapsto (y, 0)^\top$, and 1D Elvis objective, with `convexOn_elvisObj1D`,
  `continuous_elvisObj1D`, and `isMinOn_elvisObj1D_iff_isElvisSolution`.
- `Papers.arxiv_2303_08281.nonempty_subdifferential_gauge`,
  `Papers.arxiv_2303_08281.mem_subdifferential_gauge_iff_mem_dualNormalCone_and_polar`,
  `Papers.arxiv_2303_08281.exists_bisectionSubgradients`,
  `Papers.arxiv_2303_08281.subgradient_elvisObj1D_of_subgradients`,
  `Papers.arxiv_2303_08281.subgradient_elvisObj1D_of_normalCone`: nonemptiness and Step 3
  normal-cone/subgradient correspondence giving strict-monotonicity and approximate-optimality
  consequences.
- `Papers.arxiv_2303_08281.BisectionBracket`, `Papers.arxiv_2303_08281.BisectionStepValid`,
  `Papers.arxiv_2303_08281.BisectionLinearBound`,
  `Papers.arxiv_2303_08281.bisectionStep`, `Papers.arxiv_2303_08281.bisectionSeq`,
  `Papers.arxiv_2303_08281.chooseBisectionSubgradients`,
  `Papers.arxiv_2303_08281.bisectionSeqChosen`,
  `Papers.arxiv_2303_08281.bisection_linear_convergence`,
  `Papers.arxiv_2303_08281.bisectionSeqChosen_linear_convergence`,
  `Papers.arxiv_2303_08281.bisectionStepInverted`,
  `Papers.arxiv_2303_08281.bisectionSeqInverted`,
  `Papers.arxiv_2303_08281.bisectionSeqInverted_linear_convergence`: repaired Algorithm 1,
  constructive Step 3 realization, Remark 3.1 reversed-endpoint iteration, and linear convergence.
- `Papers.arxiv_2303_08281.minimizer_mem_Icc_of_ball_bounds`,
  `Papers.arxiv_2303_08281.exists_enclosing_bracket`, `Papers.arxiv_2303_08281.xReflect`,
  `Papers.arxiv_2303_08281.exists_minimizer_mem_Icc_of_xReflect`,
  `Papers.arxiv_2303_08281.minimizer_mem_Icc_of_xReflect`,
  `Papers.arxiv_2303_08281.axisAlignedEllipse`: universal coercivity bracket and $Y$-axis
  reflection-symmetry enclosing-bracket theorems instantiated on balls and axis-aligned ellipses.

## Source correspondence

- Section 3 (`Algorithm.tex:213–220`): `xAxisProj` ($\Pi_\Sigma$), `xAxisPoint`, `elvisObj1D`,
  `convexOn_elvisObj1D`, `continuous_elvisObj1D`, `isMinOn_elvisObj1D_iff_isElvisSolution`.
- Section 3.1 (`Algorithm.tex:221–255`): `exists_bisectionSubgradients`, `BisectionBracket`,
  `bisectionStep`, `bisectionSeq`, `bisectionSeqChosen`, and Remark 3.1 (`bisectionStepInverted`,
  `bisectionSeqInverted`).
- Section 3.2 (`Algorithm.tex:257–265`): `bisection_linear_convergence`,
  `bisectionSeqChosen_linear_convergence`, `bisectionSeqInverted_linear_convergence`.

## Formalization notes

- In Algorithm 1, Step 4(b)–(c) (`Algorithm.tex:245–246`), the endpoint updates are swapped
  relative to the subgradient sign $\delta$ and midpoint updates: when $\delta < -\varepsilon$
  (forcing $y^k \le y^*$), Step 4(b) sets $l^{k+1} := l^k$, $r^{k+1} := y^k$ despite setting
  $y^{k+1} := \frac{1}{2}(r^k + y^k)$; symmetrically, when $\delta > \varepsilon$ (forcing
  $y^* \le y^k$), Step 4(c) sets $r^{k+1} := r^k$, $l^{k+1} := y^k$ despite setting
  $y^{k+1} := \frac{1}{2}(l^k + y^k)$. Here `bisectionStep` repairs Step 4(b)–(c) to
  $(l', r') = (y, r)$ for $\delta < -\varepsilon$ and $(l', r') = (l, y)$ for $\delta > \varepsilon$
  (and `bisectionStepInverted` swaps them for $l^0 > r^0$ as in Remark 3.1).
- In Algorithm 1, Step 1 (`Algorithm.tex:227`) initializes $[l^0, r^0] = [\Pi_\Sigma(\mathbf{x}_0),
  \Pi_\Sigma(\mathbf{x}_1)]$, which encloses a minimizer under $Y$-axis reflection symmetry of
  $F_0, F_1$ (`exists_minimizer_mem_Icc_of_xReflect`, and all minimizers when one velocity set is
  strictly convex in `minimizer_mem_Icc_of_xReflect`), whereas for general asymmetric velocity sets
  in $\mathcal{C}_0$ a minimizer can lie outside $[\Pi_\Sigma(\mathbf{x}_0),
  \Pi_\Sigma(\mathbf{x}_1)]$ and an explicit coercivity bracket (`exists_enclosing_bracket`) is
  needed.
- In Section 3.2 (`Algorithm.tex:257–265`), the linear convergence proof is stated for any
  enclosing bracket $[l^0, r^0]$ containing a minimizer $y^*$; with midpoint updates
  $y^k = (l^k + r^k)/2$, the sharper bound $|y^k - y^*| \le d^0 / 2^{k+1} \le d^0 / 2^k$ holds
  while not terminated.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology RealInnerProductSpace

namespace Papers.arxiv_2303_08281

/-! ### 1D projection onto the horizontal axis and reduced Elvis objective -/

/-- Orthogonal projection $\Pi_\Sigma(\mathbf{z}) = z_0$ onto the horizontal coordinate of the
$x$-axis interface $\Sigma$. -/
def xAxisProj (z : EuclideanPlane) : ℝ := z 0

/-- Definitional unfolding of `xAxisProj`. -/
theorem xAxisProj_def (z : EuclideanPlane) : xAxisProj z = z 0 := rfl

/-- Evaluation formula for `xAxisProj`. -/
@[simp, grind =]
theorem xAxisProj_apply (z : EuclideanPlane) : xAxisProj z = z 0 := rfl

/-- Canonical embedding $y \mapsto (y, 0)^\top$ of $\mathbb{R}$ into `EuclideanPlane` along the
$x$-axis interface. -/
noncomputable def xAxisPoint (y : ℝ) : EuclideanPlane := EuclideanSpace.single (0 : Fin 2) y

/-- Definitional unfolding of `xAxisPoint`. -/
theorem xAxisPoint_def (y : ℝ) :
    xAxisPoint y = EuclideanSpace.single (0 : Fin 2) y := rfl

/-- Zero-th coordinate of `xAxisPoint y`. -/
@[simp, grind =]
theorem xAxisPoint_apply_zero (y : ℝ) : xAxisPoint y 0 = y := by
  simp [xAxisPoint_def, EuclideanSpace.single]

/-- First coordinate of `xAxisPoint y`. -/
@[simp, grind =]
theorem xAxisPoint_apply_one (y : ℝ) : xAxisPoint y 1 = 0 := by
  simp [xAxisPoint_def, EuclideanSpace.single]

/-- Every `xAxisPoint y` lies on `xAxisInterface`. -/
theorem xAxisPoint_mem_xAxisInterface (y : ℝ) : xAxisPoint y ∈ xAxisInterface := by
  rw [mem_xAxisInterface_iff, xAxisPoint_apply_one]

/-- Projecting `xAxisPoint y` recovers `y`. -/
@[grind =]
theorem xAxisProj_xAxisPoint (y : ℝ) : xAxisProj (xAxisPoint y) = y := by
  rw [xAxisProj_apply, xAxisPoint_apply_zero]

/-- On `xAxisInterface`, `xAxisPoint ∘ xAxisProj` is the identity. -/
theorem xAxisPoint_xAxisProj_of_mem {z : EuclideanPlane} (hz : z ∈ xAxisInterface) :
    xAxisPoint (xAxisProj z) = z := by
  ext i
  fin_cases i <;> simp [mem_xAxisInterface_iff.1 hz]

/-- `xAxisPoint` preserves addition. -/
theorem xAxisPoint_add (y₁ y₂ : ℝ) :
    xAxisPoint (y₁ + y₂) = xAxisPoint y₁ + xAxisPoint y₂ := by
  ext i; fin_cases i <;> simp

/-- `xAxisPoint` preserves subtraction. -/
theorem xAxisPoint_sub (y₁ y₂ : ℝ) :
    xAxisPoint (y₁ - y₂) = xAxisPoint y₁ - xAxisPoint y₂ := by
  ext i; fin_cases i <;> simp

/-- `xAxisPoint` preserves scalar multiplication. -/
theorem xAxisPoint_smul (a y : ℝ) :
    xAxisPoint (a * y) = a • xAxisPoint y := by
  ext i; fin_cases i <;> simp

/-- `xAxisPoint y` as a scalar multiple of the horizontal unit vector `EuclideanSpace.single 0 1`.
-/
theorem xAxisPoint_eq_smul_single (y : ℝ) :
    xAxisPoint y = y • EuclideanSpace.single (0 : Fin 2) 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Norm of `xAxisPoint y` equals `|y|`. -/
@[simp, grind =]
theorem norm_xAxisPoint (y : ℝ) : ‖xAxisPoint y‖ = |y| := by
  have hsq : ‖xAxisPoint y‖ ^ 2 = |y| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, xAxisPoint_apply_zero,
      xAxisPoint_apply_one, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq

/-- Distance between `xAxisPoint y₁` and `xAxisPoint y₂` equals `|y₁ - y₂|`. -/
@[simp, grind =]
theorem norm_xAxisPoint_sub (y₁ y₂ : ℝ) :
    ‖xAxisPoint y₁ - xAxisPoint y₂‖ = |y₁ - y₂| := by
  rw [← xAxisPoint_sub, norm_xAxisPoint]

/-- `xAxisPoint` is continuous on `ℝ`. -/
theorem continuous_xAxisPoint : Continuous xAxisPoint := by
  refine Isometry.continuous fun y₁ y₂ ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq, norm_xAxisPoint_sub]

/-- Applying `xAxisProj` to the Riesz dual representative of `ζ` equals evaluating `ζ` at the
horizontal unit vector `EuclideanSpace.single 0 1`. -/
theorem xAxisProj_toDual_symm (ζ : StrongDual ℝ EuclideanPlane) :
    xAxisProj ((InnerProductSpace.toDual ℝ EuclideanPlane).symm ζ) =
      ζ (EuclideanSpace.single (0 : Fin 2) 1) := by
  let z : EuclideanPlane := (InnerProductSpace.toDual ℝ EuclideanPlane).symm ζ
  have hin : inner ℝ z (EuclideanSpace.single (0 : Fin 2) 1) =
      ζ (EuclideanSpace.single (0 : Fin 2) 1) :=
    InnerProductSpace.toDual_symm_apply
  rw [← hin, PiLp.inner_apply, Fin.sum_univ_two]
  simp [xAxisProj_apply, EuclideanSpace.single, z]

/-- Reduced 1D Elvis objective $y \mapsto \gamma_{F_0}((y, 0)^\top - \mathbf{x}_0) +
\gamma_{F_1}(\mathbf{x}_1 - (y, 0)^\top)$ along the $x$-axis interface. -/
noncomputable def elvisObj1D (F₀ F₁ : Set EuclideanPlane) (x₀ x₁ : EuclideanPlane) (y : ℝ) : ℝ :=
  elvisCost F₀ F₁ x₀ x₁ (xAxisPoint y)

/-- Definitional unfolding of `elvisObj1D`. -/
theorem elvisObj1D_def (F₀ F₁ : Set EuclideanPlane) (x₀ x₁ : EuclideanPlane) (y : ℝ) :
    elvisObj1D F₀ F₁ x₀ x₁ y = elvisCost F₀ F₁ x₀ x₁ (xAxisPoint y) := rfl

/-- Explicit gauge-sum formula for `elvisObj1D`. -/
theorem elvisObj1D_eq (F₀ F₁ : Set EuclideanPlane) (x₀ x₁ : EuclideanPlane) (y : ℝ) :
    elvisObj1D F₀ F₁ x₀ x₁ y =
      gauge F₀ (xAxisPoint y - x₀) + gauge F₁ (x₁ - xAxisPoint y) := by
  rw [elvisObj1D_def, elvisCost_def]

/-- Convexity of `elvisObj1D F₀ F₁ x₀ x₁` under `VariationalAnalysis.IsAdmissibleDynamics`. -/
theorem convexOn_elvisObj1D {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁) (x₀ x₁ : EuclideanPlane) :
    ConvexOn ℝ Set.univ (elvisObj1D F₀ F₁ x₀ x₁) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
  simp only [elvisObj1D_def, smul_eq_mul]
  rw [xAxisPoint_add, xAxisPoint_smul, xAxisPoint_smul]
  exact (convexOn_elvisCost hF₀ hF₁ x₀ x₁).2 trivial trivial ha hb hab

/-- Continuity of `elvisObj1D F₀ F₁ x₀ x₁` under `VariationalAnalysis.IsAdmissibleDynamics`. -/
theorem continuous_elvisObj1D {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁) (x₀ x₁ : EuclideanPlane) :
    Continuous (elvisObj1D F₀ F₁ x₀ x₁) :=
  (continuous_elvisCost hF₀ hF₁ x₀ x₁).comp continuous_xAxisPoint

/-- Global minimization of `elvisObj1D F₀ F₁ x₀ x₁` on `ℝ` is equivalent to solving the
generalized Elvis problem `(P)` at `xAxisPoint y`. -/
theorem isMinOn_elvisObj1D_iff_isElvisSolution {F₀ F₁ : Set EuclideanPlane}
    {x₀ x₁ : EuclideanPlane} {y : ℝ} :
    IsMinOn (elvisObj1D F₀ F₁ x₀ x₁) Set.univ y ↔
      IsElvisSolution F₀ F₁ xAxisInterface x₀ x₁ (xAxisPoint y) := by
  rw [isElvisSolution_iff]
  refine ⟨fun hmin ↦ ⟨xAxisPoint_mem_xAxisInterface y, fun z hz ↦ ?_⟩,
    fun ⟨_, hmin⟩ t _ ↦ hmin (xAxisPoint_mem_xAxisInterface t)⟩
  rw [← xAxisPoint_xAxisProj_of_mem hz]
  exact hmin (mem_univ (xAxisProj z))

/-- Solving `(P)` at `z : EuclideanPlane` is equivalent to `z ∈ xAxisInterface` and
`xAxisProj z` globally minimizing `elvisObj1D F₀ F₁ x₀ x₁`. -/
theorem isElvisSolution_iff_isMinOn_elvisObj1D {F₀ F₁ : Set EuclideanPlane}
    {x₀ x₁ z : EuclideanPlane} :
    IsElvisSolution F₀ F₁ xAxisInterface x₀ x₁ z ↔
      z ∈ xAxisInterface ∧ IsMinOn (elvisObj1D F₀ F₁ x₀ x₁) Set.univ (xAxisProj z) := by
  constructor
  · intro hsol
    have hzI : z ∈ xAxisInterface := (isElvisSolution_iff.1 hsol).1
    refine ⟨hzI, isMinOn_elvisObj1D_iff_isElvisSolution.2 ?_⟩
    rwa [xAxisPoint_xAxisProj_of_mem hzI]
  · rintro ⟨hzI, hmin⟩
    have hsol := isMinOn_elvisObj1D_iff_isElvisSolution.1 hmin
    rwa [xAxisPoint_xAxisProj_of_mem hzI] at hsol

/-- Existence of a global minimizer `y : ℝ` for `elvisObj1D F₀ F₁ x₀ x₁`. -/
theorem exists_isMinOn_elvisObj1D {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁) (x₀ x₁ : EuclideanPlane) :
    ∃ y : ℝ, IsMinOn (elvisObj1D F₀ F₁ x₀ x₁) Set.univ y := by
  obtain ⟨z, hz⟩ := exists_isElvisSolution hF₀ hF₁ (isClosed_horizontalSubspace 1)
    ⟨0, by simp [mem_horizontalSubspace_iff]⟩ x₀ x₁
  exact ⟨xAxisProj z, (isElvisSolution_iff_isMinOn_elvisObj1D.1 hz).2⟩

/-! ### Subdifferential nonemptiness and Step 3 normal-cone correspondence -/

/-- For any admissible dynamics set `F ∈ C₀`, the Minkowski gauge `gauge F` has a nonempty
subdifferential at every point `w : E`. -/
theorem nonempty_subdifferential_gauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} (hF : VariationalAnalysis.IsAdmissibleDynamics F) (w : E) :
    (TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun z ↦ (gauge F z : EReal)) w).Nonempty := by
  classical
  obtain ⟨_, hK⟩ := VariationalAnalysis.exists_lipschitzWith_gauge hF
  simpa using TauCeti.nonempty_subdifferential_ite (S := Set.univ)
    (VariationalAnalysis.convexOn_gauge hF) (by simp : w ∈ interior (Set.univ : Set E))
    hK.continuous.continuousAt

/-- Away from `0`, `ζ ∈ ∂γ_F(w)` is equivalent to the normal-cone and unit-dual-gauge
conditions `ζ ∈ N_F(w / γ_F(w))` and `γ_{F^\circ}(ζ) = 1`. -/
theorem mem_subdifferential_gauge_iff_mem_dualNormalCone_and_polar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    {w : E} (hw : w ≠ 0) (ζ : StrongDual ℝ E) :
    ζ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (gauge F z : EReal)) w ↔
      ζ ∈ VariationalAnalysis.dualNormalCone F ((gauge F w)⁻¹ • w) ∧
        gauge (VariationalAnalysis.oneSidedPolar F) ζ = 1 := by
  constructor
  · intro hζ
    have hop := optimalVelocity_props hF hw hζ
    exact ⟨hop.2.1, hop.2.2.1⟩
  · rintro ⟨hN, hpol⟩
    have hsup : VariationalAnalysis.realSupportFun F ζ = 1 := by
      rwa [← VariationalAnalysis.gauge_oneSidedPolar_eq_realSupportFun hF ζ]
    have hFne : F.Nonempty := ⟨0, interior_subset (VariationalAnalysis.isAdmissibleDynamics_iff.1
      hF).2.2.2⟩
    have hFbdd : Bornology.IsBounded F :=
      (VariationalAnalysis.isAdmissibleDynamics_iff.1 hF).2.1
    have hpol_mem : ζ ∈ VariationalAnalysis.oneSidedPolar F :=
      (VariationalAnalysis.mem_oneSidedPolar_iff_realSupportFun_le_one hFne hFbdd).2 hsup.le
    have hN' := VariationalAnalysis.mem_dualNormalCone_iff.1 hN
    let v : E := (gauge F w)⁻¹ • w
    have hle_v : ∀ u ∈ F, ζ u ≤ ζ v := fun u hu ↦ by
      have hsub := hN'.2 u hu
      rw [map_sub] at hsub
      linarith
    have hone_le : 1 ≤ ζ v := by
      rw [← hsup, VariationalAnalysis.realSupportFun_def]
      exact csSup_le (hFne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hle_v u hu)
    have hζv : ζ v = 1 := le_antisymm
      (VariationalAnalysis.mem_oneSidedPolar_iff.1 hpol_mem v hN'.1) hone_le
    have hgpos : 0 < gauge F w := (VariationalAnalysis.gauge_pos_iff hF w).2 hw
    have hw_eq : w = gauge F w • v := by
      dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hgpos.ne', one_smul]
    have hζw : ζ w = gauge F w := by
      conv_lhs => rw [hw_eq]
      rw [map_smul, smul_eq_mul, hζv, mul_one]
    rw [VariationalAnalysis.subdifferential_gauge_of_ne_zero hF hw, mem_ofPred_eq]
    exact ⟨hsup, hζw⟩

/-- If `x₀ ∈ lowerHalfPlane`, then `xAxisPoint y - x₀ ≠ 0` for every `y : ℝ`. -/
theorem xAxisPoint_sub_ne_zero_of_mem_lowerHalfPlane {x₀ : EuclideanPlane}
    (hx₀ : x₀ ∈ lowerHalfPlane) (y : ℝ) :
    xAxisPoint y - x₀ ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun z : EuclideanPlane ↦ z 1) h0
  have hx0_neg : x₀ 1 < 0 := mem_lowerHalfPlane_iff.1 hx₀
  simp only [PiLp.sub_apply, xAxisPoint_apply_one, zero_sub, PiLp.zero_apply] at h1
  linarith

/-- If `x₁ ∈ upperHalfPlane`, then `x₁ - xAxisPoint y ≠ 0` for every `y : ℝ`. -/
theorem sub_xAxisPoint_ne_zero_of_mem_upperHalfPlane {x₁ : EuclideanPlane}
    (hx₁ : x₁ ∈ upperHalfPlane) (y : ℝ) :
    x₁ - xAxisPoint y ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun z : EuclideanPlane ↦ z 1) h0
  have hx1_pos : 0 < x₁ 1 := mem_upperHalfPlane_iff.1 hx₁
  simp only [PiLp.sub_apply, xAxisPoint_apply_one, sub_zero, PiLp.zero_apply] at h1
  linarith

/-- **Existence of dual normal-cone subgradients**: for any admissible dynamics sets `F₀, F₁`,
`x₀ ∈ lowerHalfPlane`, `x₁ ∈ upperHalfPlane`, and `y : ℝ`, there exist
`ζ₀, ζ₁ : StrongDual ℝ EuclideanPlane` satisfying `ζ₀ ∈ N_{F₀}((xAxisPoint y - x₀) / γ₀)`,
`-ζ₁ ∈ N_{F₁}((x₁ - xAxisPoint y) / γ₁)`, and `γ_{F₀^\circ}(ζ₀) = 1 = γ_{F₁^\circ}(-ζ₁)`. -/
theorem exists_bisectionSubgradients {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    (y : ℝ) :
    ∃ ζ₀ ζ₁ : StrongDual ℝ EuclideanPlane,
      ζ₀ ∈ VariationalAnalysis.dualNormalCone F₀
          ((gauge F₀ (xAxisPoint y - x₀))⁻¹ • (xAxisPoint y - x₀)) ∧
        gauge (VariationalAnalysis.oneSidedPolar F₀) ζ₀ = 1 ∧
      -ζ₁ ∈ VariationalAnalysis.dualNormalCone F₁
          ((gauge F₁ (x₁ - xAxisPoint y))⁻¹ • (x₁ - xAxisPoint y)) ∧
        gauge (VariationalAnalysis.oneSidedPolar F₁) (-ζ₁) = 1 := by
  obtain ⟨ζ₀, hζ₀⟩ := nonempty_subdifferential_gauge hF₀ (xAxisPoint y - x₀)
  obtain ⟨η₁, hη₁⟩ := nonempty_subdifferential_gauge hF₁ (x₁ - xAxisPoint y)
  have h0 := (mem_subdifferential_gauge_iff_mem_dualNormalCone_and_polar hF₀
    (xAxisPoint_sub_ne_zero_of_mem_lowerHalfPlane hx₀ y) ζ₀).1 hζ₀
  have h1 := (mem_subdifferential_gauge_iff_mem_dualNormalCone_and_polar hF₁
    (sub_xAxisPoint_ne_zero_of_mem_upperHalfPlane hx₁ y) η₁).1 hη₁
  exact ⟨ζ₀, -η₁, h0.1, h0.2, by simpa using h1.1, by simpa using h1.2⟩

/-- Horizontal component `Π_Σ(ζ₀ + ζ₁)` of the sum of two dual vectors. -/
noncomputable def bisectionDelta (ζ₀ ζ₁ : StrongDual ℝ EuclideanPlane) : ℝ :=
  xAxisProj ((InnerProductSpace.toDual ℝ EuclideanPlane).symm (ζ₀ + ζ₁))

/-- Definitional unfolding of `bisectionDelta`. -/
theorem bisectionDelta_def (ζ₀ ζ₁ : StrongDual ℝ EuclideanPlane) :
    bisectionDelta ζ₀ ζ₁ =
      xAxisProj ((InnerProductSpace.toDual ℝ EuclideanPlane).symm (ζ₀ + ζ₁)) := rfl

/-- Evaluation formula for `bisectionDelta`. -/
@[simp, grind =]
theorem bisectionDelta_eq_apply (ζ₀ ζ₁ : StrongDual ℝ EuclideanPlane) :
    bisectionDelta ζ₀ ζ₁ = (ζ₀ + ζ₁) (EuclideanSpace.single (0 : Fin 2) 1) :=
  xAxisProj_toDual_symm (ζ₀ + ζ₁)

/-- **1D subgradient lemma**: if `ζ₀ ∈ ∂γ_{F₀}(xAxisPoint y - x₀)` and
`-ζ₁ ∈ ∂γ_{F₁}(x₁ - xAxisPoint y)`, then `δ := bisectionDelta ζ₀ ζ₁` is a 1D subgradient of
`elvisObj1D F₀ F₁ x₀ x₁` at `y`. -/
theorem subgradient_elvisObj1D_of_subgradients {F₀ F₁ : Set EuclideanPlane}
    {x₀ x₁ : EuclideanPlane} {y : ℝ} {ζ₀ ζ₁ : StrongDual ℝ EuclideanPlane}
    (hζ₀ : ζ₀ ∈ TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
      (fun z ↦ (gauge F₀ z : EReal)) (xAxisPoint y - x₀))
    (hζ₁ : -ζ₁ ∈ TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
      (fun z ↦ (gauge F₁ z : EReal)) (x₁ - xAxisPoint y)) :
    ∀ t : ℝ,
      elvisObj1D F₀ F₁ x₀ x₁ y + bisectionDelta ζ₀ ζ₁ * (t - y) ≤
        elvisObj1D F₀ F₁ x₀ x₁ t := by
  intro t
  rw [TauCeti.mem_subdifferential_coe_iff] at hζ₀ hζ₁
  have h0 := hζ₀ (xAxisPoint t - x₀)
  have h1 := hζ₁ (x₁ - xAxisPoint t)
  simp only [LinearMap.flip_apply, topDualPairing_apply] at h0 h1
  have hd0 : (xAxisPoint t - x₀) - (xAxisPoint y - x₀) =
      (t - y) • EuclideanSpace.single (0 : Fin 2) 1 := by
    rw [sub_sub_sub_cancel_right, ← xAxisPoint_sub, xAxisPoint_eq_smul_single]
  have hd1 : (x₁ - xAxisPoint t) - (x₁ - xAxisPoint y) =
      -((t - y) • EuclideanSpace.single (0 : Fin 2) 1) := by
    rw [sub_sub_sub_cancel_left, ← xAxisPoint_sub, xAxisPoint_eq_smul_single,
      show y - t = -(t - y) by ring, neg_smul]
  rw [hd0, map_smul, smul_eq_mul] at h0
  rw [hd1, map_neg, map_smul, smul_eq_mul,
    show (-ζ₁) (EuclideanSpace.single (0 : Fin 2) 1) =
      -ζ₁ (EuclideanSpace.single (0 : Fin 2) 1) from rfl] at h1
  rw [bisectionDelta_eq_apply, elvisObj1D_eq, elvisObj1D_eq]
  have hadd : (ζ₀ + ζ₁) (EuclideanSpace.single (0 : Fin 2) 1) =
      ζ₀ (EuclideanSpace.single (0 : Fin 2) 1) +
      ζ₁ (EuclideanSpace.single (0 : Fin 2) 1) := rfl
  rw [hadd]
  linarith

/-- Normal-cone and unit-polar-gauge conditions imply `bisectionDelta ζ₀ ζ₁` is a 1D
subgradient of `elvisObj1D F₀ F₁ x₀ x₁` at `y`. -/
theorem subgradient_elvisObj1D_of_normalCone {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    {y : ℝ} {ζ₀ ζ₁ : StrongDual ℝ EuclideanPlane}
    (hN₀ : ζ₀ ∈ VariationalAnalysis.dualNormalCone F₀
      ((gauge F₀ (xAxisPoint y - x₀))⁻¹ • (xAxisPoint y - x₀)))
    (hp₀ : gauge (VariationalAnalysis.oneSidedPolar F₀) ζ₀ = 1)
    (hN₁ : -ζ₁ ∈ VariationalAnalysis.dualNormalCone F₁
      ((gauge F₁ (x₁ - xAxisPoint y))⁻¹ • (x₁ - xAxisPoint y)))
    (hp₁ : gauge (VariationalAnalysis.oneSidedPolar F₁) (-ζ₁) = 1) :
    ∀ t : ℝ,
      elvisObj1D F₀ F₁ x₀ x₁ y + bisectionDelta ζ₀ ζ₁ * (t - y) ≤
        elvisObj1D F₀ F₁ x₀ x₁ t :=
  subgradient_elvisObj1D_of_subgradients
    ((mem_subdifferential_gauge_iff_mem_dualNormalCone_and_polar hF₀
      (xAxisPoint_sub_ne_zero_of_mem_lowerHalfPlane hx₀ y) ζ₀).2 ⟨hN₀, hp₀⟩)
    ((mem_subdifferential_gauge_iff_mem_dualNormalCone_and_polar hF₁
      (sub_xAxisPoint_ne_zero_of_mem_upperHalfPlane hx₁ y) (-ζ₁)).2 ⟨hN₁, hp₁⟩)

private lemma lt_elvisObj1D_of_subgradient_neg {f : ℝ → ℝ} {y δ : ℝ}
    (hsub : ∀ t : ℝ, f y + δ * (t - y) ≤ f t) (hδ : δ < 0) {t : ℝ} (ht : t < y) :
    f y < f t := by
  linarith [hsub t, mul_pos_of_neg_of_neg hδ (sub_neg.2 ht)]

/-- A negative 1D subgradient `δ < 0` forces every minimizer `y*` to satisfy `y ≤ y*`. -/
theorem le_minimizer_of_subgradient_neg {f : ℝ → ℝ} {y δ yStar : ℝ}
    (hsub : ∀ t : ℝ, f y + δ * (t - y) ≤ f t) (hδ : δ < 0)
    (hmin : IsMinOn f Set.univ yStar) :
    y ≤ yStar := by
  by_contra hlt
  exact (hmin (mem_univ y)).not_gt (lt_elvisObj1D_of_subgradient_neg hsub hδ (not_le.1 hlt))

private lemma lt_elvisObj1D_of_subgradient_pos {f : ℝ → ℝ} {y δ : ℝ}
    (hsub : ∀ t : ℝ, f y + δ * (t - y) ≤ f t) (hδ : 0 < δ) {t : ℝ} (ht : y < t) :
    f y < f t := by
  linarith [hsub t, mul_pos hδ (sub_pos.2 ht)]

/-- A positive 1D subgradient `0 < δ` forces every minimizer `y*` to satisfy `y* ≤ y`. -/
theorem minimizer_le_of_subgradient_pos {f : ℝ → ℝ} {y δ yStar : ℝ}
    (hsub : ∀ t : ℝ, f y + δ * (t - y) ≤ f t) (hδ : 0 < δ)
    (hmin : IsMinOn f Set.univ yStar) :
    yStar ≤ y := by
  by_contra hlt
  exact (hmin (mem_univ y)).not_gt (lt_elvisObj1D_of_subgradient_pos hsub hδ (not_le.1 hlt))

/-- When `|δ| ≤ ε`, the 1D subgradient inequality yields the approximate optimality bound
`f y - f t ≤ ε * |t - y|` for all `t : ℝ` (and exact optimality when `ε = 0`). -/
theorem approxMin_of_abs_subgradient_le {f : ℝ → ℝ} {y δ ε : ℝ}
    (hsub : ∀ t : ℝ, f y + δ * (t - y) ≤ f t) (hδ : |δ| ≤ ε) :
    ∀ t : ℝ, f y - f t ≤ ε * |t - y| := by
  intro t
  have h1 : f y - f t ≤ (-δ) * (t - y) := by linarith [hsub t]
  have h2 : (-δ) * (t - y) ≤ |δ| * |t - y| := by
    simpa only [abs_mul, abs_neg] using le_abs_self ((-δ) * (t - y))
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hδ (abs_nonneg _)))

/-- When `bisectionDelta ζ₀ ζ₁ = 0` for normal-cone dual vectors at `y`, `xAxisPoint y` is an
exact solution to `IsElvisSolution`. -/
theorem isElvisSolution_of_bisectionDelta_eq_zero {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    {y : ℝ} {ζ₀ ζ₁ : StrongDual ℝ EuclideanPlane}
    (hN₀ : ζ₀ ∈ VariationalAnalysis.dualNormalCone F₀
      ((gauge F₀ (xAxisPoint y - x₀))⁻¹ • (xAxisPoint y - x₀)))
    (hp₀ : gauge (VariationalAnalysis.oneSidedPolar F₀) ζ₀ = 1)
    (hN₁ : -ζ₁ ∈ VariationalAnalysis.dualNormalCone F₁
      ((gauge F₁ (x₁ - xAxisPoint y))⁻¹ • (x₁ - xAxisPoint y)))
    (hp₁ : gauge (VariationalAnalysis.oneSidedPolar F₁) (-ζ₁) = 1)
    (hδ : bisectionDelta ζ₀ ζ₁ = 0) :
    IsElvisSolution F₀ F₁ xAxisInterface x₀ x₁ (xAxisPoint y) := by
  rw [← isMinOn_elvisObj1D_iff_isElvisSolution]
  intro t _
  have hsub := subgradient_elvisObj1D_of_normalCone hF₀ hF₁ hx₀ hx₁ hN₀ hp₀ hN₁ hp₁ t
  rwa [hδ, zero_mul, add_zero] at hsub

/-! ### Repaired bisection iteration, linear convergence, and inverted brackets -/

/-- State of the 1D bisection method: bracket endpoints `(l, r)` together with a termination flag.
-/
@[ext]
structure BisectionBracket where
  /-- Left (or initial `x₀`-side) endpoint of the bracket. -/
  l : ℝ
  /-- Right (or initial `x₁`-side) endpoint of the bracket. -/
  r : ℝ
  /-- Whether the termination criterion `|δ| ≤ ε` has been met. -/
  terminated : Bool := false

/-- Midpoint `(b.l + b.r) / 2` of a `BisectionBracket`. -/
noncomputable def BisectionBracket.midpoint (b : BisectionBracket) : ℝ := (b.l + b.r) / 2

/-- Definitional unfolding of `BisectionBracket.midpoint`. -/
theorem BisectionBracket.midpoint_def (b : BisectionBracket) :
    b.midpoint = (b.l + b.r) / 2 := rfl

/-- Signed width `b.r - b.l` of a `BisectionBracket`. -/
noncomputable def BisectionBracket.width (b : BisectionBracket) : ℝ := b.r - b.l

/-- Definitional unfolding of `BisectionBracket.width`. -/
theorem BisectionBracket.width_def (b : BisectionBracket) :
    b.width = b.r - b.l := rfl

/-- Swap the endpoints `l` and `r` of a `BisectionBracket` while keeping `terminated`. -/
def BisectionBracket.swap (b : BisectionBracket) : BisectionBracket :=
  ⟨b.r, b.l, b.terminated⟩

/-- Definitional unfolding of `BisectionBracket.swap`. -/
theorem BisectionBracket.swap_def (b : BisectionBracket) :
    b.swap = ⟨b.r, b.l, b.terminated⟩ := rfl

/-- Left endpoint of `b.swap`. -/
@[simp, grind =]
theorem BisectionBracket.swap_l (b : BisectionBracket) : b.swap.l = b.r := rfl

/-- Right endpoint of `b.swap`. -/
@[simp, grind =]
theorem BisectionBracket.swap_r (b : BisectionBracket) : b.swap.r = b.l := rfl

/-- Termination flag of `b.swap`. -/
@[simp, grind =]
theorem BisectionBracket.swap_terminated (b : BisectionBracket) :
    b.swap.terminated = b.terminated := rfl

/-- Swapping preserves the midpoint. -/
@[simp, grind =]
theorem BisectionBracket.swap_midpoint (b : BisectionBracket) :
    b.swap.midpoint = b.midpoint := by
  rw [BisectionBracket.midpoint_def, BisectionBracket.midpoint_def,
    BisectionBracket.swap_l, BisectionBracket.swap_r, add_comm]

/-- Swapping twice is the identity. -/
@[simp, grind =]
theorem BisectionBracket.swap_swap (b : BisectionBracket) : b.swap.swap = b := rfl

/-- Bisection update for a bracket `(l, r)` with midpoint `y = (l + r) / 2`, tolerance `ε`, and
subgradient `δ`:
- if `b.terminated`, keep `b`;
- if `δ < -ε`, keep the right half `(y, r)` (`l' = y, r' = r`);
- if `δ > ε`, keep the left half `(l, y)` (`l' = l, r' = y`);
- otherwise (`|δ| ≤ ε`), halt with `terminated = true`. -/
noncomputable def bisectionStep (ε δ : ℝ) (b : BisectionBracket) : BisectionBracket :=
  if b.terminated then b
  else if δ < -ε then ⟨b.midpoint, b.r, false⟩
  else if ε < δ then ⟨b.l, b.midpoint, false⟩
  else ⟨b.l, b.r, true⟩

/-- Definitional unfolding of `bisectionStep`. -/
theorem bisectionStep_def (ε δ : ℝ) (b : BisectionBracket) :
    bisectionStep ε δ b =
      if b.terminated then b
      else if δ < -ε then ⟨b.midpoint, b.r, false⟩
      else if ε < δ then ⟨b.l, b.midpoint, false⟩
      else ⟨b.l, b.r, true⟩ := rfl

/-- Once terminated, `bisectionStep` leaves the bracket unchanged. -/
@[simp, grind =]
theorem bisectionStep_of_terminated (ε δ : ℝ) {b : BisectionBracket}
    (hb : b.terminated = true) :
    bisectionStep ε δ b = b := by
  simp [bisectionStep_def, hb]

/-- When `b.terminated = false` and `δ < -ε`, `bisectionStep` returns
`⟨b.midpoint, b.r, false⟩`. -/
theorem bisectionStep_of_lt_neg {ε δ : ℝ} {b : BisectionBracket}
    (hb : b.terminated = false) (hδ : δ < -ε) :
    bisectionStep ε δ b = ⟨b.midpoint, b.r, false⟩ := by
  rw [bisectionStep_def]
  split_ifs <;> simp_all

/-- When `b.terminated = false`, `0 ≤ ε`, and `ε < δ`, `bisectionStep` returns
`⟨b.l, b.midpoint, false⟩`. -/
theorem bisectionStep_of_gt {ε δ : ℝ} {b : BisectionBracket}
    (hb : b.terminated = false) (hε : 0 ≤ ε) (hδ : ε < δ) :
    bisectionStep ε δ b = ⟨b.l, b.midpoint, false⟩ := by
  rw [bisectionStep_def]
  split_ifs <;> simp_all; linarith

/-- When `b.terminated = false` and `|δ| ≤ ε`, `bisectionStep` halts at
`⟨b.l, b.r, true⟩`. -/
theorem bisectionStep_of_abs_le {ε δ : ℝ} {b : BisectionBracket}
    (hb : b.terminated = false) (hδ : |δ| ≤ ε) :
    bisectionStep ε δ b = ⟨b.l, b.r, true⟩ := by
  rw [bisectionStep_def]
  have hbd := abs_le.1 hδ
  split_ifs <;> simp_all <;> linarith

/-- Bisection iterate sequence starting from `(l₀, r₀)` driven by dual sequences `ζ₀, ζ₁`. -/
noncomputable def bisectionSeq (ε l₀ r₀ : ℝ)
    (ζ₀ ζ₁ : ℕ → StrongDual ℝ EuclideanPlane) : ℕ → BisectionBracket
  | 0 => ⟨l₀, r₀, false⟩
  | k + 1 =>
    let b := bisectionSeq ε l₀ r₀ ζ₀ ζ₁ k
    bisectionStep ε (bisectionDelta (ζ₀ k) (ζ₁ k)) b

/-- Initial bracket of `bisectionSeq`. -/
@[simp, grind =]
theorem bisectionSeq_zero (ε l₀ r₀ : ℝ) (ζ₀ ζ₁ : ℕ → StrongDual ℝ EuclideanPlane) :
    bisectionSeq ε l₀ r₀ ζ₀ ζ₁ 0 = ⟨l₀, r₀, false⟩ := rfl

/-- Recursive step of `bisectionSeq`. -/
@[simp, grind =]
theorem bisectionSeq_succ (ε l₀ r₀ : ℝ) (ζ₀ ζ₁ : ℕ → StrongDual ℝ EuclideanPlane) (k : ℕ) :
    bisectionSeq ε l₀ r₀ ζ₀ ζ₁ (k + 1) =
      bisectionStep ε (bisectionDelta (ζ₀ k) (ζ₁ k)) (bisectionSeq ε l₀ r₀ ζ₀ ζ₁ k) := rfl

/-- Once `bisectionSeq` terminates at step `k`, all later iterates remain equal to step `k`. -/
theorem bisectionSeq_eq_of_terminated {ε l₀ r₀ : ℝ}
    {ζ₀ ζ₁ : ℕ → StrongDual ℝ EuclideanPlane} {k : ℕ}
    (hk : (bisectionSeq ε l₀ r₀ ζ₀ ζ₁ k).terminated = true) :
    ∀ m : ℕ, k ≤ m → bisectionSeq ε l₀ r₀ ζ₀ ζ₁ m = bisectionSeq ε l₀ r₀ ζ₀ ζ₁ k := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, bisectionSeq_succ, ih (Nat.le_add_right k d),
      bisectionStep_of_terminated _ _ hk]

/-- Constructive dual selector built from `exists_bisectionSubgradients` via `Classical.choose`.
-/
noncomputable def chooseBisectionSubgradients
    {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    (y : ℝ) : StrongDual ℝ EuclideanPlane × StrongDual ℝ EuclideanPlane :=
  let h := exists_bisectionSubgradients hF₀ hF₁ hx₀ hx₁ y
  (h.choose, h.choose_spec.choose)

/-- The dual pair returned by `chooseBisectionSubgradients` satisfies the normal-cone and
unit-polar-gauge optimality conditions at `y`. -/
theorem chooseBisectionSubgradients_spec
    {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    (y : ℝ) :
    let ζ := chooseBisectionSubgradients hF₀ hF₁ hx₀ hx₁ y
    ζ.1 ∈ VariationalAnalysis.dualNormalCone F₀
        ((gauge F₀ (xAxisPoint y - x₀))⁻¹ • (xAxisPoint y - x₀)) ∧
      gauge (VariationalAnalysis.oneSidedPolar F₀) ζ.1 = 1 ∧
    -ζ.2 ∈ VariationalAnalysis.dualNormalCone F₁
        ((gauge F₁ (x₁ - xAxisPoint y))⁻¹ • (x₁ - xAxisPoint y)) ∧
      gauge (VariationalAnalysis.oneSidedPolar F₁) (-ζ.2) = 1 :=
  (exists_bisectionSubgradients hF₀ hF₁ hx₀ hx₁ y).choose_spec.choose_spec

/-- Explicit constructive realization of `bisectionSeq` obtained by evaluating
`chooseBisectionSubgradients` at each iterate midpoint. -/
noncomputable def bisectionSeqChosen
    {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    (ε l₀ r₀ : ℝ) : ℕ → BisectionBracket
  | 0 => ⟨l₀, r₀, false⟩
  | k + 1 =>
    let b := bisectionSeqChosen hF₀ hF₁ hx₀ hx₁ ε l₀ r₀ k
    let ζ := chooseBisectionSubgradients hF₀ hF₁ hx₀ hx₁ b.midpoint
    bisectionStep ε (bisectionDelta ζ.1 ζ.2) b

/-- Initial bracket of `bisectionSeqChosen`. -/
@[simp, grind =]
theorem bisectionSeqChosen_zero
    {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    (ε l₀ r₀ : ℝ) :
    bisectionSeqChosen hF₀ hF₁ hx₀ hx₁ ε l₀ r₀ 0 = ⟨l₀, r₀, false⟩ := rfl

/-- Recursive step of `bisectionSeqChosen`. -/
@[simp, grind =]
theorem bisectionSeqChosen_succ
    {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    (ε l₀ r₀ : ℝ) (k : ℕ) :
    bisectionSeqChosen hF₀ hF₁ hx₀ hx₁ ε l₀ r₀ (k + 1) =
      let b := bisectionSeqChosen hF₀ hF₁ hx₀ hx₁ ε l₀ r₀ k
      let ζ := chooseBisectionSubgradients hF₀ hF₁ hx₀ hx₁ b.midpoint
      bisectionStep ε (bisectionDelta ζ.1 ζ.2) b := rfl

private noncomputable def chosenSeqDuals
    {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    (ε l₀ r₀ : ℝ) (k : ℕ) : StrongDual ℝ EuclideanPlane × StrongDual ℝ EuclideanPlane :=
  chooseBisectionSubgradients hF₀ hF₁ hx₀ hx₁
    (bisectionSeqChosen hF₀ hF₁ hx₀ hx₁ ε l₀ r₀ k).midpoint

private theorem bisectionSeqChosen_eq_bisectionSeq
    {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    (ε l₀ r₀ : ℝ) (k : ℕ) :
    bisectionSeqChosen hF₀ hF₁ hx₀ hx₁ ε l₀ r₀ k =
      bisectionSeq ε l₀ r₀
        (fun i ↦ (chosenSeqDuals hF₀ hF₁ hx₀ hx₁ ε l₀ r₀ i).1)
        (fun i ↦ (chosenSeqDuals hF₀ hF₁ hx₀ hx₁ ε l₀ r₀ i).2) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bisectionSeqChosen, bisectionSeq_succ, ← ih]
    rfl

private theorem abs_midpoint_sub_le_half_width {l r yStar : ℝ}
    (hy : yStar ∈ Set.Icc l r) :
    |(l + r) / 2 - yStar| ≤ (r - l) / 2 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [hy.1, hy.2]

private theorem tendsto_zero_of_bound_div_pow {f : ℕ → ℝ} {d₀ : ℝ}
    (hf_nonneg : ∀ k : ℕ, 0 ≤ f k) (hf_le : ∀ k : ℕ, f k ≤ d₀ / 2 ^ k) :
    Tendsto f atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ d₀ * (1 / 2 : ℝ) ^ k) atTop (𝓝 (d₀ * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [mul_zero] at hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow hf_nonneg fun k ↦ ?_
  calc f k ≤ d₀ / 2 ^ k := hf_le k
    _ = d₀ * (1 / 2 : ℝ) ^ k := by rw [div_eq_mul_inv, one_div, inv_pow]

/-- Step-3 normal-cone and unit-polar-gauge condition along a bisection bracket sequence `b`. -/
def BisectionStepValid (F₀ F₁ : Set EuclideanPlane) (x₀ x₁ : EuclideanPlane)
    (b : ℕ → BisectionBracket) (ζ₀ ζ₁ : ℕ → StrongDual ℝ EuclideanPlane) : Prop :=
  ∀ k : ℕ, (b k).terminated = false →
    ζ₀ k ∈ VariationalAnalysis.dualNormalCone F₀
        ((gauge F₀ (xAxisPoint (b k).midpoint - x₀))⁻¹ • (xAxisPoint (b k).midpoint - x₀)) ∧
      gauge (VariationalAnalysis.oneSidedPolar F₀) (ζ₀ k) = 1 ∧
    -ζ₁ k ∈ VariationalAnalysis.dualNormalCone F₁
        ((gauge F₁ (x₁ - xAxisPoint (b k).midpoint))⁻¹ • (x₁ - xAxisPoint (b k).midpoint)) ∧
      gauge (VariationalAnalysis.oneSidedPolar F₁) (-ζ₁ k) = 1

/-- Definitional unfolding of `BisectionStepValid`. -/
theorem bisectionStepValid_def (F₀ F₁ : Set EuclideanPlane) (x₀ x₁ : EuclideanPlane)
    (b : ℕ → BisectionBracket) (ζ₀ ζ₁ : ℕ → StrongDual ℝ EuclideanPlane) :
    BisectionStepValid F₀ F₁ x₀ x₁ b ζ₀ ζ₁ ↔
      ∀ k : ℕ, (b k).terminated = false →
        ζ₀ k ∈ VariationalAnalysis.dualNormalCone F₀
            ((gauge F₀ (xAxisPoint (b k).midpoint - x₀))⁻¹ •
              (xAxisPoint (b k).midpoint - x₀)) ∧
          gauge (VariationalAnalysis.oneSidedPolar F₀) (ζ₀ k) = 1 ∧
        -ζ₁ k ∈ VariationalAnalysis.dualNormalCone F₁
            ((gauge F₁ (x₁ - xAxisPoint (b k).midpoint))⁻¹ •
              (x₁ - xAxisPoint (b k).midpoint)) ∧
          gauge (VariationalAnalysis.oneSidedPolar F₁) (-ζ₁ k) = 1 :=
  Iff.rfl

/-- Linear convergence invariant for an increasing bracket sequence `(l^k < r^k)`. -/
def BisectionLinearBound (F₀ F₁ : Set EuclideanPlane) (x₀ x₁ : EuclideanPlane)
    (ε : ℝ) (b : ℕ → BisectionBracket) (d₀ yStar : ℝ) : Prop :=
  (∀ k : ℕ, (b k).l < (b k).r ∧ yStar ∈ Set.Icc (b k).l (b k).r) ∧
    (∀ k : ℕ, (b k).terminated = false →
      (b k).r - (b k).l = d₀ / 2 ^ k ∧
        |(b k).midpoint - yStar| ≤ d₀ / 2 ^ (k + 1) ∧
        |(b k).midpoint - yStar| ≤ d₀ / 2 ^ k ∧
        ‖xAxisPoint (b k).midpoint - xAxisPoint yStar‖ ≤ d₀ / 2 ^ k) ∧
    (∀ k : ℕ, (b k).terminated = false → (b (k + 1)).terminated = true →
      ∀ t : ℝ, elvisObj1D F₀ F₁ x₀ x₁ (b k).midpoint - elvisObj1D F₀ F₁ x₀ x₁ t ≤
        ε * |t - (b k).midpoint|) ∧
    ((∀ k : ℕ, (b k).terminated = false) →
      Tendsto (fun k : ℕ ↦ |(b k).midpoint - yStar|) atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ ‖xAxisPoint (b k).midpoint - xAxisPoint yStar‖) atTop (𝓝 0))

/-- Definitional unfolding of `BisectionLinearBound`. -/
theorem bisectionLinearBound_def (F₀ F₁ : Set EuclideanPlane) (x₀ x₁ : EuclideanPlane)
    (ε : ℝ) (b : ℕ → BisectionBracket) (d₀ yStar : ℝ) :
    BisectionLinearBound F₀ F₁ x₀ x₁ ε b d₀ yStar ↔
      (∀ k : ℕ, (b k).l < (b k).r ∧ yStar ∈ Set.Icc (b k).l (b k).r) ∧
        (∀ k : ℕ, (b k).terminated = false →
          (b k).r - (b k).l = d₀ / 2 ^ k ∧
            |(b k).midpoint - yStar| ≤ d₀ / 2 ^ (k + 1) ∧
            |(b k).midpoint - yStar| ≤ d₀ / 2 ^ k ∧
            ‖xAxisPoint (b k).midpoint - xAxisPoint yStar‖ ≤ d₀ / 2 ^ k) ∧
        (∀ k : ℕ, (b k).terminated = false → (b (k + 1)).terminated = true →
          ∀ t : ℝ, elvisObj1D F₀ F₁ x₀ x₁ (b k).midpoint - elvisObj1D F₀ F₁ x₀ x₁ t ≤
            ε * |t - (b k).midpoint|) ∧
        ((∀ k : ℕ, (b k).terminated = false) →
          Tendsto (fun k : ℕ ↦ |(b k).midpoint - yStar|) atTop (𝓝 0) ∧
            Tendsto (fun k : ℕ ↦ ‖xAxisPoint (b k).midpoint - xAxisPoint yStar‖) atTop (𝓝 0)) :=
  Iff.rfl

/-- **Bracket & Halving Invariant and Linear Convergence**: starting from any enclosing bracket
`l₀ ≤ y* ≤ r₀` with `l₀ < r₀` and `d₀ = r₀ - l₀`, for any sequence of valid dual vectors
`ζ₀, ζ₁`:
1. Every iterate keeps `l^k < r^k` and `y* ∈ [l^k, r^k]`;
2. While not terminated before step `k`, `r^k - l^k = d₀ / 2^k` and
   `‖xAxisPoint y^k - xAxisPoint y*‖ = |y^k - y*| ≤ d₀ / 2^(k+1) ≤ d₀ / 2^k`;
3. When termination occurs at step `k`, `y^k` is `ε`-optimal (`f(y^k) - f(t) ≤ ε |t - y^k|`);
4. If the algorithm never terminates (in particular for `ε = 0`), `|y^k - y*| → 0`. -/
theorem bisection_linear_convergence {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    {ε : ℝ} (hε : 0 ≤ ε) {l₀ r₀ : ℝ} (hlr : l₀ < r₀) {yStar : ℝ}
    (hyStar_min : IsMinOn (elvisObj1D F₀ F₁ x₀ x₁) Set.univ yStar)
    (hyStar_mem : yStar ∈ Set.Icc l₀ r₀)
    {ζ₀ ζ₁ : ℕ → StrongDual ℝ EuclideanPlane}
    (hstep : BisectionStepValid F₀ F₁ x₀ x₁ (bisectionSeq ε l₀ r₀ ζ₀ ζ₁) ζ₀ ζ₁) :
    BisectionLinearBound F₀ F₁ x₀ x₁ ε (bisectionSeq ε l₀ r₀ ζ₀ ζ₁) (r₀ - l₀) yStar := by
  let b := bisectionSeq ε l₀ r₀ ζ₀ ζ₁
  let d₀ := r₀ - l₀
  have hinv : ∀ k : ℕ,
      ((b k).l < (b k).r ∧ yStar ∈ Set.Icc (b k).l (b k).r) ∧
        ((b k).terminated = false → (b k).r - (b k).l = d₀ / 2 ^ k) := by
    intro k
    induction k with
    | zero => refine ⟨⟨hlr, hyStar_mem⟩, fun _ ↦ by simp [b, d₀]⟩
    | succ k ih =>
      rcases ih with ⟨⟨hlr_k, hy_k⟩, hw_k⟩
      change ((bisectionStep ε (bisectionDelta (ζ₀ k) (ζ₁ k)) (b k)).l <
          (bisectionStep ε (bisectionDelta (ζ₀ k) (ζ₁ k)) (b k)).r ∧
          yStar ∈ Set.Icc (bisectionStep ε (bisectionDelta (ζ₀ k) (ζ₁ k)) (b k)).l
            (bisectionStep ε (bisectionDelta (ζ₀ k) (ζ₁ k)) (b k)).r) ∧
        ((bisectionStep ε (bisectionDelta (ζ₀ k) (ζ₁ k)) (b k)).terminated = false →
          (bisectionStep ε (bisectionDelta (ζ₀ k) (ζ₁ k)) (b k)).r -
            (bisectionStep ε (bisectionDelta (ζ₀ k) (ζ₁ k)) (b k)).l = d₀ / 2 ^ (k + 1))
      cases hterm : (b k).terminated
      · obtain ⟨hN₀, hp₀, hN₁, hp₁⟩ := hstep k hterm
        have hsub := subgradient_elvisObj1D_of_normalCone hF₀ hF₁ hx₀ hx₁ hN₀ hp₀ hN₁ hp₁
        have hwk := hw_k hterm
        by_cases hlt : bisectionDelta (ζ₀ k) (ζ₁ k) < -ε
        · rw [bisectionStep_of_lt_neg hterm hlt]
          have hmid_le : (b k).midpoint ≤ yStar :=
            le_minimizer_of_subgradient_neg hsub (by linarith) hyStar_min
          refine ⟨⟨by rw [BisectionBracket.midpoint_def]; linarith, ⟨hmid_le, hy_k.2⟩⟩, fun _ ↦ ?_⟩
          rw [BisectionBracket.midpoint_def]
          calc (b k).r - ((b k).l + (b k).r) / 2 = ((b k).r - (b k).l) / 2 := by ring
            _ = (d₀ / 2 ^ k) / 2 := by rw [hwk]
            _ = d₀ / 2 ^ (k + 1) := by rw [pow_succ, div_div]
        · by_cases hgt : ε < bisectionDelta (ζ₀ k) (ζ₁ k)
          · rw [bisectionStep_of_gt hterm hε hgt]
            have hle_mid : yStar ≤ (b k).midpoint :=
              minimizer_le_of_subgradient_pos hsub (by linarith) hyStar_min
            refine ⟨⟨by rw [BisectionBracket.midpoint_def]; linarith, ⟨hy_k.1, hle_mid⟩⟩,
              fun _ ↦ ?_⟩
            rw [BisectionBracket.midpoint_def]
            calc ((b k).l + (b k).r) / 2 - (b k).l = ((b k).r - (b k).l) / 2 := by ring
              _ = (d₀ / 2 ^ k) / 2 := by rw [hwk]
              _ = d₀ / 2 ^ (k + 1) := by rw [pow_succ, div_div]
          · have habs : |bisectionDelta (ζ₀ k) (ζ₁ k)| ≤ ε :=
              abs_le.2 ⟨not_lt.1 hlt, not_lt.1 hgt⟩
            rw [bisectionStep_of_abs_le hterm habs]
            exact ⟨⟨hlr_k, hy_k⟩, fun hfalse ↦ by simp at hfalse⟩
      · rw [bisectionStep_of_terminated _ _ hterm]
        exact ⟨⟨hlr_k, hy_k⟩, fun hfalse ↦ by rw [hterm] at hfalse; cases hfalse⟩
  have h1 : ∀ k : ℕ, (b k).l < (b k).r ∧ yStar ∈ Set.Icc (b k).l (b k).r := fun k ↦ (hinv k).1
  have h2 : ∀ k : ℕ, (b k).terminated = false →
      (b k).r - (b k).l = d₀ / 2 ^ k ∧
        |(b k).midpoint - yStar| ≤ d₀ / 2 ^ (k + 1) ∧
        |(b k).midpoint - yStar| ≤ d₀ / 2 ^ k ∧
        ‖xAxisPoint (b k).midpoint - xAxisPoint yStar‖ ≤ d₀ / 2 ^ k := by
    intro k hk
    have hw := (hinv k).2 hk
    have hmid_le : |(b k).midpoint - yStar| ≤ d₀ / 2 ^ (k + 1) := by
      calc |(b k).midpoint - yStar| = |((b k).l + (b k).r) / 2 - yStar| := rfl
        _ ≤ ((b k).r - (b k).l) / 2 := abs_midpoint_sub_le_half_width (h1 k).2
        _ = (d₀ / 2 ^ k) / 2 := by rw [hw]
        _ = d₀ / 2 ^ (k + 1) := by rw [pow_succ, div_div]
    have hd0_nonneg : 0 ≤ d₀ := sub_nonneg.2 hlr.le
    have hpow_le : d₀ / 2 ^ (k + 1) ≤ d₀ / 2 ^ k :=
      div_le_div_of_nonneg_left hd0_nonneg (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
    have hle_k : |(b k).midpoint - yStar| ≤ d₀ / 2 ^ k := hmid_le.trans hpow_le
    refine ⟨hw, hmid_le, hle_k, ?_⟩
    rwa [norm_xAxisPoint_sub]
  have h3 : ∀ k : ℕ, (b k).terminated = false → (b (k + 1)).terminated = true →
      ∀ t : ℝ, elvisObj1D F₀ F₁ x₀ x₁ (b k).midpoint - elvisObj1D F₀ F₁ x₀ x₁ t ≤
        ε * |t - (b k).midpoint| := by
    intro k hk0 hk1
    obtain ⟨hN₀, hp₀, hN₁, hp₁⟩ := hstep k hk0
    have hsub := subgradient_elvisObj1D_of_normalCone hF₀ hF₁ hx₀ hx₁ hN₀ hp₀ hN₁ hp₁
    have habs : |bisectionDelta (ζ₀ k) (ζ₁ k)| ≤ ε := by
      have h1' : b (k + 1) = bisectionStep ε (bisectionDelta (ζ₀ k) (ζ₁ k)) (b k) :=
        bisectionSeq_succ ε l₀ r₀ ζ₀ ζ₁ k
      by_contra hnot
      rw [not_le, lt_abs] at hnot
      rcases hnot with hgt | hneg
      · rw [bisectionStep_of_gt hk0 hε hgt] at h1'; simp [h1'] at hk1
      · rw [bisectionStep_of_lt_neg hk0 (by linarith)] at h1'; simp [h1'] at hk1
    exact approxMin_of_abs_subgradient_le hsub habs
  refine ⟨h1, h2, h3, fun hnever ↦ ?_⟩
  have ht1 : Tendsto (fun k : ℕ ↦ |(b k).midpoint - yStar|) atTop (𝓝 0) :=
    tendsto_zero_of_bound_div_pow (fun _ ↦ abs_nonneg _) fun k ↦ (h2 k (hnever k)).2.2.1
  exact ⟨ht1, by simpa only [norm_xAxisPoint_sub] using ht1⟩

/-- Exact-tolerance (`ε = 0`) specialization of `bisection_linear_convergence`: if the algorithm
terminates at step `k`, `xAxisPoint (b k).midpoint` solves `IsElvisSolution`; if it never
terminates, `|(b k).midpoint - y*| → 0`. -/
theorem bisection_exact_convergence_of_zero_tol {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    {l₀ r₀ : ℝ} (hlr : l₀ < r₀) {yStar : ℝ}
    (hyStar_min : IsMinOn (elvisObj1D F₀ F₁ x₀ x₁) Set.univ yStar)
    (hyStar_mem : yStar ∈ Set.Icc l₀ r₀)
    {ζ₀ ζ₁ : ℕ → StrongDual ℝ EuclideanPlane}
    (hstep : BisectionStepValid F₀ F₁ x₀ x₁ (bisectionSeq 0 l₀ r₀ ζ₀ ζ₁) ζ₀ ζ₁) :
    let b := bisectionSeq 0 l₀ r₀ ζ₀ ζ₁
    (∀ k : ℕ, (b k).terminated = false → (b (k + 1)).terminated = true →
      IsElvisSolution F₀ F₁ xAxisInterface x₀ x₁ (xAxisPoint (b k).midpoint)) ∧
      ((∀ k : ℕ, (b k).terminated = false) →
        Tendsto (fun k : ℕ ↦ |(b k).midpoint - yStar|) atTop (𝓝 0)) := by
  have hconv := bisection_linear_convergence hF₀ hF₁ hx₀ hx₁ (le_refl (0 : ℝ)) hlr
    hyStar_min hyStar_mem hstep
  refine ⟨fun k hk0 hk1 ↦ ?_, fun hnever ↦ (hconv.2.2.2 hnever).1⟩
  rw [← isMinOn_elvisObj1D_iff_isElvisSolution]
  intro t _
  have happrox := hconv.2.2.1 k hk0 hk1 t
  rw [zero_mul] at happrox
  exact sub_nonpos.1 happrox

/-- Linear convergence of the constructive realization `bisectionSeqChosen` using
`exists_bisectionSubgradients` and `Classical.choose`. -/
theorem bisectionSeqChosen_linear_convergence {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    {ε : ℝ} (hε : 0 ≤ ε) {l₀ r₀ : ℝ} (hlr : l₀ < r₀) {yStar : ℝ}
    (hyStar_min : IsMinOn (elvisObj1D F₀ F₁ x₀ x₁) Set.univ yStar)
    (hyStar_mem : yStar ∈ Set.Icc l₀ r₀) :
    BisectionLinearBound F₀ F₁ x₀ x₁ ε
      (bisectionSeqChosen hF₀ hF₁ hx₀ hx₁ ε l₀ r₀) (r₀ - l₀) yStar := by
  let ζ₀ : ℕ → StrongDual ℝ EuclideanPlane :=
    fun k ↦ (chosenSeqDuals hF₀ hF₁ hx₀ hx₁ ε l₀ r₀ k).1
  let ζ₁ : ℕ → StrongDual ℝ EuclideanPlane :=
    fun k ↦ (chosenSeqDuals hF₀ hF₁ hx₀ hx₁ ε l₀ r₀ k).2
  have heq : ∀ k : ℕ, bisectionSeqChosen hF₀ hF₁ hx₀ hx₁ ε l₀ r₀ k =
      bisectionSeq ε l₀ r₀ ζ₀ ζ₁ k :=
    bisectionSeqChosen_eq_bisectionSeq hF₀ hF₁ hx₀ hx₁ ε l₀ r₀
  have hstep : BisectionStepValid F₀ F₁ x₀ x₁ (bisectionSeq ε l₀ r₀ ζ₀ ζ₁) ζ₀ ζ₁ := by
    intro k _
    rw [← heq k]
    exact chooseBisectionSubgradients_spec hF₀ hF₁ hx₀ hx₁
      (bisectionSeqChosen hF₀ hF₁ hx₀ hx₁ ε l₀ r₀ k).midpoint
  rw [funext heq]
  exact bisection_linear_convergence hF₀ hF₁ hx₀ hx₁ hε hlr hyStar_min hyStar_mem hstep

/-- Inverted bisection update for brackets `(l, r)` with `l > r` (arising when
`xAxisProj x₀ > xAxisProj x₁`), swapping the endpoint updates of `l` and `r` for `δ < -ε` and
`ε < δ` while preserving `[r, l]`. -/
noncomputable def bisectionStepInverted (ε δ : ℝ) (b : BisectionBracket) : BisectionBracket :=
  if b.terminated then b
  else if δ < -ε then ⟨b.l, b.midpoint, false⟩
  else if ε < δ then ⟨b.midpoint, b.r, false⟩
  else ⟨b.l, b.r, true⟩

/-- Definitional unfolding of `bisectionStepInverted`. -/
theorem bisectionStepInverted_def (ε δ : ℝ) (b : BisectionBracket) :
    bisectionStepInverted ε δ b =
      if b.terminated then b
      else if δ < -ε then ⟨b.l, b.midpoint, false⟩
      else if ε < δ then ⟨b.midpoint, b.r, false⟩
      else ⟨b.l, b.r, true⟩ := rfl

/-- Swapping endpoints conjugates `bisectionStepInverted` into `bisectionStep`. -/
theorem swap_bisectionStepInverted (ε δ : ℝ) (b : BisectionBracket) :
    (bisectionStepInverted ε δ b).swap = bisectionStep ε δ b.swap := by
  rw [bisectionStepInverted_def, bisectionStep_def, BisectionBracket.swap_terminated,
    BisectionBracket.swap_midpoint]
  split_ifs <;> rfl

/-- Inverted bisection iterate sequence starting from `(l₀, r₀)` with `l₀ > r₀`. -/
noncomputable def bisectionSeqInverted (ε l₀ r₀ : ℝ)
    (ζ₀ ζ₁ : ℕ → StrongDual ℝ EuclideanPlane) : ℕ → BisectionBracket
  | 0 => ⟨l₀, r₀, false⟩
  | k + 1 =>
    let b := bisectionSeqInverted ε l₀ r₀ ζ₀ ζ₁ k
    bisectionStepInverted ε (bisectionDelta (ζ₀ k) (ζ₁ k)) b

/-- Initial bracket of `bisectionSeqInverted`. -/
@[simp, grind =]
theorem bisectionSeqInverted_zero (ε l₀ r₀ : ℝ) (ζ₀ ζ₁ : ℕ → StrongDual ℝ EuclideanPlane) :
    bisectionSeqInverted ε l₀ r₀ ζ₀ ζ₁ 0 = ⟨l₀, r₀, false⟩ := rfl

/-- Recursive step of `bisectionSeqInverted`. -/
@[simp, grind =]
theorem bisectionSeqInverted_succ (ε l₀ r₀ : ℝ)
    (ζ₀ ζ₁ : ℕ → StrongDual ℝ EuclideanPlane) (k : ℕ) :
    bisectionSeqInverted ε l₀ r₀ ζ₀ ζ₁ (k + 1) =
      bisectionStepInverted ε (bisectionDelta (ζ₀ k) (ζ₁ k))
        (bisectionSeqInverted ε l₀ r₀ ζ₀ ζ₁ k) := rfl

/-- Endpoint-swapping identifies `bisectionSeqInverted ε l₀ r₀` with `bisectionSeq ε r₀ l₀`. -/
theorem swap_bisectionSeqInverted (ε l₀ r₀ : ℝ)
    (ζ₀ ζ₁ : ℕ → StrongDual ℝ EuclideanPlane) (k : ℕ) :
    (bisectionSeqInverted ε l₀ r₀ ζ₀ ζ₁ k).swap = bisectionSeq ε r₀ l₀ ζ₀ ζ₁ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bisectionSeqInverted_succ, bisectionSeq_succ, swap_bisectionStepInverted, ih]

/-- **Inverted-bracket linear convergence**: when `l₀ > r₀` and `y* ∈ [r₀, l₀]`,
`bisectionSeqInverted` preserves `r^k ≤ y* ≤ l^k`, halves `l^k - r^k = (l₀ - r₀) / 2^k` while
not terminated, and converges linearly at rate `(l₀ - r₀) / 2^(k+1)`. -/
theorem bisectionSeqInverted_linear_convergence {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    {ε : ℝ} (hε : 0 ≤ ε) {l₀ r₀ : ℝ} (hrl : r₀ < l₀) {yStar : ℝ}
    (hyStar_min : IsMinOn (elvisObj1D F₀ F₁ x₀ x₁) Set.univ yStar)
    (hyStar_mem : yStar ∈ Set.Icc r₀ l₀)
    {ζ₀ ζ₁ : ℕ → StrongDual ℝ EuclideanPlane}
    (hstep : BisectionStepValid F₀ F₁ x₀ x₁ (bisectionSeqInverted ε l₀ r₀ ζ₀ ζ₁) ζ₀ ζ₁) :
    BisectionLinearBound F₀ F₁ x₀ x₁ ε
      (fun k ↦ (bisectionSeqInverted ε l₀ r₀ ζ₀ ζ₁ k).swap) (l₀ - r₀) yStar := by
  have hstep' : BisectionStepValid F₀ F₁ x₀ x₁ (bisectionSeq ε r₀ l₀ ζ₀ ζ₁) ζ₀ ζ₁ := by
    intro k hk
    rw [← swap_bisectionSeqInverted, BisectionBracket.swap_terminated] at hk
    rw [← swap_bisectionSeqInverted, BisectionBracket.swap_midpoint]
    exact hstep k hk
  rw [show (fun k ↦ (bisectionSeqInverted ε l₀ r₀ ζ₀ ζ₁ k).swap) = bisectionSeq ε r₀ l₀ ζ₀ ζ₁ from
    funext (swap_bisectionSeqInverted ε l₀ r₀ ζ₀ ζ₁)]
  exact bisection_linear_convergence hF₀ hF₁ hx₀ hx₁ hε hrl hyStar_min hyStar_mem hstep'

/-! ### Enclosing bracket guarantees: universal coercivity and Y-axis symmetry -/

/-- Upper gauge bound from an inner open ball: if `Metric.ball 0 r ⊆ F` with `0 < r`, then
`gauge F z ≤ ‖z‖ / r`. -/
theorem gauge_le_div_of_ball_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} {r : ℝ} (hr : 0 < r) (hsub : Metric.ball (0 : E) r ⊆ F) (z : E) :
    gauge F z ≤ ‖z‖ / r := by
  rw [le_div_iff₀ hr, mul_comm]
  exact mul_gauge_le_norm hsub

/-- **Explicit universal coercivity bracket**: given inner ball bounds
`Metric.ball 0 r₀ ⊆ F₀`, `Metric.ball 0 r₁ ⊆ F₁` (`r₀, r₁ > 0`) and an outer ball bound
`F₀ ⊆ Metric.closedBall 0 R₀` (`R₀ > 0`), every minimizer `y*` of `elvisObj1D F₀ F₁ x₀ x₁` lies
strictly inside `[-B, B]` for `B := |x₀ 0| + R₀ * (‖x₀‖ / r₀ + ‖x₁‖ / r₁) + 1`. -/
theorem minimizer_mem_Icc_of_ball_bounds {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    {r₀ R₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hR₀ : 0 < R₀) (hr₁ : 0 < r₁)
    (hin₀ : Metric.ball (0 : EuclideanPlane) r₀ ⊆ F₀)
    (hout₀ : F₀ ⊆ Metric.closedBall (0 : EuclideanPlane) R₀)
    (hin₁ : Metric.ball (0 : EuclideanPlane) r₁ ⊆ F₁)
    (x₀ x₁ : EuclideanPlane) :
    let B : ℝ := |x₀ 0| + R₀ * (‖x₀‖ / r₀ + ‖x₁‖ / r₁) + 1;
    -B < B ∧ ∀ y : ℝ, IsMinOn (elvisObj1D F₀ F₁ x₀ x₁) Set.univ y → y ∈ Set.Icc (-B) B := by
  intro B
  have hB_pos : 0 < B := by positivity
  refine ⟨by linarith, fun y hymin ↦ ?_⟩
  have hF₀abs : Absorbent ℝ F₀ :=
    absorbent_nhds_zero
      (mem_interior_iff_mem_nhds.1 (VariationalAnalysis.isAdmissibleDynamics_iff.1 hF₀).2.2.2)
  have hcost_le : elvisObj1D F₀ F₁ x₀ x₁ y ≤ elvisObj1D F₀ F₁ x₀ x₁ 0 :=
    hymin (mem_univ (0 : ℝ))
  have h0_eq : xAxisPoint (0 : ℝ) = 0 := by ext i; fin_cases i <;> simp
  have h0_bound : elvisObj1D F₀ F₁ x₀ x₁ 0 ≤ ‖x₀‖ / r₀ + ‖x₁‖ / r₁ := by
    rw [elvisObj1D_eq, h0_eq, zero_sub, sub_zero]
    exact add_le_add (by simpa [norm_neg] using gauge_le_div_of_ball_subset hr₀ hin₀ (-x₀))
      (gauge_le_div_of_ball_subset hr₁ hin₁ x₁)
  have hy_low : ‖xAxisPoint y - x₀‖ / R₀ ≤ elvisObj1D F₀ F₁ x₀ x₁ y := by
    rw [elvisObj1D_eq]
    exact (le_gauge_of_subset_closedBall hF₀abs hR₀.le hout₀).trans
      (le_add_of_nonneg_right (gauge_nonneg _))
  have hnorm_ge : |y - x₀ 0| ≤ ‖xAxisPoint y - x₀‖ := by
    have h0 : |y - x₀ 0| = ‖(xAxisPoint y - x₀) 0‖ := by
      rw [PiLp.sub_apply, xAxisPoint_apply_zero, Real.norm_eq_abs]
    rw [h0]
    exact PiLp.norm_apply_le (xAxisPoint y - x₀) 0
  have hnorm_prod : |y - x₀ 0| ≤ R₀ * (‖x₀‖ / r₀ + ‖x₁‖ / r₁) :=
    hnorm_ge.trans ((div_le_iff₀' hR₀).1 (hy_low.trans (hcost_le.trans h0_bound)))
  have habs_y : |y| ≤ |x₀ 0| + R₀ * (‖x₀‖ / r₀ + ‖x₁‖ / r₁) := by
    linarith [abs_sub_abs_le_abs_sub y (x₀ 0)]
  have hlt : |y| < B := by dsimp [B]; linarith
  exact ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩

/-- **Universal coercivity bracket**: for arbitrary `F₀, F₁ ∈ C₀` and endpoints `x₀, x₁`,
there exist `L < R` such that every minimizer `y*` of `elvisObj1D F₀ F₁ x₀ x₁` lies in
`Set.Icc L R`. -/
theorem exists_enclosing_bracket {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    (x₀ x₁ : EuclideanPlane) :
    ∃ L R : ℝ, L < R ∧ ∀ y : ℝ, IsMinOn (elvisObj1D F₀ F₁ x₀ x₁) Set.univ y → y ∈ Set.Icc L R := by
  obtain ⟨r₀, hr₀, hin₀⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1
    (VariationalAnalysis.isAdmissibleDynamics_iff.1 hF₀).2.2.2)
  obtain ⟨r₁, hr₁, hin₁⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1
    (VariationalAnalysis.isAdmissibleDynamics_iff.1 hF₁).2.2.2)
  obtain ⟨R₀', hR₀'⟩ :=
    (VariationalAnalysis.isAdmissibleDynamics_iff.1 hF₀).2.1.subset_closedBall (0 : EuclideanPlane)
  let R₀ : ℝ := max R₀' 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R₀' 1)
  have hout₀ : F₀ ⊆ Metric.closedBall (0 : EuclideanPlane) R₀ :=
    hR₀'.trans (Metric.closedBall_subset_closedBall (le_max_left R₀' 1))
  have hmem := minimizer_mem_Icc_of_ball_bounds hF₀ hr₀ hR₀ hr₁ hin₀ hout₀ hin₁ x₀ x₁
  exact ⟨_, _, hmem.1, hmem.2⟩

/-- Reflection across the $Y$-axis `(u 0, u 1) ↦ (-u 0, u 1)` on `EuclideanPlane`. -/
noncomputable def xReflect : EuclideanPlane ≃ₗᵢ[ℝ] EuclideanPlane where
  toFun u := !₂[-u 0, u 1]
  invFun u := !₂[-u 0, u 1]
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv u := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp; ring
  map_smul' a u := by ext i; fin_cases i <;> simp
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp

/-- Zero-th coordinate of `xReflect u`. -/
@[simp, grind =]
theorem xReflect_apply_zero (u : EuclideanPlane) : xReflect u 0 = -u 0 := rfl

/-- First coordinate of `xReflect u`. -/
@[simp, grind =]
theorem xReflect_apply_one (u : EuclideanPlane) : xReflect u 1 = u 1 := rfl

/-- `xReflect` is an involution. -/
@[simp, grind =]
theorem xReflect_xReflect (u : EuclideanPlane) : xReflect (xReflect u) = u :=
  xReflect.left_inv u

/-- Gauge invariance under $Y$-axis reflection symmetry. -/
theorem gauge_xReflect {F : Set EuclideanPlane} (hFsym : ∀ u ∈ F, xReflect u ∈ F)
    (z : EuclideanPlane) :
    gauge F (xReflect z) = gauge F z := by
  have hmem : ∀ t : ℝ, t⁻¹ • xReflect z ∈ F ↔ t⁻¹ • z ∈ F := fun t ↦ by
    constructor <;> intro h
    · simpa [xReflect.map_smul] using hFsym _ h
    · simpa [xReflect.map_smul] using hFsym _ h
  rw [gauge_def', gauge_def']
  congr 1
  ext t
  exact and_congr_right fun _ ↦ hmem t

private lemma convex_combo_xReflect {a b v : ℝ} (hb : b ≠ 0) (hab : |a| ≤ |b|) :
    let t : ℝ := (1 + a / b) / 2
    0 ≤ t ∧ 0 ≤ 1 - t ∧ t + (1 - t) = 1 ∧
      t • !₂[b, v] + (1 - t) • xReflect !₂[b, v] = !₂[a, v] := by
  have hbd : -1 ≤ a / b ∧ a / b ≤ 1 := abs_le.1 (by rwa [abs_div, div_le_one (abs_pos.2 hb)])
  refine ⟨by linarith, by linarith, by ring, ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, xReflect_apply_zero, mul_neg]
    have h1 : (1 + a / b) / 2 * b + -((1 - (1 + a / b) / 2) * b) = (a / b) * b := by ring
    rwa [div_mul_cancel₀ _ hb] at h1
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, xReflect_apply_one]; ring

/-- Monotonicity of the gauge in `|a|` under $Y$-axis reflection symmetry. -/
theorem gauge_le_of_xReflect_of_abs_le {F : Set EuclideanPlane}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    (hFsym : ∀ u ∈ F, xReflect u ∈ F) {a b v : ℝ} (hab : |a| ≤ |b|) :
    gauge F !₂[a, v] ≤ gauge F !₂[b, v] := by
  by_cases hb : b = 0
  · subst hb
    have ha : a = 0 := abs_nonpos_iff.1 (by simpa using hab)
    subst ha
    exact le_rfl
  · obtain ⟨ht0, ht1, hsum, hcomb⟩ := convex_combo_xReflect (v := v) hb hab
    rw [← hcomb]
    have hconv := (VariationalAnalysis.convexOn_gauge hF).2
      (mem_univ !₂[b, v]) (mem_univ (xReflect !₂[b, v])) ht0 ht1 hsum
    have hxref : gauge F (xReflect !₂[b, v]) = gauge F !₂[b, v] := gauge_xReflect hFsym !₂[b, v]
    simp only [smul_eq_mul] at hconv
    calc gauge F (((1 + a / b) / 2) • !₂[b, v] + (1 - (1 + a / b) / 2) • xReflect !₂[b, v])
        ≤ (1 + a / b) / 2 * gauge F !₂[b, v] +
            (1 - (1 + a / b) / 2) * gauge F (xReflect !₂[b, v]) := hconv
      _ = gauge F !₂[b, v] := by rw [hxref]; ring

/-- Strict monotonicity of the gauge in `|a|` under $Y$-axis reflection symmetry and strict
convexity of `F`. -/
theorem gauge_lt_of_xReflect_of_abs_lt {F : Set EuclideanPlane}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    (hFsc : StrictConvex ℝ F) (hFsym : ∀ u ∈ F, xReflect u ∈ F)
    {a b v : ℝ} (hab : |a| < |b|) :
    gauge F !₂[a, v] < gauge F !₂[b, v] := by
  have hb : b ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hab; linarith [abs_nonneg a]
  have hvec_ne : (!₂[b, v] : EuclideanPlane) ≠ 0 := fun h0 ↦
    hb (by simpa using congrArg (fun z : EuclideanPlane ↦ z 0) h0)
  let g : ℝ := gauge F !₂[b, v]
  have hg_pos : 0 < g := (VariationalAnalysis.gauge_pos_iff hF _).2 hvec_ne
  let uPlus : EuclideanPlane := g⁻¹ • !₂[b, v]
  let uMinus : EuclideanPlane := xReflect uPlus
  have huPlus_mem : uPlus ∈ F := by
    obtain ⟨w, hw, hweq⟩ := VariationalAnalysis.mem_gauge_smul_self hF !₂[b, v]
    have hweq' : g • w = !₂[b, v] := hweq
    have hu_eq : uPlus = w := by
      dsimp [uPlus]; conv_lhs => rhs; rw [← hweq']
      rw [smul_smul, inv_mul_cancel₀ hg_pos.ne', one_smul]
    rwa [hu_eq]
  have hu_ne : uPlus ≠ uMinus := fun heq ↦ by
    have h0 := congrArg (fun z : EuclideanPlane ↦ z 0) heq
    have hp0 : uPlus 0 = g⁻¹ * b := by simp [uPlus]
    have hm0 : uMinus 0 = -(g⁻¹ * b) := by simp [uMinus, uPlus]
    rw [hp0, hm0] at h0
    rcases mul_eq_zero.1 (by linarith : g⁻¹ * b = 0) with hg0 | hb0
    · exact inv_ne_zero hg_pos.ne' hg0
    · exact hb hb0
  have hdiv : |a / b| < 1 := by rwa [abs_div, div_lt_one (abs_pos.2 hb)]
  have hbd := abs_lt.1 hdiv
  let t : ℝ := (1 + a / b) / 2
  have hint_mem : t • uPlus + (1 - t) • uMinus ∈ interior F :=
    hFsc huPlus_mem (hFsym uPlus huPlus_mem) hu_ne (by dsimp [t]; linarith)
      (by dsimp [t]; linarith) (by ring)
  obtain ⟨_, _, _, hcomb⟩ := convex_combo_xReflect (v := v) hb hab.le
  have hcomb' : t • uPlus + (1 - t) • uMinus = g⁻¹ • !₂[a, v] := by
    dsimp [uPlus, uMinus]
    calc t • (g⁻¹ • !₂[b, v]) + (1 - t) • xReflect (g⁻¹ • !₂[b, v])
        = g⁻¹ • (t • !₂[b, v] + (1 - t) • xReflect !₂[b, v]) := by
          rw [smul_add, smul_comm t g⁻¹, xReflect.map_smul, smul_comm (1 - t) g⁻¹]
      _ = g⁻¹ • !₂[a, v] := by rw [hcomb]
  rw [hcomb'] at hint_mem
  have hlt1 : gauge F (g⁻¹ • !₂[a, v]) < 1 := by
    rw [gauge_lt_one_iff_mem_interior
      (VariationalAnalysis.isAdmissibleDynamics_iff.1 hF).2.2.1
      (mem_interior_iff_mem_nhds.1 (VariationalAnalysis.isAdmissibleDynamics_iff.1 hF).2.2.2)]
    exact hint_mem
  rw [gauge_smul_of_nonneg (inv_nonneg.2 hg_pos.le), smul_eq_mul, inv_mul_lt_iff₀ hg_pos,
    mul_one] at hlt1
  exact hlt1

private lemma xAxisPoint_sub_eq_vec (y : ℝ) (x₀ : EuclideanPlane) :
    xAxisPoint y - x₀ = !₂[y - x₀ 0, -x₀ 1] := by ext i; fin_cases i <;> simp

private lemma sub_xAxisPoint_eq_vec (x₁ : EuclideanPlane) (y : ℝ) :
    x₁ - xAxisPoint y = !₂[x₁ 0 - y, x₁ 1] := by ext i; fin_cases i <;> simp

private lemma abs_sub_le_of_le_of_le {y b x : ℝ} (hyb : y ≤ b) (hbx : b ≤ x) :
    |b - x| ≤ |y - x| := by
  rw [abs_of_nonpos (sub_nonpos.2 hbx), abs_of_nonpos (sub_nonpos.2 (hyb.trans hbx))]; linarith

private lemma abs_sub_le_of_le_of_le' {y b x : ℝ} (hxb : x ≤ b) (hby : b ≤ y) :
    |b - x| ≤ |y - x| := by
  rw [abs_of_nonneg (sub_nonneg.2 hxb), abs_of_nonneg (sub_nonneg.2 (hxb.trans hby))]; linarith

/-- Under $Y$-axis reflection symmetry of `F₀` and `F₁`, `elvisObj1D F₀ F₁ x₀ x₁` decreases
monotonically toward `[min (x₀ 0) (x₁ 0), max (x₀ 0) (x₁ 0)]` from outside. -/
theorem elvisObj1D_le_of_xReflect {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    (hF₀sym : ∀ u ∈ F₀, xReflect u ∈ F₀) (hF₁sym : ∀ u ∈ F₁, xReflect u ∈ F₁)
    (x₀ x₁ : EuclideanPlane) :
    (∀ y : ℝ, y ≤ min (x₀ 0) (x₁ 0) →
      elvisObj1D F₀ F₁ x₀ x₁ (min (x₀ 0) (x₁ 0)) ≤ elvisObj1D F₀ F₁ x₀ x₁ y) ∧
    (∀ y : ℝ, max (x₀ 0) (x₁ 0) ≤ y →
      elvisObj1D F₀ F₁ x₀ x₁ (max (x₀ 0) (x₁ 0)) ≤ elvisObj1D F₀ F₁ x₀ x₁ y) := by
  constructor
  · intro y hy
    rw [elvisObj1D_eq, elvisObj1D_eq, xAxisPoint_sub_eq_vec, xAxisPoint_sub_eq_vec,
      sub_xAxisPoint_eq_vec, sub_xAxisPoint_eq_vec]
    exact add_le_add
      (gauge_le_of_xReflect_of_abs_le hF₀ hF₀sym (abs_sub_le_of_le_of_le hy (min_le_left _ _)))
      (gauge_le_of_xReflect_of_abs_le hF₁ hF₁sym
        (by simpa only [abs_sub_comm (x₁ 0)] using abs_sub_le_of_le_of_le hy (min_le_right _ _)))
  · intro y hy
    rw [elvisObj1D_eq, elvisObj1D_eq, xAxisPoint_sub_eq_vec, xAxisPoint_sub_eq_vec,
      sub_xAxisPoint_eq_vec, sub_xAxisPoint_eq_vec]
    exact add_le_add
      (gauge_le_of_xReflect_of_abs_le hF₀ hF₀sym (abs_sub_le_of_le_of_le' (le_max_left _ _) hy))
      (gauge_le_of_xReflect_of_abs_le hF₁ hF₁sym
        (by simpa only [abs_sub_comm (x₁ 0)] using abs_sub_le_of_le_of_le' (le_max_right _ _) hy))

/-- Under $Y$-axis reflection symmetry of `F₀, F₁ ∈ C₀` (without requiring strict convexity),
there exists a minimizer `y* ∈ [min (x₀ 0) (x₁ 0), max (x₀ 0) (x₁ 0)]`. -/
theorem exists_minimizer_mem_Icc_of_xReflect {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    (hF₀sym : ∀ u ∈ F₀, xReflect u ∈ F₀) (hF₁sym : ∀ u ∈ F₁, xReflect u ∈ F₁)
    (x₀ x₁ : EuclideanPlane) :
    ∃ yStar : ℝ, IsMinOn (elvisObj1D F₀ F₁ x₀ x₁) Set.univ yStar ∧
      yStar ∈ Set.Icc (min (x₀ 0) (x₁ 0)) (max (x₀ 0) (x₁ 0)) := by
  obtain ⟨y, hy⟩ := exists_isMinOn_elvisObj1D hF₀ hF₁ x₀ x₁
  have hmono := elvisObj1D_le_of_xReflect hF₀ hF₁ hF₀sym hF₁sym x₀ x₁
  let L : ℝ := min (x₀ 0) (x₁ 0)
  let R : ℝ := max (x₀ 0) (x₁ 0)
  by_cases hyL : y < L
  · exact ⟨L, fun t ht ↦ (hmono.1 y hyL.le).trans (hy ht), left_mem_Icc.2 min_le_max⟩
  · by_cases hyR : R < y
    · exact ⟨R, fun t ht ↦ (hmono.2 y hyR.le).trans (hy ht), right_mem_Icc.2 min_le_max⟩
    · exact ⟨y, hy, ⟨not_lt.1 hyL, not_lt.1 hyR⟩⟩

private lemma elvisObj1D_lt_of_abs_lt {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    (hFsc : StrictConvex ℝ F₀ ∨ StrictConvex ℝ F₁)
    (hF₀sym : ∀ u ∈ F₀, xReflect u ∈ F₀) (hF₁sym : ∀ u ∈ F₁, xReflect u ∈ F₁)
    {x₀ x₁ : EuclideanPlane} {z y : ℝ}
    (h0 : |z - x₀ 0| < |y - x₀ 0|) (h1 : |x₁ 0 - z| < |x₁ 0 - y|) :
    elvisObj1D F₀ F₁ x₀ x₁ z < elvisObj1D F₀ F₁ x₀ x₁ y := by
  rw [elvisObj1D_eq, elvisObj1D_eq, xAxisPoint_sub_eq_vec, xAxisPoint_sub_eq_vec,
    sub_xAxisPoint_eq_vec, sub_xAxisPoint_eq_vec]
  rcases hFsc with hF₀sc | hF₁sc
  · exact add_lt_add_of_lt_of_le (gauge_lt_of_xReflect_of_abs_lt hF₀ hF₀sc hF₀sym h0)
      (gauge_le_of_xReflect_of_abs_le hF₁ hF₁sym h1.le)
  · exact add_lt_add_of_le_of_lt (gauge_le_of_xReflect_of_abs_le hF₀ hF₀sym h0.le)
      (gauge_lt_of_xReflect_of_abs_lt hF₁ hF₁sc hF₁sym h1)

/-- **$Y$-axis reflection symmetry bracket**: when `F₀, F₁ ∈ C₀` are symmetric under
`(u 0, u 1) ↦ (-u 0, u 1)` and at least one of `F₀, F₁` is strictly convex (e.g. centered balls
and axis-aligned ellipses), every minimizer `y*` of `elvisObj1D F₀ F₁ x₀ x₁` lies in
`Set.Icc (min (x₀ 0) (x₁ 0)) (max (x₀ 0) (x₁ 0))`. -/
theorem minimizer_mem_Icc_of_xReflect {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    (hFsc : StrictConvex ℝ F₀ ∨ StrictConvex ℝ F₁)
    (hF₀sym : ∀ u ∈ F₀, xReflect u ∈ F₀) (hF₁sym : ∀ u ∈ F₁, xReflect u ∈ F₁)
    (x₀ x₁ : EuclideanPlane) {yStar : ℝ}
    (hyStar : IsMinOn (elvisObj1D F₀ F₁ x₀ x₁) Set.univ yStar) :
    yStar ∈ Set.Icc (min (x₀ 0) (x₁ 0)) (max (x₀ 0) (x₁ 0)) := by
  let L : ℝ := min (x₀ 0) (x₁ 0)
  let R : ℝ := max (x₀ 0) (x₁ 0)
  by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hyL | hyR
  · have h0lt : |L - x₀ 0| < |yStar - x₀ 0| := by
      have hL0 : L ≤ x₀ 0 := min_le_left _ _
      rw [abs_of_nonpos (sub_nonpos.2 hL0), abs_of_nonpos (sub_nonpos.2 (hyL.le.trans hL0))]
      linarith
    have h1lt : |x₁ 0 - L| < |x₁ 0 - yStar| := by
      have hL1 : L ≤ x₁ 0 := min_le_right _ _
      rw [abs_of_nonneg (sub_nonneg.2 hL1), abs_of_nonneg (sub_nonneg.2 (hyL.le.trans hL1))]
      linarith
    exact (hyStar (mem_univ L)).not_gt
      (elvisObj1D_lt_of_abs_lt hF₀ hF₁ hFsc hF₀sym hF₁sym h0lt h1lt)
  · have h0lt : |R - x₀ 0| < |yStar - x₀ 0| := by
      have hR0 : x₀ 0 ≤ R := le_max_left _ _
      rw [abs_of_nonneg (sub_nonneg.2 hR0), abs_of_nonneg (sub_nonneg.2 (hR0.trans hyR.le))]
      linarith
    have h1lt : |x₁ 0 - R| < |x₁ 0 - yStar| := by
      have hR1 : x₁ 0 ≤ R := le_max_right _ _
      rw [abs_of_nonpos (sub_nonpos.2 hR1), abs_of_nonpos (sub_nonpos.2 (hR1.trans hyR.le))]
      linarith
    exact (hyStar (mem_univ R)).not_gt
      (elvisObj1D_lt_of_abs_lt hF₀ hF₁ hFsc hF₀sym hF₁sym h0lt h1lt)

/-- Specialization of `minimizer_mem_Icc_of_xReflect` when `xAxisProj x₀ ≤ xAxisProj x₁`: every
minimizer lies in `[xAxisProj x₀, xAxisProj x₁]`. -/
theorem minimizer_mem_Icc_of_xReflect_of_le {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    (hFsc : StrictConvex ℝ F₀ ∨ StrictConvex ℝ F₁)
    (hF₀sym : ∀ u ∈ F₀, xReflect u ∈ F₀) (hF₁sym : ∀ u ∈ F₁, xReflect u ∈ F₁)
    {x₀ x₁ : EuclideanPlane} (hx : xAxisProj x₀ ≤ xAxisProj x₁) {yStar : ℝ}
    (hyStar : IsMinOn (elvisObj1D F₀ F₁ x₀ x₁) Set.univ yStar) :
    yStar ∈ Set.Icc (xAxisProj x₀) (xAxisProj x₁) := by
  have hmem := minimizer_mem_Icc_of_xReflect hF₀ hF₁ hFsc hF₀sym hF₁sym x₀ x₁ hyStar
  rwa [← xAxisProj_apply x₀, ← xAxisProj_apply x₁, min_eq_left hx, max_eq_right hx] at hmem

/-! ### Canonical symmetric velocity sets: isotropic balls and axis-aligned ellipses -/

/-- Centered isotropic balls `isotropicBall r` are `xReflect`-symmetric. -/
theorem xReflect_mem_isotropicBall (r : ℝ) {u : EuclideanPlane} (hu : u ∈ isotropicBall r) :
    xReflect u ∈ isotropicBall r := by
  rw [mem_isotropicBall_iff] at hu ⊢
  rwa [xReflect.norm_map]

/-- Centered isotropic balls `isotropicBall r` are strictly convex. -/
theorem strictConvex_isotropicBall (r : ℝ) : StrictConvex ℝ (isotropicBall r) := by
  rw [isotropicBall_def]
  exact strictConvex_closedBall ℝ (0 : EuclideanPlane) r

/-- Axis-aligned ellipse `{u | (u 0 / a)^2 + (u 1 / b)^2 ≤ 1}` with semi-axes `a, b > 0`. -/
def axisAlignedEllipse (a b : ℝ) : Set EuclideanPlane :=
  {u | (u 0 / a) ^ 2 + (u 1 / b) ^ 2 ≤ 1}

/-- Definitional unfolding of `axisAlignedEllipse`. -/
theorem axisAlignedEllipse_def (a b : ℝ) :
    axisAlignedEllipse a b = {u : EuclideanPlane | (u 0 / a) ^ 2 + (u 1 / b) ^ 2 ≤ 1} := rfl

/-- Membership criterion for `axisAlignedEllipse`. -/
@[simp, grind =]
theorem mem_axisAlignedEllipse_iff {a b : ℝ} {u : EuclideanPlane} :
    u ∈ axisAlignedEllipse a b ↔ (u 0 / a) ^ 2 + (u 1 / b) ^ 2 ≤ 1 := Iff.rfl

private noncomputable def ellipseScaleEquiv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    EuclideanPlane ≃L[ℝ] EuclideanPlane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ !₂[u 0 / a, u 1 / b]
      invFun := fun w ↦ !₂[a * w 0, b * w 1]
      left_inv := fun u ↦ by
        ext i; fin_cases i <;> simp [mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hb]
      right_inv := fun w ↦ by
        ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ ha, mul_div_cancel_left₀ _ hb]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_div]
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [mul_div_assoc] }

private lemma preimage_closedBall_ellipseScale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (ellipseScaleEquiv a b ha.ne' hb.ne') ⁻¹' Metric.closedBall (0 : EuclideanPlane) 1 =
      axisAlignedEllipse a b := by
  ext u
  rw [mem_preimage, EuclideanSpace.closedBall_zero_eq 1 zero_le_one, mem_ofPred_eq,
    Fin.sum_univ_two, mem_axisAlignedEllipse_iff]
  simp [ellipseScaleEquiv]

private lemma preimage_openBall_ellipseScale_subset {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsOpen ((ellipseScaleEquiv a b ha.ne' hb.ne') ⁻¹' Metric.ball (0 : EuclideanPlane) 1) ∧
      (ellipseScaleEquiv a b ha.ne' hb.ne') ⁻¹' Metric.ball (0 : EuclideanPlane) 1 ⊆
        axisAlignedEllipse a b := by
  refine ⟨Metric.isOpen_ball.preimage (ellipseScaleEquiv a b ha.ne' hb.ne').continuous, ?_⟩
  rw [← preimage_closedBall_ellipseScale ha hb]
  exact preimage_mono Metric.ball_subset_closedBall

/-- Axis-aligned ellipses with positive semi-axes belong to `C₀`. -/
theorem isAdmissibleDynamics_axisAlignedEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    VariationalAnalysis.IsAdmissibleDynamics (axisAlignedEllipse a b) := by
  let T := ellipseScaleEquiv a b ha.ne' hb.ne'
  have hpre := preimage_closedBall_ellipseScale ha hb
  obtain ⟨hopen, hsub⟩ := preimage_openBall_ellipseScale_subset ha hb
  rw [VariationalAnalysis.isAdmissibleDynamics_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hpre]; exact Metric.isClosed_closedBall.preimage T.continuous
  · refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanPlane)).2
      ⟨max a b, fun u hu ↦ ?_⟩
    rw [mem_axisAlignedEllipse_iff] at hu
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (le_max_of_le_left ha.le),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : u 0 ^ 2 = a ^ 2 * (u 0 / a) ^ 2 := by field_simp [ha.ne']
    have h1 : u 1 ^ 2 = b ^ 2 * (u 1 / b) ^ 2 := by field_simp [hb.ne']
    have ha2 : a ^ 2 ≤ (max a b) ^ 2 := by nlinarith [le_max_left a b]
    have hb2 : b ^ 2 ≤ (max a b) ^ 2 := by nlinarith [le_max_right a b]
    calc u 0 ^ 2 + u 1 ^ 2 = a ^ 2 * (u 0 / a) ^ 2 + b ^ 2 * (u 1 / b) ^ 2 := by rw [h0, h1]
      _ ≤ (max a b) ^ 2 * (u 0 / a) ^ 2 + (max a b) ^ 2 * (u 1 / b) ^ 2 := by gcongr
      _ = (max a b) ^ 2 * ((u 0 / a) ^ 2 + (u 1 / b) ^ 2) := by ring
      _ ≤ (max a b) ^ 2 * 1 := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = (max a b) ^ 2 := mul_one _
  · rw [← hpre]; exact (convex_closedBall (0 : EuclideanPlane) 1).linear_preimage T.toLinearMap
  · refine interior_maximal hsub hopen ?_
    rw [mem_preimage, map_zero]
    exact Metric.mem_ball_self zero_lt_one

/-- Axis-aligned ellipses with positive semi-axes are strictly convex. -/
theorem strictConvex_axisAlignedEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictConvex ℝ (axisAlignedEllipse a b) := by
  let T := ellipseScaleEquiv a b ha.ne' hb.ne'
  have hpre := preimage_closedBall_ellipseScale ha hb
  obtain ⟨hopen, hsub⟩ := preimage_openBall_ellipseScale_subset ha hb
  intro u hu v hv huv c d hc hd hcd
  have hTu : T u ∈ Metric.closedBall (0 : EuclideanPlane) 1 := by rwa [← hpre] at hu
  have hTv : T v ∈ Metric.closedBall (0 : EuclideanPlane) 1 := by rwa [← hpre] at hv
  have hball : T (c • u + d • v) ∈ Metric.ball (0 : EuclideanPlane) 1 := by
    rw [map_add, map_smul, map_smul]
    exact combo_mem_ball_of_ne hTu hTv (fun heq ↦ huv (T.injective heq)) hc hd hcd
  exact interior_maximal hsub hopen hball

/-- Axis-aligned ellipses are `xReflect`-symmetric. -/
theorem xReflect_mem_axisAlignedEllipse {a b : ℝ} {u : EuclideanPlane}
    (hu : u ∈ axisAlignedEllipse a b) :
    xReflect u ∈ axisAlignedEllipse a b := by
  rw [mem_axisAlignedEllipse_iff] at hu ⊢
  simpa [neg_div, neg_sq] using hu

end Papers.arxiv_2303_08281
