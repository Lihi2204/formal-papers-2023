module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Xu, Shangyou Zhang, "A family of
   stabilizer-free virtual elements on triangular meshes", arXiv:2309.09660,
   https://arxiv.org/abs/2309.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09660.WellPosedness
public import TauCeti.Analysis.PDE.DirichletProblem

/-!
# Optimal $H^1$ and $L^2$ Convergence of Stabilizer-Free Virtual Elements (Section 3)

This module formalizes the optimal-order $H^1(\Omega)$ and $L^2(\Omega)$ error analysis of the
stabilizer-free $P_k$ virtual element method (`arXiv:2309.09660`, Section 3):

1. **Degree monotonicity of conforming Lagrange zero-boundary spaces**: `lagrangeZeroCastLE`
   embedding `lagrangeZeroSpace hmesh m` into `lagrangeZeroSpace hmesh k` for `m ≤ k` while
   preserving the canonical Sobolev image `scalarFEToW1p`.
2. **Galerkin orthogonality and Céa best approximation (`\eqref{w-e}`, `\eqref{f-e}`)**:
   `inner_gradient_eq_of_isWeakSolutionDirichlet`, `sfVem_galerkin_orthogonality`,
   `sfVem_cea_best_approx`, `sfVem_cea_lagrangeZero_of_le`, and `sfVem_cea_lagrangeZero`.
3. **Optimal $H^1$ error estimate (`\label{h-1}`)**: `sfVem_h1_error_bound` and
   `sfVem_h1_error_bound_tilde`, bounding `‖∇(u - u_h)‖_{L^2(Ω)} ≤ C h^k |u|_{k+1}` for
   `k ≥ 1` and `u ∈ W^{k+1,2}(Ω) ∩ H^1_0(Ω)` via the degree-`k` conforming Lagrange nodal
   interpolant `globalNodalInterpW1p0`.
4. **Dual $H^2$-regularity (`\label{r}`) and optimal $L^2$ error estimate (`\label{d2}`)**:
   `HasDualH2Regularity`, `sfVem_l2_error_bound`, and `sfVem_l2_error_bound_tilde`, proving
   `‖u - u_h‖_{L^2(Ω)} ≤ C h^{k+1} |u|_{k+1}` by the Aubin–Nitsche duality argument using the
   degree-`1` nodal interpolant of the dual solution `w ∈ H^2(Ω) ∩ H^1_0(Ω)` and Céa's estimate
   in `V_h` (via `1 ≤ k`).

## Main declarations

* `lagrangeZeroCastLE`, `lagrangeZeroCastLE_apply`, `scalarFEToW1p_lagrangeZeroCastLE`.
* `inner_gradient_eq_of_isWeakSolutionDirichlet`, `inner_gradient_sfVemSolution_eq`,
  `sfVem_galerkin_orthogonality`, `sfVem_galerkin_orthogonality_tilde`.
* `sfVem_cea_best_approx`, `sfVem_cea_best_approx_tilde`, `sfVem_cea_lagrangeZero_of_le`,
  `sfVem_cea_lagrangeZero`.
* `sfVem_h1_error_bound`, `sfVem_h1_error_bound_tilde`, `sfVemSolution_eq_of_lagrangeZero`.
* `HasDualH2Regularity`, `hasDualH2Regularity_iff`, `HasDualH2Regularity.nonneg`,
  `sfVem_l2_error_bound`, `sfVem_l2_error_bound_tilde`.

## Source correspondence

`main.tex` (`arXiv:2309.09660`), Section 3 (lines 324–373):
`\eqref{w-e}`, `\eqref{f-e}`, `\label{h-1}`, `\label{r}`, and `\label{d2}`.
-/

public section

namespace Papers.arxiv_2309_09660

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace FiniteElement
open scoped ContDiff ENNReal Gradient InnerProductSpace Polynomial
open scoped RealInnerProductSpace Topology

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Tri2" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2

private lemma w1p_gradient_sub {Ω : Opens Vec2}
    (u v : TauCeti.W1p volume Ω 2) :
    TauCeti.W1p.gradient (u - v) = TauCeti.W1p.gradient u - TauCeti.W1p.gradient v := by
  rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply,
    ← TauCeti.W1p.gradientL_apply, map_sub]

/-! ### 1. Degree Monotonicity of Conforming Lagrange Zero-Boundary Spaces -/

section LagrangeDegreeMono

/-- Canonical inclusion `S_h^m(𝒯_h) ∩ H^1_0(Ω) →ₗ[ℝ] S_h^k(𝒯_h) ∩ H^1_0(Ω)` for `m ≤ k`. -/
noncomputable def lagrangeZeroCastLE {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {m k : ℕ} (hmk : m ≤ k) :
    lagrangeZeroSpace hmesh m →ₗ[ℝ] lagrangeZeroSpace hmesh k where
  toFun p :=
    ⟨⟨p.1,
      ⟨p.1.continuousOn_closure, fun _ hT ↦
        let q := localPolyRep hT (ConformingFE.toSubmoduleLM p.1)
        ⟨q.1, Module.polyFunSubmodule_mono hmk q.2,
          eqOn_localPolyRep hT (ConformingFE.toSubmoduleLM p.1)⟩⟩,
      fun _ hx ↦ p.1.apply_eq_zero_of_notMem_closure hx⟩,
     p.2⟩
  map_add' _ _ := Subtype.ext (ConformingFE.ext rfl)
  map_smul' _ _ := Subtype.ext (ConformingFE.ext rfl)

@[simp]
theorem lagrangeZeroCastLE_apply {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {m k : ℕ} (hmk : m ≤ k)
    (p : lagrangeZeroSpace hmesh m) (x : Vec2) :
    (lagrangeZeroCastLE hmesh hmk p).1 x = p.1 x := by
  rfl

/-- Pointwise evaluation of `lagrangeZeroCastLE` under `le_rfl` is the identity. -/
theorem lagrangeZeroCastLE_refl {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (p : lagrangeZeroSpace hmesh k) :
    lagrangeZeroCastLE hmesh (le_refl k) p = p := by
  exact Subtype.ext (ConformingFE.ext rfl)

/-- Composition law for `lagrangeZeroCastLE` across ordered polynomial degrees `m ≤ k ≤ l`. -/
theorem lagrangeZeroCastLE_trans {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {m k l : ℕ} (hmk : m ≤ k) (hkl : k ≤ l)
    (p : lagrangeZeroSpace hmesh m) :
    lagrangeZeroCastLE hmesh hkl (lagrangeZeroCastLE hmesh hmk p) =
      lagrangeZeroCastLE hmesh (hmk.trans hkl) p := by
  exact Subtype.ext (ConformingFE.ext rfl)

/-- Injectivity of the degree-lifting inclusion `lagrangeZeroCastLE`. -/
theorem lagrangeZeroCastLE_injective {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {m k : ℕ} (hmk : m ≤ k) :
    Function.Injective (lagrangeZeroCastLE hmesh hmk) := by
  intro p₁ p₂ hp
  refine Subtype.ext (DFunLike.ext p₁.1 p₂.1 fun x ↦ ?_)
  have hx := congrArg (fun q : lagrangeZeroSpace hmesh k ↦ q.1 x) hp
  simpa only [lagrangeZeroCastLE_apply] using hx

/-- Lifting the polynomial degree of a conforming Lagrange finite element function preserves its
canonical image in `W^{1,2}(Ω)`. -/
theorem scalarFEToW1p_lagrangeZeroCastLE {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {m k : ℕ} (hmk : m ≤ k)
    (p : lagrangeZeroSpace hmesh m) :
    scalarFEToW1p hmesh (lagrangeZeroCastLE hmesh hmk p).1 = scalarFEToW1p hmesh p.1 := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  filter_upwards [value_scalarFEToW1p_ae hmesh (lagrangeZeroCastLE hmesh hmk p).1,
    value_scalarFEToW1p_ae hmesh p.1] with x h1 h2
  exact h1.trans ((lagrangeZeroCastLE_apply hmesh hmk p x).trans h2.symm)

/-- Lifting a degree-`m` Lagrange function into degree `k` (`m ≤ k`), embedding into `V_h`, and
mapping to `W^{1,2}(Ω)` reproduces `scalarFEToW1p hmesh p.1`. -/
theorem globalHctZeroToW1p_globalHctGradInterp_lagrangeZeroCastLE {Ω : Set Vec2}
    {mesh : Finset Tri2} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) {m k : ℕ}
    (hmk : m ≤ k) (p : lagrangeZeroSpace hmesh m) :
    globalHctZeroToW1p hmesh k
        (globalHctGradInterp hmesh k (lagrangeZeroToVem hmesh k (lagrangeZeroCastLE hmesh hmk p))) =
      scalarFEToW1p hmesh p.1 := by
  rw [globalHctGradInterp_lagrangeZero, globalHctZeroToW1p_lagrangeZeroToGlobalHctZero,
    scalarFEToW1p_lagrangeZeroCastLE]

end LagrangeDegreeMono

/-! ### 2. Weak Formulation Bridge, Galerkin Orthogonality, and Céa Best Approximation -/

section GalerkinAndCea

/-- Any weak solution `u₀ ∈ H^1_0(Ω)` of `-Δ u₀ = f` satisfies the inner-product variational
identity `⟪∇ u₀, ∇ v⟫_{L^2(Ω)} = ⟪f, v⟫_{L^2(Ω)}` for every `v ∈ H^1_0(Ω)` (`\eqref{w-e}`). -/
theorem inner_gradient_eq_of_isWeakSolutionDirichlet {Ω : Opens Vec2}
    {f : Lp ℝ 2 (volume.restrict (Ω : Set Vec2))} {u₀ : TauCeti.W1p0 volume Ω 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u₀)
    (v : TauCeti.W1p0 volume Ω 2) :
    ⟪TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume Ω 2),
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫ =
      ⟪f, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫ := by
  have h := hu.energyFormH1_eq_dirichletForcing v
  rwa [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, TauCeti.PDE.dirichletForcing_apply] at h

/-- Discrete variational identity (`\eqref{f-e}`) for `sfVemSolution` in `TauCeti.W1p`
inner-product form. -/
theorem inner_gradient_sfVemSolution_eq {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (f : Lp ℝ 2 (volume.restrict Ω)) (w_h : vemInterpSpace hmesh k) :
    ⟪TauCeti.W1p.gradient (globalHctZeroToW1p hmesh k (sfVemSolution hmesh k f).1),
      TauCeti.W1p.gradient (globalHctZeroToW1p hmesh k w_h.1)⟫ =
      ⟪f, TauCeti.W1p.value (globalHctZeroToW1p hmesh k w_h.1)⟫ := by
  rw [inner_gradient_globalHctZeroToW1p, sfVemSolution_spec hmesh k f w_h, globalHctZeroToL2_apply]

/-- Discrete variational identity (`\eqref{f-e}`) for `sfVemTildeSolution` in `TauCeti.W1p`
inner-product form. -/
theorem inner_gradient_sfVemTildeSolution_eq {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (f : Lp ℝ 2 (volume.restrict Ω)) (v_tilde : globalVemSpace hmesh k) :
    ⟪TauCeti.W1p.gradient
        (globalHctZeroToW1p hmesh k (globalHctGradInterp hmesh k (sfVemTildeSolution hmesh k f))),
      TauCeti.W1p.gradient
        (globalHctZeroToW1p hmesh k (globalHctGradInterp hmesh k v_tilde))⟫ =
      ⟪f, TauCeti.W1p.value
        (globalHctZeroToW1p hmesh k (globalHctGradInterp hmesh k v_tilde))⟫ := by
  have heq := congrArg (fun z : globalHctZeroSpace hmesh k ↦
      ⟪TauCeti.W1p.gradient (globalHctZeroToW1p hmesh k z),
        TauCeti.W1p.gradient
          (globalHctZeroToW1p hmesh k (globalHctGradInterp hmesh k v_tilde))⟫)
    (globalHctGradInterp_sfVemTildeSolution hmesh k f)
  exact heq.trans (inner_gradient_sfVemSolution_eq hmesh k f
    ⟨globalHctGradInterp hmesh k v_tilde,
      (mem_vemInterpSpace_iff (hmesh := hmesh) (k := k)).mpr ⟨v_tilde, rfl⟩⟩)

/-- **Galerkin orthogonality** for the stabilizer-free virtual element solution `u_h ∈ V_h`:
`⟪∇(u₀ - u_h), ∇ w_h⟫_{L^2(Ω)} = 0` for every `w_h ∈ V_h`. -/
theorem sfVem_galerkin_orthogonality {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {f : Lp ℝ 2 (volume.restrict Ω)} {u₀ : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u₀)
    (w_h : vemInterpSpace hmesh k) :
    ⟪TauCeti.W1p.gradient ((u₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
        globalHctZeroToW1p hmesh k (sfVemSolution hmesh k f).1),
      TauCeti.W1p.gradient (globalHctZeroToW1p hmesh k w_h.1)⟫ = 0 := by
  have hc := inner_gradient_eq_of_isWeakSolutionDirichlet hu_sol
    (globalHctZeroToW1p0 hmesh k w_h.1)
  rw [coe_globalHctZeroToW1p0] at hc
  have hd := inner_gradient_sfVemSolution_eq hmesh k f w_h
  rw [w1p_gradient_sub, inner_sub_left, hc, hd, sub_self]

/-- **Galerkin orthogonality** expressed in terms of `sfVemTildeSolution` and arbitrary
`v_tilde ∈ \tilde{V}_h`. -/
theorem sfVem_galerkin_orthogonality_tilde {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {f : Lp ℝ 2 (volume.restrict Ω)} {u₀ : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u₀)
    (v_tilde : globalVemSpace hmesh k) :
    ⟪TauCeti.W1p.gradient ((u₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
        globalHctZeroToW1p hmesh k (globalHctGradInterp hmesh k (sfVemTildeSolution hmesh k f))),
      TauCeti.W1p.gradient
        (globalHctZeroToW1p hmesh k (globalHctGradInterp hmesh k v_tilde))⟫ = 0 := by
  have heq := congrArg (fun z : globalHctZeroSpace hmesh k ↦
      ⟪TauCeti.W1p.gradient ((u₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
          globalHctZeroToW1p hmesh k z),
        TauCeti.W1p.gradient
          (globalHctZeroToW1p hmesh k (globalHctGradInterp hmesh k v_tilde))⟫)
    (globalHctGradInterp_sfVemTildeSolution hmesh k f)
  exact heq.trans (sfVem_galerkin_orthogonality hmesh hu_sol
    ⟨globalHctGradInterp hmesh k v_tilde,
      (mem_vemInterpSpace_iff (hmesh := hmesh) (k := k)).mpr ⟨v_tilde, rfl⟩⟩)

/-- **Céa best approximation** in `V_h`: the stabilizer-free virtual element solution `u_h`
minimizes the $H^1(\Omega)$-seminorm error over all `v_h ∈ V_h`. -/
theorem sfVem_cea_best_approx {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {f : Lp ℝ 2 (volume.restrict Ω)} {u₀ : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u₀)
    (v_h : vemInterpSpace hmesh k) :
    ‖TauCeti.W1p.gradient ((u₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
        globalHctZeroToW1p hmesh k (sfVemSolution hmesh k f).1)‖ ≤
      ‖TauCeti.W1p.gradient ((u₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
        globalHctZeroToW1p hmesh k v_h.1)‖ := by
  let uW : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 := u₀
  let uhW : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 :=
    globalHctZeroToW1p hmesh k (sfVemSolution hmesh k f).1
  let vhW : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 := globalHctZeroToW1p hmesh k v_h.1
  let e : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 := uW - uhW
  let w_h : vemInterpSpace hmesh k := sfVemSolution hmesh k f - v_h
  have he_split : e = (uW - vhW) - globalHctZeroToW1p hmesh k w_h.1 := by
    have hsub : globalHctZeroToW1p hmesh k w_h.1 = uhW - vhW := by
      change globalHctZeroToW1p hmesh k ((sfVemSolution hmesh k f).1 - v_h.1) = _
      exact map_sub (globalHctZeroToW1p hmesh k) (sfVemSolution hmesh k f).1 v_h.1
    rw [hsub]
    dsimp only [e]
    abel
  have horth : ⟪TauCeti.W1p.gradient e,
      TauCeti.W1p.gradient (globalHctZeroToW1p hmesh k w_h.1)⟫ = 0 :=
    sfVem_galerkin_orthogonality hmesh hu_sol w_h
  have hsq : ‖TauCeti.W1p.gradient e‖ ^ 2 =
      ⟪TauCeti.W1p.gradient e, TauCeti.W1p.gradient (uW - vhW)⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; rw [he_split, w1p_gradient_sub]
    rw [inner_sub_right, horth, sub_zero]
  have hcs : ‖TauCeti.W1p.gradient e‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient e‖ * ‖TauCeti.W1p.gradient (uW - vhW)‖ :=
    hsq ▸ (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  by_cases he0 : ‖TauCeti.W1p.gradient e‖ = 0
  · rw [he0]; exact norm_nonneg _
  · have he_pos : 0 < ‖TauCeti.W1p.gradient e‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm he0)
    rw [sq] at hcs
    exact le_of_mul_le_mul_left hcs he_pos

/-- **Céa best approximation** expressed for `sfVemTildeSolution` over `v_tilde ∈ \tilde{V}_h`. -/
theorem sfVem_cea_best_approx_tilde {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {f : Lp ℝ 2 (volume.restrict Ω)} {u₀ : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u₀)
    (v_tilde : globalVemSpace hmesh k) :
    ‖TauCeti.W1p.gradient ((u₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
        globalHctZeroToW1p hmesh k (globalHctGradInterp hmesh k (sfVemTildeSolution hmesh k f)))‖ ≤
      ‖TauCeti.W1p.gradient ((u₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
        globalHctZeroToW1p hmesh k (globalHctGradInterp hmesh k v_tilde))‖ := by
  have heq := congrArg (fun z : globalHctZeroSpace hmesh k ↦
      ‖TauCeti.W1p.gradient ((u₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
          globalHctZeroToW1p hmesh k z)‖)
    (globalHctGradInterp_sfVemTildeSolution hmesh k f)
  exact heq.trans_le (sfVem_cea_best_approx hmesh hu_sol
    ⟨globalHctGradInterp hmesh k v_tilde,
      (mem_vemInterpSpace_iff (hmesh := hmesh) (k := k)).mpr ⟨v_tilde, rfl⟩⟩)

/-- **Céa comparison against conforming $P_m$ Lagrange functions (`m ≤ k`)**: by polynomial
preservation (`globalHctGradInterp_lagrangeZero`) and degree monotonicity (`lagrangeZeroCastLE`),
the degree-`k` SF-VEM $H^1$ error is bounded by the error against any
`p ∈ S_h^m(𝒯_h) ∩ H^1_0(Ω)`. -/
theorem sfVem_cea_lagrangeZero_of_le {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {m k : ℕ} (hmk : m ≤ k)
    {f : Lp ℝ 2 (volume.restrict Ω)} {u₀ : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u₀)
    (p : lagrangeZeroSpace hmesh m) :
    ‖TauCeti.W1p.gradient ((u₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
        globalHctZeroToW1p hmesh k (sfVemSolution hmesh k f).1)‖ ≤
      ‖TauCeti.W1p.gradient ((u₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
        scalarFEToW1p hmesh p.1)‖ := by
  let v_tilde : globalVemSpace hmesh k :=
    lagrangeZeroToVem hmesh k (lagrangeZeroCastLE hmesh hmk p)
  let v_h : vemInterpSpace hmesh k :=
    ⟨globalHctGradInterp hmesh k v_tilde,
      (mem_vemInterpSpace_iff (hmesh := hmesh) (k := k)).mpr ⟨v_tilde, rfl⟩⟩
  have hcea := sfVem_cea_best_approx hmesh hu_sol v_h
  have hv_eq : globalHctZeroToW1p hmesh k v_h.1 = scalarFEToW1p hmesh p.1 :=
    globalHctZeroToW1p_globalHctGradInterp_lagrangeZeroCastLE hmesh hmk p
  rwa [hv_eq] at hcea

/-- **Céa comparison against conforming $P_k$ Lagrange functions**: specialization of
`sfVem_cea_lagrangeZero_of_le` to `m = k`. -/
theorem sfVem_cea_lagrangeZero {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {f : Lp ℝ 2 (volume.restrict Ω)} {u₀ : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u₀)
    (p : lagrangeZeroSpace hmesh k) :
    ‖TauCeti.W1p.gradient ((u₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
        globalHctZeroToW1p hmesh k (sfVemSolution hmesh k f).1)‖ ≤
      ‖TauCeti.W1p.gradient ((u₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
        scalarFEToW1p hmesh p.1)‖ :=
  sfVem_cea_lagrangeZero_of_le hmesh (le_refl k) hu_sol p

end GalerkinAndCea

/-! ### 3. Optimal $H^1$ Error Estimate (`\label{h-1}`) -/

section H1ErrorEstimate

/-- **Optimal $H^1(\Omega)$ error estimate (`\label{h-1}`)**: for any $(\sigma, Q)$-conforming
planar triangulation, polynomial degree `k ≥ 1`, and weak solution `u ∈ W^{k+1,2}(Ω) ∩ H^1_0(Ω)`
of `-Δ u = f`, the stabilizer-free virtual element solution `u_h` satisfies
`‖∇(u - u_h)‖_{L^2(Ω)} ≤ (2^{k+1} * C_{\mathrm{BH}}(k) * σ) * h^k * ‖D^{k+1} u‖_{L^2(Ω)}`. -/
theorem sfVem_h1_error_bound {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (hk : 1 ≤ k)
    {f : Lp ℝ 2 (volume.restrict Ω)}
    (u : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    (hu0 : TauCeti.Wkp.firstOrder k u ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2)
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f
      ⟨TauCeti.Wkp.firstOrder k u, hu0⟩) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k u -
        globalHctZeroToW1p hmesh k (sfVemSolution hmesh k f).1)‖ ≤
      (2 ^ (k + 1) * brambleHilbertRefConst k hk * σ) *
        simplexMeshDiam mesh ^ k * ‖TauCeti.Wkp.iteratedGradient k u‖ := by
  let Iu : lagrangeZeroSpace hmesh k :=
    ⟨globalNodalInterpW1p0 hmesh hk u hu0, globalNodalInterpW1p0_mem_zeroOnFacets hmesh hk u hu0⟩
  have hcea := sfVem_cea_lagrangeZero hmesh hu_sol Iu
  have hbh := norm_gradient_sub_globalNodalInterpW1p0_le hmesh hk u hu0
  have hconst :
      brambleHilbertRefConst k hk * σ * (2 * simplexMeshDiam mesh) ^ k * 2 *
          ‖TauCeti.Wkp.iteratedGradient k u‖ =
        (2 ^ (k + 1) * brambleHilbertRefConst k hk * σ) *
          simplexMeshDiam mesh ^ k * ‖TauCeti.Wkp.iteratedGradient k u‖ := by
    rw [mul_pow, pow_succ]
    ring
  exact hcea.trans (hbh.trans_eq hconst)

/-- Equivalent $H^1(\Omega)$ error estimate for `globalHctGradInterp hmesh k
(sfVemTildeSolution hmesh k f)`. -/
theorem sfVem_h1_error_bound_tilde {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (hk : 1 ≤ k)
    {f : Lp ℝ 2 (volume.restrict Ω)}
    (u : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    (hu0 : TauCeti.Wkp.firstOrder k u ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2)
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f
      ⟨TauCeti.Wkp.firstOrder k u, hu0⟩) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k u -
        globalHctZeroToW1p hmesh k
          (globalHctGradInterp hmesh k (sfVemTildeSolution hmesh k f)))‖ ≤
      (2 ^ (k + 1) * brambleHilbertRefConst k hk * σ) *
        simplexMeshDiam mesh ^ k * ‖TauCeti.Wkp.iteratedGradient k u‖ := by
  rw [globalHctGradInterp_sfVemTildeSolution]
  exact sfVem_h1_error_bound hmesh hk u hu0 hu_sol

/-- Exact reproduction of conforming $P_k$ Lagrange solutions: whenever a conforming zero-boundary
$P_k$ finite element function `p` is the exact weak Dirichlet solution for forcing `f`, the SF-VEM
solution coincides with `lagrangeZeroToGlobalHctZero hmesh k p`. -/
theorem sfVemSolution_eq_of_lagrangeZero {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {f : Lp ℝ 2 (volume.restrict Ω)} (p : lagrangeZeroSpace hmesh k)
    (hp_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f
      (globalHctZeroToW1p0 hmesh k (lagrangeZeroToGlobalHctZero hmesh k p))) :
    (sfVemSolution hmesh k f).1 = lagrangeZeroToGlobalHctZero hmesh k p := by
  have hcea := sfVem_cea_lagrangeZero hmesh hp_sol p
  have hrhs0 :
      TauCeti.W1p.gradient ((globalHctZeroToW1p0 hmesh k (lagrangeZeroToGlobalHctZero hmesh k p) :
        TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) - scalarFEToW1p hmesh p.1) = 0 := by
    rw [coe_globalHctZeroToW1p0, globalHctZeroToW1p_lagrangeZeroToGlobalHctZero, sub_self,
      ← TauCeti.W1p.gradientL_apply, map_zero]
  have hgrad0 : TauCeti.W1p.gradient
      (globalHctZeroToW1p hmesh k (lagrangeZeroToGlobalHctZero hmesh k p) -
        globalHctZeroToW1p hmesh k (sfVemSolution hmesh k f).1) = 0 := by
    rw [← coe_globalHctZeroToW1p0]
    exact norm_le_zero_iff.mp (hcea.trans (by rw [hrhs0, norm_zero]))
  obtain ⟨_, _, hpoinc⟩ := poincare_const_w1p0 hmesh
  let d₀ : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2 :=
    globalHctZeroToW1p0 hmesh k
      (lagrangeZeroToGlobalHctZero hmesh k p - (sfVemSolution hmesh k f).1)
  have hd_coe : (d₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) =
      globalHctZeroToW1p hmesh k
        (lagrangeZeroToGlobalHctZero hmesh k p - (sfVemSolution hmesh k f).1) :=
    coe_globalHctZeroToW1p0 hmesh k _
  have hgrad_d0 : TauCeti.W1p.gradient (d₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) = 0 := by
    rw [hd_coe, map_sub]
    exact hgrad0
  have hval_le := hpoinc d₀
  rw [hgrad_d0, norm_zero, mul_zero] at hval_le
  have hval0 : TauCeti.W1p.value (d₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) = 0 :=
    norm_le_zero_iff.mp hval_le
  have hw1p0 : (d₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) = 0 :=
    TauCeti.W1p.ext_value (hval0.trans (by rw [← TauCeti.W1p.valueL_apply, map_zero]))
  have hdiff0 : lagrangeZeroToGlobalHctZero hmesh k p - (sfVemSolution hmesh k f).1 = 0 :=
    globalHctZeroToW1p_injective hmesh k
      (hd_coe.symm.trans (hw1p0.trans (map_zero (globalHctZeroToW1p hmesh k)).symm))
  exact (sub_eq_zero.mp hdiff0).symm

end H1ErrorEstimate

/-! ### 4. Dual $H^2$-Regularity (`\label{r}`) and Optimal $L^2$ Error Estimate (`\label{d2}`) -/

section L2ErrorEstimate

/-- Full elliptic $H^2$-regularity of the homogeneous Dirichlet Poisson problem on `Ω`
(`\label{r}`): `0 ≤ C_reg` and for every `g ∈ L^2(Ω)`, there exists `w ∈ W^{2,2}(Ω) ∩ H^1_0(Ω)`
solving `-Δ w = g` in the weak sense with `‖D^2 w‖_{L^2(Ω)} ≤ C_reg * ‖g‖_{L^2(Ω)}`. -/
def HasDualH2Regularity (Ω : Opens Vec2) (C_reg : ℝ) : Prop :=
  0 ≤ C_reg ∧ ∀ g : Lp ℝ 2 (volume.restrict (Ω : Set Vec2)),
    ∃ w : TauCeti.Wkp volume Ω 2 2,
      ∃ hw0 : TauCeti.Wkp.firstOrder 1 w ∈ TauCeti.w1p0Submodule volume Ω 2,
        TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 g
          ⟨TauCeti.Wkp.firstOrder 1 w, hw0⟩ ∧
        ‖TauCeti.Wkp.iteratedGradient 1 w‖ ≤ C_reg * ‖g‖

@[simp]
theorem hasDualH2Regularity_iff (Ω : Opens Vec2) (C_reg : ℝ) :
    HasDualH2Regularity Ω C_reg ↔
      0 ≤ C_reg ∧ ∀ g : Lp ℝ 2 (volume.restrict (Ω : Set Vec2)),
        ∃ w : TauCeti.Wkp volume Ω 2 2,
          ∃ hw0 : TauCeti.Wkp.firstOrder 1 w ∈ TauCeti.w1p0Submodule volume Ω 2,
            TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 g
              ⟨TauCeti.Wkp.firstOrder 1 w, hw0⟩ ∧
            ‖TauCeti.Wkp.iteratedGradient 1 w‖ ≤ C_reg * ‖g‖ :=
  Iff.rfl

/-- Nonnegativity of the regularity constant in `HasDualH2Regularity`. -/
theorem HasDualH2Regularity.nonneg {Ω : Opens Vec2} {C_reg : ℝ}
    (hreg : HasDualH2Regularity Ω C_reg) : 0 ≤ C_reg :=
  hreg.1

/-- **Optimal $L^2(\Omega)$ error estimate (`\label{d2}`)**: assuming full dual $H^2$-regularity
`HasDualH2Regularity ⟨Ω, hmesh.isOpen⟩ C_reg`, for any `k ≥ 1` and weak solution
`u ∈ W^{k+1,2}(Ω) ∩ H^1_0(Ω)` of `-Δ u = f`, the stabilizer-free virtual element solution `u_h`
satisfies `‖u - u_h‖_{L^2(Ω)} ≤ (4 C_{\mathrm{BH}}(1) 2^{k+1} C_{\mathrm{BH}}(k) σ^2 C_reg)
h^{k+1} ‖D^{k+1} u‖_{L^2(Ω)}`. -/
theorem sfVem_l2_error_bound {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q C_reg : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (hreg : HasDualH2Regularity ⟨Ω, hmesh.isOpen⟩ C_reg)
    {k : ℕ} (hk : 1 ≤ k) {f : Lp ℝ 2 (volume.restrict Ω)}
    (u : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    (hu0 : TauCeti.Wkp.firstOrder k u ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2)
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f
      ⟨TauCeti.Wkp.firstOrder k u, hu0⟩) :
    ‖TauCeti.W1p.value (TauCeti.Wkp.firstOrder k u -
        globalHctZeroToW1p hmesh k (sfVemSolution hmesh k f).1)‖ ≤
      (4 * brambleHilbertRefConst 1 le_rfl *
          (2 ^ (k + 1) * brambleHilbertRefConst k hk) * σ ^ 2 * C_reg) *
        simplexMeshDiam mesh ^ (k + 1) * ‖TauCeti.Wkp.iteratedGradient k u‖ := by
  let e₀ : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2 :=
    ⟨TauCeti.Wkp.firstOrder k u, hu0⟩ - globalHctZeroToW1p0 hmesh k (sfVemSolution hmesh k f).1
  let e : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 :=
    TauCeti.Wkp.firstOrder k u - globalHctZeroToW1p hmesh k (sfVemSolution hmesh k f).1
  have he_coe : (e₀ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) = e := by
    change TauCeti.Wkp.firstOrder k u -
      ((globalHctZeroToW1p0 hmesh k (sfVemSolution hmesh k f).1 :
        TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2) :
        TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) = e
    rw [coe_globalHctZeroToW1p0]
  let g : Lp ℝ 2 (volume.restrict Ω) := TauCeti.W1p.value e
  have hCreg_nn : 0 ≤ C_reg := hreg.1
  have hσ_nn : 0 ≤ σ := by linarith [hmesh.two_le_σ]
  have hbh1_nn : 0 ≤ brambleHilbertRefConst 1 le_rfl := (brambleHilbertRefConst_pos 1 le_rfl).le
  have hbhk_nn : 0 ≤ brambleHilbertRefConst k hk := (brambleHilbertRefConst_pos k hk).le
  have hdiam_nn : 0 ≤ simplexMeshDiam mesh := simplexMeshDiam_nonneg mesh
  by_cases hg0 : ‖g‖ = 0
  · change ‖g‖ ≤ _
    rw [hg0]
    positivity
  · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
    obtain ⟨w, hw0, hw_sol, hw_reg⟩ := hreg.2 g
    let w_h : vemInterpSpace hmesh k := sfVemSolution hmesh k g
    have hdual_eq :
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w), TauCeti.W1p.gradient e⟫ =
          ‖g‖ ^ 2 := by
      have hid := inner_gradient_eq_of_isWeakSolutionDirichlet hw_sol e₀
      rw [he_coe] at hid
      exact hid.trans (real_inner_self_eq_norm_sq g)
    have horth :
        ⟪TauCeti.W1p.gradient (globalHctZeroToW1p hmesh k w_h.1),
          TauCeti.W1p.gradient e⟫ = 0 := by
      rw [real_inner_comm]
      exact sfVem_galerkin_orthogonality hmesh hu_sol w_h
    have hsq_eq : ‖g‖ ^ 2 =
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w -
            globalHctZeroToW1p hmesh k w_h.1),
          TauCeti.W1p.gradient e⟫ := by
      rw [w1p_gradient_sub, inner_sub_left, hdual_eq, horth, sub_zero]
    have hcs : ‖g‖ ^ 2 ≤
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w -
            globalHctZeroToW1p hmesh k w_h.1)‖ * ‖TauCeti.W1p.gradient e‖ :=
      hsq_eq ▸ (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    let Iw : lagrangeZeroSpace hmesh 1 :=
      ⟨globalNodalInterpW1p0 hmesh le_rfl w hw0,
        globalNodalInterpW1p0_mem_zeroOnFacets hmesh le_rfl w hw0⟩
    have hcea_w :
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w -
            globalHctZeroToW1p hmesh k w_h.1)‖ ≤
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w - scalarFEToW1p hmesh Iw.1)‖ :=
      sfVem_cea_lagrangeZero_of_le hmesh hk hw_sol Iw
    have hbh_w :
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w - scalarFEToW1p hmesh Iw.1)‖ ≤
          brambleHilbertRefConst 1 le_rfl * σ * (2 * simplexMeshDiam mesh) ^ 1 * 2 *
            ‖TauCeti.Wkp.iteratedGradient 1 w‖ :=
      norm_gradient_sub_globalNodalInterpW1p0_le hmesh le_rfl w hw0
    have hw_bound :
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w -
            globalHctZeroToW1p hmesh k w_h.1)‖ ≤
          (4 * brambleHilbertRefConst 1 le_rfl * σ * simplexMeshDiam mesh) *
            (C_reg * ‖g‖) := by
      have hc_eq :
          brambleHilbertRefConst 1 le_rfl * σ * (2 * simplexMeshDiam mesh) ^ 1 * 2 =
            4 * brambleHilbertRefConst 1 le_rfl * σ * simplexMeshDiam mesh := by
        ring
      have h1 :
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w -
              globalHctZeroToW1p hmesh k w_h.1)‖ ≤
            (4 * brambleHilbertRefConst 1 le_rfl * σ * simplexMeshDiam mesh) *
              ‖TauCeti.Wkp.iteratedGradient 1 w‖ :=
        hcea_w.trans (hbh_w.trans_eq (by rw [hc_eq]))
      exact h1.trans (mul_le_mul_of_nonneg_left hw_reg (by positivity))
    have he_bound :
        ‖TauCeti.W1p.gradient e‖ ≤
          (2 ^ (k + 1) * brambleHilbertRefConst k hk * σ) *
            simplexMeshDiam mesh ^ k * ‖TauCeti.Wkp.iteratedGradient k u‖ :=
      sfVem_h1_error_bound hmesh hk u hu0 hu_sol
    have hmul :
        ‖g‖ ^ 2 ≤
          ((4 * brambleHilbertRefConst 1 le_rfl * σ * simplexMeshDiam mesh) * (C_reg * ‖g‖)) *
            ((2 ^ (k + 1) * brambleHilbertRefConst k hk * σ) *
              simplexMeshDiam mesh ^ k * ‖TauCeti.Wkp.iteratedGradient k u‖) :=
      hcs.trans (mul_le_mul hw_bound he_bound (norm_nonneg _) (by positivity))
    have hrhs_eq :
        ((4 * brambleHilbertRefConst 1 le_rfl * σ * simplexMeshDiam mesh) * (C_reg * ‖g‖)) *
            ((2 ^ (k + 1) * brambleHilbertRefConst k hk * σ) *
              simplexMeshDiam mesh ^ k * ‖TauCeti.Wkp.iteratedGradient k u‖) =
          ‖g‖ * ((4 * brambleHilbertRefConst 1 le_rfl *
              (2 ^ (k + 1) * brambleHilbertRefConst k hk) * σ ^ 2 * C_reg) *
            simplexMeshDiam mesh ^ (k + 1) * ‖TauCeti.Wkp.iteratedGradient k u‖) := by
      rw [pow_succ]
      ring
    rw [sq, hrhs_eq] at hmul
    exact le_of_mul_le_mul_left hmul hg_pos

/-- Equivalent $L^2(\Omega)$ error estimate for `globalHctGradInterp hmesh k
(sfVemTildeSolution hmesh k f)`. -/
theorem sfVem_l2_error_bound_tilde {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q C_reg : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (hreg : HasDualH2Regularity ⟨Ω, hmesh.isOpen⟩ C_reg)
    {k : ℕ} (hk : 1 ≤ k) {f : Lp ℝ 2 (volume.restrict Ω)}
    (u : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    (hu0 : TauCeti.Wkp.firstOrder k u ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2)
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f
      ⟨TauCeti.Wkp.firstOrder k u, hu0⟩) :
    ‖TauCeti.W1p.value (TauCeti.Wkp.firstOrder k u -
        globalHctZeroToW1p hmesh k
          (globalHctGradInterp hmesh k (sfVemTildeSolution hmesh k f)))‖ ≤
      (4 * brambleHilbertRefConst 1 le_rfl *
          (2 ^ (k + 1) * brambleHilbertRefConst k hk) * σ ^ 2 * C_reg) *
        simplexMeshDiam mesh ^ (k + 1) * ‖TauCeti.Wkp.iteratedGradient k u‖ := by
  rw [globalHctGradInterp_sfVemTildeSolution]
  exact sfVem_l2_error_bound hmesh hreg hk u hu0 hu_sol

end L2ErrorEstimate

end Papers.arxiv_2309_09660

end
