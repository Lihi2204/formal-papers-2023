module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyu Tan, "On Lagrange multipliers of
   constrained optimization in Hilbert spaces", arXiv:2306.03261,
   https://arxiv.org/abs/2306.03261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2306_03261.AugmentedLagrangian
import «Papers».arxiv_2306_03261.StrongConvexity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Module.Dual.Adjoint

/-!
# Existence, Uniqueness, and ALM Convergence of Essential Lagrange Multipliers

Uniqueness, adjoint-range existence characterization, closed-range necessity and sufficiency,
finite-dimensional corollaries, global optimality sufficiency, and classical augmented Lagrangian
multiplier weak convergence for essential Lagrange multipliers of constrained strongly convex
optimization problems in real Hilbert spaces.

## Main declarations

- `Papers.arxiv_2306_03261.isEssentialLagrangeMultiplier_unique`: uniqueness of the essential
  Lagrange multiplier in `closure (range S)`.
- `Papers.arxiv_2306_03261.exists_isEssentialLagrangeMultiplier_iff_mem_range_adjoint` and
  `exists_isEssentialLagrangeMultiplier_iff_mem_range_adjoint_of_contDiff`: equivalence between
  existence of the essential Lagrange multiplier and `-∇θ(uStar) ∈ range S^*`.
- `Papers.arxiv_2306_03261.isClosed_range_adjoint_iff_isClosed_range`,
  `Papers.arxiv_2306_03261.exists_isEssentialLagrangeMultiplier_of_isClosed_range`,
  `Papers.arxiv_2306_03261.isClosed_range_of_forall_exists_isEssentialLagrangeMultiplier`, and
  `Papers.arxiv_2306_03261.isClosed_range_iff_forall_exists_isEssentialLagrangeMultiplier`:
  closed-range equivalence for universal existence of the essential Lagrange multiplier.
- `Papers.arxiv_2306_03261.exists_isEssentialLagrangeMultiplier_of_finiteDimensional_range` and
  `Papers.arxiv_2306_03261.exists_isEssentialLagrangeMultiplier_of_finiteDimensional`:
  existence of the essential Lagrange multiplier when `range S` or `X` is finite-dimensional.
- `Papers.arxiv_2306_03261.isModelGlobalMinimizer_of_isEssentialLagrangeMultiplier` and
  `isModelGlobalMinimizer_iff_exists_isEssentialLagrangeMultiplier_of_isClosed_range`:
  optimality sufficiency and closed-range optimality equivalence via essential multipliers.
- `Papers.arxiv_2306_03261.alm_tendsto_inner_of_isEssentialLagrangeMultiplier`,
  `Papers.arxiv_2306_03261.isEssentialLagrangeMultiplier_of_alm_weak_tendsto`, and
  `Papers.arxiv_2306_03261.alm_starProjection_weak_tendsto_of_isClosed_range`:
  characterization of classical ALM multiplier convergence on `closure (range S)` via the essential
  Lagrange multiplier.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`), Section 3.1 (`thm:ELM_unique`, `thm:ELM_exist_iff`,
  `thm:ELM_exist_aiff`, `cor:finite`, `cor:finite-d`, `thm:optimality`, and Corollary 3.4) and
  Section 3.3 (`thm:ALM-ELM`, `eq:m-c`, and Corollary 3.10).
-/

namespace Papers.arxiv_2306_03261

open Filter Topology InnerProductSpace Set

public section

section UniquenessAndSufficiency

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Uniqueness of the essential Lagrange multiplier of the model problem at `uStar`. -/
theorem isEssentialLagrangeMultiplier_unique {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X}
    {uStar : U} {lam₁ lam₂ : X}
    (h₁ : IsEssentialLagrangeMultiplier θ S K uStar lam₁)
    (h₂ : IsEssentialLagrangeMultiplier θ S K uStar lam₂) :
    lam₁ = lam₂ := by
  obtain ⟨hmem₁, hstat₁, _⟩ := isEssentialLagrangeMultiplier_iff.mp h₁
  obtain ⟨hmem₂, hstat₂, _⟩ := isEssentialLagrangeMultiplier_iff.mp h₂
  let d : X := lam₁ - lam₂
  have hd_mem : d ∈ closure (S.range : Set X) := by
    rw [← S.range.topologicalClosure_coe]
    exact S.range.topologicalClosure.sub_mem hmem₁ hmem₂
  have hsub_zero : (S.range : Set X) ⊆ {x : X | ⟪d, x⟫_ℝ = 0} := by
    rintro _ ⟨v, rfl⟩
    change ⟪lam₁ - lam₂, S v⟫_ℝ = 0
    rw [inner_sub_left]
    linarith [hstat₁ v, hstat₂ v]
  have hcl : IsClosed {x : X | ⟪d, x⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hd_self : ⟪d, d⟫_ℝ = 0 := closure_minimal hsub_zero hcl hd_mem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hd_self)

/-- Sufficiency of an essential Lagrange multiplier for global optimality: if a feasible point
`uStar` (`S uStar ∈ K`) admits an essential Lagrange multiplier `lamStar`, then `uStar` is a global
minimizer of the model problem `min θ(u)` subject to `S u ∈ K`. -/
theorem isModelGlobalMinimizer_of_isEssentialLagrangeMultiplier {c₀ : ℝ} {θ : U → ℝ}
    {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lamStar : X} (hc₀ : 0 ≤ c₀)
    (hK_conv : Convex ℝ K) (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ)
    (hfeas : S uStar ∈ K) (hELM : IsEssentialLagrangeMultiplier θ S K uStar lamStar) :
    IsModelGlobalMinimizer θ S K uStar := by
  rw [isModelGlobalMinimizer_iff_gradient_nonneg hc₀ hK_conv hθ hsc]
  refine ⟨hfeas, fun v hv ↦ ?_⟩
  obtain ⟨_, hstat, hdual⟩ := isEssentialLagrangeMultiplier_iff.mp hELM
  have hSv_mem : S v ∈ closure (K ∩ (S.range : Set X)) :=
    subset_closure ⟨hv, v, rfl⟩
  have h1 := hstat (v - uStar)
  rw [map_sub] at h1
  have h2 := hdual (S v) hSv_mem
  linarith

end UniquenessAndSufficiency

section ExistenceAndClosedRange

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma starProjection_inner_eq_of_mem (P : Submodule ℝ X) [P.HasOrthogonalProjection]
    (x y : X) (hy : y ∈ P) :
    ⟪P.starProjection x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have h0 : ⟪x - P.starProjection x, y⟫_ℝ = 0 := P.starProjection_inner_eq_zero x y hy
  rw [inner_sub_left] at h0
  linarith

/-- Any essential Lagrange multiplier `lamStar` at `uStar` satisfies `S^*(lamStar) = -∇θ(uStar)`,
hence `-∇θ(uStar) ∈ Set.range S.adjoint`. -/
theorem neg_gradient_mem_range_adjoint_of_isEssentialLagrangeMultiplier {θ : U → ℝ}
    {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lamStar : X}
    (hELM : IsEssentialLagrangeMultiplier θ S K uStar lamStar) :
    -gradient θ uStar ∈ Set.range S.adjoint := by
  obtain ⟨_, hstat, _⟩ := isEssentialLagrangeMultiplier_iff.mp hELM
  refine ⟨lamStar, ?_⟩
  apply ext_inner_right ℝ
  intro v
  rw [S.adjoint_inner_left, inner_neg_left]
  linarith [hstat v]

/-- Equivalence between existence of an essential Lagrange multiplier at the global minimizer
`uStar` of the strongly convex model problem and membership `-∇θ(uStar) ∈ Set.range S.adjoint`. -/
theorem exists_isEssentialLagrangeMultiplier_iff_mem_range_adjoint {c₀ : ℝ} {θ : U → ℝ}
    {S : U →L[ℝ] X} {K : Set X} {uStar : U} (hc₀ : 0 < c₀) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K) (hθ : Differentiable ℝ θ) (hgrad : Continuous (gradient θ))
    (hsc : IsStronglyConvexGrad c₀ θ) (huStar : IsModelGlobalMinimizer θ S K uStar) :
    (∃ lamStar : X, IsEssentialLagrangeMultiplier θ S K uStar lamStar) ↔
      -gradient θ uStar ∈ Set.range S.adjoint := by
  constructor
  · rintro ⟨lamStar, hELM⟩
    exact neg_gradient_mem_range_adjoint_of_isEssentialLagrangeMultiplier hELM
  · rintro ⟨lamBar, hlamBar⟩
    have hfeas : S uStar ∈ K := (isModelGlobalMinimizer_iff.mp huStar).1
    obtain ⟨lam, hw⟩ := (isModelGlobalMinimizer_iff_exists_isWeakAsymptoticKKT
      hc₀ hK_cl hK_conv hθ hgrad hsc hfeas).mp huStar
    obtain ⟨hw_stat, hw_dual⟩ := isWeakAsymptoticKKT_iff.mp hw
    let P : Submodule ℝ X := S.range.topologicalClosure
    let lamStar : X := P.starProjection lamBar
    have hstat_lamStar : ∀ v : U, ⟪gradient θ uStar, v⟫_ℝ + ⟪lamStar, S v⟫_ℝ = 0 := by
      intro v
      have hSv_mem : S v ∈ P := S.range.le_topologicalClosure ⟨v, rfl⟩
      have hproj : ⟪lamStar, S v⟫_ℝ = ⟪lamBar, S v⟫_ℝ :=
        starProjection_inner_eq_of_mem P lamBar (S v) hSv_mem
      have hadj : ⟪lamBar, S v⟫_ℝ = -⟪gradient θ uStar, v⟫_ℝ := by
        rw [← S.adjoint_inner_left, hlamBar, inner_neg_left]
      linarith
    refine ⟨lamStar, isEssentialLagrangeMultiplier_iff.mpr ⟨P.starProjection_apply_mem lamBar,
      hstat_lamStar, ?_⟩⟩
    have hsub : K ∩ (S.range : Set X) ⊆ {ζ : X | 0 ≤ -⟪lamStar, ζ - S uStar⟫_ℝ} := by
      rintro _ ⟨hζK, v, rfl⟩
      change 0 ≤ -⟪lamStar, S v - S uStar⟫_ℝ
      have hlim_real : Tendsto (fun k ↦ ⟪lam k, S v - S uStar⟫_ℝ) atTop
          (𝓝 ⟪lamStar, S v - S uStar⟫_ℝ) := by
        have heq_lim : -⟪gradient θ uStar, v - uStar⟫_ℝ = ⟪lamStar, S v - S uStar⟫_ℝ := by
          have h := hstat_lamStar (v - uStar)
          rw [map_sub] at h
          linarith
        have h := hw_stat (v - uStar)
        rwa [map_sub, heq_lim] at h
      have hcoe_cont : Continuous (fun r : ℝ ↦ (r : EReal)) :=
        EReal.continuous_coe_iff.mpr continuous_id
      have hls_eq : Filter.limsup (fun k ↦ ((⟪lam k, S v - S uStar⟫_ℝ : ℝ) : EReal)) atTop =
          ((⟪lamStar, S v - S uStar⟫_ℝ : ℝ) : EReal) :=
        ((hcoe_cont.tendsto _).comp hlim_real).limsup_eq
      have hle_zero : ((⟪lamStar, S v - S uStar⟫_ℝ : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := by
        simpa [hls_eq] using hw_dual (S v) hζK
      linarith [EReal.coe_le_coe_iff.mp hle_zero]
    have hcl : IsClosed {ζ : X | 0 ≤ -⟪lamStar, ζ - S uStar⟫_ℝ} :=
      isClosed_le continuous_const
        ((continuous_const.inner (continuous_id.sub continuous_const)).neg)
    exact fun ζ hζ ↦ closure_minimal hsub hcl hζ

/-- Continuous Fréchet differentiability (`ContDiff ℝ 1 θ`) version of the adjoint-range
characterization for existence of the essential Lagrange multiplier. -/
theorem exists_isEssentialLagrangeMultiplier_iff_mem_range_adjoint_of_contDiff {c₀ : ℝ}
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} (hc₀ : 0 < c₀) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K) (hθ : ContDiff ℝ 1 θ) (hsc : IsStronglyConvexGrad c₀ θ)
    (huStar : IsModelGlobalMinimizer θ S K uStar) :
    (∃ lamStar : X, IsEssentialLagrangeMultiplier θ S K uStar lamStar) ↔
      -gradient θ uStar ∈ Set.range S.adjoint := by
  obtain ⟨hdiff, hgrad⟩ := differentiable_and_continuous_gradient_of_contDiff hθ
  exact exists_isEssentialLagrangeMultiplier_iff_mem_range_adjoint hc₀ hK_cl hK_conv hdiff hgrad
    hsc huStar

/-- Hilbert-space closed range equivalence: `Set.range S.adjoint` is closed in `U` if and only if
`S.range` is closed in `X`. -/
theorem isClosed_range_adjoint_iff_isClosed_range (S : U →L[ℝ] X) :
    IsClosed (Set.range S.adjoint) ↔ IsClosed (S.range : Set X) := by
  have hrel : ∀ x : X,
      (ContinuousLinearMap.precomp ℝ S : StrongDual ℝ X →L[ℝ] StrongDual ℝ U) (toDual ℝ X x) =
        toDual ℝ U (S.adjoint x) := by
    intro x
    have hlin := LinearMap.congr_fun (ContinuousLinearMap.precomp_comp_toDual S) x
    simpa using hlin
  have hrange_eq :
      ((ContinuousLinearMap.precomp ℝ S : StrongDual ℝ X →L[ℝ] StrongDual ℝ U).range :
        Set (StrongDual ℝ U)) = (toDual ℝ U) '' Set.range S.adjoint := by
    ext φ
    simp only [LinearMap.coe_range, ContinuousLinearMap.coe_coe, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨ψ, rfl⟩
      obtain ⟨x, rfl⟩ := (toDual ℝ X).surjective ψ
      exact ⟨S.adjoint x, ⟨x, rfl⟩, (hrel x).symm⟩
    · rintro ⟨u, ⟨x, rfl⟩, rfl⟩
      exact ⟨toDual ℝ X x, hrel x⟩
  rw [← ContinuousLinearMap.isClosed_range_precomp_iff S, hrange_eq]
  exact (toDual ℝ U).toHomeomorph.isClosed_image.symm

/-- Existence of the essential Lagrange multiplier at the global minimizer `uStar` whenever
`S.range` is closed in `X`. -/
theorem exists_isEssentialLagrangeMultiplier_of_isClosed_range {c₀ : ℝ} {θ : U → ℝ}
    {S : U →L[ℝ] X} {K : Set X} {uStar : U} (hc₀ : 0 < c₀) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K) (hθ : Differentiable ℝ θ) (hgrad : Continuous (gradient θ))
    (hsc : IsStronglyConvexGrad c₀ θ) (huStar : IsModelGlobalMinimizer θ S K uStar)
    (hS_cl : IsClosed (S.range : Set X)) :
    ∃ lamStar : X, IsEssentialLagrangeMultiplier θ S K uStar lamStar := by
  rw [exists_isEssentialLagrangeMultiplier_iff_mem_range_adjoint hc₀ hK_cl hK_conv hθ hgrad hsc
    huStar]
  have hfeas : S uStar ∈ K := (isModelGlobalMinimizer_iff.mp huStar).1
  obtain ⟨lam, hw⟩ := (isModelGlobalMinimizer_iff_exists_isWeakAsymptoticKKT
    hc₀ hK_cl hK_conv hθ hgrad hsc hfeas).mp huStar
  obtain ⟨hw_stat, _⟩ := isWeakAsymptoticKKT_iff.mp hw
  have hmem_orth : -gradient θ uStar ∈ S.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hSv : S v = 0 := LinearMap.mem_ker.mp hv
    have hlim : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (-⟪gradient θ uStar, v⟫_ℝ)) := by
      have h := hw_stat v
      simp_rw [hSv, inner_zero_right] at h
      exact h
    have hzero : 0 = -⟪gradient θ uStar, v⟫_ℝ := tendsto_nhds_unique tendsto_const_nhds hlim
    rw [inner_neg_right, real_inner_comm]
    linarith
  rw [S.orthogonal_ker, ← SetLike.mem_coe, S.adjoint.range.topologicalClosure_coe,
    LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hmem_orth
  have hadj_cl : IsClosed (Set.range S.adjoint) :=
    (isClosed_range_adjoint_iff_isClosed_range S).mpr hS_cl
  rwa [hadj_cl.closure_eq] at hmem_orth

/-- Converse closed-range theorem: if the essential Lagrange multiplier exists at the global
minimizer for every closed convex feasible set `K` and continuously differentiable strongly convex
objective `θ`, then `S.range` is closed in `X`. -/
theorem isClosed_range_of_forall_exists_isEssentialLagrangeMultiplier {S : U →L[ℝ] X}
    (hex : ∀ (K : Set X) (c₀ : ℝ) (θ : U → ℝ) (uStar : U),
      IsClosed K → Convex ℝ K → (S ⁻¹' K).Nonempty → 0 < c₀ → ContDiff ℝ 1 θ →
        IsStronglyConvexGrad c₀ θ → IsModelGlobalMinimizer θ S K uStar →
        ∃ lamStar : X, IsEssentialLagrangeMultiplier θ S K uStar lamStar) :
    IsClosed (S.range : Set X) := by
  rw [← isClosed_range_adjoint_iff_isClosed_range]
  rw [← closure_subset_iff_isClosed]
  intro w hw
  have hw_tc : w ∈ S.adjoint.range.topologicalClosure := by
    rw [← SetLike.mem_coe, S.adjoint.range.topologicalClosure_coe, LinearMap.coe_range,
      ContinuousLinearMap.coe_coe]
    exact hw
  rw [← S.orthogonal_ker] at hw_tc
  let u₀ : U := -w
  have hu₀_orth : u₀ ∈ S.kerᗮ := S.kerᗮ.neg_mem hw_tc
  let fZero : U → ℝ := fun _ ↦ 0
  let θ : U → ℝ := surrogateObjective fZero 0 1
  have hgrad_zero : gradient fZero 0 = 0 := by
    have h0 : HasGradientAt fZero 0 0 := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]
      exact hasFDerivAt_const (0 : ℝ) (0 : U)
    exact h0.gradient
  have hθ_eq : ∀ u : U, θ u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    intro u
    simp [θ, fZero, hgrad_zero]
  have hθ_cd : ContDiff ℝ 1 θ := by
    have heq : θ = fun u : U ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 := funext hθ_eq
    rw [heq]
    exact contDiff_const.mul (contDiff_norm_sq ℝ)
  have hsc : IsStronglyConvexGrad 1 θ := isStronglyConvexGrad_surrogateObjective fZero 0 1
  have hmin : IsModelGlobalMinimizer θ S {S u₀} u₀ := by
    rw [isModelGlobalMinimizer_iff]
    refine ⟨rfl, fun u hu ↦ ?_⟩
    have hker : u - u₀ ∈ S.ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
        Set.mem_singleton_iff.mp hu, sub_self]
    have horth : ⟪u₀, u - u₀⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal S.ker u₀).mp hu₀_orth (u - u₀) hker
    have hsplit : u = u₀ + (u - u₀) := (add_sub_cancel u₀ u).symm
    have hnorm_sq : ‖u‖ ^ 2 = ‖u₀‖ ^ 2 + ‖u - u₀‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, horth]
      ring
    rw [hθ_eq u₀, hθ_eq u, hnorm_sq]
    have hnn : 0 ≤ ‖u - u₀‖ ^ 2 := sq_nonneg _
    linarith
  obtain ⟨lamStar, hELM⟩ := hex {S u₀} 1 θ u₀ isClosed_singleton (convex_singleton (S u₀))
    ⟨u₀, rfl⟩ zero_lt_one hθ_cd hsc hmin
  have hmem := neg_gradient_mem_range_adjoint_of_isEssentialLagrangeMultiplier hELM
  have hgrad_u₀ : gradient θ u₀ = u₀ := by
    simp [θ, gradient_surrogateObjective, hgrad_zero]
  have hneg : -gradient θ u₀ = w := by
    rw [hgrad_u₀]
    simp [u₀]
  rwa [hneg] at hmem

/-- Closedness of `S.range` in `X` is necessary and sufficient for the essential Lagrange
multiplier to exist for every instance of the strongly convex model problem. -/
theorem isClosed_range_iff_forall_exists_isEssentialLagrangeMultiplier (S : U →L[ℝ] X) :
    IsClosed (S.range : Set X) ↔
      ∀ (K : Set X) (c₀ : ℝ) (θ : U → ℝ) (uStar : U),
        IsClosed K → Convex ℝ K → (S ⁻¹' K).Nonempty → 0 < c₀ → ContDiff ℝ 1 θ →
          IsStronglyConvexGrad c₀ θ → IsModelGlobalMinimizer θ S K uStar →
          ∃ lamStar : X, IsEssentialLagrangeMultiplier θ S K uStar lamStar := by
  constructor
  · intro hcl K c₀ θ uStar hK_cl hK_conv _ hc₀ hθ hsc huStar
    obtain ⟨hdiff, hgrad⟩ := differentiable_and_continuous_gradient_of_contDiff hθ
    exact exists_isEssentialLagrangeMultiplier_of_isClosed_range hc₀ hK_cl hK_conv hdiff hgrad
      hsc huStar hcl
  · exact isClosed_range_of_forall_exists_isEssentialLagrangeMultiplier

/-- Existence of the essential Lagrange multiplier whenever `S.range` is finite-dimensional. -/
theorem exists_isEssentialLagrangeMultiplier_of_finiteDimensional_range {c₀ : ℝ} {θ : U → ℝ}
    {S : U →L[ℝ] X} {K : Set X} {uStar : U} [FiniteDimensional ℝ S.range] (hc₀ : 0 < c₀)
    (hK_cl : IsClosed K) (hK_conv : Convex ℝ K) (hθ : Differentiable ℝ θ)
    (hgrad : Continuous (gradient θ)) (hsc : IsStronglyConvexGrad c₀ θ)
    (huStar : IsModelGlobalMinimizer θ S K uStar) :
    ∃ lamStar : X, IsEssentialLagrangeMultiplier θ S K uStar lamStar :=
  exists_isEssentialLagrangeMultiplier_of_isClosed_range hc₀ hK_cl hK_conv hθ hgrad hsc huStar
    S.range.isClosed_of_finiteDimensional

/-- Existence of the essential Lagrange multiplier whenever the target space `X` is
finite-dimensional. -/
theorem exists_isEssentialLagrangeMultiplier_of_finiteDimensional {c₀ : ℝ} {θ : U → ℝ}
    {S : U →L[ℝ] X} {K : Set X} {uStar : U} [FiniteDimensional ℝ X] (hc₀ : 0 < c₀)
    (hK_cl : IsClosed K) (hK_conv : Convex ℝ K) (hθ : Differentiable ℝ θ)
    (hgrad : Continuous (gradient θ)) (hsc : IsStronglyConvexGrad c₀ θ)
    (huStar : IsModelGlobalMinimizer θ S K uStar) :
    ∃ lamStar : X, IsEssentialLagrangeMultiplier θ S K uStar lamStar :=
  exists_isEssentialLagrangeMultiplier_of_finiteDimensional_range hc₀ hK_cl hK_conv hθ hgrad hsc
    huStar

/-- Equivalence between global optimality of a feasible point `uStar` (`S uStar ∈ K`) and
existence of an essential Lagrange multiplier at `uStar` when `S.range` is closed in `X`. -/
theorem isModelGlobalMinimizer_iff_exists_isEssentialLagrangeMultiplier_of_isClosed_range
    {c₀ : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} (hc₀ : 0 < c₀)
    (hK_cl : IsClosed K) (hK_conv : Convex ℝ K) (hθ : Differentiable ℝ θ)
    (hgrad : Continuous (gradient θ)) (hsc : IsStronglyConvexGrad c₀ θ)
    (hS_cl : IsClosed (S.range : Set X)) (hfeas : S uStar ∈ K) :
    IsModelGlobalMinimizer θ S K uStar ↔
      ∃ lamStar : X, IsEssentialLagrangeMultiplier θ S K uStar lamStar := by
  constructor
  · intro huStar
    exact exists_isEssentialLagrangeMultiplier_of_isClosed_range hc₀ hK_cl hK_conv hθ hgrad hsc
      huStar hS_cl
  · rintro ⟨lamStar, hELM⟩
    exact isModelGlobalMinimizer_of_isEssentialLagrangeMultiplier hc₀.le hK_conv hθ hsc hfeas hELM

end ExistenceAndClosedRange

section ALMMultiplierConvergence

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- If the essential Lagrange multiplier `lamStar` exists at `uStar`, then the multipliers
`lamSeq` generated by the classical augmented Lagrangian method satisfy
`⟪lamSeq k, S v⟫ → ⟪lamStar, S v⟫` for every `v : U`. -/
theorem alm_tendsto_inner_of_isEssentialLagrangeMultiplier {c₀ β : ℝ} {θ : U → ℝ}
    {S : U →L[ℝ] X} {K : Set X} {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X} {uStar : U} {lamStar : X}
    (hc₀ : 0 < c₀) (hβ : 0 < β) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hθ : Differentiable ℝ θ) (hgrad : Continuous (gradient θ))
    (hsc : IsStronglyConvexGrad c₀ θ) (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq)
    (huStar : IsModelGlobalMinimizer θ S K uStar)
    (hELM : IsEssentialLagrangeMultiplier θ S K uStar lamStar) (v : U) :
    Tendsto (fun k ↦ ⟪lamSeq k, S v⟫_ℝ) atTop (𝓝 ⟪lamStar, S v⟫_ℝ) := by
  have hw := isWeakAsymptoticKKT_of_isALMIterateSeq hc₀ hβ hK_cl hK_conv hθ hgrad hsc hALM huStar
  obtain ⟨hw_stat, _⟩ := isWeakAsymptoticKKT_iff.mp hw
  obtain ⟨_, hELM_stat, _⟩ := isEssentialLagrangeMultiplier_iff.mp hELM
  have heq : -⟪gradient θ uStar, v⟫_ℝ = ⟪lamStar, S v⟫_ℝ := by linarith [hELM_stat v]
  have h := hw_stat v
  rwa [heq] at h

/-- If the orthogonal projections of the classical augmented Lagrangian multipliers onto
`closure (range S)` converge weakly in `closure (range S)` to `lamStar ∈ closure (range S)`, then
`lamStar` is the essential Lagrange multiplier at `uStar`. -/
theorem isEssentialLagrangeMultiplier_of_alm_weak_tendsto [CompleteSpace X] {c₀ β : ℝ}
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X}
    {uStar : U} {lamStar : X} (hc₀ : 0 < c₀) (hβ : 0 < β) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K) (hθ : Differentiable ℝ θ) (hgrad : Continuous (gradient θ))
    (hsc : IsStronglyConvexGrad c₀ θ) (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq)
    (huStar : IsModelGlobalMinimizer θ S K uStar) (hmem : lamStar ∈ S.range.topologicalClosure)
    (hweak : ∀ ζ ∈ S.range.topologicalClosure,
      Tendsto (fun k ↦ ⟪S.range.topologicalClosure.starProjection (lamSeq k), ζ⟫_ℝ)
        atTop (𝓝 ⟪lamStar, ζ⟫_ℝ)) :
    IsEssentialLagrangeMultiplier θ S K uStar lamStar := by
  have hw := isWeakAsymptoticKKT_of_isALMIterateSeq hc₀ hβ hK_cl hK_conv hθ hgrad hsc hALM huStar
  obtain ⟨hw_stat, hw_dual⟩ := isWeakAsymptoticKKT_iff.mp hw
  let P : Submodule ℝ X := S.range.topologicalClosure
  have hlim_P : ∀ ζ ∈ P, Tendsto (fun k ↦ ⟪lamSeq k, ζ⟫_ℝ) atTop (𝓝 ⟪lamStar, ζ⟫_ℝ) := by
    intro ζ hζ
    refine (hweak ζ hζ).congr fun k ↦ ?_
    exact starProjection_inner_eq_of_mem P (lamSeq k) ζ hζ
  have hstat : ∀ v : U, ⟪gradient θ uStar, v⟫_ℝ + ⟪lamStar, S v⟫_ℝ = 0 := by
    intro v
    have hSv : S v ∈ P := S.range.le_topologicalClosure ⟨v, rfl⟩
    have heq := tendsto_nhds_unique (hlim_P (S v) hSv) (hw_stat v)
    linarith
  rw [isEssentialLagrangeMultiplier_iff]
  refine ⟨hmem, hstat, ?_⟩
  have hsub : K ∩ (S.range : Set X) ⊆ {ζ : X | 0 ≤ -⟪lamStar, ζ - S uStar⟫_ℝ} := by
    rintro ζ ⟨hζK, hζR⟩
    change 0 ≤ -⟪lamStar, ζ - S uStar⟫_ℝ
    have hdiff_mem : ζ - S uStar ∈ P :=
      P.sub_mem (S.range.le_topologicalClosure hζR) (S.range.le_topologicalClosure ⟨uStar, rfl⟩)
    have hcoe_cont : Continuous (fun r : ℝ ↦ (r : EReal)) :=
      EReal.continuous_coe_iff.mpr continuous_id
    have hls_eq : Filter.limsup (fun k ↦ ((⟪lamSeq k, ζ - S uStar⟫_ℝ : ℝ) : EReal)) atTop =
        ((⟪lamStar, ζ - S uStar⟫_ℝ : ℝ) : EReal) :=
      ((hcoe_cont.tendsto _).comp (hlim_P (ζ - S uStar) hdiff_mem)).limsup_eq
    have hle_zero : ((⟪lamStar, ζ - S uStar⟫_ℝ : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := by
      simpa [hls_eq] using hw_dual ζ hζK
    linarith [EReal.coe_le_coe_iff.mp hle_zero]
  have hcl : IsClosed {ζ : X | 0 ≤ -⟪lamStar, ζ - S uStar⟫_ℝ} :=
    isClosed_le continuous_const
      ((continuous_const.inner (continuous_id.sub continuous_const)).neg)
  exact fun ζ hζ ↦ closure_minimal hsub hcl hζ

/-- When `S.range` is closed in `X`, the orthogonal projections of the classical augmented
Lagrangian multipliers onto `S.range` always converge weakly on `S.range` to the unique essential
Lagrange multiplier `lamStar` at `uStar`. -/
theorem alm_starProjection_weak_tendsto_of_isClosed_range [CompleteSpace X] {c₀ β : ℝ}
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X}
    {uStar : U} (hc₀ : 0 < c₀) (hβ : 0 < β) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hθ : Differentiable ℝ θ) (hgrad : Continuous (gradient θ))
    (hsc : IsStronglyConvexGrad c₀ θ) (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq)
    (huStar : IsModelGlobalMinimizer θ S K uStar) (hS_cl : IsClosed (S.range : Set X)) :
    ∃! lamStar : X,
      IsEssentialLagrangeMultiplier θ S K uStar lamStar ∧
        ∀ ζ ∈ S.range,
          Tendsto (fun k ↦ ⟪S.range.topologicalClosure.starProjection (lamSeq k), ζ⟫_ℝ)
            atTop (𝓝 ⟪lamStar, ζ⟫_ℝ) := by
  obtain ⟨lamStar, hELM⟩ := exists_isEssentialLagrangeMultiplier_of_isClosed_range
    hc₀ hK_cl hK_conv hθ hgrad hsc huStar hS_cl
  refine ⟨lamStar, ⟨hELM, ?_⟩, ?_⟩
  · rintro _ ⟨v, rfl⟩
    have hSv : S v ∈ S.range.topologicalClosure := S.range.le_topologicalClosure ⟨v, rfl⟩
    have hlim := alm_tendsto_inner_of_isEssentialLagrangeMultiplier hc₀ hβ hK_cl hK_conv hθ
      hgrad hsc hALM huStar hELM v
    refine hlim.congr fun k ↦ ?_
    exact (starProjection_inner_eq_of_mem S.range.topologicalClosure (lamSeq k) (S v) hSv).symm
  · rintro lam' ⟨hELM', _⟩
    exact isEssentialLagrangeMultiplier_unique hELM' hELM

end ALMMultiplierConvergence

end

end Papers.arxiv_2306_03261
