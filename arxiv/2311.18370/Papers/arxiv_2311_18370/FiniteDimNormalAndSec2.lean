module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Sang Kim, Pham Tien Son, Nguyen Minh
   Tung, Nguyen Van Tuyen, "Coderivatives at infinity of set-valued mappings", arXiv:2311.18370,
   https://arxiv.org/abs/2311.18370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18370.Defs
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

import PaperLib.Analysis.AbstractConvexity.Variational
import PaperLib.Optimization.SetOptimization.Gerstewitz
import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
import PaperLib.Optimization.VariationalAnalysis.MordukhovichCriterion
import PaperLib.Optimization.VariationalAnalysis.PreimageNormalCone
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Product Normal Cone Bridges, Section 2 Variational Prerequisites, and Gerstewitz Calculus

Bridge lemmas and Section 2 variational analysis results supporting Kim, Pham, Tung, and Tuyen
(`arXiv:2311.18370`):
- Product Fréchet and limiting normal cone identifications with `WithLp 2 (H₁ × H₂)` and primal
  coderivatives (`mem_prodFrechetNormalCone_iff_withLp`, `mem_prodLimitingNormalCone_iff_withLp`,
  `mem_prodLimitingNormalCone_iff_exists_seq`, `exists_seq_of_innerLimitingCoderivative`).
- Section 2 remark properties: closedness and convexity of Fréchet normal cones, closed-cone
  (and possibly non-convex) limiting normal cones (Remark 2.2(i)), and coincidence of Fréchet and
  limiting normal cones with the differential-geometric normal space on `C¹` embedded submanifolds
  (Remark 2.2(ii)).
- Section 2 lemmas: contingent polarity and nearest-point characterization of limiting normals
  (`frechetNormalCone_eq_polar_tangentCone`, `mem_limitingNormalCone_iff_exists_nearestPts`),
  indicator, norm, Fermat, and sum rules (`subdiff_indicatorEReal_eq_normalCone`,
  `subdiff_norm_sub_eq`, `fermat_rule_localMin`, `subdiff_add_coe_subset`,
  `subdiff_finset_sum_subset`), and Ekeland's variational principle
  (`ekeland_variational_principle`).
- Gerstewitz–Tammer scalarizing functional calculus (`gerstewitzFun`, `gerstewitz_lipschitz`,
  `gerstewitz_subdiff_eq`).

## Main declarations

- `Papers.arxiv_2311_18370.mem_prodFrechetNormalCone_iff_withLp`,
  `Papers.arxiv_2311_18370.mem_prodLimitingNormalCone_iff_withLp`,
  `Papers.arxiv_2311_18370.mem_prodLimitingNormalCone_iff_exists_seq`,
  `Papers.arxiv_2311_18370.exists_seq_of_innerLimitingCoderivative`.
- `Papers.arxiv_2311_18370.convex_innerFrechetNormalCone`,
  `Papers.arxiv_2311_18370.convex_prodFrechetNormalCone`,
  `Papers.arxiv_2311_18370.isClosed_prodFrechetNormalCone`,
  `Papers.arxiv_2311_18370.not_convex_innerLimitingNormalCone_axes`,
  `Papers.arxiv_2311_18370.innerFrechetNormalCone_eq_orthogonal_submanifoldTangentSubspace`,
  `Papers.arxiv_2311_18370.innerLimitingNormalCone_eq_orthogonal_submanifoldTangentSubspace`.
- `Papers.arxiv_2311_18370.frechetNormalCone_eq_polar_tangentCone`,
  `Papers.arxiv_2311_18370.mem_limitingNormalCone_iff_exists_nearestPts`,
  `Papers.arxiv_2311_18370.subdiff_indicatorEReal_eq_normalCone`,
  `Papers.arxiv_2311_18370.subdiff_norm_sub_eq`,
  `Papers.arxiv_2311_18370.fermat_rule_localMin`,
  `Papers.arxiv_2311_18370.subdiff_add_coe_subset`,
  `Papers.arxiv_2311_18370.subdiff_finset_sum_subset`,
  `Papers.arxiv_2311_18370.ekeland_variational_principle`.
- `Papers.arxiv_2311_18370.gerstewitzFun`,
  `Papers.arxiv_2311_18370.gerstewitz_lipschitz`,
  `Papers.arxiv_2311_18370.gerstewitz_subdiff_eq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.18370`):
- Section 2 (Remark 2.2, lines 224–310).
- Section 5 (`\label{Tammerbook}`, lines 1202–1220): Lipschitz continuity and limiting
  subdifferential of the Gerstewitz scalarizing functional.

## Formalization Notes

See `README.md#formalization-notes` for the domain typo `λ ∈ B` in the definition of `φ` at
`main.tex` line 1204; `gerstewitzFun` uses the standard real domain `t ∈ ℝ`.
-/

public section

open Filter Set Metric
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2311_18370

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

private lemma norm_smul_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} (hw : w ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖t • (‖w‖⁻¹ • w)‖ = t := by
  rw [norm_smul, Real.norm_of_nonneg ht, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hw), mul_one]

private lemma inner_smul_inv_norm_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : E} (hw : w ≠ 0) (t : ℝ) :
    ⟪w, t • (‖w‖⁻¹ • w)⟫_ℝ = t * ‖w‖ := by
  rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.2 hw]

/-! ### 1. Product Normal Cone Bridges -/

section ProductNormalBridges

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

private lemma innerSL_withLp_comp_symm_eq_prodInnerCLM (u : H₁) (v : H₂) :
    (innerSL ℝ (WithLp.toLp 2 (u, v))).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm :
        (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)) = prodInnerCLM u v :=
  ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_symm_apply, innerSL_apply_apply,
      WithLp.prod_inner_apply, prodInnerCLM_apply]

/-- Primal Fréchet normal cones on `H₁ × H₂` agree with `VariationalAnalysis.innerFrechetNormalCone`
on `WithLp 2 (H₁ × H₂)`. -/
theorem mem_prodFrechetNormalCone_iff_withLp {Ω : Set (H₁ × H₂)} {x u : H₁} {y v : H₂} :
    (u, v) ∈ prodFrechetNormalCone Ω (x, y) ↔
      WithLp.toLp 2 (u, v) ∈ VariationalAnalysis.innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' Ω) (WithLp.toLp 2 (x, y)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  have hpre : (WithLp.ofLp ⁻¹' Ω : Set (WithLp 2 (H₁ × H₂))) = e ⁻¹' Ω := rfl
  have hex : e (WithLp.toLp 2 (x, y)) = (x, y) := rfl
  have hclm : (innerSL ℝ (WithLp.toLp 2 (u, v))).comp
      (e.symm : (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)) = prodInnerCLM u v :=
    innerSL_withLp_comp_symm_eq_prodInnerCLM u v
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff, hpre,
    VariationalAnalysis.mem_frechetNormalCone_preimage_iff e, hex, hclm,
    mem_prodFrechetNormalCone_iff]

/-- Primal limiting normal cones on `H₁ × H₂` agree with
`VariationalAnalysis.innerLimitingNormalCone` on `WithLp 2 (H₁ × H₂)`. -/
theorem mem_prodLimitingNormalCone_iff_withLp {Ω : Set (H₁ × H₂)} {x u : H₁} {y v : H₂} :
    (u, v) ∈ prodLimitingNormalCone Ω (x, y) ↔
      WithLp.toLp 2 (u, v) ∈ VariationalAnalysis.innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' Ω) (WithLp.toLp 2 (x, y)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  have hpre : (WithLp.ofLp ⁻¹' Ω : Set (WithLp 2 (H₁ × H₂))) = e ⁻¹' Ω := rfl
  have hex : e (WithLp.toLp 2 (x, y)) = (x, y) := rfl
  have hclm : (innerSL ℝ (WithLp.toLp 2 (u, v))).comp
      (e.symm : (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)) = prodInnerCLM u v :=
    innerSL_withLp_comp_symm_eq_prodInnerCLM u v
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff, hpre,
    VariationalAnalysis.mem_limitingNormalCone_preimage_iff e, hex, hclm,
    mem_prodLimitingNormalCone_iff]

/-- Every primal Fréchet normal lies in the primal limiting normal cone. -/
theorem prodFrechetNormalCone_subset_prodLimitingNormalCone (Ω : Set (H₁ × H₂)) (p : H₁ × H₂) :
    prodFrechetNormalCone Ω p ⊆ prodLimitingNormalCone Ω p := fun ⟨_, _⟩ hq ↦
  mem_prodLimitingNormalCone_iff_withLp.2
    (VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
      (mem_prodFrechetNormalCone_iff_withLp.1 hq))

/-- `0` lies in the primal limiting normal cone at every point `p ∈ Ω`. -/
theorem zero_mem_prodLimitingNormalCone {Ω : Set (H₁ × H₂)} {p : H₁ × H₂} (hp : p ∈ Ω) :
    (0 : H₁ × H₂) ∈ prodLimitingNormalCone Ω p := by
  refine prodFrechetNormalCone_subset_prodLimitingNormalCone _ _ ?_
  rw [show (0 : H₁ × H₂) = (0, 0) from rfl, show p = (p.1, p.2) from Prod.mk.eta.symm,
    mem_prodFrechetNormalCone_iff_withLp]
  exact VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.2 hp

/-- `prodLimitingNormalCone Ω p` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_prodLimitingNormalCone {Ω : Set (H₁ × H₂)} {p q : H₁ × H₂} {t : ℝ}
    (ht : 0 ≤ t) (hq : q ∈ prodLimitingNormalCone Ω p) :
    t • q ∈ prodLimitingNormalCone Ω p := by
  rcases p with ⟨x, y⟩; rcases q with ⟨u, v⟩
  rw [Prod.smul_mk, mem_prodLimitingNormalCone_iff_withLp]
  exact VariationalAnalysis.smul_mem_innerLimitingNormalCone ht
    (mem_prodLimitingNormalCone_iff_withLp.1 hq)

/-- `prodLimitingNormalCone Ω p` is closed in `H₁ × H₂`. -/
theorem isClosed_prodLimitingNormalCone (Ω : Set (H₁ × H₂)) (p : H₁ × H₂) :
    IsClosed (prodLimitingNormalCone Ω p) := by
  rcases p with ⟨x, y⟩
  rw [show prodLimitingNormalCone Ω (x, y) = (fun q : H₁ × H₂ ↦ WithLp.toLp 2 q) ⁻¹'
      VariationalAnalysis.innerLimitingNormalCone (WithLp.ofLp ⁻¹' Ω) (WithLp.toLp 2 (x, y)) from
    Set.ext fun ⟨_, _⟩ ↦ mem_prodLimitingNormalCone_iff_withLp]
  exact (VariationalAnalysis.isClosed_innerLimitingNormalCone _ _).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous

/-- Sequential characterization of `prodLimitingNormalCone` via `prodFrechetNormalCone` in
complete inner product spaces. -/
theorem mem_prodLimitingNormalCone_iff_exists_seq [CompleteSpace H₁] [CompleteSpace H₂]
    {Ω : Set (H₁ × H₂)} {p q : H₁ × H₂} :
    q ∈ prodLimitingNormalCone Ω p ↔
      ∃ (pk qk : ℕ → H₁ × H₂), (∀ k, pk k ∈ Ω) ∧
        Tendsto pk atTop (𝓝 p) ∧ Tendsto qk atTop (𝓝 q) ∧
        ∀ k, qk k ∈ prodFrechetNormalCone Ω (pk k) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  rcases p with ⟨x, y⟩; rcases q with ⟨u, v⟩
  rw [mem_prodLimitingNormalCone_iff_withLp,
    VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
  exact ⟨fun ⟨uk, wk, h1, h2, h3, h4⟩ ↦ ⟨fun k ↦ e (uk k), fun k ↦ e (wk k), h1,
      e.continuous.tendsto _ |>.comp h2, e.continuous.tendsto _ |>.comp h3,
      fun k ↦ mem_prodFrechetNormalCone_iff_withLp.2 (h4 k)⟩,
    fun ⟨pk, qk, h1, h2, h3, h4⟩ ↦ ⟨fun k ↦ e.symm (pk k), fun k ↦ e.symm (qk k), h1,
      e.symm.continuous.tendsto _ |>.comp h2, e.symm.continuous.tendsto _ |>.comp h3,
      fun k ↦ mem_prodFrechetNormalCone_iff_withLp.1 (h4 k)⟩⟩

/-- Primal Fréchet normal cone to `SetValuedMap.graph F` characterizes
`VariationalAnalysis.innerRegularCoderivative`. -/
theorem mem_prodFrechetNormalCone_graph_iff_innerRegularCoderivative
    {F : H₁ → Set H₂} {x u : H₁} {y v : H₂} :
    (u, -v) ∈ prodFrechetNormalCone (SetValuedMap.graph F) (x, y) ↔
      u ∈ VariationalAnalysis.innerRegularCoderivative F x y v := by
  rw [mem_prodFrechetNormalCone_iff_withLp,
    VariationalAnalysis.mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph]

/-- Primal limiting normal cone to `SetValuedMap.graph F` characterizes
`VariationalAnalysis.innerLimitingCoderivative`. -/
theorem mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative
    {F : H₁ → Set H₂} {x u : H₁} {y v : H₂} :
    (u, -v) ∈ prodLimitingNormalCone (SetValuedMap.graph F) (x, y) ↔
      u ∈ VariationalAnalysis.innerLimitingCoderivative F x y v := by
  rw [mem_prodLimitingNormalCone_iff_withLp,
    VariationalAnalysis.mem_innerLimitingCoderivative_iff_mem_innerLimitingNormalCone_graph]

/-- Sequential Fréchet approximation for `VariationalAnalysis.innerLimitingCoderivative` on
complete inner product spaces. -/
theorem exists_seq_of_innerLimitingCoderivative
    [CompleteSpace H₁] [CompleteSpace H₂]
    {F : H₁ → Set H₂} {x u : H₁} {y v : H₂}
    (hu : u ∈ VariationalAnalysis.innerLimitingCoderivative F x y v) :
    ∃ (xk uk : ℕ → H₁) (yk vk : ℕ → H₂),
      (∀ k, (xk k, yk k) ∈ SetValuedMap.graph F) ∧
      Tendsto xk atTop (𝓝 x) ∧ Tendsto yk atTop (𝓝 y) ∧
      Tendsto uk atTop (𝓝 u) ∧ Tendsto vk atTop (𝓝 v) ∧
      ∀ k, (uk k, -vk k) ∈ prodFrechetNormalCone (SetValuedMap.graph F) (xk k, yk k) := by
  rcases mem_prodLimitingNormalCone_iff_exists_seq.1
    (mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative.2 hu) with
    ⟨pk, qk, hpk_mem, hpk_lim, hqk_lim, hqk_norm⟩
  refine ⟨fun k ↦ (pk k).1, fun k ↦ (qk k).1, fun k ↦ (pk k).2, fun k ↦ -(qk k).2,
    hpk_mem, (continuous_fst.tendsto _).comp hpk_lim, (continuous_snd.tendsto _).comp hpk_lim,
    (continuous_fst.tendsto _).comp hqk_lim,
    by simpa using ((continuous_snd.tendsto _).comp hqk_lim).neg, fun k ↦ ?_⟩
  have h1 := hqk_norm k
  rwa [show ((qk k).1, -(-(qk k).2)) = qk k from Prod.ext rfl (neg_neg _),
    show ((pk k).1, (pk k).2) = pk k from Prod.mk.eta.symm]

end ProductNormalBridges

/-! ### 1b. Remark 2.2: Cone Properties and `C¹` Manifolds -/

section Remark22

open scoped Manifold

section ConeProperties

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Remark 2.2(i)**: `VariationalAnalysis.innerFrechetNormalCone Ω x` is convex. -/
theorem convex_innerFrechetNormalCone (Ω : Set H₁) (x : H₁) :
    Convex ℝ (VariationalAnalysis.innerFrechetNormalCone Ω x) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb _
  exact VariationalAnalysis.add_mem_innerFrechetNormalCone
    (VariationalAnalysis.smul_mem_innerFrechetNormalCone ha hv₁)
    (VariationalAnalysis.smul_mem_innerFrechetNormalCone hb hv₂)

/-- `prodFrechetNormalCone Ω p` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_prodFrechetNormalCone {Ω : Set (H₁ × H₂)} {p q : H₁ × H₂} {t : ℝ}
    (ht : 0 ≤ t) (hq : q ∈ prodFrechetNormalCone Ω p) :
    t • q ∈ prodFrechetNormalCone Ω p := by
  rcases p with ⟨x, y⟩; rcases q with ⟨u, v⟩
  rw [Prod.smul_mk, mem_prodFrechetNormalCone_iff_withLp]
  exact VariationalAnalysis.smul_mem_innerFrechetNormalCone ht
    (mem_prodFrechetNormalCone_iff_withLp.1 hq)

/-- `prodFrechetNormalCone Ω p` is closed under addition. -/
theorem add_mem_prodFrechetNormalCone {Ω : Set (H₁ × H₂)} {p q₁ q₂ : H₁ × H₂}
    (h₁ : q₁ ∈ prodFrechetNormalCone Ω p) (h₂ : q₂ ∈ prodFrechetNormalCone Ω p) :
    q₁ + q₂ ∈ prodFrechetNormalCone Ω p := by
  rcases p with ⟨x, y⟩; rcases q₁ with ⟨u₁, v₁⟩; rcases q₂ with ⟨u₂, v₂⟩
  rw [Prod.mk_add_mk, mem_prodFrechetNormalCone_iff_withLp]
  exact VariationalAnalysis.add_mem_innerFrechetNormalCone
    (mem_prodFrechetNormalCone_iff_withLp.1 h₁)
    (mem_prodFrechetNormalCone_iff_withLp.1 h₂)

/-- **Remark 2.2(i)**: `prodFrechetNormalCone Ω p` is convex. -/
theorem convex_prodFrechetNormalCone (Ω : Set (H₁ × H₂)) (p : H₁ × H₂) :
    Convex ℝ (prodFrechetNormalCone Ω p) := fun _ hv₁ _ hv₂ _ _ ha hb _ ↦
  add_mem_prodFrechetNormalCone (smul_mem_prodFrechetNormalCone ha hv₁)
    (smul_mem_prodFrechetNormalCone hb hv₂)

/-- **Remark 2.2(i)**: `prodFrechetNormalCone Ω p` is closed in `H₁ × H₂`. -/
theorem isClosed_prodFrechetNormalCone (Ω : Set (H₁ × H₂)) (p : H₁ × H₂) :
    IsClosed (prodFrechetNormalCone Ω p) := by
  rcases p with ⟨x, y⟩
  rw [show prodFrechetNormalCone Ω (x, y) = (fun q : H₁ × H₂ ↦ WithLp.toLp 2 q) ⁻¹'
      VariationalAnalysis.innerFrechetNormalCone (WithLp.ofLp ⁻¹' Ω) (WithLp.toLp 2 (x, y)) from
    Set.ext fun ⟨_, _⟩ ↦ mem_prodFrechetNormalCone_iff_withLp]
  exact (VariationalAnalysis.isClosed_innerFrechetNormalCone _ _).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous

/-- **Remark 2.2(i)**: Limiting normal cones may be non-convex; for the union of coordinate axes
`Ω = {x ∈ ℝ² | x₀ = 0 ∨ x₁ = 0}` at `0`, `(1, 0)` and `(0, 1)` lie in `N_Ω(0)` while
`(1/2, 1/2)` does not. -/
theorem not_convex_innerLimitingNormalCone_axes :
    ¬ Convex ℝ (VariationalAnalysis.innerLimitingNormalCone
      {x : Eucl 2 | x 0 = 0 ∨ x 1 = 0} 0) := by
  let S : Set (Eucl 2) := {x | x 0 = 0 ∨ x 1 = 0}
  let e₀ : Eucl 2 := WithLp.toLp 2 ![1, 0]
  let e₁ : Eucl 2 := WithLp.toLp 2 ![0, 1]
  have he₀ : e₀ ∈ VariationalAnalysis.innerLimitingNormalCone S 0 := by
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
    refine ⟨fun k : ℕ ↦ WithLp.toLp 2 ![0, ((k : ℝ) + 1)⁻¹], fun _ ↦ e₀,
      fun _ ↦ Or.inl rfl, ?_, tendsto_const_nhds, fun k ↦ ?_⟩
    · exact (by simpa [zero_smul] using tendsto_inv_nat_add_one.smul_const e₁ :
          Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • e₁) atTop (𝓝 0)).congr
        fun k ↦ by ext i; fin_cases i <;> simp [e₁]
    · rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨Or.inl rfl, fun ε hε ↦ ⟨((k : ℝ) + 1)⁻¹ / 2, by positivity, fun y hy hnorm ↦ ?_⟩⟩
      have hy1 : y 1 ≠ 0 := fun h0 ↦ by
        have h1 := (PiLp.norm_apply_le (y - WithLp.toLp 2 ![0, ((k : ℝ) + 1)⁻¹]) 1).trans_lt hnorm
        have h2 : (y - WithLp.toLp 2 ![0, ((k : ℝ) + 1)⁻¹]) 1 = -((k : ℝ) + 1)⁻¹ := by
          change y 1 - ((k : ℝ) + 1)⁻¹ = _; rw [h0, zero_sub]
        rw [h2, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)] at h1
        linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
      have hy0 : y 0 = 0 := hy.elim id (fun h1 ↦ absurd h1 hy1)
      have hinner : ⟪e₀, y - WithLp.toLp 2 ![0, ((k : ℝ) + 1)⁻¹]⟫_ℝ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [e₀, hy0]
      rw [hinner]
      exact mul_nonneg hε.le (norm_nonneg _)
  have he₁ : e₁ ∈ VariationalAnalysis.innerLimitingNormalCone S 0 := by
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
    refine ⟨fun k : ℕ ↦ WithLp.toLp 2 ![((k : ℝ) + 1)⁻¹, 0], fun _ ↦ e₁,
      fun _ ↦ Or.inr rfl, ?_, tendsto_const_nhds, fun k ↦ ?_⟩
    · exact (by simpa [zero_smul] using tendsto_inv_nat_add_one.smul_const e₀ :
          Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • e₀) atTop (𝓝 0)).congr
        fun k ↦ by ext i; fin_cases i <;> simp [e₀]
    · rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨Or.inr rfl, fun ε hε ↦ ⟨((k : ℝ) + 1)⁻¹ / 2, by positivity, fun y hy hnorm ↦ ?_⟩⟩
      have hy0 : y 0 ≠ 0 := fun h0 ↦ by
        have h1 := (PiLp.norm_apply_le (y - WithLp.toLp 2 ![((k : ℝ) + 1)⁻¹, 0]) 0).trans_lt hnorm
        have h2 : (y - WithLp.toLp 2 ![((k : ℝ) + 1)⁻¹, 0]) 0 = -((k : ℝ) + 1)⁻¹ := by
          change y 0 - ((k : ℝ) + 1)⁻¹ = _; rw [h0, zero_sub]
        rw [h2, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)] at h1
        linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
      have hy1 : y 1 = 0 := hy.elim (fun h0 ↦ absurd h0 hy0) id
      have hinner : ⟪e₁, y - WithLp.toLp 2 ![((k : ℝ) + 1)⁻¹, 0]⟫_ℝ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [e₁, hy1]
      rw [hinner]
      exact mul_nonneg hε.le (norm_nonneg _)
  intro hconv
  have hmid : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁ ∈
      VariationalAnalysis.innerLimitingNormalCone S 0 :=
    hconv he₀ he₁ (by norm_num) (by norm_num) (by norm_num)
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq] at hmid
  rcases hmid with ⟨uk, wk, huk, _, hwk_lim, hwk⟩
  have hzero : ∀ k, (wk k) 0 = 0 ∨ (wk k) 1 = 0 := fun k ↦ by
    have hm := VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 (hwk k)
    rcases hm.1 with hu0 | hu1
    · right
      have hle : ∀ s : ℝ, (wk k) 1 * s ≤ 0 := fun s ↦ by
        by_contra hgt; push Not at hgt
        have hs0 : s ≠ 0 := by rintro rfl; simp at hgt
        let ε : ℝ := ((wk k) 1 * s) / (2 * |s|)
        have hε : 0 < ε := div_pos hgt (mul_pos zero_lt_two (abs_pos.2 hs0))
        obtain ⟨δ, hδ, hineq⟩ := hm.2 ε hε
        let t : ℝ := min (δ / (2 * |s|)) 1
        have ht : 0 < t := lt_min (div_pos hδ (mul_pos zero_lt_two (abs_pos.2 hs0))) one_pos
        let y : Eucl 2 := uk k + (t * s) • e₁
        have hyS : y ∈ S := Or.inl (by simp [y, e₁, hu0])
        have hy_norm : ‖y - uk k‖ = t * |s| := by
          rw [show y - uk k = (t * s) • e₁ by simp [y], norm_smul, Real.norm_eq_abs,
            abs_mul, abs_of_pos ht, show ‖e₁‖ = 1 by
              rw [PiLp.norm_eq_of_L2]; simp [e₁], mul_one]
        have hy_lt : ‖y - uk k‖ < δ := by
          rw [hy_norm]
          calc t * |s| ≤ (δ / (2 * |s|)) * |s| :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg s)
            _ = δ / 2 := by field_simp [abs_ne_zero.2 hs0]
            _ < δ := half_lt_self hδ
        have hi := hineq y hyS hy_lt
        have hinner : ⟪wk k, y - uk k⟫_ℝ = t * ((wk k) 1 * s) := by
          rw [show y - uk k = (t * s) • e₁ by simp [y], inner_smul_right,
            PiLp.inner_apply, Fin.sum_univ_two]
          simp [e₁]; ring
        rw [hinner, hy_norm] at hi
        dsimp [ε] at hi
        have h1 : t * ((wk k) 1 * s) ≤ t * (((wk k) 1 * s) / 2) := by
          calc t * ((wk k) 1 * s) ≤ ((wk k) 1 * s) / (2 * |s|) * (t * |s|) := hi
            _ = t * (((wk k) 1 * s) / 2) := by field_simp [abs_ne_zero.2 hs0]
        linarith [le_of_mul_le_mul_left h1 ht]
      linarith [hle 1, hle (-1)]
    · left
      have hle : ∀ s : ℝ, (wk k) 0 * s ≤ 0 := fun s ↦ by
        by_contra hgt; push Not at hgt
        have hs0 : s ≠ 0 := by rintro rfl; simp at hgt
        let ε : ℝ := ((wk k) 0 * s) / (2 * |s|)
        have hε : 0 < ε := div_pos hgt (mul_pos zero_lt_two (abs_pos.2 hs0))
        obtain ⟨δ, hδ, hineq⟩ := hm.2 ε hε
        let t : ℝ := min (δ / (2 * |s|)) 1
        have ht : 0 < t := lt_min (div_pos hδ (mul_pos zero_lt_two (abs_pos.2 hs0))) one_pos
        let y : Eucl 2 := uk k + (t * s) • e₀
        have hyS : y ∈ S := Or.inr (by simp [y, e₀, hu1])
        have hy_norm : ‖y - uk k‖ = t * |s| := by
          rw [show y - uk k = (t * s) • e₀ by simp [y], norm_smul, Real.norm_eq_abs,
            abs_mul, abs_of_pos ht, show ‖e₀‖ = 1 by
              rw [PiLp.norm_eq_of_L2]; simp [e₀], mul_one]
        have hy_lt : ‖y - uk k‖ < δ := by
          rw [hy_norm]
          calc t * |s| ≤ (δ / (2 * |s|)) * |s| :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg s)
            _ = δ / 2 := by field_simp [abs_ne_zero.2 hs0]
            _ < δ := half_lt_self hδ
        have hi := hineq y hyS hy_lt
        have hinner : ⟪wk k, y - uk k⟫_ℝ = t * ((wk k) 0 * s) := by
          rw [show y - uk k = (t * s) • e₀ by simp [y], inner_smul_right,
            PiLp.inner_apply, Fin.sum_univ_two]
          simp [e₀]; ring
        rw [hinner, hy_norm] at hi
        dsimp [ε] at hi
        have h1 : t * ((wk k) 0 * s) ≤ t * (((wk k) 0 * s) / 2) := by
          calc t * ((wk k) 0 * s) ≤ ((wk k) 0 * s) / (2 * |s|) * (t * |s|) := hi
            _ = t * (((wk k) 0 * s) / 2) := by field_simp [abs_ne_zero.2 hs0]
        linarith [le_of_mul_le_mul_left h1 ht]
      linarith [hle 1, hle (-1)]
  have hprod : Tendsto (fun k ↦ (wk k) 0 * (wk k) 1) atTop
      (𝓝 (((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁) 0 *
        ((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁) 1)) :=
    ((PiLp.continuous_apply 2 _ 0).tendsto _ |>.comp hwk_lim).mul
      ((PiLp.continuous_apply 2 _ 1).tendsto _ |>.comp hwk_lim)
  have hzero_seq : (fun k ↦ (wk k) 0 * (wk k) 1) = fun _ ↦ (0 : ℝ) := funext fun k ↦
    (hzero k).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  rw [hzero_seq] at hprod
  have heq := tendsto_nhds_unique tendsto_const_nhds hprod
  simp [e₀, e₁] at heq

end ConeProperties

section ManifoldNormalSpace

private lemma innerFrechetNormalCone_inter_nhds
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω U : Set H} {x : H} (hU : U ∈ 𝓝 x) :
    VariationalAnalysis.innerFrechetNormalCone (Ω ∩ U) x =
      VariationalAnalysis.innerFrechetNormalCone Ω x := by
  ext v
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos,
    VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hxU : x ∈ U := hball (Metric.mem_ball_self hδ₀)
  constructor
  · rintro ⟨⟨hxΩ, _⟩, h⟩
    refine ⟨hxΩ, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_ineq⟩ := h ε hε
    refine ⟨min δ δ₀, lt_min hδ hδ₀, fun y hy hnorm ↦ hδ_ineq y ⟨hy, hball (Metric.mem_ball.2
      (by rw [dist_eq_norm]; exact hnorm.trans_le (min_le_right _ _)))⟩
      (hnorm.trans_le (min_le_left _ _))⟩
  · rintro ⟨hxΩ, h⟩
    refine ⟨⟨hxΩ, hxU⟩, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_ineq⟩ := h ε hε
    exact ⟨δ, hδ, fun y hy hnorm ↦ hδ_ineq y hy.1 hnorm⟩

private lemma innerLimitingNormalCone_inter_of_isOpen
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Set H} {x : H} (hU : IsOpen U) (hxU : x ∈ U) :
    VariationalAnalysis.innerLimitingNormalCone (Ω ∩ U) x =
      VariationalAnalysis.innerLimitingNormalCone Ω x := by
  ext v
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq,
    VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
  constructor
  · rintro ⟨u, w, hu, hu_lim, hw_lim, hw⟩
    refine ⟨u, w, fun n ↦ (hu n).1, hu_lim, hw_lim, fun n ↦ ?_⟩
    rw [← innerFrechetNormalCone_inter_nhds (hU.mem_nhds (hu n).2)]
    exact hw n
  · rintro ⟨u, w, hu, hu_lim, hw_lim, hw⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu_lim.eventually (hU.mem_nhds hxU))
    refine ⟨fun k ↦ u (k + N), fun k ↦ w (k + N),
      fun k ↦ ⟨hu (k + N), hN (k + N) (Nat.le_add_left N k)⟩,
      hu_lim.comp (tendsto_add_atTop_nat N), hw_lim.comp (tendsto_add_atTop_nat N), fun k ↦ ?_⟩
    rw [innerFrechetNormalCone_inter_nhds (hU.mem_nhds (hN (k + N) (Nat.le_add_left N k)))]
    exact hw (k + N)

private lemma exists_eucl_local_submersion
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} {Ω : Set H} (hΩ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) 1 d Ω)
    {x : H} (hx : x ∈ Ω) :
    ∃ (U : Set H) (Φ : H → EuclideanSpace ℝ (Fin (Module.finrank ℝ H - d))),
      IsOpen U ∧ x ∈ U ∧ ContDiffAt ℝ 1 Φ x ∧
      Φ ⁻¹' {(0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ H - d)))} ∩ U = Ω ∩ U ∧
      Φ x = 0 ∧ Function.Surjective (fderiv ℝ Φ x) ∧
      LinearMap.ker (fderiv ℝ Φ x).toLinearMap =
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) Ω x).map
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toLinearMap := by
  obtain ⟨U, g, hU, hxU, hg, hΩU, hsurj, hker⟩ := hΩ.exists_local_submersion le_rfl hx
  let m := Module.finrank ℝ H - d
  let eLp : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm
  let Φ : H → EuclideanSpace ℝ (Fin m) := fun z ↦ eLp (g z)
  have hg_cd : ContDiffAt ℝ 1 g x :=
    (contMDiffOn_iff_contDiffOn.1 hg).contDiffAt (hU.mem_nhds hxU)
  have hΦ_cd : ContDiffAt ℝ 1 Φ x := eLp.toContinuousLinearMap.contDiff.contDiffAt.comp x hg_cd
  have hΦ_fderiv : fderiv ℝ Φ x = eLp.toContinuousLinearMap.comp (fderiv ℝ g x) :=
    (eLp.toContinuousLinearMap.hasFDerivAt.comp x
      (hg_cd.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hmf : mfderiv 𝓘(ℝ, H) 𝓘(ℝ, Fin m → ℝ) g x =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x)).symm ∘L
        (fderiv ℝ g x) ∘L (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) :=
    mfderiv_eq_fderiv
  have hΦ_surj : Function.Surjective (fderiv ℝ Φ x) := by
    intro y
    obtain ⟨v, hv⟩ := hsurj ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x)).symm (eLp.symm y))
    refine ⟨NormedSpace.fromTangentSpace (𝕜 := ℝ) x v, ?_⟩
    rw [hmf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hv
    have hgf : fderiv ℝ g x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) = eLp.symm y :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x)).symm.injective hv
    rw [hΦ_fderiv, ContinuousLinearMap.comp_apply, hgf]
    exact eLp.apply_symm_apply y
  have hpreU : Φ ⁻¹' {(0 : EuclideanSpace ℝ (Fin m))} ∩ U = Ω ∩ U := by
    ext z
    have hmem : z ∈ Ω ∩ U ↔ z ∈ U ∧ g z = 0 := by
      rw [hΩU]; rfl
    rw [hmem, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, and_comm]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ eLp.injective (by simpa [Φ] using h), fun h ↦ by simp [Φ, h]⟩
  have hΦx : Φ x = 0 := by
    have hx_mem : x ∈ Ω ∩ U := ⟨hx, hxU⟩
    rw [← hpreU] at hx_mem
    exact hx_mem.1
  refine ⟨U, Φ, hU, hxU, hΦ_cd, hpreU, hΦx, hΦ_surj, ?_⟩
  ext v
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΦ_fderiv, ContinuousLinearMap.comp_apply,
    Submodule.mem_map]
  constructor
  · intro hv
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v, ?_,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply v⟩
    rw [← hker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hmf,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply]
    have hv0 : fderiv ℝ g x v = 0 := eLp.injective (by simpa using hv)
    rw [hv0, map_zero]
  · rintro ⟨w, hw, rfl⟩
    rw [← hker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hmf,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hw
    have hw0 : fderiv ℝ g x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) w) = 0 :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x)).symm.injective (by simpa using hw)
    change eLp (fderiv ℝ g x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) w)) = 0
    rw [hw0, map_zero]

/-- **Remark 2.2(ii)**: For a `C¹` embedded submanifold `Ω` of a finite-dimensional real inner
product space `H` and any `x ∈ Ω`, the Fréchet normal cone `innerFrechetNormalCone Ω x` equals
the differential-geometric normal space `(Tₓ Ω)ᗮ`. -/
theorem innerFrechetNormalCone_eq_orthogonal_submanifoldTangentSubspace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {d : ℕ} {Ω : Set H} (hΩ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) 1 d Ω)
    {x : H} (hx : x ∈ Ω) :
    VariationalAnalysis.innerFrechetNormalCone Ω x =
      ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) Ω x).map
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toLinearMap)ᗮ := by
  obtain ⟨U, Φ, hU, hxU, hΦ_cd, hpreU, hΦx, hΦ_surj, hker⟩ :=
    exists_eucl_local_submersion hΩ hx
  rw [← innerFrechetNormalCone_inter_nhds (hU.mem_nhds hxU), ← hpreU,
    innerFrechetNormalCone_inter_nhds (hU.mem_nhds hxU),
    VariationalAnalysis.innerFrechetNormalCone_preimage_eq_of_contDiffAt_surjective hΦ_cd hΦ_surj,
    hΦx, VariationalAnalysis.innerFrechetNormalCone_singleton_self, Set.image_univ]
  change (LinearMap.range ((ContinuousLinearMap.adjoint (fderiv ℝ Φ x)) :
      EuclideanSpace ℝ (Fin (Module.finrank ℝ H - d)) →ₗ[ℝ] H) : Set H) = _
  rw [ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range _
    (Submodule.isClosed_of_finiteDimensional _), hker]

/-- **Remark 2.2(ii)**: For a `C¹` embedded submanifold `Ω` of a finite-dimensional real inner
product space `H` and any `x ∈ Ω`, the limiting normal cone `innerLimitingNormalCone Ω x` equals
the differential-geometric normal space `(Tₓ Ω)ᗮ`. -/
theorem innerLimitingNormalCone_eq_orthogonal_submanifoldTangentSubspace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {d : ℕ} {Ω : Set H} (hΩ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) 1 d Ω)
    {x : H} (hx : x ∈ Ω) :
    VariationalAnalysis.innerLimitingNormalCone Ω x =
      ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) Ω x).map
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toLinearMap)ᗮ := by
  obtain ⟨U, Φ, hU, hxU, hΦ_cd, hpreU, hΦx, hΦ_surj, hker⟩ :=
    exists_eucl_local_submersion hΩ hx
  rw [← innerLimitingNormalCone_inter_of_isOpen hU hxU, ← hpreU,
    innerLimitingNormalCone_inter_of_isOpen hU hxU,
    VariationalAnalysis.innerLimitingNormalCone_preimage_eq_of_contDiffAt_surjective hΦ_cd hΦx
      ⟨Set.univ, univ_mem, by simp⟩ hΦ_surj,
    hΦx, VariationalAnalysis.innerLimitingNormalCone_singleton_self, Set.image_univ]
  change (LinearMap.range ((ContinuousLinearMap.adjoint (fderiv ℝ Φ x)) :
      EuclideanSpace ℝ (Fin (Module.finrank ℝ H - d)) →ₗ[ℝ] H) : Set H) = _
  rw [ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range _
    (Submodule.isClosed_of_finiteDimensional _), hker]

end ManifoldNormalSpace

end Remark22

/-! ### 2. Section 2 Known Variational Analysis Results -/

section SectionTwoLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Lemma 2.3(i)**: In a proper real inner product space (in particular, finite-dimensional),
the Fréchet normal cone to `Ω` at `x ∈ Ω` is the negative polar of the contingent cone
`posTangentConeAt Ω x`. -/
theorem frechetNormalCone_eq_polar_tangentCone [ProperSpace H]
    {Ω : Set H} {x v : H} (hx : x ∈ Ω) :
    v ∈ VariationalAnalysis.innerFrechetNormalCone Ω x ↔
      ∀ d ∈ posTangentConeAt Ω x, ⟪v, d⟫_ℝ ≤ 0 := by
  constructor
  · intro hv d hd
    rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.1 hd with
      ⟨h, w, hh_pos, hh_lim, hw_lim, hw_mem⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_ineq⟩ :=
      (VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 hv).2
        (ε / (‖d‖ + 1)) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((by simpa using hh_lim.smul hw_lim :
          Tendsto (fun n ↦ h n • w n) atTop (𝓝 (0 : H))).eventually
        (Metric.ball_mem_nhds 0 hδ))
    have hlim_le : ⟪v, d⟫_ℝ ≤ (ε / (‖d‖ + 1)) * ‖d‖ := by
      have hL : Tendsto (fun m ↦ ⟪v, w (m + N)⟫_ℝ) atTop (𝓝 ⟪v, d⟫_ℝ) :=
        ((continuous_const.inner continuous_id).tendsto d).comp
          (hw_lim.comp (tendsto_add_atTop_nat N))
      have hR : Tendsto (fun m ↦ (ε / (‖d‖ + 1)) * ‖w (m + N)‖) atTop
          (𝓝 ((ε / (‖d‖ + 1)) * ‖d‖)) :=
        tendsto_const_nhds.mul
          ((continuous_norm.tendsto d).comp (hw_lim.comp (tendsto_add_atTop_nat N)))
      refine le_of_tendsto_of_tendsto' hL hR fun m ↦ ?_
      have hs := hδ_ineq (x + h (m + N) • w (m + N)) (hw_mem (m + N)) (by
        rw [add_sub_cancel_left]
        simpa [dist_zero_right] using Metric.mem_ball.1 (hN (m + N) (Nat.le_add_left N m)))
      rw [add_sub_cancel_left, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (hh_pos (m + N)).le] at hs
      have hmul : h (m + N) * ⟪v, w (m + N)⟫_ℝ ≤
          h (m + N) * ((ε / (‖d‖ + 1)) * ‖w (m + N)‖) := by linarith
      exact le_of_mul_le_mul_left hmul (hh_pos (m + N))
    have hdiv_le : (ε / (‖d‖ + 1)) * ‖d‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg d]
    linarith
  · intro hpolar
    by_contra hnot
    rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos] at hnot
    push Not at hnot
    rcases hnot hx with ⟨ε, hε, hfail⟩
    choose yn hyn_mem hyn_norm hyn_gt using fun n : ℕ ↦ hfail (((n : ℝ) + 1)⁻¹) (by positivity)
    let hn : ℕ → ℝ := fun n ↦ ‖yn n - x‖
    have hhn_pos : ∀ n, 0 < hn n := fun n ↦ norm_pos_iff.2 fun heq ↦ by
      have hg := hyn_gt n; rw [heq, norm_zero, mul_zero, inner_zero_right] at hg
      exact lt_irrefl 0 hg
    have hhn_lim : Tendsto hn atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero (fun n ↦ (hhn_pos n).le) (fun n ↦ (hyn_norm n).le) tendsto_inv_nat_add_one
    let wn : ℕ → H := fun n ↦ (hn n)⁻¹ • (yn n - x)
    have hwn_mem : ∀ n, wn n ∈ Metric.sphere (0 : H) 1 := fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (hhn_pos n).le), inv_mul_cancel₀ (hhn_pos n).ne']
    obtain ⟨d, _, φ, hφ, hwn_lim⟩ := (isCompact_sphere (0 : H) 1).isSeqCompact hwn_mem
    have hd_tan : d ∈ posTangentConeAt Ω x :=
      VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.2
        ⟨hn ∘ φ, wn ∘ φ, fun k ↦ hhn_pos (φ k), hhn_lim.comp hφ.tendsto_atTop, hwn_lim,
          fun k ↦ by
            change x + hn (φ k) • ((hn (φ k))⁻¹ • (yn (φ k) - x)) ∈ Ω
            rw [smul_smul, mul_inv_cancel₀ (hhn_pos (φ k)).ne', one_smul, add_sub_cancel]
            exact hyn_mem (φ k)⟩
    have hd_le : ⟪v, d⟫_ℝ ≤ 0 := hpolar d hd_tan
    have hlim_ge : ε ≤ ⟪v, d⟫_ℝ :=
      ge_of_tendsto ((continuous_const.inner continuous_id).tendsto d |>.comp hwn_lim)
        (.of_forall fun k ↦ by
          change ε ≤ ⟪v, (hn (φ k))⁻¹ • (yn (φ k) - x)⟫_ℝ
          rw [inner_smul_right, inv_mul_eq_div, le_div_iff₀ (hhn_pos (φ k))]
          exact (hyn_gt (φ k)).le)
    linarith

/-- **Lemma 2.3(ii)**: In a proper real inner product space (in particular, finite-dimensional),
for a set `Ω` locally closed at `x ∈ Ω`, `ξ ∈ VariationalAnalysis.innerLimitingNormalCone Ω x`
if and only if `ξ` is the limit of `tk • (xk - zk)` for `tk ≥ 0`, `xk → x`, and nearest points
`zk ∈ VariationalAnalysis.nearestPts Ω (xk)`. -/
theorem mem_limitingNormalCone_iff_exists_nearestPts [ProperSpace H]
    {Ω : Set H} {x ξ : H} (hx : x ∈ Ω) (hΩ : IsLocallyClosedAt Ω x) :
    ξ ∈ VariationalAnalysis.innerLimitingNormalCone Ω x ↔
      ∃ (xk zk wk : ℕ → H) (tk : ℕ → ℝ),
        (∀ k, 0 ≤ tk k) ∧
        (∀ k, zk k ∈ VariationalAnalysis.nearestPts Ω (xk k)) ∧
        (∀ k, wk k = tk k • (xk k - zk k)) ∧
        Tendsto xk atTop (𝓝 x) ∧
        Tendsto wk atTop (𝓝 ξ) := by
  classical
  constructor
  · intro hξ
    rw [isLocallyClosedAt_iff] at hΩ
    rcases hΩ with ⟨V, hV, hV_cl⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hV
    let S : Set H := Ω ∩ Metric.closedBall x (r / 2)
    have hS_ne : S.Nonempty := ⟨x, hx, Metric.mem_closedBall_self (by positivity)⟩
    have hS_cl : IsClosed S :=
      (show S = (Ω ∩ V) ∩ Metric.closedBall x (r / 2) from Set.ext fun z ↦
        ⟨fun ⟨hzΩ, hzr⟩ ↦ ⟨⟨hzΩ, hball (Metric.mem_ball.2 (by
          rw [Metric.mem_closedBall, dist_eq_norm] at hzr; rw [dist_eq_norm]; linarith))⟩, hzr⟩,
          fun ⟨⟨hzΩ, _⟩, hzr⟩ ↦ ⟨hzΩ, hzr⟩⟩) ▸ hV_cl.inter Metric.isClosed_closedBall
    rcases VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq.1 hξ with
      ⟨u, v, hu_mem, hu_lim, hv_lim, hv_norm⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hu_lim.eventually (Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < r / 8)))
    let u' : ℕ → H := fun k ↦ u (k + N); let v' : ℕ → H := fun k ↦ v (k + N)
    have hu'_ball : ∀ k, ‖u' k - x‖ < r / 8 := fun k ↦ by
      simpa [u', dist_eq_norm] using Metric.mem_ball.1 (hN (k + N) (Nat.le_add_left N k))
    have hstep : ∀ k : ℕ, ∃ (xk zk wk : H) (tk : ℝ),
        0 ≤ tk ∧ zk ∈ VariationalAnalysis.nearestPts Ω xk ∧
        wk = tk • (xk - zk) ∧ ‖xk - u' k‖ < ((k : ℝ) + 1)⁻¹ ∧
        ‖wk - v' k‖ ≤ 2 * ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      by_cases hv0 : v' k = 0
      · exact ⟨u' k, u' k, 0, 0, le_rfl, VariationalAnalysis.self_mem_nearestPts (hu_mem _),
          by simp, by simp only [sub_self, norm_zero, inv_pos]; positivity,
          by simp only [hv0, zero_sub, norm_neg, norm_zero]; positivity⟩
      · have hv_pos : 0 < ‖v' k‖ := norm_pos_iff.2 hv0
        obtain ⟨δ₀, hδ₀, hδ₀_ineq⟩ :=
          (VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 (hv_norm (k + N))).2
            (((k : ℝ) + 1)⁻¹) (by positivity)
        let δ : ℝ := min δ₀ (min (r / 8) (((k : ℝ) + 1)⁻¹))
        have hδ : 0 < δ := lt_min hδ₀ (lt_min (by positivity) (by positivity))
        let xk : H := u' k + (δ / 3) • (‖v' k‖⁻¹ • v' k)
        have hxk_sub : ‖xk - u' k‖ = δ / 3 := by
          rw [add_sub_cancel_left]; exact norm_smul_inv_norm_smul hv0 (by positivity)
        obtain ⟨zk, hzk_S⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed hS_ne hS_cl xk
        have hdist_le_u : ‖xk - zk‖ ≤ ‖xk - u' k‖ := by
          simpa [dist_eq_norm] using hzk_S.2 (u' k) ⟨hu_mem _, Metric.mem_closedBall.2 (by
            rw [dist_eq_norm]; linarith [hu'_ball k])⟩
        have hzk_u : ‖zk - u' k‖ ≤ 2 * (δ / 3) := by
          have htri := norm_add_le (zk - xk) (xk - u' k)
          rw [sub_add_sub_cancel, norm_sub_rev zk xk] at htri; linarith
        have hzk_near : zk ∈ VariationalAnalysis.nearestPts Ω xk := by
          refine ⟨hzk_S.1.1, fun y hyΩ ↦ ?_⟩
          by_cases hy_ball : y ∈ Metric.closedBall x (r / 2)
          · exact hzk_S.2 y ⟨hyΩ, hy_ball⟩
          · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy_ball
            have hδ_r8 : δ ≤ r / 8 := (min_le_right _ _).trans (min_le_left _ _)
            have hxk_x : ‖xk - x‖ < r / 4 := by
              have htri := norm_add_le (xk - u' k) (u' k - x)
              rw [sub_add_sub_cancel] at htri; linarith [hu'_ball k]
            have hy_xk : r / 4 < dist xk y := by
              rw [dist_eq_norm, norm_sub_rev]
              have htri := norm_add_le (y - xk) (xk - x)
              rw [sub_add_sub_cancel] at htri; linarith
            have hxk_zk : dist xk zk ≤ r / 4 := by rw [dist_eq_norm]; linarith
            linarith
        let tk : ℝ := (3 / δ) * ‖v' k‖; have htk_pos : 0 < tk := by positivity
        let wk : H := tk • (xk - zk)
        have htk_u : tk • (xk - u' k) = v' k := by
          dsimp [tk, xk]; rw [add_sub_cancel_left, smul_smul, smul_smul]
          rw [show (3 / δ) * ‖v' k‖ * (δ / 3) * ‖v' k‖⁻¹ = 1 by
            field_simp [hδ.ne', hv_pos.ne'], one_smul]
        have hinner_v : ⟪v' k, zk - u' k⟫_ℝ ≤ ((k : ℝ) + 1)⁻¹ * ‖zk - u' k‖ :=
          hδ₀_ineq zk hzk_S.1.1 (by have : δ ≤ δ₀ := min_le_left _ _; linarith)
        have hsq : ‖zk - u' k‖ ^ 2 ≤ 2 * ⟪xk - u' k, zk - u' k⟫_ℝ := by
          have hid : ‖xk - zk‖ ^ 2 =
              ‖xk - u' k‖ ^ 2 - 2 * ⟪xk - u' k, zk - u' k⟫_ℝ + ‖zk - u' k‖ ^ 2 := by
            rw [show xk - zk = (xk - u' k) - (zk - u' k) by abel, norm_sub_sq_real]
          have hsq_le : ‖xk - zk‖ ^ 2 ≤ ‖xk - u' k‖ ^ 2 :=
            sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
          linarith
        have hinner_xk : ⟪xk - u' k, zk - u' k⟫_ℝ = (δ / 3) * ‖v' k‖⁻¹ * ⟪v' k, zk - u' k⟫_ℝ := by
          dsimp [xk]; rw [add_sub_cancel_left, inner_smul_left, inner_smul_left]; simp [mul_assoc]
        have hzk_bound : ‖zk - u' k‖ ≤ 2 * (δ / 3) * ‖v' k‖⁻¹ * ((k : ℝ) + 1)⁻¹ := by
          by_cases hzk0 : ‖zk - u' k‖ = 0
          · rw [hzk0]; positivity
          · have hzk_pos : 0 < ‖zk - u' k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzk0)
            have hmul : ‖zk - u' k‖ * ‖zk - u' k‖ ≤
                (2 * (δ / 3) * ‖v' k‖⁻¹ * ((k : ℝ) + 1)⁻¹) * ‖zk - u' k‖ := by
              calc ‖zk - u' k‖ * ‖zk - u' k‖ = ‖zk - u' k‖ ^ 2 := (sq _).symm
                _ ≤ 2 * ((δ / 3) * ‖v' k‖⁻¹ * ⟪v' k, zk - u' k⟫_ℝ) := by linarith
                _ ≤ 2 * ((δ / 3) * ‖v' k‖⁻¹ * (((k : ℝ) + 1)⁻¹ * ‖zk - u' k‖)) := by gcongr
                _ = (2 * (δ / 3) * ‖v' k‖⁻¹ * ((k : ℝ) + 1)⁻¹) * ‖zk - u' k‖ := by ring
            exact le_of_mul_le_mul_right hmul hzk_pos
        have hwk_diff : ‖wk - v' k‖ ≤ 2 * ((k : ℝ) + 1)⁻¹ := by
          have heq : wk - v' k = -(tk • (zk - u' k)) := by
            dsimp [wk]; rw [← htk_u, ← smul_sub, ← smul_neg]; congr 1; abel
          rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg htk_pos.le]
          calc tk * ‖zk - u' k‖ ≤ tk * (2 * (δ / 3) * ‖v' k‖⁻¹ * ((k : ℝ) + 1)⁻¹) :=
                mul_le_mul_of_nonneg_left hzk_bound htk_pos.le
            _ = 2 * ((k : ℝ) + 1)⁻¹ := by dsimp [tk]; field_simp [hδ.ne', hv_pos.ne']
        have hxk_lt : ‖xk - u' k‖ < ((k : ℝ) + 1)⁻¹ := by
          have : δ ≤ ((k : ℝ) + 1)⁻¹ := (min_le_right _ _).trans (min_le_right _ _); linarith
        exact ⟨xk, zk, wk, tk, htk_pos.le, hzk_near, rfl, hxk_lt, hwk_diff⟩
    choose xk zk wk tk htk_nn hzk_near hwk_eq hxk_u hwk_v using hstep
    have hxk_diff : Tendsto (fun k ↦ xk k - u' k) atTop (𝓝 (0 : H)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by simpa using (hxk_u k).le) tendsto_inv_nat_add_one)
    have hwk_diff : Tendsto (fun k ↦ wk k - v' k) atTop (𝓝 (0 : H)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by simpa using hwk_v k)
        (by simpa [mul_zero] using tendsto_inv_nat_add_one.const_mul (2 : ℝ)))
    refine ⟨xk, zk, wk, tk, htk_nn, hzk_near, hwk_eq, ?_, ?_⟩
    · have hx_lim := (hxk_diff.add (hu_lim.comp (tendsto_add_atTop_nat N))).congr
        fun k ↦ sub_add_cancel (xk k) (u (k + N))
      rwa [zero_add] at hx_lim
    · have hw_lim := (hwk_diff.add (hv_lim.comp (tendsto_add_atTop_nat N))).congr
        fun k ↦ sub_add_cancel (wk k) (v (k + N))
      rwa [zero_add] at hw_lim
  · rintro ⟨xk, zk, wk, tk, htk_nn, hzk_near, hwk_eq, hxk_lim, hwk_lim⟩
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
    refine ⟨zk, wk, fun k ↦ (hzk_near k).1, ?_, hwk_lim, fun k ↦ ?_⟩
    · have hzk_xk : Tendsto (fun k ↦ zk k - xk k) atTop (𝓝 (0 : H)) :=
        tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ by
            rw [sub_zero, norm_sub_rev]
            simpa [dist_eq_norm] using (hzk_near k).2 x hx)
          (tendsto_iff_norm_sub_tendsto_zero.1 hxk_lim))
      simpa using hzk_xk.add hxk_lim
    · rw [hwk_eq k]
      exact VariationalAnalysis.smul_mem_innerFrechetNormalCone (htk_nn k)
        (VariationalAnalysis.sub_mem_innerFrechetNormalCone_of_isMinOn_norm
          (hzk_near k).1 fun y hy ↦ by simpa [dist_eq_norm] using (hzk_near k).2 y hy)

/-- **Lemma 2.6**: For `x ∈ Ω`, both the limiting subdifferential and the singular (horizon)
subdifferential of the indicator `indicatorEReal Ω` coincide with
`VariationalAnalysis.innerLimitingNormalCone Ω x`. -/
theorem subdiff_indicatorEReal_eq_normalCone {Ω : Set H} {x : H} (hx : x ∈ Ω) :
    VariationalAnalysis.innerLimitingSubdiff (indicatorEReal Ω) x =
      VariationalAnalysis.innerLimitingNormalCone Ω x ∧
    VariationalAnalysis.innerHorizonSubdiff (indicatorEReal Ω) x =
      VariationalAnalysis.innerLimitingNormalCone Ω x := by
  constructor
  · ext v
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, indicatorEReal_def,
      VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hx,
      VariationalAnalysis.mem_innerLimitingNormalCone_iff]
  · ext v
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, indicatorEReal_def,
      VariationalAnalysis.mem_horizonSubdiff_iff,
      VariationalAnalysis.mem_innerLimitingNormalCone_iff,
      VariationalAnalysis.mem_limitingNormalCone_iff]
    refine ⟨fun ⟨_, _, u, η, t, ht_pos, _, hη_sub, hu_lim, _, hlim⟩ ↦
        ⟨u, fun n ↦ t n • η n, fun n ↦ VariationalAnalysis.smul_mem_frechetNormalCone (ht_pos n).le
          (VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone.1
            (hη_sub n)), hu_lim, hlim⟩,
      fun ⟨u, η, hη_norm, hu_lim, hlim⟩ ↦
        ⟨VariationalAnalysis.charIndicator_ne_bot Ω x,
          by simp [VariationalAnalysis.charIndicator_of_mem hx],
          u, fun n ↦ ((n : ℝ) + 1) • η n, fun n ↦ ((n : ℝ) + 1)⁻¹, fun _ ↦ by positivity,
          tendsto_inv_nat_add_one,
          fun n ↦ VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone.2
            (VariationalAnalysis.smul_mem_frechetNormalCone (by positivity) (hη_norm n)),
          hu_lim, by simp [VariationalAnalysis.charIndicator_of_mem hx,
            fun n ↦ VariationalAnalysis.charIndicator_of_mem (hη_norm n).1],
          hlim.congr fun n ↦ by rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]⟩⟩

/-- **Lemma 2.7** (diagonal case): Limiting subdifferential of `z ↦ ‖z - xBar‖` at `xBar`. -/
theorem subdiff_norm_sub_self_eq [FiniteDimensional ℝ H] (xBar : H) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (‖z - xBar‖ : EReal)) xBar =
      Metric.closedBall 0 1 :=
  VariationalAnalysis.innerLimitingSubdiff_norm_sub_self_eq_closedBall xBar

/-- **Lemma 2.7** (off-diagonal case): Limiting subdifferential of `z ↦ ‖z - xBar‖` at
`x ≠ xBar`. -/
theorem subdiff_norm_sub_of_ne {xBar x : H} (hx : x ≠ xBar) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (‖z - xBar‖ : EReal)) x =
      {(‖x - xBar‖)⁻¹ • (x - xBar)} := by
  have hne : x - xBar ≠ 0 := sub_ne_zero.2 hx
  have hcd : ContDiffAt ℝ 1 (fun z : H ↦ ‖z - xBar‖) x :=
    (contDiffAt_norm (𝕜 := ℝ) hne).comp x (contDiff_id.sub contDiff_const).contDiffAt
  have hfd : HasFDerivAt (fun z : H ↦ ‖z - xBar‖)
      (innerSL ℝ ((‖x - xBar‖)⁻¹ • (x - xBar))) x := by
    have hcomp := (TauCeti.hasFDerivAt_norm_of_ne hne).comp x ((hasFDerivAt_id x).sub_const xBar)
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
    simp
  ext v
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd,
    hfd.fderiv, mem_singleton_iff]
  refine ⟨fun h ↦ ext_inner_right ℝ fun y ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h' := DFunLike.congr_fun h y
  simpa only [innerSL_apply_apply] using h'

/-- **Lemma 2.7**: Formula for the limiting subdifferential of `z ↦ ‖z - xBar‖`. -/
theorem subdiff_norm_sub_eq [FiniteDimensional ℝ H] [DecidableEq H] (xBar x : H) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (‖z - xBar‖ : EReal)) x =
      if x = xBar then Metric.closedBall 0 1 else {(‖x - xBar‖)⁻¹ • (x - xBar)} := by
  split_ifs with hx
  · subst hx; exact subdiff_norm_sub_self_eq x
  · exact subdiff_norm_sub_of_ne hx

/-- **Lemma 2.8 (Fermat's rule)**: If `f : H → EReal` has a local minimum at `xBar` with
`f xBar ≠ ⊥` and `f xBar ≠ ⊤`, then `0 ∈ VariationalAnalysis.innerLimitingSubdiff f xBar`. -/
theorem fermat_rule_localMin {f : H → EReal} {xBar : H}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) (hmin : IsLocalMin f xBar) :
    (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff f xBar := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
  exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin hbot htop hmin

/-- **Lemma 2.9 (two-function case)**: Limiting subdifferential sum rule for a locally
lower semicontinuous `EReal` function plus a locally Lipschitz real function in finite
dimensions. -/
theorem subdiff_add_coe_subset [FiniteDimensional ℝ H] {f : H → EReal} {g : H → ℝ} {xBar : H}
    (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f xBar)
    (hg : VariationalAnalysis.IsLocallyLipschitzAt g xBar) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ f z + (g z : EReal)) xBar ⊆
      VariationalAnalysis.innerLimitingSubdiff f xBar +
        VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g z : EReal)) xBar :=
  VariationalAnalysis.innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt hf hg

/-- **Lemma 2.9 (finite sum)**: Limiting subdifferential sum rule for `m + 1` functions when one
term `f l₀` is locally lower semicontinuous at `xBar` and all other terms are locally Lipschitz
real-valued functions around `xBar`. -/
theorem subdiff_finset_sum_subset [FiniteDimensional ℝ H] {m : ℕ} (l₀ : Fin (m + 1))
    {f : Fin (m + 1) → H → EReal} {xBar : H}
    (hf₀ : VariationalAnalysis.IsLocallyLowerSemicontinuousAt (f l₀) xBar)
    (hf_lip : ∀ l ≠ l₀, ∃ g : H → ℝ, VariationalAnalysis.IsLocallyLipschitzAt g xBar ∧
      ∀ᶠ z in 𝓝 xBar, f l z = (g z : EReal)) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ∑ l, f l z) xBar ⊆
      ∑ l, VariationalAnalysis.innerLimitingSubdiff (f l) xBar :=
  VariationalAnalysis.innerLimitingSubdiff_sum_ereal_subset l₀ hf₀ hf_lip

/-- **Theorem 2.10 (Ekeland's variational principle)**: Two-parameter extended-real variational
principle on complete metric spaces. -/
theorem ekeland_variational_principle {X : Type*} [MetricSpace X] [CompleteSpace X]
    {φ : X → EReal} (hφ : LowerSemicontinuous φ) {m : ℝ} (hm : ∀ x, (m : EReal) ≤ φ x)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {x₀ : X} (hx₀ : φ x₀ ≤ (m : EReal) + (ε : EReal)) :
    ∃ y : X, φ y ≠ ⊤ ∧ dist y x₀ ≤ δ ∧
      φ y + (((ε / δ) * dist y x₀ : ℝ) : EReal) ≤ φ x₀ ∧
      ∀ z : X, z ≠ y → φ y < φ z + (((ε / δ) * dist z y : ℝ) : EReal) :=
  hφ.exists_ereal_ekeland_two_param hm hε hδ hx₀

end SectionTwoLemmas

/-! ### 3. Gerstewitz Scalarizing Functional (Lemma 5.3) -/

section GerstewitzCalculus

variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Gerstewitz scalarizing functional `φ_{K, e}(y) = inf {t ∈ ℝ | t • e - y ∈ K}`
(`main.tex` line 1204, with corrected real domain `t ∈ ℝ`). -/
noncomputable def gerstewitzFun (K : Set H₂) (e y : H₂) : ℝ :=
  sInf {t : ℝ | t • e - y ∈ K}

theorem gerstewitzFun_def (K : Set H₂) (e y : H₂) :
    gerstewitzFun K e y = sInf {t : ℝ | t • e - y ∈ K} := by rfl

private def toProperCone {K : Set H₂} (hK : IsPointedClosedConvexCone K) : ProperCone ℝ H₂ where
  carrier := K
  add_mem' {a b} ha hb := by
    rw [isPointedClosedConvexCone_iff] at hK
    have hhalf : (1 / 2 : ℝ) • (a + b) ∈ K := by
      simpa [smul_add] using hK.2.2.1 ha hb (by positivity) (by positivity) (by norm_num)
    simpa [smul_smul] using hK.2.2.2.2.1 _ hhalf 2 (by positivity)
  zero_mem' := by
    rw [isPointedClosedConvexCone_iff] at hK
    obtain ⟨z, hz⟩ := hK.2.2.2.1
    simpa using hK.2.2.2.2.1 z (interior_subset hz) 0 le_rfl
  smul_mem' c {x} hx := by
    rw [isPointedClosedConvexCone_iff] at hK
    exact hK.2.2.2.2.1 x hx c c.2
  isClosed' := (isPointedClosedConvexCone_iff.1 hK).2.1

private lemma toProperCone_ne_top {K : Set H₂} (hK : IsPointedClosedConvexCone K) :
    toProperCone hK ≠ ⊤ := fun htop ↦
  (isPointedClosedConvexCone_iff.1 hK).1 (Set.ext fun x ↦
    ⟨fun _ ↦ mem_univ x, fun _ ↦ (SetLike.ext_iff.1 htop x).2 Submodule.mem_top⟩)

private lemma gerstewitzFun_eq_properCone {K : Set H₂} (hK : IsPointedClosedConvexCone K)
    (e : H₂) : gerstewitzFun K e = (toProperCone hK).gerstewitz e := by
  ext y; rw [gerstewitzFun_def, ProperCone.gerstewitz_def]; rfl

/-- Strict sublevel characterization `gerstewitzFun K e y < r ↔ r • e - y ∈ interior K`. -/
theorem gerstewitzFun_lt_iff {K : Set H₂} (hK : IsPointedClosedConvexCone K)
    {e : H₂} (he : e ∈ interior K) {y : H₂} {r : ℝ} :
    gerstewitzFun K e y < r ↔ r • e - y ∈ interior K := by
  rw [gerstewitzFun_eq_properCone hK e]
  exact (toProperCone hK).gerstewitz_lt_iff (toProperCone_ne_top hK) he

/-- Sublevel characterization `gerstewitzFun K e y ≤ r ↔ r • e - y ∈ K`. -/
theorem gerstewitzFun_le_iff {K : Set H₂} (hK : IsPointedClosedConvexCone K)
    {e : H₂} (he : e ∈ interior K) {y : H₂} {r : ℝ} :
    gerstewitzFun K e y ≤ r ↔ r • e - y ∈ K := by
  rw [gerstewitzFun_eq_properCone hK e]
  exact (toProperCone hK).gerstewitz_le_iff (toProperCone_ne_top hK) he

/-- Normalization `gerstewitzFun K e 0 = 0`. -/
theorem gerstewitzFun_zero {K : Set H₂} (hK : IsPointedClosedConvexCone K)
    {e : H₂} (he : e ∈ interior K) :
    gerstewitzFun K e 0 = 0 := by
  rw [gerstewitzFun_eq_properCone hK e]
  exact (toProperCone hK).gerstewitz_zero (toProperCone_ne_top hK) he

/-- **Lemma 5.3(i)**: For a proper pointed closed convex cone `K` and `e ∈ interior K`,
`gerstewitzFun K e` is globally Lipschitz on `H₂`. -/
theorem gerstewitz_lipschitz {K : Set H₂} (hK : IsPointedClosedConvexCone K)
    {e : H₂} (he : e ∈ interior K) :
    ∃ L : NNReal, 0 < L ∧ LipschitzWith L (gerstewitzFun K e) := by
  rw [gerstewitzFun_eq_properCone hK e]
  exact (toProperCone hK).lipschitzWith_gerstewitz (toProperCone_ne_top hK) he

/-- **Lemma 5.3(ii)**: Exact limiting subdifferential formula for `gerstewitzFun K e` at every
`y ∈ H₂`. -/
theorem gerstewitz_subdiff_eq [FiniteDimensional ℝ H₂]
    {K : Set H₂} (hK : IsPointedClosedConvexCone K)
    {e : H₂} (he : e ∈ interior K) (y : H₂) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (gerstewitzFun K e z : EReal)) y =
      {cStar ∈ posPolarCone K | ⟪cStar, e⟫_ℝ = 1 ∧ ⟪cStar, y⟫_ℝ = gerstewitzFun K e y} := by
  let Kc := toProperCone hK
  have hKc_top : Kc ≠ ⊤ := toProperCone_ne_top hK
  have hfun : (fun z ↦ (gerstewitzFun K e z : EReal)) = fun z ↦ (Kc.gerstewitz e z : EReal) := by
    funext z; exact congrArg ((↑) : ℝ → EReal) (congrFun (gerstewitzFun_eq_properCone hK e) z)
  rw [hfun, VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn
    (Kc.convexOn_gerstewitz hKc_top he)]
  ext cStar
  simp only [TauCeti.mem_subdifferential_iff, mem_ofPred_eq, mem_posPolarCone_iff]
  rw [gerstewitzFun_eq_properCone hK e]
  constructor
  · intro hsub
    have h1 : ∀ z : H₂, Kc.gerstewitz e y + ⟪cStar, z - y⟫_ℝ ≤ Kc.gerstewitz e z := fun z ↦ by
      have hz := hsub.2.2 z
      simp only [innerₗ_apply_apply] at hz
      rw [real_inner_comm, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz
      exact hz
    have he_eq : ⟪cStar, e⟫_ℝ = 1 := by
      have hpos := h1 (y + (1 : ℝ) • e); have hneg := h1 (y + (-1 : ℝ) • e)
      rw [Kc.gerstewitz_add_smul hKc_top he y 1, one_smul, add_sub_cancel_left] at hpos
      rw [Kc.gerstewitz_add_smul hKc_top he y (-1), add_sub_cancel_left, inner_smul_right] at hneg
      linarith
    have hy_eq : ⟪cStar, y⟫_ℝ = Kc.gerstewitz e y := by
      have h0 := h1 0; have h2 := h1 ((2 : ℝ) • y)
      rw [Kc.gerstewitz_zero hKc_top he, zero_sub, inner_neg_right] at h0
      rw [Kc.gerstewitz_smul_of_nonneg hKc_top he (by norm_num) y,
        show (2 : ℝ) • y - y = y by module] at h2; linarith
    refine ⟨fun w hw ↦ ?_, he_eq, hy_eq⟩
    have hsub_w := h1 (y - w)
    have hmono : Kc.gerstewitz e (y - w) ≤ Kc.gerstewitz e y := by
      have hwKc : w ∈ (Kc : Set H₂) := hw
      refine Kc.gerstewitz_mono hKc_top he ?_
      rwa [sub_sub_cancel]
    rw [show (y - w) - y = -w by abel, inner_neg_right] at hsub_w; linarith
  · rintro ⟨hpol, he_eq, hy_eq⟩
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
    simp only [innerₗ_apply_apply]
    rw [real_inner_comm, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hnonneg := hpol _ ((Kc.gerstewitz_le_iff hKc_top he
      (x := z) (r := Kc.gerstewitz e z)).1 le_rfl)
    rw [inner_sub_right, inner_smul_right, he_eq, mul_one] at hnonneg
    rw [inner_sub_right, hy_eq]; linarith

end GerstewitzCalculus

end Papers.arxiv_2311_18370
