module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Mafakheri, Jonathan H. Manton, Iman
   Shames, "On Distributed Nonconvex Optimisation Via Modified ADMM", arXiv:2312.03958,
   https://arxiv.org/abs/2312.03958. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Section 2: Preliminaries (`arXiv:2312.03958`)

Formalization of Section 2 (`Preliminaries`) of Behnam Mafakheri, Jonathan H. Manton, and Iman
Shames, *"On Distributed Nonconvex Optimisation Via Modified ADMM"* (`arXiv:2312.03958`).

## Main declarations

- **Graph weight matrices & consensus rate**: `IsGraphWeightMatrix`,
  `l2_opNorm_le_card_mul_of_abs_le`, `fix_graph_consensus_rate`.
- **Subdifferentials & graph closedness**: `IsProperLscConvex`, `closeness_subdiff`,
  `closeness_subdiff_toReal`.
- **Proximal optimality & convex proximal operators**:
  `apply_ne_top_of_mem_moreauYosidaResolvent_of_proper`,
  `inv_smul_sub_mem_innerFrechetSubdiff_of_mem_moreauYosidaResolvent`,
  `inv_smul_sub_mem_innerLimitingSubdiff_of_mem_moreauYosidaResolvent`,
  `prox_map_optimality_cond`, `exists_mem_innerLimitingSubdiff_of_mem_moreauYosidaResolvent`,
  `inv_smul_sub_mem_subdifferential_of_mem_moreauYosidaResolvent`,
  `prox_properties_convex`.
- **Smoothness descent**: `descent_lemma_1`, `descent_lemma_abs`,
  `hasLipschitzGrad_gradient_of_differentiable`.

## Source correspondence

Corresponds to `root.tex`, Section `\label{preliminaries}`
(lines 49–127):

- `\label{fix_graph_consensus_rate}` (Lemma 1): `IsGraphWeightMatrix` (on
  `SimpleGraph.closedNeighborSet`), `l2_opNorm_le_card_mul_of_abs_le`, `fix_graph_consensus_rate`.
- Definition 2 (lines 66–81): `VariationalAnalysis.innerFrechetSubdiff`,
  `VariationalAnalysis.innerLimitingSubdiff` (reused from `HorizonClarke`).
- `\label{closeness_subdiff}` (Remark 3): `closeness_subdiff`, `closeness_subdiff_toReal`.
- `\label{prox_map_optimality_cond}`:
  `inv_smul_sub_mem_innerFrechetSubdiff_of_mem_moreauYosidaResolvent`,
  `inv_smul_sub_mem_innerLimitingSubdiff_of_mem_moreauYosidaResolvent`,
  `prox_map_optimality_cond`, `exists_mem_innerLimitingSubdiff_of_mem_moreauYosidaResolvent`.
- `\label{prox_properties_convex}`: `IsProperLscConvex`, `prox_properties_convex`.
- `\label{descent_lemma_1}`: `descent_lemma_1`, `descent_lemma_abs`.

## Formalization Notes

None in Section 2. The routine positivity condition `0 < γ` on the proximal parameter (implicit in
writing `1 / (2 * γ)` in the definition of the proximal mapping) is made explicit.
-/

@[expose] public section

open Filter Set
open scoped Matrix NNReal Topology InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2312_03958

/-! ### 1. Graph weight matrices and exponential consensus convergence -/

section GraphWeightMatrix

variable {V : Type*}

/-- A matrix `W : Matrix V V ℝ` is a weight matrix associated with a simple graph `G` if there
exists `η > 0` such that `W i j > η` whenever `j ∈ G.closedNeighborSet i`, and `W i j = 0`
otherwise. -/
def IsGraphWeightMatrix (G : SimpleGraph V) (W : Matrix V V ℝ) : Prop :=
  ∃ η > (0 : ℝ), ∀ i j : V,
    (j ∈ G.closedNeighborSet i → η < W i j) ∧ (j ∉ G.closedNeighborSet i → W i j = 0)

/-- Definitional unfolding of `IsGraphWeightMatrix`. -/
theorem isGraphWeightMatrix_def (G : SimpleGraph V) (W : Matrix V V ℝ) :
    IsGraphWeightMatrix G W =
      (∃ η > (0 : ℝ), ∀ i j : V,
        (j ∈ G.closedNeighborSet i → η < W i j) ∧ (j ∉ G.closedNeighborSet i → W i j = 0)) := rfl

/-- Logical equivalence characterizing `IsGraphWeightMatrix`. -/
@[simp, grind =]
theorem isGraphWeightMatrix_iff {G : SimpleGraph V} {W : Matrix V V ℝ} :
    IsGraphWeightMatrix G W ↔
      ∃ η > (0 : ℝ), ∀ i j : V,
        (j ∈ G.closedNeighborSet i → η < W i j) ∧ (j ∉ G.closedNeighborSet i → W i j = 0) :=
  Iff.rfl

/-- Every entry of a graph weight matrix is nonnegative. -/
theorem IsGraphWeightMatrix.nonneg {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : IsGraphWeightMatrix G W) (i j : V) : 0 ≤ W i j := by
  obtain ⟨η, hη, hspec⟩ := hW
  by_cases h : j ∈ G.closedNeighborSet i
  · exact (hη.trans ((hspec i j).1 h)).le
  · rw [(hspec i j).2 h]

/-- Every diagonal entry of a graph weight matrix is strictly positive. -/
theorem IsGraphWeightMatrix.diag_pos {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : IsGraphWeightMatrix G W) (i : V) : 0 < W i i := by
  obtain ⟨η, hη, hspec⟩ := hW
  exact hη.trans ((hspec i i).1 (G.self_mem_closedNeighborSet i))

/-- Every entry along an edge of `G` is strictly positive. -/
theorem IsGraphWeightMatrix.pos_of_adj {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : IsGraphWeightMatrix G W) {i j : V} (hij : G.Adj i j) : 0 < W i j := by
  obtain ⟨η, hη, hspec⟩ := hW
  exact hη.trans ((hspec i j).1 (Or.inr hij))

/-- Entries outside the closed neighborhood vanish. -/
theorem IsGraphWeightMatrix.eq_zero_of_notMem {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : IsGraphWeightMatrix G W) {i j : V} (hij : j ∉ G.closedNeighborSet i) :
    W i j = 0 := by
  obtain ⟨_, _, hspec⟩ := hW
  exact (hspec i j).2 hij

end GraphWeightMatrix

section SpectralConsensusRate

open scoped Matrix.Norms.L2Operator

/-- Entrywise bound to spectral (`L²` operator) norm bound: if every entry of `A : Matrix V V ℝ`
satisfies `|A i j| ≤ M` (`0 ≤ M`), then `‖A‖ ≤ (Fintype.card V : ℝ) * M`. -/
theorem l2_opNorm_le_card_mul_of_abs_le {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j : V, |A i j| ≤ M) :
    ‖A‖ ≤ (Fintype.card V : ℝ) * M := by
  set T := Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound T (mul_nonneg (Nat.cast_nonneg _) hM) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : V, ‖(T x).ofLp i‖ ^ 2 ≤
      ((Fintype.card V : ℝ) * M ^ 2) * ∑ j : V, (x.ofLp j) ^ 2 := fun i ↦ by
    simp only [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    calc
      (∑ j : V, A i j * x.ofLp j) ^ 2
          ≤ (∑ j : V, (A i j) ^ 2) * (∑ j : V, (x.ofLp j) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)
      _ ≤ (∑ _j : V, M ^ 2) * (∑ j : V, (x.ofLp j) ^ 2) := by
            refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            rw [← sq_abs (A i j)]
            exact sq_le_sq' (by linarith [abs_nonneg (A i j), hA i j]) (hA i j)
      _ = ((Fintype.card V : ℝ) * M ^ 2) * ∑ j : V, (x.ofLp j) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
  calc
    ∑ i : V, ‖(T x).ofLp i‖ ^ 2
        ≤ ∑ _i : V, ((Fintype.card V : ℝ) * M ^ 2) * ∑ j : V, (x.ofLp j) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ((Fintype.card V : ℝ) * M) ^ 2 * ‖x‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs]
          ring
    _ = ((Fintype.card V : ℝ) * M * ‖x‖) ^ 2 := by ring

private lemma exists_entrywise_exp_bound_of_nontrivial {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {W : Matrix V V ℝ}
    (hW_ds : W ∈ doublyStochastic ℝ V) (hW_wt : IsGraphWeightMatrix G W) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∀ m ≥ 1, ∀ i j : V,
      |(W ^ m) i j - Matrix.completeConsensus V i j| ≤ C * ρ ^ m := by
  have hW_nn : ∀ i j, 0 ≤ W i j := fun _ _ ↦ nonneg_of_mem_doublyStochastic hW_ds
  have hsc : W.supportDigraph.IsStronglyConnected := fun u v ↦ by
    obtain ⟨w⟩ := hG u v
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | cons hab _ ih =>
      exact Relation.ReflTransGen.head (hW_wt.pos_of_adj hab) ih
  have hirr : W.IsIrreducible :=
    (Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hW_nn).2 hsc
  obtain ⟨i₀⟩ := hG.nonempty
  have hprim : W.IsPrimitive :=
    Matrix.isPrimitive_of_isIrreducible_of_pos_diag hirr ⟨i₀, hW_wt.diag_pos i₀⟩
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  let v : V → ℝ := fun _ ↦ 1
  let w : V → ℝ := fun _ ↦ (Fintype.card V : ℝ)⁻¹
  have hv : ∀ i, 0 < v i := fun _ ↦ one_pos
  have hw : ∀ i, 0 < w i := fun _ ↦ inv_pos.2 hcard_pos
  have hWv : W *ᵥ v = (1 : ℝ) • v := by
    rw [one_smul]
    exact mulVec_one_of_mem_doublyStochastic hW_ds
  have hWw : Wᵀ *ᵥ w = (1 : ℝ) • w := by
    rw [one_smul]
    ext j
    simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hW_ds j, one_mul]
  have hwv : w ⬝ᵥ v = 1 := by
    simp only [w, v, dotProduct, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'
  obtain ⟨ρ, hρ, C, hC, hexp, _⟩ :=
    hprim.exists_norm_pow_sub_vecMulVec_le one_pos hv hWv hWw hwv
  refine ⟨ρ, hρ, C, hC, fun m hm i j ↦ ?_⟩
  have hbound := (hexp m hm).2 i j
  have hvec : Matrix.vecMulVec v w = Matrix.completeConsensus V :=
    (Matrix.completeConsensus_eq_vecMulVec V).symm
  simpa only [inv_one, one_smul, hvec] using hbound

/-- For a doubly stochastic weight matrix `W` associated with a connected undirected graph `G`,
powers `W ^ m` converge exponentially fast to the complete consensus matrix `(card V)⁻¹ • 11ᵀ`
in the spectral (`L²` operator) norm. -/
theorem fix_graph_consensus_rate {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {W : Matrix V V ℝ}
    (hW_ds : W ∈ doublyStochastic ℝ V) (hW_wt : IsGraphWeightMatrix G W) :
    ∃ c > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ m ≥ 1,
      ‖W ^ m - Matrix.completeConsensus V‖ ≤ c * ρ ^ m := by
  have : Nonempty V := hG.nonempty
  by_cases hV : Subsingleton V
  · have hW_one : W = 1 := by
      ext i j
      rw [Subsingleton.elim j i, Matrix.one_apply_eq, ← sum_row_of_mem_doublyStochastic hW_ds i,
        Finset.sum_eq_single i (fun k _ hki ↦ absurd (Subsingleton.elim k i) hki) (by simp)]
    have hcons_one : Matrix.completeConsensus V = 1 := by
      ext i j
      rw [Subsingleton.elim j i, Matrix.one_apply_eq, Matrix.completeConsensus_apply]
      have hcard : Fintype.card V = 1 := Fintype.card_eq_one_iff.2
        ⟨Classical.arbitrary V, fun x ↦ Subsingleton.elim x _⟩
      simp [hcard]
    refine ⟨1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, fun m _ ↦ ?_⟩
    rw [hW_one, hcons_one, one_pow, sub_self, norm_zero]
    positivity
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
    obtain ⟨ρ, hρ, C, hC, hexp⟩ := exists_entrywise_exp_bound_of_nontrivial hG hW_ds hW_wt
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
    refine ⟨(Fintype.card V : ℝ) * C, mul_pos hcard_pos hC, ρ, hρ, fun m hm ↦ ?_⟩
    have hM_nn : 0 ≤ C * ρ ^ m := mul_nonneg hC.le (pow_nonneg hρ.1.le m)
    have hle := l2_opNorm_le_card_mul_of_abs_le (W ^ m - Matrix.completeConsensus V) hM_nn
      fun i j ↦ hexp m hm i j
    linarith [hle]

end SpectralConsensusRate

/-! ### 2. Proper, lower semicontinuous, convex functionals and subdifferential closedness -/

section Subdifferentials

/-- Predicate bundling properness, epigraphical convexity, and lower semicontinuity for an
extended-real functional `φ : E → EReal`. -/
def IsProperLscConvex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (φ : E → EReal) : Prop :=
  VariationalAnalysis.IsProperPotential φ ∧
    Convex ℝ {q : E × ℝ | φ q.1 ≤ (q.2 : EReal)} ∧
    LowerSemicontinuous φ

/-- Definitional unfolding of `IsProperLscConvex`. -/
theorem isProperLscConvex_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (φ : E → EReal) :
    IsProperLscConvex φ =
      (VariationalAnalysis.IsProperPotential φ ∧
        Convex ℝ {q : E × ℝ | φ q.1 ≤ (q.2 : EReal)} ∧
        LowerSemicontinuous φ) := rfl

/-- Logical equivalence characterizing `IsProperLscConvex`. -/
@[simp, grind =]
theorem isProperLscConvex_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {φ : E → EReal} :
    IsProperLscConvex φ ↔
      VariationalAnalysis.IsProperPotential φ ∧
        Convex ℝ {q : E × ℝ | φ q.1 ≤ (q.2 : EReal)} ∧
        LowerSemicontinuous φ := Iff.rfl

section Projections

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {φ : E → EReal}

/-- Properness component of `IsProperLscConvex`. -/
theorem IsProperLscConvex.isProperPotential (h : IsProperLscConvex φ) :
    VariationalAnalysis.IsProperPotential φ := h.1

/-- Epigraphical convexity component of `IsProperLscConvex`. -/
theorem IsProperLscConvex.convex_epigraph (h : IsProperLscConvex φ) :
    Convex ℝ {q : E × ℝ | φ q.1 ≤ (q.2 : EReal)} := h.2.1

/-- Lower semicontinuity component of `IsProperLscConvex`. -/
theorem IsProperLscConvex.lowerSemicontinuous (h : IsProperLscConvex φ) :
    LowerSemicontinuous φ := h.2.2

/-- A proper, lsc, convex functional never attains `⊥`. -/
theorem IsProperLscConvex.ne_bot (h : IsProperLscConvex φ) (z : E) : φ z ≠ ⊥ :=
  h.isProperPotential.ne_bot z

/-- A proper, lsc, convex functional has nonempty effective domain. -/
theorem IsProperLscConvex.exists_ne_top (h : IsProperLscConvex φ) : ∃ z₀ : E, φ z₀ ≠ ⊤ :=
  h.isProperPotential.exists_ne_top

end Projections

/-- Sequential graph closedness (robustness) of the limiting subdifferential in `.toReal` form:
if `φ x` is finite, `s r ∈ innerLimitingSubdiff φ (u r)`, `u r → x`,
`(φ (u r)).toReal → (φ x).toReal`, and `s r → s₀`, then `s₀ ∈ innerLimitingSubdiff φ x`. -/
theorem closeness_subdiff_toReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → EReal} {x s₀ : E} {u s : ℕ → E}
    (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤)
    (hs : ∀ r : ℕ, s r ∈ VariationalAnalysis.innerLimitingSubdiff φ (u r))
    (hu : Tendsto u atTop (𝓝 x))
    (hval : Tendsto (fun r ↦ (φ (u r)).toReal) atTop (𝓝 (φ x).toReal))
    (hs_lim : Tendsto s atTop (𝓝 s₀)) :
    s₀ ∈ VariationalAnalysis.innerLimitingSubdiff φ x := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
  exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto hbot htop
    (fun r ↦ (VariationalAnalysis.mem_innerLimitingSubdiff_iff).1 (hs r))
    hu hval (((innerSL ℝ).continuous.tendsto s₀).comp hs_lim)

/-- Sequential graph closedness (robustness) of the limiting subdifferential: if `φ x` is finite,
`s r ∈ innerLimitingSubdiff φ (u r)`, `u r → x`, `φ (u r) → φ x` in `EReal`, and `s r → s₀`,
then `s₀ ∈ innerLimitingSubdiff φ x`. -/
theorem closeness_subdiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → EReal} {x s₀ : E} {u s : ℕ → E}
    (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤)
    (hs : ∀ r : ℕ, s r ∈ VariationalAnalysis.innerLimitingSubdiff φ (u r))
    (hu : Tendsto u atTop (𝓝 x))
    (hval : Tendsto (fun r ↦ φ (u r)) atTop (𝓝 (φ x)))
    (hs_lim : Tendsto s atTop (𝓝 s₀)) :
    s₀ ∈ VariationalAnalysis.innerLimitingSubdiff φ x :=
  closeness_subdiff_toReal hbot htop hs hu ((EReal.tendsto_toReal htop hbot).comp hval) hs_lim

end Subdifferentials

/-! ### 3. Proximal optimality condition and convex proximal properties -/

section ProximalOptimality

variable {E : Type*} [NormedAddCommGroup E]

/-- Any point in the Moreau–Yosida resolvent of a proper functional with `γ > 0` has finite
functional value. -/
theorem apply_ne_top_of_mem_moreauYosidaResolvent_of_proper {φ : E → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ) {γ : ℝ≥0} (hγ : 0 < γ) {x u : E}
    (hu : u ∈ TauCeti.moreauYosidaResolvent φ γ x) :
    φ u ≠ ⊥ ∧ φ u ≠ ⊤ := by
  refine ⟨hφ.ne_bot u, fun hut ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hγ hu z₀
  rw [hut, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hmin
  exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _) hmin

variable [InnerProductSpace ℝ E]

/-- Variational optimality of the Moreau–Yosida resolvent for an arbitrary extended-real functional
(without convexity): if `u ∈ J_γ φ(x)` with `γ > 0` and `φ u` is finite, then
`γ⁻¹ • (x - u)` lies in the primal Fréchet subdifferential of `φ` at `u`. -/
theorem inv_smul_sub_mem_innerFrechetSubdiff_of_mem_moreauYosidaResolvent {φ : E → EReal}
    {γ : ℝ≥0} (hγ : 0 < γ) {x u : E} (hu : u ∈ TauCeti.moreauYosidaResolvent φ γ x)
    (hbot : φ u ≠ ⊥) (htop : φ u ≠ ⊤) :
    (γ : ℝ)⁻¹ • (x - u) ∈ VariationalAnalysis.innerFrechetSubdiff φ u := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  refine ⟨2 * (γ : ℝ) * ε, by positivity, fun y hy ↦ ?_⟩
  rcases eq_or_ne (φ y) ⊤ with hy_top | hy_top
  · simp [hy_top]
  have hy_bot : φ y ≠ ⊥ :=
    TauCeti.apply_ne_bot_of_mem_moreauYosidaResolvent hu hbot (edist_ne_top x y)
  have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hγ hu y
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hy_top hy_bot,
    dist_eq_norm, dist_eq_norm, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
  have hnorm : ‖x - y‖ ^ 2 - ‖x - u‖ ^ 2 =
      ‖y - u‖ ^ 2 - 2 * ⟪x - u, y - u⟫_ℝ := by
    rw [show x - y = (x - u) - (y - u) by abel, norm_sub_sq_real]
    ring
  have hquad : (φ u).toReal + ⟪(γ : ℝ)⁻¹ • (x - u), y - u⟫_ℝ - ‖y - u‖ ^ 2 / (2 * (γ : ℝ)) ≤
      (φ y).toReal := by
    rw [real_inner_smul_left]
    have hdiff : (‖x - y‖ ^ 2 / (2 * (γ : ℝ)) - ‖x - u‖ ^ 2 / (2 * (γ : ℝ))) =
        ‖y - u‖ ^ 2 / (2 * (γ : ℝ)) - (γ : ℝ)⁻¹ * ⟪x - u, y - u⟫_ℝ := by
      rw [← sub_div, hnorm]
      field_simp [hγ_pos.ne']
    linarith
  have hsq : ‖y - u‖ ^ 2 / (2 * (γ : ℝ)) ≤ ε * ‖y - u‖ := by
    have hmul : ‖y - u‖ * ‖y - u‖ ≤ (2 * (γ : ℝ) * ε) * ‖y - u‖ :=
      mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)
    rw [sq, div_le_iff₀ (by positivity)]
    linarith
  rw [← EReal.coe_toReal hy_top hy_bot, EReal.coe_le_coe_iff]
  calc
    (φ u).toReal + ⟪(γ : ℝ)⁻¹ • (x - u), y - u⟫_ℝ - ε * ‖y - u‖
        ≤ (φ u).toReal + ⟪(γ : ℝ)⁻¹ • (x - u), y - u⟫_ℝ - ‖y - u‖ ^ 2 / (2 * (γ : ℝ)) := by
          linarith
    _ ≤ (φ y).toReal := hquad

/-- Variational optimality of the Moreau–Yosida resolvent in the limiting subdifferential
(without convexity) whenever `φ u` is finite. -/
theorem inv_smul_sub_mem_innerLimitingSubdiff_of_mem_moreauYosidaResolvent {φ : E → EReal}
    {γ : ℝ≥0} (hγ : 0 < γ) {x u : E} (hu : u ∈ TauCeti.moreauYosidaResolvent φ γ x)
    (hbot : φ u ≠ ⊥) (htop : φ u ≠ ⊤) :
    (γ : ℝ)⁻¹ • (x - u) ∈ VariationalAnalysis.innerLimitingSubdiff φ u :=
  VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff φ u
    (inv_smul_sub_mem_innerFrechetSubdiff_of_mem_moreauYosidaResolvent hγ hu hbot htop)

/-- Necessary optimality condition for the proximal mapping of a proper functional:
if `u ∈ J_γ φ(x)` with `γ > 0`, then `γ⁻¹ • (x - u)` lies in both the Fréchet and limiting
subdifferentials of `φ` at `u`. -/
theorem prox_map_optimality_cond {φ : E → EReal} (hφ : VariationalAnalysis.IsProperPotential φ)
    {γ : ℝ≥0} (hγ : 0 < γ) {x u : E} (hu : u ∈ TauCeti.moreauYosidaResolvent φ γ x) :
    (γ : ℝ)⁻¹ • (x - u) ∈ VariationalAnalysis.innerFrechetSubdiff φ u ∧
      (γ : ℝ)⁻¹ • (x - u) ∈ VariationalAnalysis.innerLimitingSubdiff φ u := by
  obtain ⟨hbot, htop⟩ := apply_ne_top_of_mem_moreauYosidaResolvent_of_proper hφ hγ hu
  have hfrechet := inv_smul_sub_mem_innerFrechetSubdiff_of_mem_moreauYosidaResolvent hγ hu hbot htop
  exact ⟨hfrechet, VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff φ u hfrechet⟩

/-- Scaled inclusion form `x - u ∈ γ • ∂φ(u)` for the proximal optimality condition. -/
theorem exists_mem_innerLimitingSubdiff_of_mem_moreauYosidaResolvent {φ : E → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ) {γ : ℝ≥0} (hγ : 0 < γ) {x u : E}
    (hu : u ∈ TauCeti.moreauYosidaResolvent φ γ x) :
    ∃ s ∈ VariationalAnalysis.innerLimitingSubdiff φ u, x - u = (γ : ℝ) • s := by
  refine ⟨(γ : ℝ)⁻¹ • (x - u), (prox_map_optimality_cond hφ hγ hu).2, ?_⟩
  rw [smul_inv_smul₀ (NNReal.coe_pos.2 hγ).ne']

/-- Convex subdifferential inclusion for the Moreau–Yosida resolvent of a proper functional with
convex epigraph. -/
theorem inv_smul_sub_mem_subdifferential_of_mem_moreauYosidaResolvent {φ : E → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : E × ℝ | φ q.1 ≤ (q.2 : EReal)}) {γ : ℝ≥0} (hγ : 0 < γ) {x u : E}
    (hu : u ∈ TauCeti.moreauYosidaResolvent φ γ x) :
    (γ : ℝ)⁻¹ • (x - u) ∈ TauCeti.subdifferential (innerₗ E) φ u :=
  VariationalAnalysis.mem_subdifferential_of_mem_moreauYosidaResolvent
    hγ hφ.ne_bot hconv hφ.exists_ne_top hu

end ProximalOptimality

section ConvexProximalProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a proper, lower semicontinuous, convex functional `φ` on a real Hilbert space and `γ > 0`,
the Moreau–Yosida resolvent is the singleton `{proximalOp φ γ x}`. -/
theorem moreauYosidaResolvent_eq_singleton_of_isProperLscConvex {φ : E → EReal}
    (hφ : IsProperLscConvex φ) {γ : ℝ≥0} (hγ : 0 < γ) (x : E) :
    TauCeti.moreauYosidaResolvent φ γ x = {VariationalAnalysis.proximalOp φ γ x} :=
  VariationalAnalysis.moreauYosidaResolvent_eq_singleton_proximalOp
    hφ.isProperPotential hφ.convex_epigraph hφ.lowerSemicontinuous hγ x

/-- For a proper, lower semicontinuous, convex functional `φ` on a real Hilbert space and `γ > 0`,
the Moreau–Yosida resolvent is uniquely inhabited at every point. -/
theorem existsUnique_mem_moreauYosidaResolvent_of_isProperLscConvex {φ : E → EReal}
    (hφ : IsProperLscConvex φ) {γ : ℝ≥0} (hγ : 0 < γ) (x : E) :
    ∃! u : E, u ∈ TauCeti.moreauYosidaResolvent φ γ x :=
  VariationalAnalysis.existsUnique_mem_moreauYosidaResolvent
    hφ.isProperPotential hφ.convex_epigraph hφ.lowerSemicontinuous hγ x

/-- For a proper, lower semicontinuous, convex functional `φ` on a real Hilbert space and `γ > 0`,
`proximalOp φ γ` is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_proximalOp_of_isProperLscConvex {φ : E → EReal}
    (hφ : IsProperLscConvex φ) {γ : ℝ≥0} (hγ : 0 < γ) :
    IsFirmlyNonexpansive (VariationalAnalysis.proximalOp φ γ) :=
  VariationalAnalysis.isFirmlyNonexpansive_proximalOp
    hφ.isProperPotential hφ.convex_epigraph hφ.lowerSemicontinuous hγ

/-- For a proper, lower semicontinuous, convex functional `φ` on a real Hilbert space and `γ > 0`,
`proximalOp φ γ` is `1`-Lipschitz. -/
theorem lipschitzWith_one_proximalOp_of_isProperLscConvex {φ : E → EReal}
    (hφ : IsProperLscConvex φ) {γ : ℝ≥0} (hγ : 0 < γ) :
    LipschitzWith 1 (VariationalAnalysis.proximalOp φ γ) :=
  VariationalAnalysis.lipschitzWith_one_proximalOp
    hφ.isProperPotential hφ.convex_epigraph hφ.lowerSemicontinuous hγ

/-- For a proper, lower semicontinuous, convex functional `φ` on a real Hilbert space and `γ > 0`,
`proximalOp φ γ` is continuous. -/
theorem continuous_proximalOp_of_isProperLscConvex {φ : E → EReal}
    (hφ : IsProperLscConvex φ) {γ : ℝ≥0} (hγ : 0 < γ) :
    Continuous (VariationalAnalysis.proximalOp φ γ) :=
  (lipschitzWith_one_proximalOp_of_isProperLscConvex hφ hγ).continuous

/-- Properties of the proximal operator of a proper, lower semicontinuous, convex functional on a
real Hilbert space for `γ > 0`: single-valuedness of the resolvent, firm nonexpansiveness,
`1`-Lipschitz continuity, and global continuity. -/
theorem prox_properties_convex {φ : E → EReal} (hφ : IsProperLscConvex φ) {γ : ℝ≥0} (hγ : 0 < γ) :
    (∀ x, TauCeti.moreauYosidaResolvent φ γ x = {VariationalAnalysis.proximalOp φ γ x}) ∧
      (∀ x, ∃! u : E, u ∈ TauCeti.moreauYosidaResolvent φ γ x) ∧
      IsFirmlyNonexpansive (VariationalAnalysis.proximalOp φ γ) ∧
      LipschitzWith 1 (VariationalAnalysis.proximalOp φ γ) ∧
      Continuous (VariationalAnalysis.proximalOp φ γ) :=
  ⟨moreauYosidaResolvent_eq_singleton_of_isProperLscConvex hφ hγ,
    existsUnique_mem_moreauYosidaResolvent_of_isProperLscConvex hφ hγ,
    isFirmlyNonexpansive_proximalOp_of_isProperLscConvex hφ hγ,
    lipschitzWith_one_proximalOp_of_isProperLscConvex hφ hγ,
    continuous_proximalOp_of_isProperLscConvex hφ hγ⟩

end ConvexProximalProperties

/-! ### 4. Descent lemma for functions with Lipschitz continuous gradient -/

section SmoothDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Quadratic upper bound (Descent Lemma) for a differentiable function with `L`-Lipschitz
gradient: `f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem descent_lemma_1 {L : ℝ} {f : E → ℝ}
    (hL : TauCeti.HasLipschitzGrad L f (gradient f)) (x y : E) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 :=
  hL.apply_le_add_inner_add_div_norm_sq x y

/-- Two-sided quadratic Taylor bound for a differentiable function with `L`-Lipschitz gradient:
`|f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2`. -/
theorem descent_lemma_abs {L : ℝ} {f : E → ℝ}
    (hL : TauCeti.HasLipschitzGrad L f (gradient f)) (x y : E) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2 :=
  hL.abs_sub_sub_inner_le x y

/-- A globally differentiable function on a Hilbert space whose gradient is `L`-Lipschitz
(`0 ≤ L`) satisfies `TauCeti.HasLipschitzGrad L f (gradient f)`. -/
theorem hasLipschitzGrad_gradient_of_differentiable {L : ℝ} {f : E → ℝ}
    (hL : 0 ≤ L) (hf : Differentiable ℝ f)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    TauCeti.HasLipschitzGrad L f (gradient f) := by
  refine ⟨hL, fun x ↦ ?_, hlip⟩
  have hd := (hf x).hasFDerivAt
  rw [← toDual_gradient (𝕜 := ℝ) (f := f) (x := x)] at hd
  exact hd.congr_fderiv (by ext v; simp)

end SmoothDescent

end Papers.arxiv_2312_03958
