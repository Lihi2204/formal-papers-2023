module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Pareto
   Frontier for the Performance-Complexity Trade-off in Beyond Diagonal Reconfigurable
   Intelligent Surfaces", arXiv:2305.19773 (v2), https://arxiv.org/abs/2305.19773. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2305_19773.SystemModel
public import Papers.arxiv_2305_19773.RayleighExpectation
public import Papers.arxiv_2305_19773.GammaAsymptotics
public import Papers.arxiv_2305_19773.GraphReduction
public import Papers.arxiv_2305_19773.ParetoFrontier

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Complexity-Constrained Optimality, Unitary Scattering Bounds, and Benchmarks

This module complements `SystemModel`, `GraphReduction`, and `ParetoFrontier` for Nerini and
Clerckx (`arXiv:2305.19773v2`), establishing:

1. **General unitary component-decoupled scattering bound (`Sections II--III`, `Eq. (4)`
   `\eqref{eq:PR}`)**:
   Any unitary matrix `\Theta \in U(V)` whose off-component entries vanish across distinct
   connected components of `G` satisfies
   `receivedPower PT hR \Theta hT \le maxReceivedPower PT G hR hT`,
   and the supremum over all unitary, symmetric, `G`-decoupled scattering matrices equals
   `maxReceivedPower PT G hR hT`, together with the explicit tree specialization `Eq. (3)`.
2. **Equivalence between Pareto efficiency and complexity-constrained power maximization
   (`Section III`, `Lemma 1`, `Proposition 1`)**:
   Proves that for `0 < PT` on a nonempty RIS `V`, Pareto efficiency for `bdRisTradeoffObj PT`
   coincides with maximizing `expectedMaxReceivedPower PT` at a complexity budget
   `C \in [|V|, 2|V| - 1]`, and derives fixed-complexity versions of Lemma 1 (`G.IsAcyclic`)
   and Proposition 1 (`|C(G)| = 2|V| - C`).
3. **Section V remarks and `Fig. 1` (`\label{fig:pareto}`, `N = 64`) / relative-error benchmark
   witnesses**:
   Proves minimum complexity and minimum expected power for single-connected RIS (`Remark 1`),
   complete Pareto-efficiency classification and suboptimality of group-connected RISs (`Remark 3`),
   concrete `N = 64` benchmark evaluations (`\label{fig:pareto}`, which compiles as `Fig. 1` in
   `v2` and `Fig. 2` in `v1`), Laurent relative-error bounds for `M \in \{1, \dots, 10\}`
   (`\label{fig:relative-error}` from `v1`, commented out in the `v2` `.tex` source), and
   non-degenerate joint-hypothesis witnesses for `SupportedOnGraph` and intermediate
   Pareto-efficient BD-RIS topologies.
-/

public section

namespace Papers.arxiv_2305_19773

open Complex Matrix MeasureTheory SimpleGraph
open scoped BigOperators InnerProductSpace

/-! ### General unitary scattering bound and tree specialization -/

section UnitaryScattering

private noncomputable def compSlice {V : Type*} (G : SimpleGraph V) (g : G.ConnectedComponent)
    (z : V → ℂ) (v : V) : ℂ :=
  @ite _ (G.connectedComponentMk v = g) (Classical.propDecidable _) (z v) 0

private lemma compSlice_apply {V : Type*} (G : SimpleGraph V) (g : G.ConnectedComponent)
    (z : V → ℂ) (v : V) [Decidable (G.connectedComponentMk v = g)] :
    compSlice G g z v = if G.connectedComponentMk v = g then z v else 0 := by
  classical
  simp only [compSlice]
  congr 1

private lemma norm_toLp_compSlice {V : Type*} [Fintype V] (G : SimpleGraph V)
    (g : G.ConnectedComponent) (z : V → ℂ) :
    ‖WithLp.toLp 2 (compSlice G g z)‖ = componentNorm G g z := by
  classical
  rw [← sq_eq_sq₀ (norm_nonneg _) (componentNorm_nonneg G g z), componentNorm_sq,
    PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [PiLp.toLp_apply, compSlice_apply]
  split_ifs <;> simp

/-- Any unitary scattering matrix `Θ ∈ U(V)` whose entries between distinct connected components
of `G` vanish satisfies `receivedPower PT hR Θ hT ≤ maxReceivedPower PT G hR hT` for `0 ≤ PT`. -/
theorem receivedPower_le_maxReceivedPower_of_unitary {V : Type*} [Fintype V] [DecidableEq V]
    {PT : ℝ} (hPT : 0 ≤ PT) (G : SimpleGraph V) {Θ : Matrix V V ℂ}
    (hΘ : Θ ∈ Matrix.unitaryGroup V ℂ)
    (hdec : ∀ i j, ¬ G.Reachable i j → Θ i j = 0) (hR hT : V → ℂ) :
    receivedPower PT hR Θ hT ≤ maxReceivedPower PT G hR hT := by
  classical
  rw [receivedPower_def, maxReceivedPower_def]
  have hchan : sisoChannel hR Θ hT =
      ∑ g : G.ConnectedComponent, compSlice G g hR ⬝ᵥ (Θ *ᵥ compSlice G g hT) := by
    rw [sisoChannel_def]
    simp only [dotProduct, Matrix.mulVec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : ∀ g : G.ConnectedComponent,
        compSlice G g hR i * ∑ j : V, Θ i j * compSlice G g hT j =
          if G.connectedComponentMk i = g then hR i * ∑ j : V, Θ i j * hT j else 0 := by
      intro g
      rw [compSlice_apply]
      split_ifs with hig
      · congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [compSlice_apply]
        split_ifs with hjg
        · rfl
        · have hnreach : ¬ G.Reachable i j := by
            intro hr
            exact hjg ((SimpleGraph.ConnectedComponent.sound hr).symm.trans hig)
          simp [hdec i j hnreach]
      · simp
    simp_rw [hrow]
    simp [Finset.sum_ite_eq]
  have hterm : ∀ g : G.ConnectedComponent,
      ‖compSlice G g hR ⬝ᵥ (Θ *ᵥ compSlice G g hT)‖ ≤
        componentNorm G g hR * componentNorm G g hT := by
    intro g
    let x : EuclideanSpace ℂ V := WithLp.toLp 2 (star (compSlice G g hR))
    let y : EuclideanSpace ℂ V := WithLp.toLp 2 (Θ *ᵥ compSlice G g hT)
    have hdot : compSlice G g hR ⬝ᵥ (Θ *ᵥ compSlice G g hT) = ⟪x, y⟫_ℂ := by
      simp [x, y, PiLp.inner_apply, dotProduct, mul_comm]
    have hx : ‖x‖ = componentNorm G g hR := by
      have hx_norm : ‖x‖ = ‖WithLp.toLp 2 (compSlice G g hR)‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [x]
      rw [hx_norm, norm_toLp_compSlice]
    have hy : ‖y‖ = componentNorm G g hT := by
      let U := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Θ, hΘ⟩
      have hUy : U (WithLp.toLp 2 (compSlice G g hT)) = y := by
        simp [U, y, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
      rw [← hUy, LinearIsometryEquiv.norm_map, norm_toLp_compSlice]
    simpa [hdot, hx, hy] using norm_inner_le_norm x y
  have hnorm : ‖sisoChannel hR Θ hT‖ ≤
      ∑ g : G.ConnectedComponent, componentNorm G g hR * componentNorm G g hT := by
    rw [hchan]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ ↦ hterm g)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hPT

/-- Supremum of `receivedPower PT hR Θ hT` over all unitary, complex-symmetric, `G`-decoupled
scattering matrices `Θ` equals `maxReceivedPower PT G hR hT`. -/
theorem iSup_receivedPower_unitary_eq_maxReceivedPower {V : Type*} [Fintype V] [DecidableEq V]
    {PT : ℝ} (hPT : 0 ≤ PT) (G : SimpleGraph V) (hR hT : V → ℂ) :
    (⨆ Θ : {Θ : Matrix V V ℂ //
        Θ ∈ Matrix.unitaryGroup V ℂ ∧ Θ.IsSymm ∧ ∀ i j, ¬ G.Reachable i j → Θ i j = 0},
      receivedPower PT hR Θ.1 hT) = maxReceivedPower PT G hR hT := by
  have hne : Nonempty {Θ : Matrix V V ℂ //
      Θ ∈ Matrix.unitaryGroup V ℂ ∧ Θ.IsSymm ∧ ∀ i j, ¬ G.Reachable i j → Θ i j = 0} :=
    ⟨⟨1, Submonoid.one_mem _, Matrix.isSymm_one, fun i j hnreach ↦
      Matrix.one_apply_ne (fun h ↦ hnreach (h ▸ SimpleGraph.Reachable.refl i))⟩⟩
  have hbdd : BddAbove (Set.range fun Θ : {Θ : Matrix V V ℂ //
      Θ ∈ Matrix.unitaryGroup V ℂ ∧ Θ.IsSymm ∧ ∀ i j, ¬ G.Reachable i j → Θ i j = 0} ↦
      receivedPower PT hR Θ.1 hT) := ⟨maxReceivedPower PT G hR hT, by
    rintro r ⟨Θ, rfl⟩
    exact receivedPower_le_maxReceivedPower_of_unitary hPT G Θ.2.1 Θ.2.2.2 hR hT⟩
  refine le_antisymm
    (ciSup_le fun Θ ↦ receivedPower_le_maxReceivedPower_of_unitary hPT G Θ.2.1 Θ.2.2.2 hR hT)
    (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  obtain ⟨B, hSymm, hSupp, hlt⟩ :=
    exists_scatteringMatrix_near_maxReceivedPower zero_lt_one hPT G hR hT hε
  let Θ : {Θ : Matrix V V ℂ //
      Θ ∈ Matrix.unitaryGroup V ℂ ∧ Θ.IsSymm ∧ ∀ i j, ¬ G.Reachable i j → Θ i j = 0} :=
    ⟨scatteringMatrix 1 B, scatteringMatrix_mem_unitaryGroup 1 hSymm,
      scatteringMatrix_isSymm 1 hSymm,
      fun _ _ hnreach ↦ scatteringMatrix_eq_zero_of_not_reachable hSupp 1 hnreach⟩
  linarith [le_ciSup hbdd Θ]

/-- Equation (3) specialization (`\bar{P}_R^{\mathrm{Tree}}`): for any tree-connected RIS `T`,
`maxReceivedPower PT T hR hT = PT * ‖hR‖^2 * ‖hT‖^2`. -/
theorem maxReceivedPower_of_isTree {V : Type*} [Fintype V] (PT : ℝ) {T : SimpleGraph V}
    (hT : T.IsTree) (hR hTvec : V → ℂ) :
    maxReceivedPower PT T hR hTvec = PT * (∑ v : V, ‖hR v‖ ^ 2) * (∑ v : V, ‖hTvec v‖ ^ 2) :=
  maxReceivedPower_of_connected PT hT.connected hR hTvec

end UnitaryScattering

/-! ### Complexity-constrained optimality equivalence (Lemma 1 & Proposition 1) -/

section ComplexityConstrainedOptimality

/-- **Budgeted-complexity optimality implies acyclicity, exact budget saturation, component count
`2|V| - C`, and Pareto efficiency**: any BD-RIS graph `G` maximizing `expectedMaxReceivedPower PT`
subject to `circuitComplexity G ≤ C` (for `|V| ≤ C ≤ 2|V| - 1` and `0 < PT`) is a forest with
`circuitComplexity G = C` and `2|V| - C` connected components. -/
theorem isAcyclic_and_card_components_of_maxPower_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {PT : ℝ} (hPT : 0 < PT) {G : SimpleGraph V} [Fintype G.edgeSet] {C : ℕ}
    (hNC : Fintype.card V ≤ C) (hCN : C ≤ 2 * Fintype.card V - 1)
    (hGC : circuitComplexity G ≤ C)
    (hmax : ∀ (G' : SimpleGraph V) [Fintype G'.edgeSet],
      circuitComplexity G' ≤ C → expectedMaxReceivedPower PT G' ≤ expectedMaxReceivedPower PT G) :
    G.IsAcyclic ∧ circuitComplexity G = C ∧
      Fintype.card G.ConnectedComponent = 2 * Fintype.card V - C ∧
      Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) G := by
  classical
  let N := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos
  obtain ⟨H, instH, _, hH_cplx, _, hH_exp⟩ :=
    exists_isAcyclic_optimal_of_complexity (V := V) hNC hCN
  have hH_le_G : expectedMaxReceivedPower PT H ≤ expectedMaxReceivedPower PT G :=
    @hmax H instH hH_cplx.le
  have hpareto_le : paretoFrontierPower PT N C ≤ expectedMaxReceivedPower PT G := by
    rwa [hH_exp PT, exactComponentPower_optimalGroupSizes_eq_paretoFrontierUnit hN_pos hNC hCN,
      ← paretoFrontierPower_def] at hH_le_G
  have hG_le_pareto : expectedMaxReceivedPower PT G ≤ paretoFrontierPower PT N C :=
    expectedMaxReceivedPower_le_paretoFrontierPower hPT.le G hGC hCN
  have heq_pareto : expectedMaxReceivedPower PT G = paretoFrontierPower PT N C :=
    le_antisymm hG_le_pareto hpareto_le
  obtain ⟨hG_acyc, hGC_eq, g₀, _, hrest⟩ :=
    (expectedMaxReceivedPower_eq_paretoFrontierPower_iff hPT G hNC hCN hGC).mp heq_pareto
  refine ⟨hG_acyc, hGC_eq, ?_, ?_⟩
  · rw [isAcyclic_card_components_eq_two_mul_sub_circuitComplexity hG_acyc, hGC_eq]
  · exact (isEfficient_bdRisTradeoffObj_iff hPT G).mpr ⟨hG_acyc, g₀, hrest⟩

/-- **Fixed-complexity optimality implies acyclicity, component count `2|V| - C`, and Pareto
efficiency**: any BD-RIS graph `G` of exact circuit complexity `C ∈ [|V|, 2|V| - 1]` maximizing
`expectedMaxReceivedPower PT` among graphs of circuit complexity `C` is acyclic with
`2|V| - C` connected components and is Pareto-efficient. -/
theorem isAcyclic_and_card_components_of_maxPower_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {PT : ℝ} (hPT : 0 < PT) {G : SimpleGraph V} [Fintype G.edgeSet] {C : ℕ}
    (hNC : Fintype.card V ≤ C) (hCN : C ≤ 2 * Fintype.card V - 1)
    (hGC : circuitComplexity G = C)
    (hmax : ∀ (G' : SimpleGraph V) [Fintype G'.edgeSet],
      circuitComplexity G' = C → expectedMaxReceivedPower PT G' ≤ expectedMaxReceivedPower PT G) :
    G.IsAcyclic ∧ Fintype.card G.ConnectedComponent = 2 * Fintype.card V - C ∧
      Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) G := by
  classical
  let N := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos
  obtain ⟨H, instH, _, hH_cplx, _, hH_exp⟩ :=
    exists_isAcyclic_optimal_of_complexity (V := V) hNC hCN
  have hH_le_G : expectedMaxReceivedPower PT H ≤ expectedMaxReceivedPower PT G :=
    @hmax H instH hH_cplx
  have hpareto_le : paretoFrontierPower PT N C ≤ expectedMaxReceivedPower PT G := by
    rwa [hH_exp PT, exactComponentPower_optimalGroupSizes_eq_paretoFrontierUnit hN_pos hNC hCN,
      ← paretoFrontierPower_def] at hH_le_G
  have hG_le_pareto : expectedMaxReceivedPower PT G ≤ paretoFrontierPower PT N C :=
    expectedMaxReceivedPower_le_paretoFrontierPower hPT.le G hGC.le hCN
  have heq_pareto : expectedMaxReceivedPower PT G = paretoFrontierPower PT N C :=
    le_antisymm hG_le_pareto hpareto_le
  obtain ⟨hG_acyc, _, g₀, _, hrest⟩ :=
    (expectedMaxReceivedPower_eq_paretoFrontierPower_iff hPT G hNC hCN hGC.le).mp heq_pareto
  refine ⟨hG_acyc, ?_, ?_⟩
  · rw [isAcyclic_card_components_eq_two_mul_sub_circuitComplexity hG_acyc, hGC]
  · exact (isEfficient_bdRisTradeoffObj_iff hPT G).mpr ⟨hG_acyc, g₀, hrest⟩

/-- Complete equivalence between Pareto efficiency for `bdRisTradeoffObj PT` and complexity-bounded
expected-power optimality with `|V| ≤ circuitComplexity G ≤ 2|V| - 1`. -/
theorem isEfficient_iff_maxPower_le_complexity {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {PT : ℝ} (hPT : 0 < PT) (G : SimpleGraph V) [Fintype G.edgeSet] :
    Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) G ↔
      Fintype.card V ≤ circuitComplexity G ∧ circuitComplexity G ≤ 2 * Fintype.card V - 1 ∧
      ∀ (G' : SimpleGraph V) [Fintype G'.edgeSet],
        circuitComplexity G' ≤ circuitComplexity G →
          expectedMaxReceivedPower PT G' ≤ expectedMaxReceivedPower PT G := by
  classical
  let N := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos
  constructor
  · intro heff
    obtain ⟨hG_acyc, g₀, hrest⟩ := (isEfficient_bdRisTradeoffObj_iff hPT G).mp heff
    have hbounds := isAcyclic_circuitComplexity_bounds hG_acyc
    refine ⟨hbounds.1, hbounds.2, fun G' _ hC' ↦ ?_⟩
    have hcomp_card : Fintype.card G.ConnectedComponent = 2 * N - circuitComplexity G :=
      isAcyclic_card_components_eq_two_mul_sub_circuitComplexity hG_acyc
    have hsum_rest : ∑ g ∈ Finset.univ.erase g₀, (componentFinset G g).card =
        Fintype.card G.ConnectedComponent - 1 := by
      rw [Finset.sum_congr rfl fun g hg ↦ hrest g (Finset.ne_of_mem_erase hg),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ,
        smul_eq_mul, mul_one]
    have hg₀ : (componentFinset G g₀).card = circuitComplexity G - N + 1 := by
      have htot := sum_card_componentFinset G
      rw [← Finset.add_sum_erase Finset.univ (fun g ↦ (componentFinset G g).card)
        (Finset.mem_univ g₀), hsum_rest, hcomp_card] at htot
      change (componentFinset G g₀).card + (2 * N - circuitComplexity G - 1) = N at htot
      omega
    have heq_G : expectedMaxReceivedPower PT G = paretoFrontierPower PT N (circuitComplexity G) :=
      (expectedMaxReceivedPower_eq_paretoFrontierPower_iff hPT G hbounds.1 hbounds.2 le_rfl).mpr
        ⟨hG_acyc, rfl, g₀, hg₀, hrest⟩
    rw [heq_G]
    exact expectedMaxReceivedPower_le_paretoFrontierPower hPT.le G' hC' hbounds.2
  · rintro ⟨hNC, hCN, hmax⟩
    exact (isAcyclic_and_card_components_of_maxPower_le hPT hNC hCN le_rfl hmax).2.2.2

end ComplexityConstrainedOptimality

/-! ### Section V remarks: single-connected minimality and group-connected suboptimality -/

section RemarksAndBenchmarks

/-- Remark 1: the single-connected RIS `⊥` has minimum circuit complexity among all BD-RIS
architectures on `V`. -/
theorem circuitComplexity_bot_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype (⊥ : SimpleGraph V).edgeSet] [Fintype G.edgeSet] :
    circuitComplexity (⊥ : SimpleGraph V) ≤ circuitComplexity G := by
  rw [circuitComplexity_bot, circuitComplexity_def]
  exact Nat.le_add_right _ _

/-- Remark 1: for `0 ≤ PT`, the single-connected RIS `⊥` achieves the minimum expected received
signal power among all BD-RIS architectures on `V`. -/
theorem expectedMaxReceivedPower_bot_le {V : Type*} [Fintype V] [DecidableEq V] {PT : ℝ}
    (hPT : 0 ≤ PT) (G : SimpleGraph V) :
    expectedMaxReceivedPower PT (⊥ : SimpleGraph V) ≤ expectedMaxReceivedPower PT G :=
  expectedMaxReceivedPower_mono hPT bot_le

/-- Remark 3 (`N = 2 * G` case): for `2 ≤ G` and `0 < PT`, the group-connected RIS of group size `2`
is suboptimal and not Pareto-efficient. -/
theorem not_isEfficient_groupConnectedGraph_of_two_mul {PT : ℝ} (hPT : 0 < PT) {G : ℕ}
    (hG : 2 ≤ G) :
    ¬ Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) (groupConnectedGraph (2 * G) G)
      := by
  rw [groupConnectedGraph_eq_forestConnectedGraph_two G]
  exact not_isEfficient_forestConnectedGraph hPT (by omega) (by omega) ⟨2, mul_comm 2 G⟩

private lemma groupConnectedGraph_self_eq_bot {G : ℕ} (hG : 1 ≤ G) :
    groupConnectedGraph G G = (⊥ : SimpleGraph (Fin G)) := by
  ext u v
  have hdiv : G / G = 1 := Nat.div_self hG
  rw [groupConnectedGraph_adj, hdiv, Nat.div_one, Nat.div_one]
  simp [Fin.ext_iff]

private lemma isTree_groupConnectedGraph_two_one :
    (groupConnectedGraph 2 1).IsTree := by
  have htop : groupConnectedGraph 2 1 = (⊤ : SimpleGraph (Fin 2)) := by
    ext u v
    rw [groupConnectedGraph_adj]
    have hu : u.val / (2 / 1) = 0 := by omega
    have hv : v.val / (2 / 1) = 0 := by omega
    simp [hu, hv]
  rw [htop]
  refine ⟨SimpleGraph.connected_top, fun u c hc ↦ ?_⟩
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hlen_tail : c.support.tail.length = c.length := by
    simp [SimpleGraph.Walk.length_support]
  have hcard : c.support.tail.length ≤ Fintype.card (Fin 2) := hnodup.length_le_card
  rw [hlen_tail, Fintype.card_fin] at hcard
  omega

/-- Complete Pareto-efficiency classification for group-connected BD-RISs (`1 ≤ G ≤ N` with
`G ∣ N` and `0 < PT`): `groupConnectedGraph N G` is Pareto-efficient if and only if `G = N`
(single-connected RIS `⊥`) or `(G = 1 ∧ N = 2)` (the `2`-element tree `K_2`). -/
theorem isEfficient_groupConnectedGraph_iff {PT : ℝ} (hPT : 0 < PT) {N G : ℕ}
    (hG : 1 ≤ G) (hGN : G ≤ N) (hdvd : G ∣ N) :
    Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) (groupConnectedGraph N G) ↔
      G = N ∨ (G = 1 ∧ N = 2) := by
  constructor
  · intro heff
    obtain ⟨m, rfl⟩ := hdvd
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have h0 : m = 0 := by omega
      subst h0
      simp only [mul_zero] at hGN
      omega
    rcases eq_or_lt_of_le hm_pos with rfl | hm2
    · exact Or.inl (mul_one G).symm
    · have hm2' : 2 ≤ m := hm2
      rcases eq_or_lt_of_le hm2' with rfl | hm3
      · rcases eq_or_lt_of_le hG with rfl | hG2
        · exact Or.inr ⟨rfl, rfl⟩
        · exfalso
          rw [mul_comm G 2] at heff
          exact not_isEfficient_groupConnectedGraph_of_two_mul hPT hG2 heff
      · exfalso
        have h2GN : 2 * G < G * m := by nlinarith
        exact not_isEfficient_groupConnectedGraph PT hG h2GN ⟨m, rfl⟩ heff
  · rintro (rfl | ⟨rfl, rfl⟩)
    · have : Nonempty (Fin G) := Fin.pos_iff_nonempty.mp hG
      rw [groupConnectedGraph_self_eq_bot hG]
      exact isEfficient_bot hPT
    · exact isEfficient_of_isTree hPT isTree_groupConnectedGraph_two_one

/-- Remark 3 (complete suboptimality classification): for every `1 ≤ G < N` with `G ∣ N` and
`0 < PT` (excluding the `2`-element tree `G = 1, N = 2`), `groupConnectedGraph N G` is never
Pareto-efficient. -/
theorem not_isEfficient_groupConnectedGraph_of_dvd {PT : ℝ} (hPT : 0 < PT) {N G : ℕ}
    (hG : 1 ≤ G) (hGN : G < N) (hdvd : G ∣ N) (hne : ¬ (G = 1 ∧ N = 2)) :
    ¬ Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) (groupConnectedGraph N G) := by
  rw [isEfficient_groupConnectedGraph_iff hPT hG hGN.le hdvd]
  omega

end RemarksAndBenchmarks

/-! ### Non-degenerate joint-hypothesis witnesses and `v2` Fig. 1 (`N = 64`) / relative-error
checks -/

section NonDegenerateWitnesses

/-- Concrete non-zero, non-diagonal real symmetric susceptance matrix on `Fin 4` supported on
`forestConnectedGraph 4 2` (neither `⊥` nor `⊤`), yielding a unitary symmetric component-decoupled
scattering matrix at `Z₀ = 50`. -/
theorem witness_supportedOnGraph_nonTrivial :
    ∃ (G : SimpleGraph (Fin 4)) (B : Matrix (Fin 4) (Fin 4) ℝ),
      G ≠ ⊥ ∧ G ≠ ⊤ ∧ B ≠ 0 ∧ B 0 1 ≠ 0 ∧
      B.IsSymm ∧ SupportedOnGraph G B ∧
      scatteringMatrix (50 : ℝ) B ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
      (scatteringMatrix (50 : ℝ) B).IsSymm ∧
      scatteringMatrix (50 : ℝ) B 0 2 = 0 := by
  let G : SimpleGraph (Fin 4) := forestConnectedGraph 4 2
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, -2], ![0, 0, -2, 0]]
  have hG_ne_bot : G ≠ ⊥ := by
    intro h
    have hadj : G.Adj 0 1 := by
      dsimp [G]
      rw [forestConnectedGraph_adj]
      decide
    rw [h] at hadj
    exact hadj
  have hG_ne_top : G ≠ ⊤ := by
    intro h
    have hadj : (⊤ : SimpleGraph (Fin 4)).Adj 0 2 := by decide
    rw [← h] at hadj
    dsimp [G] at hadj
    rw [forestConnectedGraph_adj] at hadj
    exact absurd hadj (by decide)
  have hB_01 : B 0 1 ≠ 0 := by simp [B]
  have hB_ne_zero : B ≠ 0 := fun h ↦ hB_01 (by simp [h])
  have hSymm : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hSupp : SupportedOnGraph G B := by
    intro i j hij hnadj
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first
      | exact False.elim (hij rfl)
      | exact False.elim (hnadj (by dsimp [G]; rw [forestConnectedGraph_adj]; decide))
      | (simp only [B, Matrix.of_apply]; norm_num)
  have hnreach : ¬ G.Reachable 0 2 := by
    rw [@forestConnectedGraph_reachable_iff 4 2 (by omega) (by omega) ⟨2, rfl⟩ 0 2]
    decide
  exact ⟨G, B, hG_ne_bot, hG_ne_top, hB_ne_zero, hB_01, hSymm, hSupp,
    scatteringMatrix_mem_unitaryGroup 50 hSymm, scatteringMatrix_isSymm 50 hSymm,
    scatteringMatrix_eq_zero_of_not_reachable hSupp 50 hnreach⟩

/-- Non-degenerate intermediate Pareto-optimal BD-RIS architecture on `N = 4` elements with
complexity `C = 5` (`4 < 5 < 7`), strictly between single-connected (`C = 4`) and tree-connected
(`C = 7`) architectures. -/
theorem witness_intermediate_paretoOptimal_bdRis :
    ∃ (H : SimpleGraph (Fin 4)) (_ : Fintype H.edgeSet),
      H.IsAcyclic ∧
      circuitComplexity H = 5 ∧
      Fintype.card H.ConnectedComponent = 3 ∧
      Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj (1 : ℝ)) H ∧
      ![(5 : ℝ), -paretoFrontierPower 1 4 5] ∈
        Multiobjective.paretoFront Set.univ (bdRisTradeoffObj (V := Fin 4) 1) ∧
      (∫ h : (Fin 4 → ℂ) × (Fin 4 → ℂ),
          (⨆ B : {B : Matrix (Fin 4) (Fin 4) ℝ // B.IsSymm ∧ SupportedOnGraph H B},
            receivedPower 1 h.1 (scatteringMatrix 50 B.1) h.2)
        ∂(rayleighChannelMeasure (Fin 4))) = paretoFrontierPower 1 4 5 ∧
      paretoFrontierPower 1 4 4 < paretoFrontierPower 1 4 5 ∧
      paretoFrontierPower 1 4 5 < paretoFrontierPower 1 4 7 := by
  classical
  have hNC : Fintype.card (Fin 4) ≤ 5 := by simp
  have hCN : 5 ≤ 2 * Fintype.card (Fin 4) - 1 := by simp
  obtain ⟨H, instH, hAcyc, hCplx, hEff, hInt⟩ :=
    exists_optimal_bdRis_achieving_paretoFrontierPower (V := Fin 4) (Z₀ := 50) (PT := 1)
      (by norm_num) zero_lt_one hNC hCN
  have hComp : Fintype.card H.ConnectedComponent = 3 := by
    rw [isAcyclic_card_components_eq_two_mul_sub_circuitComplexity hAcyc, hCplx, Fintype.card_fin]
  have hFront : ![(5 : ℝ), -paretoFrontierPower 1 4 5] ∈
      Multiobjective.paretoFront Set.univ (bdRisTradeoffObj (V := Fin 4) 1) := by
    rw [mem_paretoFront_bdRisTradeoffObj_iff (V := Fin 4) zero_lt_one]
    exact ⟨5, by simp, by simp, by simp⟩
  have hlt1 : paretoFrontierPower 1 4 4 < paretoFrontierPower 1 4 5 :=
    paretoFrontierPower_strictMonoOn zero_lt_one (by omega : 1 ≤ 4)
      ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  have hlt2 : paretoFrontierPower 1 4 5 < paretoFrontierPower 1 4 7 :=
    paretoFrontierPower_strictMonoOn zero_lt_one (by omega : 1 ≤ 4)
      ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)
  exact ⟨H, instH, hAcyc, hCplx, hComp, hEff, hFront, by simpa using hInt, hlt1, hlt2⟩

/-- Relative-error bound verification (corresponding to `\label{fig:relative-error}`, `Fig. 1` in
`v1`, which is commented out in the `v2` `.tex` source): for every `M ∈ Finset.Icc 1 10`, the
relative error `relErrorGammaRatio M` is strictly positive, strictly less than `0.006`, and
strictly decreases from `M = 1` to `M = 10`. -/
theorem witness_fig1_relativeError_ten :
    (∀ M ∈ Finset.Icc 1 10, 0 < relErrorGammaRatio M ∧ relErrorGammaRatio M < 0.006) ∧
      relErrorGammaRatio 10 < relErrorGammaRatio 1 := by
  refine ⟨fun M hM ↦ ?_, ?_⟩
  · have hM1 : 1 ≤ M := (Finset.mem_Icc.mp hM).1
    exact ⟨relErrorGammaRatio_pos hM1, relErrorGammaRatio_lt hM1⟩
  · have hstep : ∀ k : ℕ, relErrorGammaRatio (1 + (k + 1)) < relErrorGammaRatio (1 + k) :=
      fun k ↦ relErrorGammaRatio_strictAnti (by omega : 1 ≤ 1 + k)
    calc
      relErrorGammaRatio 10 = relErrorGammaRatio (1 + 9) := rfl
      _ < relErrorGammaRatio (1 + 8) := hstep 8
      _ < relErrorGammaRatio (1 + 7) := hstep 7
      _ < relErrorGammaRatio (1 + 6) := hstep 6
      _ < relErrorGammaRatio (1 + 5) := hstep 5
      _ < relErrorGammaRatio (1 + 4) := hstep 4
      _ < relErrorGammaRatio (1 + 3) := hstep 3
      _ < relErrorGammaRatio (1 + 2) := hstep 2
      _ < relErrorGammaRatio (1 + 1) := hstep 1
      _ < relErrorGammaRatio (1 + 0) := hstep 0
      _ = relErrorGammaRatio 1 := rfl

/-- Pareto frontier (`N = 64`, `\label{fig:pareto}`, which compiles as `Fig. 1` in `v2` and
`Fig. 2` in `v1`) benchmark verification:
- Single-connected (`C = 64`) and tree-connected (`C = 127`, power `4096`) lie on the Pareto front;
- Forest-connected RISs with group sizes `2, 4, 8, 16` (`G = 32, 16, 8, 4`, complexities
  `96, 112, 120, 124`) achieve strictly less power than the Pareto frontier and are not efficient;
- Group-connected RISs with group sizes `4, 8, 16` (`G = 16, 8, 4`, complexities `160, 288, 544`)
  match the corresponding forest-connected expected power at strictly higher complexity and are not
  efficient, while group size `2` (`G = 32`) coincides with `forestConnectedGraph 64 32`;
- Fully-connected RIS (`C = 2080`, power `4096`) matches tree-connected expected power with strictly
  higher complexity and is not efficient. -/
theorem witness_fig2_n64_benchmarks :
    circuitComplexity (⊥ : SimpleGraph (Fin 64)) = 64 ∧
      Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj (1 : ℝ)) (⊥ : SimpleGraph (Fin 64)) ∧
      (∀ G ∈ ({32, 16, 8, 4} : Finset ℕ), ∀ [Fintype (forestConnectedGraph 64 G).edgeSet],
        circuitComplexity (forestConnectedGraph 64 G) = 128 - G ∧
        expectedMaxReceivedPower 1 (forestConnectedGraph 64 G) <
          paretoFrontierPower 1 64 (128 - G) ∧
        ¬ Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj (1 : ℝ))
          (forestConnectedGraph 64 G)) ∧
      (∀ G ∈ ({16, 8, 4} : Finset ℕ), ∀ [Fintype (groupConnectedGraph 64 G).edgeSet],
        circuitComplexity (groupConnectedGraph 64 G) = 64 * (64 / G + 1) / 2 ∧
        128 - G < circuitComplexity (groupConnectedGraph 64 G) ∧
        expectedMaxReceivedPower 1 (groupConnectedGraph 64 G) =
          expectedMaxReceivedPower 1 (forestConnectedGraph 64 G) ∧
        ¬ Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj (1 : ℝ))
          (groupConnectedGraph 64 G)) ∧
      groupConnectedGraph 64 32 = forestConnectedGraph 64 32 ∧
      (∀ [Fintype (forestConnectedGraph 64 1).edgeSet],
        circuitComplexity (forestConnectedGraph 64 1) = 127 ∧
        expectedMaxReceivedPower 1 (forestConnectedGraph 64 1) = 4096 ∧
        Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj (1 : ℝ))
          (forestConnectedGraph 64 1)) ∧
      circuitComplexity (⊤ : SimpleGraph (Fin 64)) = 2080 ∧
      expectedMaxReceivedPower 1 (⊤ : SimpleGraph (Fin 64)) = 4096 ∧
      ¬ Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj (1 : ℝ))
        (⊤ : SimpleGraph (Fin 64)) := by
  classical
  refine ⟨by simp, isEfficient_bot zero_lt_one, ?_, ?_,
    groupConnectedGraph_eq_forestConnectedGraph_two 32, ?_, by simp, ?_,
    not_isEfficient_top 1 (by simp)⟩
  · intro G hG _
    have hG_props : 1 < G ∧ G < 64 ∧ G ∣ 64 := by
      fin_cases hG <;> decide
    rcases hG_props with ⟨hG1, hG64, hdvd⟩
    refine ⟨?_, ?_, not_isEfficient_forestConnectedGraph zero_lt_one hG1 hG64 hdvd⟩
    · rw [circuitComplexity_forestConnectedGraph (by omega) (by omega) hdvd]
    · simpa using forestConnectedGraph_suboptimal_power zero_lt_one hG1 hG64 hdvd
  · intro G hG _
    have hG_props : 1 ≤ G ∧ 2 * G < 64 ∧ G ∣ 64 := by
      fin_cases hG <;> decide
    rcases hG_props with ⟨hG1, h2G64, hdvd⟩
    refine ⟨circuitComplexity_groupConnectedGraph hG1 (by omega) hdvd, ?_,
      expectedMaxReceivedPower_of_reachable_eq 1
        (forestConnectedGraph_reachable_eq_groupConnectedGraph hG1 (by omega) hdvd).symm,
      not_isEfficient_groupConnectedGraph 1 hG1 h2G64 hdvd⟩
    rw [circuitComplexity_groupConnectedGraph hG1 (by omega) hdvd]
    fin_cases hG <;> decide
  · intro _
    have hdvd : (1 : ℕ) ∣ 64 := ⟨64, rfl⟩
    have hC : circuitComplexity (forestConnectedGraph 64 1) = 127 := by
      rw [circuitComplexity_forestConnectedGraph le_rfl (by omega) hdvd]
    have hP : expectedMaxReceivedPower 1 (forestConnectedGraph 64 1) = 4096 := by
      rw [expectedMaxReceivedPower_forestConnectedGraph 1 le_rfl (by omega) hdvd]
      norm_num
    have hE : Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj (1 : ℝ))
        (forestConnectedGraph 64 1) := by
      rw [isEfficient_bdRisTradeoffObj_iff zero_lt_one]
      refine ⟨forestConnectedGraph_isAcyclic le_rfl (by omega) hdvd,
        (forestConnectedGraph 64 1).connectedComponentMk 0, fun g hg ↦ ?_⟩
      exfalso
      apply hg
      obtain ⟨v, rfl⟩ := g.exists_rep
      exact ConnectedComponent.sound
        ((forestConnectedGraph_reachable_iff le_rfl (by omega) hdvd v 0).mpr (by simp))
    exact ⟨hC, hP, hE⟩
  · rw [expectedMaxReceivedPower_top_eq_paretoFrontierPower, Fintype.card_fin,
      paretoFrontierPower_two_mul_sub_one 1 (by omega)]
    norm_num

end NonDegenerateWitnesses

end Papers.arxiv_2305_19773

end
