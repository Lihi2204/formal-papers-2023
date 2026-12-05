module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, Jing Yuan, Twumasi
   Mensah-Boateng, "Achieving Long-term Fairness in Submodular Maximization through
   Randomization", arXiv:2304.04700, https://arxiv.org/abs/2304.04700. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2304_04700.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of Problem P.0 (Section 2 of `arXiv:2304.04700`)

This module formalizes the unnumbered Lemma in Section 2 (`main.tex:137-144`): Problem **P.0**
is NP-hard, proved by reducing from cardinality-constrained monotone submodular maximization
(Section 2 Definition, `main.tex:141-142`) via a single unconstrained group `V_1 = V` with
`\alpha_1 = 0` and `\beta_1 = |V|`.

We formalize both:
1. The exact abstract equivalence between any cardinality-constrained monotone submodular
   maximization instance and its single-group **P.0** instance (`main.tex:144`).
2. Formal `Cslib.Complexity.NPHard` theorems for the encoded decision versions of cardinality-
   constrained monotone submodular maximization (`coverageCCMSM_npHard`) and Problem **P.0**
   (`p0_npHard`), proved by reducing `Cslib.Complexity.VertexCover` to coverage-based CCMSM and
   composing with the paper's single-group reduction to **P.0**.

## Main results

- `isOptimalP0_diracDist_of_isOptimalCCMSM`: every optimal CCMSM set is a deterministic optimal
  solution of the corresponding single-group **P.0** instance.
- `isOptimalCCMSM_of_isOptimalP0_pos`: every set in the support of an optimal **P.0** distribution
  for the single-group instance is optimal for CCMSM, and both problems share the same optimum.
- `coverageCCMSM_npHard`, `p0_npHard`: formal `Cslib.Complexity.NPHard` for CCMSM and **P.0**.
-/

public section

namespace Papers.arxiv_2304_04700

open scoped BigOperators
open Cslib.Algorithms.Lean.Submodular
open Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

/-! ## Abstract Equivalence Between CCMSM and Single-Group P.0 -/

section AbstractReduction

/-- The single-group family `V_1 = V` used in the Section 2 reduction (`main.tex:144`). -/
def ccmsmGroups (V : Type*) [Fintype V] : Unit → Finset V :=
  fun _ ↦ Finset.univ

/-- The trivial lower threshold `\alpha_1 = 0` (`main.tex:144`). -/
def ccmsmAlpha : Unit → ℝ :=
  fun _ ↦ 0

/-- The trivial upper threshold `\beta_1 = |V|` (`main.tex:144`). -/
def ccmsmBeta (V : Type*) [Fintype V] : Unit → ℝ :=
  fun _ ↦ (Fintype.card V : ℝ)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every cardinality-feasible set `S` induces a deterministic feasible distribution `diracDist S`
for the single-group **P.0** instance. -/
theorem diracDist_isFeasibleP0_ccmsm {b : ℕ} {S : Finset V} (hS : S.card ≤ b) :
    IsFeasibleP0 (ccmsmGroups V) ccmsmAlpha (ccmsmBeta V) b (diracDist S) := by
  have hmem : S ∈ feasibleSets V b := mem_feasibleSets.mpr hS
  refine ⟨fun T _ ↦ diracDist_nonneg S T, fun T _ ↦ diracDist_le_one S T, fun T hT ↦ ?_, ?_,
    fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact diracDist_of_ne fun hEq ↦ hT (hEq ▸ hmem)
  · rw [sum_diracDist_feasibleSets hS]
  · rw [expectedGroupCount_diracDist hS]
    exact Nat.cast_nonneg _
  · rw [expectedGroupCount_diracDist hS]
    simpa [ccmsmGroups, ccmsmBeta] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ S)

/-- Every feasible distribution of the single-group **P.0** instance has expected utility at most
the optimal CCMSM value `f S*`. -/
theorem p0Objective_le_of_isOptimalCCMSM {f : Finset V → ℝ} {b : ℕ} {S : Finset V}
    (hf0 : ∀ T, 0 ≤ f T) (hopt : IsOptimalCCMSM f b S) {x : Finset V → ℝ}
    (hx : IsFeasibleP0 (ccmsmGroups V) ccmsmAlpha (ccmsmBeta V) b x) :
    p0Objective f b x ≤ f S := by
  have hfS : 0 ≤ f S := hf0 S
  calc p0Objective f b x
      = ∑ T ∈ feasibleSets V b, x T * f T := p0Objective_eq_sum f b x
    _ ≤ ∑ T ∈ feasibleSets V b, x T * f S := by
      refine Finset.sum_le_sum fun T hT ↦ ?_
      exact mul_le_mul_of_nonneg_left (hopt.ge_of_card_le T (mem_feasibleSets.mp hT))
        (hx.nonneg T hT)
    _ = (∑ T ∈ feasibleSets V b, x T) * f S := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * f S := mul_le_mul_of_nonneg_right hx.sum_le_one hfS
    _ = f S := one_mul _

/-- Every optimal solution `S` of CCMSM gives a deterministic optimal solution `diracDist S`
of the single-group **P.0** instance (`main.tex:144`). -/
theorem isOptimalP0_diracDist_of_isOptimalCCMSM {f : Finset V → ℝ} {b : ℕ} {S : Finset V}
    (hf0 : ∀ T, 0 ≤ f T) (hopt : IsOptimalCCMSM f b S) :
    IsOptimalP0 f (ccmsmGroups V) ccmsmAlpha (ccmsmBeta V) b (diracDist S) := by
  refine ⟨diracDist_isFeasibleP0_ccmsm hopt.card_le, fun x' hx' ↦ ?_⟩
  rw [p0Objective_diracDist hopt.card_le]
  exact p0Objective_le_of_isOptimalCCMSM hf0 hopt hx'

/-- Every optimal distribution `x*` of the single-group **P.0** instance attains the CCMSM
optimum `f S*`, and every set `T` assigned positive probability by `x*` is optimal for CCMSM
(`main.tex:144`). -/
theorem isOptimalCCMSM_of_isOptimalP0_pos {f : Finset V → ℝ} {b : ℕ} {S : Finset V}
    {x : Finset V → ℝ} (hf0 : ∀ T, 0 ≤ f T) (hoptS : IsOptimalCCMSM f b S)
    (hoptX : IsOptimalP0 f (ccmsmGroups V) ccmsmAlpha (ccmsmBeta V) b x) :
    p0Objective f b x = f S ∧
      ∀ T ∈ feasibleSets V b, 0 < x T → IsOptimalCCMSM f b T := by
  have hval : p0Objective f b x = f S := by
    apply le_antisymm
    · exact p0Objective_le_of_isOptimalCCMSM hf0 hoptS hoptX.feasible
    · have hle := hoptX.ge_of_feasible (diracDist S)
        (diracDist_isFeasibleP0_ccmsm hoptS.card_le)
      rwa [p0Objective_diracDist hoptS.card_le] at hle
  refine ⟨hval, fun T hT hxT ↦ ?_⟩
  refine ⟨mem_feasibleSets.mp hT, fun U hU ↦ ?_⟩
  have hfT_eq : f T = f S := by
    by_contra hne
    have hlt : f T < f S := lt_of_le_of_ne (hoptS.ge_of_card_le T (mem_feasibleSets.mp hT)) hne
    have hsum_lt : p0Objective f b x < (∑ W ∈ feasibleSets V b, x W) * f S := by
      rw [p0Objective_eq_sum, Finset.sum_mul]
      refine Finset.sum_lt_sum (fun W hW ↦ ?_) ⟨T, hT, ?_⟩
      · exact mul_le_mul_of_nonneg_left (hoptS.ge_of_card_le W (mem_feasibleSets.mp hW))
          (hoptX.feasible.nonneg W hW)
      · exact mul_lt_mul_of_pos_left hlt hxT
    have hbound : (∑ W ∈ feasibleSets V b, x W) * f S ≤ f S := by
      simpa using mul_le_mul_of_nonneg_right hoptX.feasible.sum_le_one (hf0 S)
    linarith
  rw [hfT_eq]
  exact hoptS.ge_of_card_le U hU

/-- Threshold equivalence: the single-group **P.0** instance achieves expected utility at least
`τ` iff some cardinality-feasible set achieves utility at least `τ`. -/
theorem exists_feasibleP0_ge_iff_ccmsm {f : Finset V → ℝ} {b : ℕ} {τ : ℝ}
    (hf0 : ∀ T, 0 ≤ f T) :
    (∃ x, IsFeasibleP0 (ccmsmGroups V) ccmsmAlpha (ccmsmBeta V) b x ∧ τ ≤ p0Objective f b x) ↔
      ∃ S : Finset V, S.card ≤ b ∧ τ ≤ f S := by
  constructor
  · rintro ⟨x, hx, hτ⟩
    obtain ⟨S, hopt⟩ := exists_optimal_ccmsm f b
    exact ⟨S, hopt.card_le, hτ.trans (p0Objective_le_of_isOptimalCCMSM hf0 hopt hx)⟩
  · rintro ⟨S, hS, hτ⟩
    refine ⟨diracDist S, diracDist_isFeasibleP0_ccmsm hS, ?_⟩
    rwa [p0Objective_diracDist hS]

end AbstractReduction

/-! ## Formal `Cslib.Complexity.NPHard` Proof via `VertexCover` -/

section FormalNPHardness

/-- An encoded coverage instance of cardinality-constrained monotone submodular maximization:
`((sets, b), target)`, where item `i < sets.length` covers the pairs in `sets[i]`. -/
abbrev CoverageCCMSMInstance : Type :=
  (List (List (ℕ × ℕ)) × ℕ) × ℕ

/-- Binary encoding of `CoverageCCMSMInstance` via `CslibFrontier`'s standard encodings. -/
abbrev encCoverageCCMSM : CoverageCCMSMInstance ↪ List Bool :=
  encPair (encPair (encList (encList (encPair encNat encNat))) encNat) encNat

/-- An encoded coverage instance of Problem **P.0**:
`(((sets, groups), (alpha, beta)), (b, target))`. -/
abbrev CoverageP0Instance : Type :=
  ((List (List (ℕ × ℕ)) × List (List ℕ)) × (List ℕ × List ℕ)) × (ℕ × ℕ)

/-- Binary encoding of `CoverageP0Instance` via `CslibFrontier`'s standard encodings. -/
abbrev encCoverageP0 : CoverageP0Instance ↪ List Bool :=
  encPair
    (encPair
      (encPair (encList (encList (encPair encNat encNat))) (encList (encList encNat)))
      (encPair (encList encNat) (encList encNat)))
    (encPair encNat encNat)

/-- The unit-weight coverage set function induced by `sets`, defined via
`Cslib.Algorithms.Lean.Submodular.weightedCoverage`. -/
def coverageUtility (sets : List (List (ℕ × ℕ))) : Finset (Fin sets.length) → ℝ :=
  weightedCoverage (fun i : Fin sets.length ↦ (sets[i]).toFinset) (fun _ ↦ (1 : ℝ))

theorem isSubmodular_coverageUtility (sets : List (List (ℕ × ℕ))) :
    IsSubmodular (coverageUtility sets) :=
  isSubmodular_weightedCoverage _ fun _ ↦ zero_le_one

theorem monotone_coverageUtility (sets : List (List (ℕ × ℕ))) :
    Monotone (coverageUtility sets) :=
  monotone_weightedCoverage _ fun _ ↦ zero_le_one

theorem coverageUtility_nonneg (sets : List (List (ℕ × ℕ))) (S : Finset (Fin sets.length)) :
    0 ≤ coverageUtility sets S := by
  have h0 : 0 ≤ coverageUtility sets ∅ := by
    simp [coverageUtility, weightedCoverage]
  exact nonneg_of_empty_nonneg_of_monotone h0 (monotone_coverageUtility sets) S

theorem coverageUtility_eq_card (sets : List (List (ℕ × ℕ))) (S : Finset (Fin sets.length)) :
    coverageUtility sets S = ((S.biUnion fun i ↦ (sets[i]).toFinset).card : ℝ) := by
  simp [coverageUtility, weightedCoverage]

/-- The decision problem for coverage-based cardinality-constrained monotone submodular
maximization (`main.tex:141-142`). -/
def CoverageCCMSM : Set CoverageCCMSMInstance :=
  {inst | ∃ S : Finset (Fin inst.1.1.length),
    S.card ≤ inst.1.2 ∧ (inst.2 : ℝ) ≤ coverageUtility inst.1.1 S}

/-- Parsed group family `V_t \subseteq \mathrm{Fin}\,|V|` of a `CoverageP0Instance`. -/
def parsedGroups (inst : CoverageP0Instance) :
    Fin inst.1.1.2.length → Finset (Fin inst.1.1.1.length) :=
  fun t ↦ Finset.univ.filter fun i ↦ i.val ∈ inst.1.1.2[t]

/-- Parsed lower bounds `\alpha_t \in \mathbb{R}_{\ge 0}` of a `CoverageP0Instance`. -/
def parsedAlpha (inst : CoverageP0Instance) : Fin inst.1.1.2.length → ℝ :=
  fun t ↦ (inst.1.2.1.getD t.val 0 : ℝ)

/-- Parsed upper bounds `\beta_t \in \mathbb{R}_{\ge 0}` of a `CoverageP0Instance`. -/
def parsedBeta (inst : CoverageP0Instance) : Fin inst.1.1.2.length → ℝ :=
  fun t ↦ (inst.1.2.2.getD t.val 0 : ℝ)

/-- The decision problem for coverage-based Problem **P.0** (`main.tex:121-129`). -/
def CoverageP0 : Set CoverageP0Instance :=
  {inst | ∃ x : Finset (Fin inst.1.1.1.length) → ℝ,
    IsFeasibleP0 (parsedGroups inst) (parsedAlpha inst) (parsedBeta inst) inst.2.1 x ∧
    (inst.2.2 : ℝ) ≤ p0Objective (coverageUtility inst.1.1.1) inst.2.1 x}

/-- Non-loop declared edges of `G`. -/
def nonLoopDeclaredEdges (G : Graph) : List (ℕ × ℕ) :=
  (VertexCover.declaredEdges G).filter fun e ↦ decide (e.1 ≠ e.2)

private theorem mem_nonLoopDeclaredEdges {G : Graph} {e : ℕ × ℕ} :
    e ∈ nonLoopDeclaredEdges G ↔
      e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp only [nonLoopDeclaredEdges, List.mem_filter, VertexCover.mem_declaredEdges,
    decide_eq_true_eq, and_assoc]

/-- Non-loop declared edges incident to vertex `v`. -/
def incidentDeclaredEdges (G : Graph) (v : ℕ) : List (ℕ × ℕ) :=
  (nonLoopDeclaredEdges G).filter fun e ↦ decide (e.1 = v) || decide (e.2 = v)

private theorem mem_incidentDeclaredEdges {G : Graph} {v : ℕ} {e : ℕ × ℕ} :
    e ∈ incidentDeclaredEdges G v ↔ e ∈ nonLoopDeclaredEdges G ∧ (e.1 = v ∨ e.2 = v) := by
  simp only [incidentDeclaredEdges, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]

/-- Deduplicated non-loop declared edges of `G` (used to compute the exact edge count in
polynomial time). -/
def distinctNonLoopDeclaredEdges (G : Graph) : List (ℕ × ℕ) :=
  (nonLoopDeclaredEdges G).eraseDupsBy fun a b ↦ decide (a = b)

private theorem length_distinctNonLoopDeclaredEdges (G : Graph) :
    (distinctNonLoopDeclaredEdges G).length = (nonLoopDeclaredEdges G).toFinset.card := by
  have hnodup : (distinctNonLoopDeclaredEdges G).Nodup :=
    List.nodup_eraseDupsBy_eq (nonLoopDeclaredEdges G)
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext e
  simp [distinctNonLoopDeclaredEdges, List.mem_eraseDupsBy_eq]

/-- Polynomial-time reduction from `VertexCover` to `CoverageCCMSM`: each distinct declared vertex
maps to its incident non-loop declared edges, with budget `k` and target equal to the number of
distinct non-loop declared edges (or an unsatisfiable instance when `k > |V|`). -/
def vertexCoverToCoverageCCMSM (x : VertexCoverInstance) : CoverageCCMSMInstance :=
  if x.k ≤ x.graph.distinctVertices.length then
    ((x.graph.distinctVertices.map (incidentDeclaredEdges x.graph), x.k),
      (distinctNonLoopDeclaredEdges x.graph).length)
  else
    (([], 0), 1)

/-- Correctness of the reduction `VertexCover → CoverageCCMSM`. -/
theorem vertexCoverToCoverageCCMSM_mem_iff (x : VertexCoverInstance) :
    vertexCoverToCoverageCCMSM x ∈ CoverageCCMSM ↔ x ∈ VertexCover := by
  obtain ⟨G, k⟩ := x
  rw [mem_VertexCover_iff_exists_card_le_mk, vertexCoverToCoverageCCMSM]
  simp only [Graph.length_distinctVertices]
  split_ifs with hk
  · simp only [CoverageCCMSM, Set.mem_ofPred_eq, coverageUtility_eq_card,
      length_distinctNonLoopDeclaredEdges, Nat.cast_le, hk, true_and]
    set U := (nonLoopDeclaredEdges G).toFinset
    set Vlist := G.distinctVertices
    set Elist := Vlist.map (incidentDeclaredEdges G)
    have hElen : Elist.length = Vlist.length := List.length_map _
    have hVnodup : Vlist.Nodup := Graph.nodup_distinctVertices G
    have hEget : ∀ i : Fin Elist.length,
        Elist[i] = incidentDeclaredEdges G (Vlist[i.val]'(hElen ▸ i.isLt)) := fun i ↦
      List.getElem_map (f := incidentDeclaredEdges G) (l := Vlist) (i := i.val) (h := i.isLt)
    constructor
    · rintro ⟨S, hScard, hUcard⟩
      let Svert : Finset ℕ := S.image fun i ↦ Vlist[i.val]'(hElen ▸ i.isLt)
      have hSsub : Svert.card ≤ k := (Finset.card_image_le).trans hScard
      have hSmem : ∀ v ∈ Svert, v ∈ G.vertices := by
        intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        exact Graph.mem_distinctVertices.mp (List.getElem_mem _)
      have hbi_sub : (S.biUnion fun i ↦ (Elist[i]).toFinset) ⊆ U := by
        intro e he
        obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
        rw [hEget i, List.mem_toFinset, mem_incidentDeclaredEdges] at hei
        exact List.mem_toFinset.mpr hei.1
      have hbi_eq : (S.biUnion fun i ↦ (Elist[i]).toFinset) = U :=
        Finset.eq_of_subset_of_card_le hbi_sub hUcard
      refine ⟨Svert, hSmem, fun u hu v hv hadj ↦ ?_, hSsub⟩
      have hne : u ≠ v := hadj.ne
      rcases hadj.2 with huv | hvu
      · have heU : (u, v) ∈ U :=
          List.mem_toFinset.mpr (mem_nonLoopDeclaredEdges.mpr ⟨huv, hu, hv, hne⟩)
        rw [← hbi_eq] at heU
        obtain ⟨i, hiS, hei⟩ := Finset.mem_biUnion.mp heU
        rw [hEget i, List.mem_toFinset, mem_incidentDeclaredEdges] at hei
        rcases hei.2 with h1 | h2
        · left; exact Finset.mem_image.mpr ⟨i, hiS, h1.symm⟩
        · right; exact Finset.mem_image.mpr ⟨i, hiS, h2.symm⟩
      · have heU : (v, u) ∈ U :=
          List.mem_toFinset.mpr (mem_nonLoopDeclaredEdges.mpr ⟨hvu, hv, hu, hne.symm⟩)
        rw [← hbi_eq] at heU
        obtain ⟨i, hiS, hei⟩ := Finset.mem_biUnion.mp heU
        rw [hEget i, List.mem_toFinset, mem_incidentDeclaredEdges] at hei
        rcases hei.2 with h1 | h2
        · right; exact Finset.mem_image.mpr ⟨i, hiS, h1.symm⟩
        · left; exact Finset.mem_image.mpr ⟨i, hiS, h2.symm⟩
    · rintro ⟨Svert, hSmem, hcov, hScard⟩
      let S : Finset (Fin Elist.length) :=
        Finset.univ.filter fun i ↦ Vlist[i.val]'(hElen ▸ i.isLt) ∈ Svert
      have hinj : ∀ a ∈ S, ∀ b ∈ S,
          Vlist[a.val]'(hElen ▸ a.isLt) = Vlist[b.val]'(hElen ▸ b.isLt) → a = b :=
        fun a _ b _ hab ↦ Fin.ext ((List.Nodup.getElem_inj_iff hVnodup).mp hab)
      have hcardS : S.card ≤ k := by
        have hsub : S.image (fun i : Fin Elist.length ↦ Vlist[i.val]'(hElen ▸ i.isLt)) ⊆ Svert := by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          exact (Finset.mem_filter.mp hi).2
        calc S.card = (S.image fun i : Fin Elist.length ↦ Vlist[i.val]'(hElen ▸ i.isLt)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ Svert.card := Finset.card_le_card hsub
          _ ≤ k := hScard
      refine ⟨S, hcardS, Finset.card_le_card fun e he ↦ ?_⟩
      obtain ⟨heG, he1, he2, hne⟩ := mem_nonLoopDeclaredEdges.mp (List.mem_toFinset.mp he)
      have hadj : G.toSimpleGraph.Adj e.1 e.2 := ⟨hne, Or.inl heG⟩
      rcases hcov e.1 he1 e.2 he2 hadj with h1 | h2
      · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr he1)
        let i : Fin Elist.length := ⟨idx, hElen.symm ▸ hidx⟩
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          by simpa [i, Vlist, hget] using h1⟩, ?_⟩
        rw [hEget i, List.mem_toFinset, mem_incidentDeclaredEdges]
        exact ⟨mem_nonLoopDeclaredEdges.mpr ⟨heG, he1, he2, hne⟩,
          Or.inl (by simpa [i, Vlist] using hget.symm)⟩
      · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr he2)
        let i : Fin Elist.length := ⟨idx, hElen.symm ▸ hidx⟩
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          by simpa [i, Vlist, hget] using h2⟩, ?_⟩
        rw [hEget i, List.mem_toFinset, mem_incidentDeclaredEdges]
        exact ⟨mem_nonLoopDeclaredEdges.mpr ⟨heG, he1, he2, hne⟩,
          Or.inr (by simpa [i, Vlist] using hget.symm)⟩
  · constructor
    · rintro ⟨S, _, hle⟩
      simp only [coverageUtility_eq_card] at hle
      have hSempty : S = ∅ := by
        ext ⟨i, hi⟩
        simp at hi
      simp [hSempty] at hle
      linarith
    · intro h
      exact absurd h.1 hk

/-- The paper's single-group reduction from `CoverageCCMSM` to `CoverageP0` (`main.tex:144`):
`m = 1`, `V_1 = V`, `\alpha_1 = 0`, `\beta_1 = |V|`. -/
def coverageCCMSMToCoverageP0 (inst : CoverageCCMSMInstance) : CoverageP0Instance :=
  (((inst.1.1, [inst.1.1.zipIdx.map Prod.snd]), ([0], [inst.1.1.length])), (inst.1.2, inst.2))

/-- Correctness of the reduction `CoverageCCMSM → CoverageP0` (`main.tex:144`). -/
theorem coverageCCMSMToCoverageP0_mem_iff (inst : CoverageCCMSMInstance) :
    coverageCCMSMToCoverageP0 inst ∈ CoverageP0 ↔ inst ∈ CoverageCCMSM := by
  obtain ⟨⟨sets, b⟩, target⟩ := inst
  let p0 := coverageCCMSMToCoverageP0 ((sets, b), target)
  have hp0len : p0.1.1.2.length = 1 := rfl
  have hgrp : ∀ t : Fin p0.1.1.2.length, parsedGroups p0 t = ccmsmGroups (Fin sets.length) () := by
    intro t
    have ht : t.val = 0 := by have := t.isLt; omega
    ext i
    simp only [parsedGroups, ccmsmGroups, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ ?_⟩
    have hlist : p0.1.1.2[t] = sets.zipIdx.map Prod.snd := by
      rcases t with ⟨tv, htv⟩
      have htv0 : tv = 0 := by omega
      subst htv0
      rfl
    rw [hlist, List.mem_map]
    have hiLt : i.val < sets.length := i.isLt
    refine ⟨(sets[i.val], i.val), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨i.val, by simpa using hiLt, by simp⟩
  have hα : ∀ t : Fin p0.1.1.2.length, parsedAlpha p0 t = ccmsmAlpha () := by
    intro t
    have ht : t.val = 0 := by have := t.isLt; omega
    simp [parsedAlpha, p0, coverageCCMSMToCoverageP0, ccmsmAlpha, ht]
  have hβ : ∀ t : Fin p0.1.1.2.length, parsedBeta p0 t = ccmsmBeta (Fin sets.length) () := by
    intro t
    have ht : t.val = 0 := by have := t.isLt; omega
    simp [parsedBeta, p0, coverageCCMSMToCoverageP0, ccmsmBeta, ht]
  have hfeas_iff : ∀ x : Finset (Fin sets.length) → ℝ,
      IsFeasibleP0 (parsedGroups p0) (parsedAlpha p0) (parsedBeta p0) b x ↔
      IsFeasibleP0 (ccmsmGroups (Fin sets.length)) ccmsmAlpha
        (ccmsmBeta (Fin sets.length)) b x := by
    intro x
    let t0 : Fin p0.1.1.2.length := ⟨0, by simp [p0, coverageCCMSMToCoverageP0]⟩
    constructor
    · intro hx
      refine ⟨hx.nonneg, hx.le_one, hx.support_subset, hx.sum_le_one, fun u ↦ ?_, fun u ↦ ?_⟩
      · cases u
        have h := hx.group_lower t0
        rwa [hgrp t0, hα t0] at h
      · cases u
        have h := hx.group_upper t0
        rwa [hgrp t0, hβ t0] at h
    · intro hx
      refine ⟨hx.nonneg, hx.le_one, hx.support_subset, hx.sum_le_one, fun t ↦ ?_, fun t ↦ ?_⟩
      · rw [hgrp t, hα t]; exact hx.group_lower ()
      · rw [hgrp t, hβ t]; exact hx.group_upper ()
  have hlhs : p0 ∈ CoverageP0 ↔
      ∃ x : Finset (Fin sets.length) → ℝ,
        IsFeasibleP0 (parsedGroups p0) (parsedAlpha p0) (parsedBeta p0) b x ∧
        (target : ℝ) ≤ p0Objective (coverageUtility sets) b x := Iff.rfl
  rw [show coverageCCMSMToCoverageP0 ((sets, b), target) = p0 from rfl, hlhs]
  simp_rw [hfeas_iff]
  exact exists_feasibleP0_ge_iff_ccmsm (coverageUtility_nonneg sets)

@[local fun_prop]
private theorem computableInPolyTime_nonLoopDeclaredEdges :
    ComputableInPolyTime nonLoopDeclaredEdges encGraph (encList (encPair encNat encNat)) := by
  unfold nonLoopDeclaredEdges
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_incidentDeclaredEdges :
    ComputableInPolyTime (fun p : Graph × ℕ ↦ incidentDeclaredEdges p.1 p.2)
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by
  unfold incidentDeclaredEdges
  exact filterWith (encP := encNat) (encA := encPair encNat encNat)
    (test := fun q : ℕ × (ℕ × ℕ) ↦ decide (q.2.1 = q.1) || decide (q.2.2 = q.1))
    (by fun_prop) (by fun_prop) (by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_distinctNonLoopDeclaredEdges :
    ComputableInPolyTime distinctNonLoopDeclaredEdges encGraph
      (encList (encPair encNat encNat)) := by
  unfold distinctNonLoopDeclaredEdges
  exact eraseDupsByWithInput (by fun_prop) (by fun_prop)

/-- The reduction `vertexCoverToCoverageCCMSM` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_vertexCoverToCoverageCCMSM :
    ComputableInPolyTime vertexCoverToCoverageCCMSM encVertexCoverInstance encCoverageCCMSM := by
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := by
    fun_prop
  have hmin : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ Cslib.BitString.boundedBinaryValue
        x.graph.distinctVertices.length (encNat x.k).reverse)
      encVertexCoverInstance encUnary :=
    bitsBoundedBinaryValueWithInput hn (bitsReverse.comp (encoding_comp (by fun_prop)))
  have hcond : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ decide (x.k ≤ x.graph.distinctVertices.length))
      encVertexCoverInstance encBool := by
    have hEq : (fun x : VertexCoverInstance ↦ decide (x.k ≤ x.graph.distinctVertices.length)) =
        fun x ↦ decide (Cslib.BitString.boundedBinaryValue
          x.graph.distinctVertices.length (encNat x.k).reverse = x.k) := funext fun x ↦ by
      simp only [encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
        Cslib.BitString.binaryValue_reverse_bits, min_eq_right_iff]
    rw [hEq]
    exact (unary_to_binary.comp hmin).decide_eq' (by fun_prop)
  have hsets : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.map (incidentDeclaredEdges x.graph))
      encVertexCoverInstance (encList (encList (encPair encNat encNat))) :=
    mapWith (encP := encGraph) (encA := encNat)
      (f := fun p : Graph × ℕ ↦ incidentDeclaredEdges p.1 p.2)
      computableInPolyTime_incidentDeclaredEdges (by fun_prop) (by fun_prop)
  have htgt : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ (distinctNonLoopDeclaredEdges x.graph).length)
      encVertexCoverInstance encNat :=
    unary_to_binary.comp (by fun_prop)
  have htrue : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        ((x.graph.distinctVertices.map (incidentDeclaredEdges x.graph), x.k),
          (distinctNonLoopDeclaredEdges x.graph).length))
      encVertexCoverInstance encCoverageCCMSM :=
    (hsets.prod (by fun_prop)).prod htgt
  have hfn : vertexCoverToCoverageCCMSM = fun x : VertexCoverInstance ↦
      if decide (x.k ≤ x.graph.distinctVertices.length) then
        ((x.graph.distinctVertices.map (incidentDeclaredEdges x.graph), x.k),
          (distinctNonLoopDeclaredEdges x.graph).length)
      else (([], 0), 1) := funext fun x ↦ by
    simp [vertexCoverToCoverageCCMSM]
  rw [hfn]
  exact ite hcond htrue (const (([], 0), 1))

/-- The single-group reduction `coverageCCMSMToCoverageP0` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_coverageCCMSMToCoverageP0 :
    ComputableInPolyTime coverageCCMSMToCoverageP0 encCoverageCCMSM encCoverageP0 := by
  have hsets : ComputableInPolyTime (fun inst : CoverageCCMSMInstance ↦ inst.1.1)
      encCoverageCCMSM (encList (encList (encPair encNat encNat))) := by
    fun_prop
  have hidxUnary : ComputableInPolyTime
      (fun inst : CoverageCCMSMInstance ↦ inst.1.1.zipIdx.map Prod.snd)
      encCoverageCCMSM (encList encUnary) :=
    (map (encA := encPair (encList (encPair encNat encNat)) encUnary) (encB := encUnary)
      (by fun_prop)).comp ((zipIdx (encList (encPair encNat encNat))).comp hsets)
  have hidxNat : ComputableInPolyTime
      (fun inst : CoverageCCMSMInstance ↦ inst.1.1.zipIdx.map Prod.snd)
      encCoverageCCMSM (encList encNat) := by
    have hEq : (fun inst : CoverageCCMSMInstance ↦ inst.1.1.zipIdx.map Prod.snd) =
        fun inst ↦ (inst.1.1.zipIdx.map Prod.snd).map id := funext fun _ ↦ by simp
    rw [hEq]
    exact (map (encA := encUnary) (encB := encNat) unary_to_binary).comp hidxUnary
  have hgroups : ComputableInPolyTime
      (fun inst : CoverageCCMSMInstance ↦ [inst.1.1.zipIdx.map Prod.snd])
      encCoverageCCMSM (encList (encList encNat)) :=
    (cons (encList encNat)).comp (hidxNat.prod (const []))
  have hbeta : ComputableInPolyTime
      (fun inst : CoverageCCMSMInstance ↦ [inst.1.1.length])
      encCoverageCCMSM (encList encNat) :=
    (cons encNat).comp ((unary_to_binary.comp (by fun_prop)).prod (const []))
  unfold coverageCCMSMToCoverageP0
  exact (((hsets.prod hgroups).prod ((const [0]).prod hbeta)).prod
    ((by fun_prop : ComputableInPolyTime (fun inst : CoverageCCMSMInstance ↦ inst.1.2)
        encCoverageCCMSM encNat).prod (by fun_prop)))

/-- Cardinality-constrained monotone submodular maximization (`CoverageCCMSM`) is NP-hard. -/
theorem coverageCCMSM_npHard : NPHard encCoverageCCMSM CoverageCCMSM :=
  VertexCover_npHard.trans
    ⟨vertexCoverToCoverageCCMSM, computableInPolyTime_vertexCoverToCoverageCCMSM,
      fun x ↦ (vertexCoverToCoverageCCMSM_mem_iff x).symm⟩

/-- **Section 2 Lemma (`main.tex:137-144`)**: Problem **P.0** is NP-hard, proved via the paper's
single-group reduction from cardinality-constrained monotone submodular maximization. -/
theorem p0_npHard : NPHard encCoverageP0 CoverageP0 :=
  coverageCCMSM_npHard.trans
    ⟨coverageCCMSMToCoverageP0, computableInPolyTime_coverageCCMSMToCoverageP0,
      fun inst ↦ (coverageCCMSMToCoverageP0_mem_iff inst).symm⟩

/-- Non-vacuity witness for `CoverageP0` and `CoverageCCMSM`: on a triangle graph `K_3` with
budget `b = 2` and target `3` edges, the encoded **P.0** instance is a YES instance, whereas with
budget `b = 1` it is a NO instance. -/
theorem coverageP0_nonvacuity_witness :
    let tri : List (List (ℕ × ℕ)) := [[(0, 1), (0, 2)], [(0, 1), (1, 2)], [(0, 2), (1, 2)]]
    coverageCCMSMToCoverageP0 ((tri, 2), 3) ∈ CoverageP0 ∧
    coverageCCMSMToCoverageP0 ((tri, 1), 3) ∉ CoverageP0 := by
  intro tri
  rw [coverageCCMSMToCoverageP0_mem_iff, coverageCCMSMToCoverageP0_mem_iff]
  constructor
  · refine ⟨{(0 : Fin 3), (1 : Fin 3)}, by decide, ?_⟩
    rw [coverageUtility_eq_card]
    have hcard :
        (({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)).biUnion
          fun i ↦ (tri[i]).toFinset).card = 3 := by
      decide
    exact le_of_eq (by exact_mod_cast hcard.symm)
  · rintro ⟨S, hScard, hge⟩
    rw [coverageUtility_eq_card] at hge
    have hnat : 3 ≤ (S.biUnion fun i ↦ (tri[i]).toFinset).card := by exact_mod_cast hge
    have hall : ∀ T : Finset (Fin 3), T.card ≤ 1 →
        (T.biUnion fun i ↦ (tri[i]).toFinset).card < 3 := by decide
    exact absurd hnat (not_le_of_gt (hall S hScard))

end FormalNPHardness

end Papers.arxiv_2304_04700
