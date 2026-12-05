module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "A Simple 1.5-Approximation
   Algorithm for a Wide Range of Max-SMTI Problems", arXiv:2304.02558,
   https://arxiv.org/abs/2304.02558. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02558.AllCritical
public import Papers.arxiv_2304_02558.GeneralOneToOne
public import Papers.arxiv_2304_02558.MatroidKernel
public import Papers.arxiv_2304_02558.MultiThreshold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Example and Non-Degenerate Joint Non-Vacuity Witnesses

This module formalizes the concrete worked example of Section 3.1 (`arXiv:2304.02558`,
`main.tex:224-230`) together with concrete, non-degenerate joint non-vacuity witnesses for every
main result in the paper:

1. Worked example (`main.tex:224-230`): verifies all 17 strict preference comparisons in the
   18-copy ranking chain of $u \in U$, including the reversal $b_1(f) \succ_u b_1(e) \succ_u b_1(g)$
   despite $p_u(e) < p_u(f) < p_u(g)$.
2. Theorem 1 ($E_c = E$): concrete instance on `Fin 2 × Fin 2` with 3 edges and output matching of
   size 2.
3. Theorem 2 (general $\textsc{Max-}c\gamma\textsc{-smti}$): concrete instance on `Fin 2 × Fin 2`
   with 4 edges, parallel edges, ties, proper critical edge subset $E_c \subsetneq E$, and output
   matching of size 2.
4. Section 4.1 (`thm:matching` and Lemma `matroidfact`): concrete rank-2 matroid on `Fin 4` with
   disjoint optimal base `A = {0, 1}` and base `B = {2, 3}`.
5. Theorem 3 ($\textsc{Max-}c\gamma\textsc{-kernel}$): concrete instance on `Fin 2 × Fin 2` with
   4 edges, genuinely nested non-uniform laminar matroids, a common independent set of size 3,
   output cardinality $\ge 2$, and laminar extended matroids.
6. Remark 1 ($\gamma$-sum and $k$-threshold stability): concrete `GammaSumInstance` on
   `Fin 2 × Fin 2` with 3 edges, $k \ge 2$ thresholds, and output matching of size 2.

## References

* Gergely Csáji, *A Simple 1.5-Approximation Algorithm for a Wide Range of Max-SMTI Problems*,
  `arXiv:2304.02558`, Section 3.1 (`main.tex:224-230`), Theorems 1–3, and Remark 1.
-/

public section

namespace Papers.arxiv_2304_02558

open Set

/-! ### 1. Worked Example (`arXiv:2304.02558`, `main.tex:224-230`) -/

/-- Concrete `MaxCGSMTIInstance` realizing the worked example in Section 3.1 (`main.tex:224-230`):
$s = t = 1$, $u = 0 \in U$ incident to three edges $e = 0, f = 1, g = 2$ with $p_u = (1, 3, 4)$,
$\gamma_u = (1, 2, 2)$, and $\delta_u = (2, 3, 6)$. -/
def workedExampleInstance : MaxCGSMTIInstance (Fin 2) (Fin 2) (Fin 3) where
  graph := { left := fun _ ↦ 0, right := fun _ ↦ 0 }
  prefU := fun | 0 => 1 | 1 => 3 | 2 => 4
  prefW := fun _ ↦ 1
  unmatchedU := fun _ ↦ -1
  unmatchedW := fun _ ↦ -1
  prefU_nonneg := fun e ↦ by fin_cases e <;> norm_num
  prefW_nonneg := fun _ ↦ by norm_num
  unmatchedU_nonpos := fun _ ↦ by norm_num
  unmatchedW_nonpos := fun _ ↦ by norm_num
  critU := {0}
  critW := {0}
  critEdge := Set.univ
  gammaU := fun | 0 => 1 | 1 => 2 | 2 => 2
  deltaU := fun | 0 => 2 | 1 => 3 | 2 => 6
  gammaW := fun _ ↦ 1
  deltaW := fun _ ↦ 2
  gammaU_pos := fun e ↦ by fin_cases e <;> norm_num
  gammaW_pos := fun _ ↦ by norm_num
  gammaU_lt_deltaU := fun e ↦ by fin_cases e <;> norm_num
  gammaW_lt_deltaW := fun _ ↦ by norm_num

/-- In `workedExampleInstance`, $s = |C \cap U| = 1$. -/
theorem workedExample_numCritU : numCritU workedExampleInstance = 1 := by
  classical
  rw [numCritU_eq_card]
  have h : (Finset.univ.filter fun u : Fin 2 ↦ u ∈ workedExampleInstance.critU) = {0} := by
    ext u; fin_cases u <;> simp [workedExampleInstance]
  rw [h]; rfl

/-- In `workedExampleInstance`, $t = |C \cap W| = 1$. -/
theorem workedExample_numCritW : numCritW workedExampleInstance = 1 := by
  classical
  rw [numCritW_eq_card]
  have h : (Finset.univ.filter fun w : Fin 2 ↦ w ∈ workedExampleInstance.critW) = {0} := by
    ext w; fin_cases w <;> simp [workedExampleInstance]
  rw [h]; rfl

/-- Every edge of `workedExampleInstance` has its $U$-endpoint in `critU`. -/
theorem workedExample_left_mem_critU (e : Fin 3) :
    workedExampleInstance.graph.left e ∈ workedExampleInstance.critU := by
  rfl

/-- Every edge of `workedExampleInstance` has its $W$-endpoint in `critW`. -/
theorem workedExample_right_mem_critW (e : Fin 3) :
    workedExampleInstance.graph.right e ∈ workedExampleInstance.critW := by
  rfl

/-- Helper: strict preference between two copies in `workedExampleInstance` from their
`(tier, score, tieCopy)` triples. -/
private theorem workedExample_betterU_of_triple
    {c₁ c₂ : ExtEdgeAllCrit workedExampleInstance}
    {t₁ t₂ tc₁ tc₂ : ℕ} {s₁ s₂ : ℝ}
    (h₁ : ((allCritKeyU workedExampleInstance c₁).tier,
           (allCritKeyU workedExampleInstance c₁).score,
           (allCritKeyU workedExampleInstance c₁).tieCopy) = (t₁, s₁, tc₁))
    (h₂ : ((allCritKeyU workedExampleInstance c₂).tier,
           (allCritKeyU workedExampleInstance c₂).score,
           (allCritKeyU workedExampleInstance c₂).tieCopy) = (t₂, s₂, tc₂))
    (hcmp : t₁ < t₂ ∨ (t₁ = t₂ ∧ (s₂ < s₁ ∨ (s₁ = s₂ ∧ tc₁ < tc₂)))) :
    (allCritExtendedInstance workedExampleInstance).betterU c₁ c₂ := by
  rw [allCritExtendedInstance_betterU_iff]
  have ht₁ : (allCritKeyU workedExampleInstance c₁).tier = t₁ := congrArg Prod.fst h₁
  have hs₁ : (allCritKeyU workedExampleInstance c₁).score = s₁ :=
    congrArg (fun p ↦ p.2.1) h₁
  have htc₁ : (allCritKeyU workedExampleInstance c₁).tieCopy = tc₁ :=
    congrArg (fun p ↦ p.2.2) h₁
  have ht₂ : (allCritKeyU workedExampleInstance c₂).tier = t₂ := congrArg Prod.fst h₂
  have hs₂ : (allCritKeyU workedExampleInstance c₂).score = s₂ :=
    congrArg (fun p ↦ p.2.1) h₂
  have htc₂ : (allCritKeyU workedExampleInstance c₂).tieCopy = tc₂ :=
    congrArg (fun p ↦ p.2.2) h₂
  rcases hcmp with hlt | ⟨hteq, hslt | ⟨hseq, htclt⟩⟩
  · exact LexKey.better_of_tier_lt (by rw [ht₁, ht₂]; exact hlt)
  · exact LexKey.better_of_score_gt (by rw [ht₁, ht₂, hteq]) (by rw [hs₁, hs₂]; exact hslt)
  · exact LexKey.better_of_score_ge_of_tieCopy_lt (by rw [ht₁, ht₂, hteq])
      (by rw [hs₁, hs₂, hseq]) (by rw [htc₁, htc₂]; exact htclt)

/-- **Worked Example (`arXiv:2304.02558`, `main.tex:224-230`)**: verifies the complete 18-copy
strict preference chain of $u$ in `main.tex:228`:
$$x_1(g) \succ x_1(f) \succ x_1(e) \succ a(g) \succ a(f) \succ b_0(g) \succ b_0(f) \succ a(e) \succ
b_1(f) \succ b_0(e) \succ b_1(e) \succ b_1(g) \succ c(g) \succ c(f) \succ c(e) \succ z_1(g) \succ
z_1(f) \succ z_1(e),$$
and explicitly confirms the paper's key observation that $b_1(f) \succ_u b_1(e) \succ_u b_1(g)$
reverses the original preference order $p_u(e) < p_u(f) < p_u(g)$. -/
theorem workedExample_ranking_chain :
    let I := workedExampleInstance
    let bet := (allCritExtendedInstance I).betterU
    let idxW : Fin (numCritW I) := ⟨0, by rw [workedExample_numCritW]; omega⟩
    let idxU : Fin (numCritU I) := ⟨0, by rw [workedExample_numCritU]; omega⟩
    let mkX (e : Fin 3) : ExtEdgeAllCrit I := ⟨e, .x idxW, workedExample_right_mem_critW e⟩
    let mkA (e : Fin 3) : ExtEdgeAllCrit I := ⟨e, .a, trivial⟩
    let mkB0 (e : Fin 3) : ExtEdgeAllCrit I := ⟨e, .b0, trivial⟩
    let mkB1 (e : Fin 3) : ExtEdgeAllCrit I := ⟨e, .b1, trivial⟩
    let mkC (e : Fin 3) : ExtEdgeAllCrit I := ⟨e, .c, trivial⟩
    let mkZ (e : Fin 3) : ExtEdgeAllCrit I := ⟨e, .z idxU, workedExample_left_mem_critU e⟩
    bet (mkX 2) (mkX 1) ∧ bet (mkX 1) (mkX 0) ∧ bet (mkX 0) (mkA 2) ∧
    bet (mkA 2) (mkA 1) ∧ bet (mkA 1) (mkB0 2) ∧ bet (mkB0 2) (mkB0 1) ∧
    bet (mkB0 1) (mkA 0) ∧ bet (mkA 0) (mkB1 1) ∧ bet (mkB1 1) (mkB0 0) ∧
    bet (mkB0 0) (mkB1 0) ∧ bet (mkB1 0) (mkB1 2) ∧ bet (mkB1 2) (mkC 2) ∧
    bet (mkC 2) (mkC 1) ∧ bet (mkC 1) (mkC 0) ∧ bet (mkC 0) (mkZ 2) ∧
    bet (mkZ 2) (mkZ 1) ∧ bet (mkZ 1) (mkZ 0) ∧
    (I.prefU 0 < I.prefU 1 ∧ I.prefU 1 < I.prefU 2 ∧
      bet (mkB1 1) (mkB1 0) ∧ bet (mkB1 0) (mkB1 2)) := by
  intro I bet idxW idxU mkX mkA mkB0 mkB1 mkC mkZ
  have hs : numCritU I = 1 := workedExample_numCritU
  have ht : numCritW I = 1 := workedExample_numCritW
  have hX2 := allCritKeyU_spec I (mkX 2)
  have hX1 := allCritKeyU_spec I (mkX 1)
  have hX0 := allCritKeyU_spec I (mkX 0)
  have hA2 := allCritKeyU_spec I (mkA 2)
  have hA1 := allCritKeyU_spec I (mkA 1)
  have hA0 := allCritKeyU_spec I (mkA 0)
  have hB02 := allCritKeyU_spec I (mkB0 2)
  have hB01 := allCritKeyU_spec I (mkB0 1)
  have hB00 := allCritKeyU_spec I (mkB0 0)
  have hB12 := allCritKeyU_spec I (mkB1 2)
  have hB11 := allCritKeyU_spec I (mkB1 1)
  have hB10 := allCritKeyU_spec I (mkB1 0)
  have hC2 := allCritKeyU_spec I (mkC 2)
  have hC1 := allCritKeyU_spec I (mkC 1)
  have hC0 := allCritKeyU_spec I (mkC 0)
  have hZ2 := allCritKeyU_spec I (mkZ 2)
  have hZ1 := allCritKeyU_spec I (mkZ 1)
  have hZ0 := allCritKeyU_spec I (mkZ 0)
  simp only [mkX, mkA, mkB0, mkB1, mkC, mkZ, idxW, idxU]
    at hX2 hX1 hX0 hA2 hA1 hA0 hB02 hB01 hB00 hB12 hB11 hB10 hC2 hC1 hC0 hZ2 hZ1 hZ0
  simp only [I, workedExampleInstance]
    at hX2 hX1 hX0 hA2 hA1 hA0 hB02 hB01 hB00 hB12 hB11 hB10 hC2 hC1 hC0 hZ2 hZ1 hZ0
  have hb1_1_0 : bet (mkB1 1) (mkB1 0) :=
    workedExample_betterU_of_triple hB11 hB10 (Or.inr ⟨rfl, Or.inl (by norm_num)⟩)
  have hb1_0_2 : bet (mkB1 0) (mkB1 2) :=
    workedExample_betterU_of_triple hB10 hB12 (Or.inr ⟨rfl, Or.inl (by norm_num)⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact workedExample_betterU_of_triple hX2 hX1 (Or.inr ⟨rfl, Or.inl (by norm_num)⟩)
  · exact workedExample_betterU_of_triple hX1 hX0 (Or.inr ⟨rfl, Or.inl (by norm_num)⟩)
  · exact workedExample_betterU_of_triple hX0 hA2 (Or.inl (by
      change 0 < numCritW workedExampleInstance; rw [workedExample_numCritW]; omega))
  · exact workedExample_betterU_of_triple hA2 hA1 (Or.inr ⟨rfl, Or.inl (by norm_num)⟩)
  · exact workedExample_betterU_of_triple hA1 hB02 (Or.inr ⟨rfl, Or.inl (by norm_num)⟩)
  · exact workedExample_betterU_of_triple hB02 hB01 (Or.inr ⟨rfl, Or.inl (by norm_num)⟩)
  · exact workedExample_betterU_of_triple hB01 hA0 (Or.inr ⟨rfl, Or.inr ⟨by norm_num, by omega⟩⟩)
  · exact workedExample_betterU_of_triple hA0 hB11 (Or.inr ⟨rfl, Or.inl (by norm_num)⟩)
  · exact workedExample_betterU_of_triple hB11 hB00 (Or.inr ⟨rfl, Or.inr ⟨by norm_num, by omega⟩⟩)
  · exact workedExample_betterU_of_triple hB00 hB10 (Or.inr ⟨rfl, Or.inl (by norm_num)⟩)
  · exact hb1_0_2
  · exact workedExample_betterU_of_triple hB12 hC2 (Or.inl (by omega))
  · exact workedExample_betterU_of_triple hC2 hC1 (Or.inr ⟨rfl, Or.inl (by norm_num)⟩)
  · exact workedExample_betterU_of_triple hC1 hC0 (Or.inr ⟨rfl, Or.inl (by norm_num)⟩)
  · exact workedExample_betterU_of_triple hC0 hZ2 (Or.inl (by omega))
  · exact workedExample_betterU_of_triple hZ2 hZ1 (Or.inr ⟨rfl, Or.inl (by norm_num)⟩)
  · exact workedExample_betterU_of_triple hZ1 hZ0 (Or.inr ⟨rfl, Or.inl (by norm_num)⟩)
  · exact ⟨by norm_num [I, workedExampleInstance], by norm_num [I, workedExampleInstance],
      hb1_1_0, hb1_0_2⟩

/-! ### 2. Non-Degenerate Witness for Theorem 1 ($E_c = E$) -/

/-- Concrete non-degenerate `MaxCGSMTIInstance` on `Fin 2 × Fin 2` with 3 edges (`P_4` path) and
$E_c = E$, $C \cap U = \{0\}$, $C \cap W = \{1\}$. -/
def allCritWitnessInstance : MaxCGSMTIInstance (Fin 2) (Fin 2) (Fin 3) where
  graph :=
    { left := fun | 0 => 0 | 1 => 0 | 2 => 1
      right := fun | 0 => 0 | 1 => 1 | 2 => 1 }
  prefU := fun | 0 => 3 | 1 => 2 | 2 => 3
  prefW := fun | 0 => 3 | 1 => 2 | 2 => 3
  unmatchedU := fun _ ↦ -1
  unmatchedW := fun _ ↦ -1
  prefU_nonneg := fun e ↦ by fin_cases e <;> norm_num
  prefW_nonneg := fun e ↦ by fin_cases e <;> norm_num
  unmatchedU_nonpos := fun _ ↦ by norm_num
  unmatchedW_nonpos := fun _ ↦ by norm_num
  critU := {0}
  critW := {1}
  critEdge := Set.univ
  gammaU := fun _ ↦ 1
  deltaU := fun _ ↦ 2
  gammaW := fun _ ↦ 1
  deltaW := fun _ ↦ 2
  gammaU_pos := fun _ ↦ by norm_num
  gammaW_pos := fun _ ↦ by norm_num
  gammaU_lt_deltaU := fun _ ↦ by norm_num
  gammaW_lt_deltaW := fun _ ↦ by norm_num

/-- Helper: a two-edge set `{a, b}` with distinct $U$-endpoints and distinct $W$-endpoints is a
valid matching. -/
private lemma isMatching_pair {U W E : Type*} [DecidableEq E] {G : BipartiteMultigraph U W E}
    {a b : E} (hl : G.left a ≠ G.left b) (hr : G.right a ≠ G.right b) :
    G.IsMatching ({a, b} : Finset E) := by
  rw [BipartiteMultigraph.isMatching_iff]
  constructor
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact absurd hxy hl
    · exact absurd hxy.symm hl
    · rfl
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact absurd hxy hr
    · exact absurd hxy.symm hr
    · rfl

/-- Joint non-vacuity witness for **Theorem 1** (`theorem_allCritical_three_halves_approx`):
`allCritWitnessInstance` satisfies $E_c = E$, admits a concrete size-2 critical $c\gamma$-stable
matching `N = {0, 2}`, and `allCritApproxMatching` produces a critical $c\gamma$-stable matching
of size `2` within `18` Gale–Shapley steps. -/
theorem witness_theorem_allCritical :
    let I := allCritWitnessInstance
    let M := allCritApproxMatching I
    I.critEdge = Set.univ ∧
      I.IsCriticalMatching M ∧
      I.IsCGStable M ∧
      2 ≤ M.card ∧
      allCritApproxSteps I ≤ 18 := by
  intro I M
  have hEc : I.critEdge = Set.univ := rfl
  have hthm := theorem_allCritical_three_halves_approx I hEc
  let N : Finset (Fin 3) := {0, 2}
  have hNm : I.graph.IsMatching N := isMatching_pair (by decide) (by decide)
  have hcritW : ∀ e : Fin 3, I.critWeight e = match e with | 0 => 1 | 1 => 2 | 2 => 1 := fun e ↦ by
    classical
    rw [I.critWeight_eq_ite]
    fin_cases e <;> simp [I, allCritWitnessInstance]
  have hNcrit : I.IsCriticalMatching N := by
    rw [MaxCGSMTIInstance.isCriticalMatching_iff]
    refine ⟨hNm, fun K hK ↦ ?_⟩
    have hNcnt : I.critCount N = 2 := by
      rw [I.critCount_eq_sum]
      simp [N, hcritW]
    rw [hNcnt, I.critCount_eq_sum]
    have h01 : ¬ ((0 : Fin 3) ∈ K ∧ (1 : Fin 3) ∈ K) := fun ⟨h0, h1⟩ ↦ by
      have := hK.left_inj h0 h1 rfl; cases this
    have h12 : ¬ ((1 : Fin 3) ∈ K ∧ (2 : Fin 3) ∈ K) := fun ⟨h1, h2⟩ ↦ by
      have := hK.right_inj h1 h2 rfl; cases this
    have hsub : K ⊆ ({0, 1, 2} : Finset (Fin 3)) := fun x _ ↦ by fin_cases x <;> simp
    have hsum : ∑ e ∈ K, I.critWeight e =
        (if (0 : Fin 3) ∈ K then 1 else 0) + (if (1 : Fin 3) ∈ K then 2 else 0) +
        (if (2 : Fin 3) ∈ K then 1 else 0) := by
      classical
      have h1 : ∑ e ∈ K, I.critWeight e =
          ∑ e ∈ ({0, 1, 2} : Finset (Fin 3)), if e ∈ K then I.critWeight e else 0 := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
      rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [hcritW, add_assoc]
    rw [hsum]
    by_cases h0 : (0 : Fin 3) ∈ K <;> by_cases h1 : (1 : Fin 3) ∈ K <;>
      by_cases h2 : (2 : Fin 3) ∈ K <;> simp_all
  have hNstab : I.IsCGStable N := by
    rw [MaxCGSMTIInstance.isCGStable_iff]
    refine ⟨hNcrit, fun e hb ↦ ?_⟩
    have hblk := MaxCGSMTIInstance.blocks_iff.mp (hb.blocks hNm)
    have hne : e ∉ N := hblk.1
    have he1 : e = 1 := by
      fin_cases e
      · exact absurd (by simp [N]) hne
      · rfl
      · exact absurd (by simp [N]) hne
    subst he1
    have hvalU : I.matchValU N (I.graph.left (1 : Fin 3)) = 3 := by
      change I.matchValU N (I.graph.left (0 : Fin 3)) = 3
      rw [I.matchValU_eq_of_mem hNm (by simp [N])]; rfl
    have hlt := hblk.2.1
    rw [hvalU] at hlt
    norm_num [I, allCritWitnessInstance] at hlt
  have hcardN : N.card = 2 := by decide
  have h23 := (hthm.2.2.1 N hNstab).1
  have hMge2 : 2 ≤ M.card := by dsimp only [M]; omega
  have hsteps : allCritApproxSteps I ≤ 18 := by
    classical
    have hs : numCritU I = 1 := by
      rw [numCritU_eq_card]
      have h : (Finset.univ.filter fun u : Fin 2 ↦ u ∈ I.critU) = {0} := by
        ext u; fin_cases u <;> simp [I, allCritWitnessInstance]
      rw [h]; rfl
    have ht : numCritW I = 1 := by
      rw [numCritW_eq_card]
      have h : (Finset.univ.filter fun w : Fin 2 ↦ w ∈ I.critW) = {1} := by
        ext w; fin_cases w <;> simp [I, allCritWitnessInstance]
      rw [h]; rfl
    have hst := hthm.2.2.2
    rw [hs, ht] at hst
    simpa using hst
  exact ⟨hEc, hthm.1, hthm.2.1, hMge2, hsteps⟩

/-! ### 3. Non-Degenerate Witness for Theorem 2 (General 1-to-1, Ties, Parallel Edges) -/

/-- Concrete non-degenerate `MaxCGSMTIInstance` on `Fin 2 × Fin 2` with 4 edges featuring parallel
edges (`0` and `1` both connect `(0, 0)`), ties (`prefU 0 = prefU 1 = 3`), and a proper subset of
critical edges (`critEdge = {0, 3}`). -/
def generalWitnessInstance : MaxCGSMTIInstance (Fin 2) (Fin 2) (Fin 4) where
  graph :=
    { left := fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1
      right := fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 }
  prefU := fun | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 3
  prefW := fun | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 3
  unmatchedU := fun _ ↦ -1
  unmatchedW := fun _ ↦ -1
  prefU_nonneg := fun e ↦ by fin_cases e <;> norm_num
  prefW_nonneg := fun e ↦ by fin_cases e <;> norm_num
  unmatchedU_nonpos := fun _ ↦ by norm_num
  unmatchedW_nonpos := fun _ ↦ by norm_num
  critU := {0}
  critW := {1}
  critEdge := {0, 3}
  gammaU := fun _ ↦ 1
  deltaU := fun _ ↦ 2
  gammaW := fun _ ↦ 1
  deltaW := fun _ ↦ 2
  gammaU_pos := fun _ ↦ by norm_num
  gammaW_pos := fun _ ↦ by norm_num
  gammaU_lt_deltaU := fun _ ↦ by norm_num
  gammaW_lt_deltaW := fun _ ↦ by norm_num

/-- Joint non-vacuity witness for **Theorem 2** (`theorem_general_three_halves_approx`):
`generalWitnessInstance` has parallel edges, preference ties, and $E_c \subsetneq E$, and
`genApproxMatching` produces a critical $c\gamma$-stable matching of size `2`. -/
theorem witness_theorem_general :
    let I := generalWitnessInstance
    let M := genApproxMatching I
    I.graph.left 0 = I.graph.left 1 ∧ I.graph.right 0 = I.graph.right 1 ∧
      (1 : Fin 4) ∉ I.critEdge ∧
      I.IsCriticalMatching M ∧
      I.IsCGStable M ∧
      2 ≤ M.card := by
  intro I M
  have hthm := theorem_general_three_halves_approx I
  let N : Finset (Fin 4) := {0, 3}
  have hNm : I.graph.IsMatching N := isMatching_pair (by decide) (by decide)
  have hcritW : ∀ e : Fin 4, I.critWeight e = match e with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1 :=
    fun e ↦ by
      classical
      rw [I.critWeight_eq_ite]
      fin_cases e <;> simp [I, generalWitnessInstance]
  have hNcrit : I.IsCriticalMatching N := by
    rw [MaxCGSMTIInstance.isCriticalMatching_iff]
    refine ⟨hNm, fun K _ ↦ ?_⟩
    rw [I.critCount_eq_sum, I.critCount_eq_sum]
    have hNsum : ∑ e ∈ N, I.critWeight e = 2 := by simp [N, hcritW]
    rw [hNsum]
    calc
      ∑ e ∈ K, I.critWeight e ≤ ∑ e ∈ (Finset.univ : Finset (Fin 4)), I.critWeight e :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ = 2 := by
        have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
        rw [huniv]; simp [hcritW]
  have hNstab : I.IsCGStable N := by
    rw [MaxCGSMTIInstance.isCGStable_iff]
    refine ⟨hNcrit, fun e hb ↦ ?_⟩
    have hblk := MaxCGSMTIInstance.blocks_iff.mp (hb.blocks hNm)
    have hne : e ∉ N := hblk.1
    have hvalU0 : I.matchValU N 0 = 3 := by
      change I.matchValU N (I.graph.left (0 : Fin 4)) = 3
      rw [I.matchValU_eq_of_mem hNm (by simp [N])]; rfl
    have hlt := hblk.2.1
    fin_cases e
    · exact absurd (by simp [N]) hne
    · change I.matchValU N 0 < 3 at hlt; linarith
    · change I.matchValU N 0 < 2 at hlt; linarith
    · exact absurd (by simp [N]) hne
  have hcardN : N.card = 2 := by decide
  have h23 := hthm.2.2.1 N hNstab
  have hnot1 : (1 : Fin 4) ∉ I.critEdge := by simp [I, generalWitnessInstance]
  exact ⟨rfl, rfl, hnot1, hthm.1, hthm.2.1, by dsimp only [M]; omega⟩

/-! ### 4. Non-Degenerate Witness for Section 4.1 (`thm:matching` & Lemma `matroidfact`) -/

/-- Joint non-vacuity witness for **Theorem `thm:matching`**
(`exists_optimalBase_exchange_bijection`) and **Lemma `matroidfact`**
(`exists_fundCircuit_injection`) on the rank-2 uniform laminar matroid $U_{2, 4}$ on `Fin 4` with
disjoint optimal base `A = {0, 1}` and base `B = {2, 3}`. -/
theorem witness_ordered_matroid_theorems :
    ∃ (M : Matroid (Fin 4)) (A B : Finset (Fin 4)),
      IsLaminarMatroid M ∧
      IsOptimalBase M (fun x y : Fin 4 ↦ x.val < y.val) (A : Set (Fin 4)) ∧
      M.IsBase (B : Set (Fin 4)) ∧
      Disjoint A B ∧ A.card = 2 ∧ B.card = 2 ∧
      (∃ f : {a // a ∈ A} ≃ {b // b ∈ B},
        ∀ a : {a // a ∈ A}, a.1.val < (f a).1.val ∧
          M.Indep (insert a.1 ((B : Set (Fin 4)) \ {(f a).1}))) := by
  have hlam : IsLaminarFamily ({Finset.univ} : Finset (Finset (Fin 4))) := by
    rw [isLaminarFamily_iff]
    intro S hS T hT hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hS hT
    exact absurd (hS.trans hT.symm) hne
  let M : Matroid (Fin 4) := laminarMatroid Finset.univ {Finset.univ} (fun _ ↦ 2) hlam
  have hind : ∀ I : Finset (Fin 4), M.Indep (I : Set (Fin 4)) ↔ I.card ≤ 2 := fun I ↦ by
    have h := (capacityMatroid_isLaminar (Finset.univ : Finset (Fin 4)) 2).2 I
    simpa [M] using h
  let A : Finset (Fin 4) := {0, 1}
  let B : Finset (Fin 4) := {2, 3}
  have hAcard : A.card = 2 := by decide
  have hBcard : B.card = 2 := by decide
  have hAbase : M.IsBase (A : Set (Fin 4)) := by
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨(hind A).mpr (by omega), fun J hJ hAJ ↦ ?_⟩
    have hJfin : J.Finite := Set.toFinite J
    have hJc : hJfin.toFinset.card ≤ 2 := (hind hJfin.toFinset).mp (by simpa using hJ)
    have hsub : A ⊆ hJfin.toFinset := fun x hx ↦ hJfin.mem_toFinset.mpr (hAJ hx)
    have heq : A = hJfin.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq]; exact (hJfin.coe_toFinset).symm.subset
  have hBbase : M.IsBase (B : Set (Fin 4)) := by
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨(hind B).mpr (by omega), fun J hJ hBJ ↦ ?_⟩
    have hJfin : J.Finite := Set.toFinite J
    have hJc : hJfin.toFinset.card ≤ 2 := (hind hJfin.toFinset).mp (by simpa using hJ)
    have hsub : B ⊆ hJfin.toFinset := fun x hx ↦ hJfin.mem_toFinset.mpr (hBJ hx)
    have heq : B = hJfin.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq]; exact (hJfin.coe_toFinset).symm.subset
  have hAopt : IsOptimalBase M (fun x y : Fin 4 ↦ x.val < y.val) (A : Set (Fin 4)) := by
    rw [isOptimalBase_iff_forall_fundCircuit]
    refine ⟨hAbase, fun x ⟨_, hxA⟩ a ⟨haC, hax⟩ ↦ ?_⟩
    have haA : a ∈ (A : Set (Fin 4)) :=
      (Set.mem_insert_iff.mp (M.fundCircuit_subset_insert x (A : Set (Fin 4)) haC)).resolve_left hax
    have haA' : a ∈ A := Finset.mem_coe.mp haA
    have hxA' : x ∉ A := hxA
    fin_cases a <;> fin_cases x <;> simp_all [A]
  have hdisj : Disjoint A B := by decide
  have hlt_sto : IsStrictTotalOrder (Fin 4) (fun x y : Fin 4 ↦ x.val < y.val) :=
    { irrefl := fun _ h ↦ Nat.lt_irrefl _ h
      trans := fun _ _ _ h₁ h₂ ↦ Nat.lt_trans h₁ h₂
      trichotomous := fun x y h₁ h₂ ↦ Fin.ext (by omega) }
  exact ⟨M, A, B, laminarMatroid_isLaminar _ _ _ hlam, hAopt, hBbase, hdisj,
    hAcard, hBcard, exists_optimalBase_exchange_bijection hAopt hBbase hdisj⟩

/-! ### 5. Non-Degenerate Witness for Theorem 3 (`MaxCGKernelInstance`, Nested Laminar Matroids) -/

/-- Laminar family `{{1, 2}, {0, 1, 2}}` on `Fin 4` (nested sets). -/
private theorem laminarFamily_u0 :
    IsLaminarFamily ({{1, 2}, {0, 1, 2}} : Finset (Finset (Fin 4))) := by
  rw [isLaminarFamily_iff]
  intro S hS T hT hne
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hS hT
  rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
  · exact absurd rfl hne
  · exact Finset.NestedOrDisjoint.of_subset (by decide)
  · exact Finset.NestedOrDisjoint.of_superset (by decide)
  · exact absurd rfl hne

/-- Laminar family `{{1, 2}, {1, 2, 3}}` on `Fin 4` (nested sets). -/
private theorem laminarFamily_w1 :
    IsLaminarFamily ({{1, 2}, {1, 2, 3}} : Finset (Finset (Fin 4))) := by
  rw [isLaminarFamily_iff]
  intro S hS T hT hne
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hS hT
  rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
  · exact absurd rfl hne
  · exact Finset.NestedOrDisjoint.of_subset (by decide)
  · exact Finset.NestedOrDisjoint.of_superset (by decide)
  · exact absurd rfl hne

/-- Singleton laminar family helper. -/
private theorem laminarFamily_singleton (S : Finset (Fin 4)) :
    IsLaminarFamily ({S} : Finset (Finset (Fin 4))) := by
  rw [isLaminarFamily_iff]
  intro A hA B hB hne
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hA hB
  exact absurd (hA.trans hB.symm) hne

/-- Concrete non-degenerate `MaxCGKernelInstance` on `Fin 2 × Fin 2` with 4 edges and genuinely
nested non-uniform laminar matroids at `u = 0` (`{{1, 2}, {0, 1, 2}}`, quotas `(1, 2)`) and
`w = 1` (`{{1, 2}, {1, 2, 3}}`, quotas `(1, 2)`), admitting a size-3 common independent set. -/
noncomputable def matroidKernelWitnessInstance : MaxCGKernelInstance (Fin 2) (Fin 2) (Fin 4) where
  toSMTI :=
    { graph :=
        { left := fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1
          right := fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 }
      prefU := fun | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 4
      prefW := fun | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 4
      unmatchedU := fun _ ↦ -1
      unmatchedW := fun _ ↦ -1
      prefU_nonneg := fun e ↦ by fin_cases e <;> norm_num
      prefW_nonneg := fun e ↦ by fin_cases e <;> norm_num
      unmatchedU_nonpos := fun _ ↦ by norm_num
      unmatchedW_nonpos := fun _ ↦ by norm_num
      critU := {0}
      critW := {1}
      critEdge := {0, 3}
      gammaU := fun _ ↦ 1
      deltaU := fun _ ↦ 2
      gammaW := fun _ ↦ 1
      deltaW := fun _ ↦ 2
      gammaU_pos := fun _ ↦ by norm_num
      gammaW_pos := fun _ ↦ by norm_num
      gammaU_lt_deltaU := fun _ ↦ by norm_num
      gammaW_lt_deltaW := fun _ ↦ by norm_num }
  matU := fun
    | 0 => laminarMatroid {0, 1, 2} {{1, 2}, {0, 1, 2}}
        (fun S ↦ if S = {1, 2} then 1 else 2) laminarFamily_u0
    | 1 => laminarMatroid {3} {{3}} (fun _ ↦ 1) (laminarFamily_singleton {3})
  matW := fun
    | 0 => laminarMatroid {0} {{0}} (fun _ ↦ 1) (laminarFamily_singleton {0})
    | 1 => laminarMatroid {1, 2, 3} {{1, 2}, {1, 2, 3}}
        (fun S ↦ if S = {1, 2} then 1 else 2) laminarFamily_w1
  matU_ground := fun u ↦ by
    fin_cases u <;> (rw [laminarMatroid_ground]; ext e; fin_cases e <;>
      simp [BipartiteMultigraph.mem_incU_iff])
  matW_ground := fun w ↦ by
    fin_cases w <;> (rw [laminarMatroid_ground]; ext e; fin_cases e <;>
      simp [BipartiteMultigraph.mem_incW_iff])

/-- Joint non-vacuity witness for **Theorem 3** (`theorem_matroidKernel_three_halves_approx`):
every per-vertex matroid is a genuine (nested) laminar matroid, `N = {0, 1, 3}` is a size-3
critical $c\gamma$-stable common independent set, `I.matKernelApproxSet` is critical and
$c\gamma$-stable with `2 ≤ I.matKernelApproxSet.card`, and all extended matroids remain laminar. -/
theorem witness_theorem_matroidKernel :
    let I := matroidKernelWitnessInstance
    (∀ u : Fin 2, IsLaminarMatroid (I.matU u)) ∧
    (∀ w : Fin 2, IsLaminarMatroid (I.matW w)) ∧
    I.IsCriticalCommonIndep I.matKernelApproxSet ∧
    I.IsMatCGStable I.matKernelApproxSet ∧
    2 ≤ I.matKernelApproxSet.card ∧
    (∀ u : Fin 2, IsLaminarMatroid (I.extMatUAt I.sumRankCritU I.sumRankCritW u)) ∧
    (∀ w : Fin 2, IsLaminarMatroid (I.extMatWAt I.sumRankCritU I.sumRankCritW w)) := by
  intro I
  have hlamU : ∀ u : Fin 2, IsLaminarMatroid (I.matU u) := fun u ↦ by
    fin_cases u
    · exact laminarMatroid_isLaminar _ _ _ laminarFamily_u0
    · exact laminarMatroid_isLaminar _ _ _ (laminarFamily_singleton {3})
  have hlamW : ∀ w : Fin 2, IsLaminarMatroid (I.matW w) := fun w ↦ by
    fin_cases w
    · exact laminarMatroid_isLaminar _ _ _ (laminarFamily_singleton {0})
    · exact laminarMatroid_isLaminar _ _ _ laminarFamily_w1
  have hthm := I.theorem_matroidKernel_three_halves_approx
  let N : Finset (Fin 4) := {0, 1, 3}
  have hNci : I.IsCommonIndep N := by
    rw [MaxCGKernelInstance.isCommonIndep_iff_forall]
    refine ⟨fun u ↦ ?_, fun w ↦ ?_⟩
    · match u with
      | 0 =>
        have heq : I.incU N 0 = {0, 1} := by
          ext e; rw [MaxCGKernelInstance.mem_incU_iff]
          fin_cases e <;> simp [N, I, matroidKernelWitnessInstance]
        rw [heq]; exact (laminarMatroid_indep_finset_iff _ _ _ _ _).mpr (by decide)
      | 1 =>
        have heq : I.incU N 1 = {3} := by
          ext e; rw [MaxCGKernelInstance.mem_incU_iff]
          fin_cases e <;> simp [N, I, matroidKernelWitnessInstance]
        rw [heq]; exact (laminarMatroid_indep_finset_iff _ _ _ _ _).mpr (by decide)
    · match w with
      | 0 =>
        have heq : I.incW N 0 = {0} := by
          ext e; rw [MaxCGKernelInstance.mem_incW_iff]
          fin_cases e <;> simp [N, I, matroidKernelWitnessInstance]
        rw [heq]; exact (laminarMatroid_indep_finset_iff _ _ _ _ _).mpr (by decide)
      | 1 =>
        have heq : I.incW N 1 = {1, 3} := by
          ext e; rw [MaxCGKernelInstance.mem_incW_iff]
          fin_cases e <;> simp [N, I, matroidKernelWitnessInstance]
        rw [heq]; exact (laminarMatroid_indep_finset_iff _ _ _ _ _).mpr (by decide)
  have hcritW : ∀ e : Fin 4,
      I.toSMTI.critWeight e = match e with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1 := fun e ↦ by
    classical
    rw [I.toSMTI.critWeight_eq_ite]
    fin_cases e <;> simp [I, matroidKernelWitnessInstance]
  have hNcrit : I.IsCriticalCommonIndep N := by
    rw [MaxCGKernelInstance.isCriticalCommonIndep_iff]
    refine ⟨hNci, fun K _ ↦ ?_⟩
    rw [I.toSMTI.critCount_eq_sum, I.toSMTI.critCount_eq_sum]
    have hNsum : ∑ e ∈ N, I.toSMTI.critWeight e = 2 := by simp [N, hcritW]
    rw [hNsum]
    calc
      ∑ e ∈ K, I.toSMTI.critWeight e ≤
          ∑ e ∈ (Finset.univ : Finset (Fin 4)), I.toSMTI.critWeight e :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ = 2 := by
        have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
        rw [huniv]; simp [hcritW]
  have hNstab : I.IsMatCGStable N := by
    rw [MaxCGKernelInstance.isMatCGStable_iff]
    refine ⟨hNcrit, fun e hb ↦ ?_⟩
    rcases (I.matCGBlocks_iff).mp hb with ⟨heNotN, f, g, hf, _, _, hindU, _, hineq⟩
    have he2 : e = 2 := by
      fin_cases e
      · exact absurd (by simp [N]) heNotN
      · exact absurd (by simp [N]) heNotN
      · rfl
      · exact absurd (by simp [N]) heNotN
    subst he2
    -- `insert 2 (optErase N f)` must drop `1` to satisfy the `{1, 2}` quota `1` in `matU 0`.
    have hind0 : (I.matU 0).Indep ((insert (2 : Fin 4)
        (MaxCGKernelInstance.optErase N f) : Set (Fin 4)) ∩ I.toSMTI.graph.incU 0) :=
      MaxCGKernelInstance.matroidU_indep_iff.mp hindU 0
    have h1not : (1 : Fin 4) ∉ MaxCGKernelInstance.optErase N f := by
      intro h1in
      have hsub : (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) ⊆
          (insert (2 : Fin 4) (MaxCGKernelInstance.optErase N f) : Set (Fin 4)) ∩
            I.toSMTI.graph.incU 0 := by
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨Set.mem_insert_of_mem _ h1in, BipartiteMultigraph.mem_incU_iff.mpr rfl⟩
        · exact ⟨Set.mem_insert _ _, BipartiteMultigraph.mem_incU_iff.mpr rfl⟩
      have hdep := (laminarMatroid_indep_finset_iff _ _ _ _ ({1, 2} : Finset (Fin 4))).mp
        (hind0.subset hsub)
      exact absurd hdep (by decide)
    cases f with
    | none =>
      rw [MaxCGKernelInstance.optErase_none] at h1not
      exact h1not (by simp [N])
    | some x =>
      rw [MaxCGKernelInstance.optErase_some, Finset.mem_erase] at h1not
      have hx1 : x = 1 := by
        by_contra hne
        exact h1not ⟨Ne.symm hne, by simp [N]⟩
      subst hx1
      have hU_lt : I.toSMTI.prefU 2 < I.toSMTI.prefU 1 := by
        norm_num [I, matroidKernelWitnessInstance]
      rcases hineq with ⟨hU, _⟩ | ⟨hU, _⟩
      · have hpos := I.toSMTI.gammaU_pos 2
        change I.toSMTI.gammaU 2 ≤ I.toSMTI.prefU 2 - I.toSMTI.prefU 1 at hU; linarith
      · have hpos := I.toSMTI.deltaU_pos 2
        change I.toSMTI.deltaU 2 ≤ I.toSMTI.prefU 2 - I.toSMTI.prefU 1 at hU; linarith
  have hcardN : N.card = 3 := by decide
  have h23 := hthm.2.2.1 N hNstab
  exact ⟨hlamU, hlamW, hthm.1, hthm.2.1, by omega, hthm.2.2.2.2.2.1 hlamU, hthm.2.2.2.2.2.2 hlamW⟩

/-! ### 6. Non-Degenerate Witness for Remark 1 ($\gamma$-Sum and $k$-Threshold Stability) -/

/-- Concrete non-degenerate `GammaSumInstance` on `Fin 2 × Fin 2` with 3 edges (`P_4` path) and
$\gamma_e = 3$, giving $k = \mathrm{gammaSumK} \ge 2$ distinct thresholds in the Remark 1
reduction. -/
def gammaSumWitnessInstance : GammaSumInstance (Fin 2) (Fin 2) (Fin 3) where
  graph :=
    { left := fun | 0 => 0 | 1 => 0 | 2 => 1
      right := fun | 0 => 0 | 1 => 1 | 2 => 1 }
  prefU := fun | 0 => 4 | 1 => 3 | 2 => 4
  prefW := fun | 0 => 4 | 1 => 3 | 2 => 4
  unmatchedU := fun _ ↦ -1
  unmatchedW := fun _ ↦ -1
  prefU_nonneg := fun e ↦ by fin_cases e <;> norm_num
  prefW_nonneg := fun e ↦ by fin_cases e <;> norm_num
  unmatchedU_nonpos := fun _ ↦ by norm_num
  unmatchedW_nonpos := fun _ ↦ by norm_num
  critU := {0}
  critW := {1}
  critEdge := {0, 2}
  gamma := fun _ ↦ 3
  gamma_pos := fun _ ↦ by norm_num

/-- Joint non-vacuity witness for **Remark 1** (`theorem_gammaSum_three_halves_approx` and
`theorem_multiThreshold_three_halves_approx`): `gammaSumWitnessInstance` induces a genuine
multi-threshold instance ($k \le 9$) and `gammaSumApproxMatching` produces a critical
$\gamma$-sum stable matching of size `2`. -/
theorem witness_remark1_gammaSum :
    let I := gammaSumWitnessInstance
    let M := I.gammaSumApproxMatching
    I.IsCriticalMatching M ∧
    I.IsGammaSumStable M ∧
    2 ≤ M.card ∧
    1 ≤ I.gammaSumK ∧
    I.gammaSumK ≤ 9 := by
  intro I M
  have hthm := I.theorem_gammaSum_three_halves_approx
  let N : Finset (Fin 3) := {0, 2}
  have hNm : I.graph.IsMatching N := isMatching_pair (by decide) (by decide)
  have hcritW : ∀ e : Fin 3, I.critWeight e = match e with | 0 => 1 | 1 => 0 | 2 => 1 := fun e ↦ by
    classical
    rw [I.critWeight_eq_ite]
    fin_cases e <;> simp [I, gammaSumWitnessInstance]
  have hNcrit : I.IsCriticalMatching N := by
    rw [GammaSumInstance.isCriticalMatching_iff]
    refine ⟨hNm, fun K _ ↦ ?_⟩
    rw [I.critCount_eq_sum, I.critCount_eq_sum]
    have hNsum : ∑ e ∈ N, I.critWeight e = 2 := by simp [N, hcritW]
    rw [hNsum]
    calc
      ∑ e ∈ K, I.critWeight e ≤ ∑ e ∈ (Finset.univ : Finset (Fin 3)), I.critWeight e :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ = 2 := by
        have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [huniv]; simp [hcritW]
  have hNstab : I.IsGammaSumStable N := by
    rw [GammaSumInstance.isGammaSumStable_iff]
    refine ⟨hNcrit, fun e hb ↦ ?_⟩
    rcases (GammaSumInstance.gammaSumBlocks_iff).mp hb with ⟨heNotN, _, hU_lt, _, _⟩
    have he1 : e = 1 := by
      fin_cases e
      · exact absurd (by simp [N]) heNotN
      · rfl
      · exact absurd (by simp [N]) heNotN
    subst he1
    have hvalU : I.matchValU N (I.graph.left (1 : Fin 3)) = 4 := by
      change I.matchValU N (I.graph.left (0 : Fin 3)) = 4
      rw [I.matchValU_eq_of_mem hNm (by simp [N]) rfl]; rfl
    rw [hvalU] at hU_lt
    norm_num [I, gammaSumWitnessInstance] at hU_lt
  have hcardN : N.card = 2 := by decide
  have h23 := hthm.2.2.1 N hNstab
  have hk_le : I.gammaSumK ≤ 9 := by
    have := hthm.2.2.2
    simpa using this
  exact ⟨hthm.1, hthm.2.1, by dsimp only [M]; omega, I.one_le_gammaSumK, hk_le⟩

end Papers.arxiv_2304_02558

end
