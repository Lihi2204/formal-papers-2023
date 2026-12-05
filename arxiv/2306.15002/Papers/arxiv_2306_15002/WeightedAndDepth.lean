module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Abbas, Oscar Gustafsson, "Integer
   Linear Programming Modeling of Addition Sequences With Additional Constraints for Evaluation
   of Power Terms", arXiv:2306.15002, https://arxiv.org/abs/2306.15002. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15002.BasicILP
public import Papers.arxiv_2306_15002.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Papers.arxiv_2306_15002.Bounds

/-!
# Sections III.B–III.C: Weighted Multiplier/Squarer Cost and Depth-Constrained ILP

Formalizes the weighted-cost and depth-constrained extensions of the ILP model from
Sections III.B and III.C of Muhammad Abbas and Oscar Gustafsson (`arXiv:2306.15002`,
`main.tex:124-163`):

* **Section III.B (`main.tex:124-141`)**:
  - Partition identity `ilpNumMultipliers_add_ilpNumSquarers` ($N_m + N_s = \sum_P y_{i,j}$) and
    the diagonal sum form `ilpNumSquarers_eq_sum_diag` of Eq. (5) (`main.tex:137`).
  - Exact optimization equivalence `minWeightedILP_eq_minWeightedDAG` between the weighted ILP
    objective $C_m N_m + C_s N_s$ and `minWeightedDAGCost T Cm Cs`.
  - Squarer maximization via weight selection (`main.tex:140`):
    `ilpWeightedCost_le_iff_squarers_ge_of_eq_obj` (for fixed length and $C_s < C_m$) and
    `lex_weights_minimize_ops_then_maximize_squarers` proving that $(C_m, C_s) = (n_r + 1, n_r)$
    lexicographically minimizes total length first and maximizes squarers second.
* **Section III.C (`main.tex:142-163`)**:
  - Big-$M$ decoding `IsDepthILPFeasible.depth_strict_of_y_eq_one` and unused-variable zeroing
    `IsDepthILPFeasible.d_eq_zero_of_x_eq_zero`.
  - Exact soundness and completeness between `IsDepthILPFeasible nMax dMax T` and depth-`≤ dMax`
    addition DAGs (`AdditionDAG.toDepthILP_feasible`, `IsDepthILPFeasible.toAdditionDAG_depth_le`,
    `minDepthILPObj_eq_minDepthBoundedOps`).
  - Exponential growth (`AdditionDAG.val_le_two_pow_nodeDepth`), validity of the repaired
    per-term depth lower bound `IsDepthILPFeasible.satisfiesDepthLowerBound`
    ($x_k \lceil \log_2 k \rceil \le d_k$), exact minimum depth feasibility characterization
    `exists_depthILP_iff_clog_le` ($d_{\min} = \lceil \log_2 n_r \rceil$), and depth-operator
    trade-off antitonicity `minDepthBoundedOps_antitone`.
  - Disproofs of the literal global-constant constraint `x_k * d_min ≤ d_k` (`main.tex:160-162`):
    `not_satisfiesLiteralDepthLowerBound` (already infeasible at $k = 1$ for all $n_r \ge 2$)
    and `not_satisfiesLiteralDepthLowerBoundGeTwo_at_dMin` (even restricted to $2 \le k \le n_r$,
    infeasible at $d_{\max} = d_{\min}$ for all $n_r \ge 3$).
-/

namespace Papers.arxiv_2306_15002

public section

/-! ### Section III.B: Multiplier/Squarer Decomposition and Weighted Cost (`main.tex:124-141`) -/

/-- Partition identity (`main.tex:136-137`): `N_m + N_s = ∑_{(i,j) ∈ P} y_{i,j}`. -/
theorem ilpNumMultipliers_add_ilpNumSquarers (nMax : ℕ) (y : ℕ × ℕ → ℕ) :
    ilpNumMultipliers nMax y + ilpNumSquarers nMax y = ilpObjY nMax y := by
  rw [ilpNumMultipliers_eq_sum, ilpNumSquarers_eq_sum, ilpObjY_eq_sum]
  simpa [add_comm] using Finset.sum_filter_add_sum_filter_not (s := pairSetP nMax)
    (p := fun p : ℕ × ℕ ↦ p.1 = p.2) (f := y)

/-- Diagonal sum form of Eq. (5) (`main.tex:137`): restricting to pairs `(k, k) ∈ P` (i.e.
`k ∈ K` with `2 * k ≤ nMax`), `N_s = ∑_{k ∈ K, 2k ≤ nMax} y_{k,k}`. -/
theorem ilpNumSquarers_eq_sum_diag (nMax : ℕ) (y : ℕ × ℕ → ℕ) :
    ilpNumSquarers nMax y =
      ∑ k ∈ (indexSetK nMax).filter (fun k ↦ 2 * k ≤ nMax), y (k, k) := by
  rw [ilpNumSquarers_eq_sum]
  symm
  refine Finset.sum_bij (fun k _ ↦ (k, k)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    have hkf := Finset.mem_filter.mp hk
    have hkK := mem_indexSetK_iff.mp hkf.1
    exact Finset.mem_filter.mpr ⟨mem_pairSetP_iff.mpr ⟨hkK.1, le_rfl, by omega⟩, rfl⟩
  · intro k₁ _ k₂ _ heq
    exact (Prod.mk.inj heq).1
  · intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpP := mem_pairSetP_iff.mp hpf.1
    refine ⟨p.1, Finset.mem_filter.mpr ⟨mem_indexSetK_iff.mpr ⟨hpP.1, by omega⟩, by omega⟩, ?_⟩
    exact Prod.ext rfl hpf.2

/-- Weighted cost preservation from `AdditionDAG` to Basic ILP. -/
theorem AdditionDAG.toILP_weightedCost_eq (G : AdditionDAG) {nMax : ℕ}
    (hbound : ∀ k ∈ G.nodes, k ≤ nMax) (Cm Cs : ℕ) :
    ilpWeightedCost nMax Cm Cs G.toILPY = G.weightedCost Cm Cs := by
  rw [ilpWeightedCost_eq, G.weightedCost_eq, G.toILP_numMultipliers_eq hbound,
    G.toILP_numSquarers_eq hbound]

/-- Weighted cost preservation from Basic ILP to `AdditionDAG`. -/
theorem IsBasicILPFeasible.toAdditionDAG_weightedCost_eq {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y)
    (Cm Cs : ℕ) :
    (h.toAdditionDAG hn).weightedCost Cm Cs = ilpWeightedCost nMax Cm Cs y := by
  rw [(h.toAdditionDAG hn).weightedCost_eq, ilpWeightedCost_eq,
    h.toAdditionDAG_numMultipliers_eq hn, h.toAdditionDAG_numSquarers_eq hn]

/-- Exact equivalence between the weighted ILP minimum and `minWeightedDAGCost T Cm Cs`
(`main.tex:128`). -/
theorem minWeightedILP_eq_minWeightedDAG {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} (hsub : T ⊆ indexSetK nMax) (Cm Cs : ℕ) :
    sInf { c : ℕ | ∃ x y, IsBasicILPFeasible nMax T x y ∧ ilpWeightedCost nMax Cm Cs y = c } =
      minWeightedDAGCost T Cm Cs := by
  have hboundT : ∀ t ∈ T, t ≤ nMax := fun t ht ↦ (mem_indexSetK_iff.mp (hsub ht)).2
  obtain ⟨G₀, hG₀, hG₀_le⟩ := exists_dag_computesSet hn hsub
  have hILP_ne : { c : ℕ | ∃ x y, IsBasicILPFeasible nMax T x y ∧
      ilpWeightedCost nMax Cm Cs y = c }.Nonempty :=
    ⟨ilpWeightedCost nMax Cm Cs G₀.toILPY, G₀.toILPX, G₀.toILPY,
      G₀.toBasicILP_feasible hG₀ hG₀_le, rfl⟩
  apply le_antisymm
  · obtain ⟨G, hG, hGcost⟩ := exists_dag_weightedCost_eq_min (T := T) (Cm := Cm) (Cs := Cs)
      ⟨G₀, hG₀⟩
    let Gt := G.truncate nMax hn
    have hcomp : Gt.ComputesSet T := G.truncate_computesSet hn hG hboundT
    have hle : ∀ k ∈ Gt.nodes, k ≤ nMax := fun k hk ↦ by
      rw [G.truncate_nodes] at hk
      exact (Finset.mem_filter.mp hk).2
    have hfeas := Gt.toBasicILP_feasible hcomp hle
    calc sInf { c : ℕ | ∃ x y, IsBasicILPFeasible nMax T x y ∧ ilpWeightedCost nMax Cm Cs y = c }
        ≤ ilpWeightedCost nMax Cm Cs Gt.toILPY := Nat.sInf_le ⟨Gt.toILPX, Gt.toILPY, hfeas, rfl⟩
      _ = Gt.weightedCost Cm Cs := Gt.toILP_weightedCost_eq hle Cm Cs
      _ ≤ G.weightedCost Cm Cs := G.truncate_weightedCost_le nMax hn Cm Cs
      _ = minWeightedDAGCost T Cm Cs := hGcost
  · apply le_csInf hILP_ne
    rintro c ⟨x, y, hfeas, rfl⟩
    rw [← hfeas.toAdditionDAG_weightedCost_eq hn Cm Cs]
    exact minWeightedDAGCost_le (hfeas.toAdditionDAG_computesSet hn hsub) Cm Cs

/-- For fixed total length and `Cs < Cm`, minimizing weighted cost `Cm * N_m + Cs * N_s` is
equivalent to maximizing the number of squarers `N_s` (`main.tex:127-140`). -/
theorem ilpWeightedCost_le_iff_squarers_ge_of_eq_obj {nMax Cm Cs : ℕ} (hC : Cs < Cm)
    {y₁ y₂ : ℕ × ℕ → ℕ} (heq : ilpObjY nMax y₁ = ilpObjY nMax y₂) :
    ilpWeightedCost nMax Cm Cs y₁ ≤ ilpWeightedCost nMax Cm Cs y₂ ↔
      ilpNumSquarers nMax y₂ ≤ ilpNumSquarers nMax y₁ := by
  have hp1 := ilpNumMultipliers_add_ilpNumSquarers nMax y₁
  have hp2 := ilpNumMultipliers_add_ilpNumSquarers nMax y₂
  rw [ilpWeightedCost_eq, ilpWeightedCost_eq]
  have h1 : (Cm * ilpNumMultipliers nMax y₁ + Cs * ilpNumSquarers nMax y₁ : ℤ) =
      (Cm : ℤ) * (ilpObjY nMax y₁ : ℤ) - ((Cm : ℤ) - (Cs : ℤ)) * (ilpNumSquarers nMax y₁ : ℤ) := by
    have : (ilpNumMultipliers nMax y₁ : ℤ) = (ilpObjY nMax y₁ : ℤ) - (ilpNumSquarers nMax y₁ : ℤ) :=
      by omega
    rw [this]; ring
  have h2 : (Cm * ilpNumMultipliers nMax y₂ + Cs * ilpNumSquarers nMax y₂ : ℤ) =
      (Cm : ℤ) * (ilpObjY nMax y₂ : ℤ) - ((Cm : ℤ) - (Cs : ℤ)) * (ilpNumSquarers nMax y₂ : ℤ) := by
    have : (ilpNumMultipliers nMax y₂ : ℤ) = (ilpObjY nMax y₂ : ℤ) - (ilpNumSquarers nMax y₂ : ℤ) :=
      by omega
    rw [this]; ring
  have hdiff : (0 : ℤ) < (Cm : ℤ) - (Cs : ℤ) := by omega
  constructor
  · intro hle
    have hleZ : (Cm * ilpNumMultipliers nMax y₁ + Cs * ilpNumSquarers nMax y₁ : ℤ) ≤
        (Cm * ilpNumMultipliers nMax y₂ + Cs * ilpNumSquarers nMax y₂ : ℤ) := by
      exact_mod_cast hle
    rw [h1, h2, heq] at hleZ
    have : (ilpNumSquarers nMax y₂ : ℤ) ≤ (ilpNumSquarers nMax y₁ : ℤ) := by nlinarith [hdiff]
    exact_mod_cast this
  · intro hge
    have hgeZ : (ilpNumSquarers nMax y₂ : ℤ) ≤ (ilpNumSquarers nMax y₁ : ℤ) := by
      exact_mod_cast hge
    have hleZ : (Cm * ilpNumMultipliers nMax y₁ + Cs * ilpNumSquarers nMax y₁ : ℤ) ≤
        (Cm * ilpNumMultipliers nMax y₂ + Cs * ilpNumSquarers nMax y₂ : ℤ) := by
      rw [h1, h2, heq]
      nlinarith [hdiff, hgeZ]
    exact_mod_cast hleZ

/-- Every feasible Basic ILP solution satisfies `ilpObjY nMax y < nMax` (when `1 ≤ nMax`). -/
theorem IsBasicILPFeasible.ilpObjY_lt_nMax {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y) :
    ilpObjY nMax y < nMax := by
  have hrel := h.ilpObjY_add_one_eq_ilpObjX hn
  have hXle : ilpObjX nMax x ≤ nMax := by
    rw [ilpObjX_eq_sum]
    calc ∑ k ∈ indexSetK nMax, x k ≤ ∑ _k ∈ indexSetK nMax, 1 :=
          Finset.sum_le_sum fun k hk ↦ h.x_binary k hk
      _ = (indexSetK nMax).card := by simp
      _ = nMax := by
          rw [indexSetK_eq_Icc, Nat.card_Icc]
          omega
  omega

/-- Exact lexicographic weight selection (`main.tex:140`): choosing `Cm = nMax + 1` and
`Cs = nMax` orders feasible solutions first by total length `ilpObjY` (ascending) and, among
equal-length solutions, by squarer count `ilpNumSquarers` (descending). -/
theorem lex_weights_minimize_ops_then_maximize_squarers {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x₁ x₂ : ℕ → ℕ} {y₁ y₂ : ℕ × ℕ → ℕ}
    (h₁ : IsBasicILPFeasible nMax T x₁ y₁) (h₂ : IsBasicILPFeasible nMax T x₂ y₂) :
    ilpWeightedCost nMax (nMax + 1) nMax y₁ ≤ ilpWeightedCost nMax (nMax + 1) nMax y₂ ↔
      ilpObjY nMax y₁ < ilpObjY nMax y₂ ∨
        (ilpObjY nMax y₁ = ilpObjY nMax y₂ ∧ ilpNumSquarers nMax y₂ ≤ ilpNumSquarers nMax y₁) := by
  have hp1 := ilpNumMultipliers_add_ilpNumSquarers nMax y₁
  have hp2 := ilpNumMultipliers_add_ilpNumSquarers nMax y₂
  have hlt1 := h₁.ilpObjY_lt_nMax hn
  have hlt2 := h₂.ilpObjY_lt_nMax hn
  have hw1 : ilpWeightedCost nMax (nMax + 1) nMax y₁ =
      nMax * ilpObjY nMax y₁ + ilpNumMultipliers nMax y₁ := by
    rw [ilpWeightedCost_eq, ← hp1]; ring
  have hw2 : ilpWeightedCost nMax (nMax + 1) nMax y₂ =
      nMax * ilpObjY nMax y₂ + ilpNumMultipliers nMax y₂ := by
    rw [ilpWeightedCost_eq, ← hp2]; ring
  rw [hw1, hw2]
  constructor
  · intro hle
    rcases lt_trichotomy (ilpObjY nMax y₁) (ilpObjY nMax y₂) with hlt | heq | hgt
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      rw [heq] at hle
      omega
    · exfalso
      have hge : nMax * (ilpObjY nMax y₂ + 1) ≤ nMax * ilpObjY nMax y₁ :=
        Nat.mul_le_mul_left nMax hgt
      have : nMax * (ilpObjY nMax y₂ + 1) = nMax * ilpObjY nMax y₂ + nMax := by ring
      omega
  · rintro (hlt | ⟨heq, hsq⟩)
    · have hge : nMax * (ilpObjY nMax y₁ + 1) ≤ nMax * ilpObjY nMax y₂ :=
        Nat.mul_le_mul_left nMax hlt
      have : nMax * (ilpObjY nMax y₁ + 1) = nMax * ilpObjY nMax y₁ + nMax := by ring
      omega
    · rw [heq]
      omega

/-- Any feasible solution minimizing the lexicographic weighted objective `(nMax + 1) * N_m +
nMax * N_s` attains both minimum length `minSeqLength T` and maximum squarer count among all
minimum-length feasible solutions (`main.tex:140`). -/
theorem lex_weights_optimal_min_length_and_max_squarers {nMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} (hsub : T ⊆ indexSetK nMax)
    {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} (h : IsBasicILPFeasible nMax T x y)
    (hopt : ∀ x' y', IsBasicILPFeasible nMax T x' y' →
      ilpWeightedCost nMax (nMax + 1) nMax y ≤ ilpWeightedCost nMax (nMax + 1) nMax y') :
    ilpObjY nMax y = minSeqLength T ∧
      ∀ x' y', IsBasicILPFeasible nMax T x' y' → ilpObjY nMax y' = minSeqLength T →
        ilpNumSquarers nMax y' ≤ ilpNumSquarers nMax y := by
  have hmin_le : ∀ x' y', IsBasicILPFeasible nMax T x' y' → ilpObjY nMax y ≤ ilpObjY nMax y' := by
    intro x' y' h'
    have hlex := (lex_weights_minimize_ops_then_maximize_squarers hn h h').mp (hopt x' y' h')
    rcases hlex with hlt | ⟨heq, _⟩ <;> omega
  have hlen : ilpObjY nMax y = minSeqLength T := by
    rw [← minBasicILPObj_eq_minSeqLength hn hsub]
    exact le_antisymm (le_minBasicILPObj ⟨x, y, h⟩ hmin_le) (minBasicILPObj_le h)
  refine ⟨hlen, fun x' y' h' heq' ↦ ?_⟩
  have hlex := (lex_weights_minimize_ops_then_maximize_squarers hn h h').mp (hopt x' y' h')
  rcases hlex with hlt | ⟨_, hsq⟩
  · omega
  · exact hsq

/-! ### Section III.C: Depth-Constrained ILP Equivalence and Minimum Depth (`main.tex:142-163`) -/

/-- Every depth variable in a feasible depth-ILP solution is bounded by `dMax`. -/
theorem IsDepthILPFeasible.d_le_dMax {nMax dMax : ℕ} {T : Finset ℕ}
    {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} {d : ℕ → ℤ}
    (h : IsDepthILPFeasible nMax dMax T x y d) {k : ℕ} (hk : k ∈ indexSetK nMax) :
    d k ≤ (dMax : ℤ) := by
  have hk' := mem_indexSetK_iff.mp hk
  by_cases h1 : k = 1
  · subst h1
    rw [h.d_one]
    exact Nat.cast_nonneg dMax
  · have hk2 : k ∈ indexSetKGeTwo nMax := mem_indexSetKGeTwo_iff.mpr ⟨by omega, hk'.2⟩
    have hle := h.d_le_dMax_mul_x k hk2
    have hbin : (x k : ℤ) ≤ 1 := by exact_mod_cast h.basic.x_binary k hk
    nlinarith [Nat.cast_nonneg (α := ℤ) dMax]

/-- Unused-variable zeroing (`main.tex:154-157`): if `2 ≤ k ≤ nMax` and `x k = 0`, then
`d k = 0`. -/
theorem IsDepthILPFeasible.d_eq_zero_of_x_eq_zero {nMax dMax : ℕ} {T : Finset ℕ}
    {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} {d : ℕ → ℤ}
    (h : IsDepthILPFeasible nMax dMax T x y d) {k : ℕ} (hk : k ∈ indexSetKGeTwo nMax)
    (hx : x k = 0) : d k = 0 := by
  have hk' := mem_indexSetKGeTwo_iff.mp hk
  have hge := h.d_nonneg k (mem_indexSetK_iff.mpr ⟨by omega, hk'.2⟩)
  have hle := h.d_le_dMax_mul_x k hk
  rw [hx] at hle
  simp only [Nat.cast_zero, mul_zero] at hle
  omega

/-- Big-$M$ decoding (`main.tex:146, 150`): whenever `y (i, j) = 1`, both `d i + 1 ≤ d (i + j)`
and `d j + 1 ≤ d (i + j)`. -/
theorem IsDepthILPFeasible.depth_strict_of_y_eq_one {nMax dMax : ℕ} {T : Finset ℕ}
    {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} {d : ℕ → ℤ}
    (h : IsDepthILPFeasible nMax dMax T x y d) {p : ℕ × ℕ} (hp : p ∈ pairSetP nMax)
    (hy : y p = 1) :
    d p.1 + 1 ≤ d (p.1 + p.2) ∧ d p.2 + 1 ≤ d (p.1 + p.2) := by
  have hp' := mem_pairSetP_iff.mp hp
  have hkK : p.1 + p.2 ∈ indexSetK nMax := mem_indexSetK_iff.mpr ⟨by omega, hp'.2.2⟩
  have hp_sum : p ∈ pairsSummingTo nMax (p.1 + p.2) := mem_pairsSummingTo_iff.mpr ⟨hp, rfl⟩
  have h1 := h.depth_fst (p.1 + p.2) hkK p hp_sum
  have h2 := h.depth_snd (p.1 + p.2) hkK p hp_sum
  rw [hy] at h1 h2
  simp only [Nat.cast_one, sub_self, zero_mul, add_zero] at h1 h2
  omega

/-- Soundness of the depth-ILP variables: for every active node `k`, the combinatorial DAG depth
`nodeDepth k` is at most `d k`. -/
theorem IsDepthILPFeasible.nodeDepth_le_d {nMax dMax : ℕ} (hn : 1 ≤ nMax) {T : Finset ℕ}
    {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} {d : ℕ → ℤ}
    (h : IsDepthILPFeasible nMax dMax T x y d) :
    ∀ k ∈ (h.basic.toAdditionDAG hn).nodes,
      ((h.basic.toAdditionDAG hn).nodeDepth k : ℤ) ≤ d k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases h1 : k = 1
    · subst h1
      rw [(h.basic.toAdditionDAG hn).nodeDepth_one, h.d_one]
      simp
    · rw [(h.basic.toAdditionDAG hn).nodeDepth_of_mem_ne_one hk h1]
      set G := h.basic.toAdditionDAG hn
      have hv := G.parents_valid k hk h1
      have hlt := G.parents_lt hk h1
      have hkle : k ≤ nMax := h.basic.toAdditionDAG_le_nMax hn hk
      have hpP : G.parents k ∈ pairSetP nMax :=
        mem_pairSetP_iff.mpr ⟨G.pos_of_mem _ hv.1, hv.2.2.1, by omega⟩
      have hy1 : y (G.parents k) = 1 :=
        (h.basic.toAdditionDAG_parents_eq_iff hn hpP).mp
          ⟨hv.2.2.2.symm ▸ hk, hv.2.2.2.symm ▸ h1, by rw [hv.2.2.2]⟩
      have hstrict := h.depth_strict_of_y_eq_one hpP hy1
      rw [hv.2.2.2] at hstrict
      have ih1 := ih (G.parents k).1 hlt.1 hv.1
      have ih2 := ih (G.parents k).2 hlt.2 hv.2.1
      push_cast
      omega

/-- Soundness: the `AdditionDAG` extracted from a feasible depth-ILP solution has depth at most
`dMax`. -/
theorem IsDepthILPFeasible.toAdditionDAG_depth_le {nMax dMax : ℕ} (hn : 1 ≤ nMax) {T : Finset ℕ}
    {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} {d : ℕ → ℤ}
    (h : IsDepthILPFeasible nMax dMax T x y d) :
    (h.basic.toAdditionDAG hn).depth ≤ dMax := by
  rw [AdditionDAG.depth_le_iff]
  intro k hk
  have h1 := h.nodeDepth_le_d hn k hk
  have hkK : k ∈ indexSetK nMax := ((h.basic.mem_toAdditionDAG_iff hn k).mp hk).1
  have h2 := h.d_le_dMax hkK
  exact_mod_cast le_trans h1 h2

/-- Integer depth assignment `d_k` induced by an `AdditionDAG` (`0` for `k = 1` and for
inactive nodes `k ∉ G.nodes`). -/
def AdditionDAG.toILPD (G : AdditionDAG) (k : ℕ) : ℤ :=
  (G.nodeDepth k : ℤ)

/-- Completeness of the depth-constrained ILP (`main.tex:142-157`): every `AdditionDAG`
computing `T` with nodes `≤ nMax` and depth `≤ dMax` yields a feasible depth-ILP solution. -/
theorem AdditionDAG.toDepthILP_feasible (G : AdditionDAG) {nMax dMax : ℕ} {T : Finset ℕ}
    (hT : G.ComputesSet T) (hbound : ∀ k ∈ G.nodes, k ≤ nMax) (hdepth : G.depth ≤ dMax) :
    IsDepthILPFeasible nMax dMax T G.toILPX G.toILPY G.toILPD where
  basic := G.toBasicILP_feasible hT hbound
  d_nonneg := fun k _ ↦ Nat.cast_nonneg _
  d_one := by dsimp [AdditionDAG.toILPD]; simp
  depth_fst := fun k _ p hp ↦ by
    have hp_mem := mem_pairsSummingTo_iff.mp hp
    have hp_sum : p.1 + p.2 = k := hp_mem.2
    dsimp [AdditionDAG.toILPD]
    by_cases hy1 : G.toILPY p = 1
    · rw [hy1]
      have hc := (G.toILPY_eq_one_iff p).mp hy1
      rw [hp_sum] at hc
      have hnd := G.nodeDepth_of_mem_ne_one hc.1 hc.2.1
      rw [hc.2.2] at hnd
      simp only [Nat.cast_one, sub_self, zero_mul, add_zero]
      have : G.nodeDepth p.1 + 1 ≤ G.nodeDepth k := by omega
      exact_mod_cast (by omega : (G.nodeDepth p.1 : ℤ) ≤ (G.nodeDepth k : ℤ) - 1)
    · have hy0 : G.toILPY p = 0 := by
        have hbin := (G.toBasicILP_feasible hT hbound).y_binary p hp_mem.1
        omega
      rw [hy0]
      have hd1 : G.nodeDepth p.1 ≤ dMax := by
        by_cases hm : p.1 ∈ G.nodes
        · exact le_trans (G.nodeDepth_le_depth hm) hdepth
        · rw [G.nodeDepth_of_not_mem hm]
          exact Nat.zero_le _
      have hd1Z : (G.nodeDepth p.1 : ℤ) ≤ (dMax : ℤ) := by exact_mod_cast hd1
      have hdk0 : (0 : ℤ) ≤ (G.nodeDepth k : ℤ) := Nat.cast_nonneg _
      simp only [Nat.cast_zero]
      linarith [hd1Z, hdk0]
  depth_snd := fun k _ p hp ↦ by
    have hp_mem := mem_pairsSummingTo_iff.mp hp
    have hp_sum : p.1 + p.2 = k := hp_mem.2
    dsimp [AdditionDAG.toILPD]
    by_cases hy1 : G.toILPY p = 1
    · rw [hy1]
      have hc := (G.toILPY_eq_one_iff p).mp hy1
      rw [hp_sum] at hc
      have hnd := G.nodeDepth_of_mem_ne_one hc.1 hc.2.1
      rw [hc.2.2] at hnd
      simp only [Nat.cast_one, sub_self, zero_mul, add_zero]
      have : G.nodeDepth p.2 + 1 ≤ G.nodeDepth k := by omega
      exact_mod_cast (by omega : (G.nodeDepth p.2 : ℤ) ≤ (G.nodeDepth k : ℤ) - 1)
    · have hy0 : G.toILPY p = 0 := by
        have hbin := (G.toBasicILP_feasible hT hbound).y_binary p hp_mem.1
        omega
      rw [hy0]
      have hd2 : G.nodeDepth p.2 ≤ dMax := by
        by_cases hm : p.2 ∈ G.nodes
        · exact le_trans (G.nodeDepth_le_depth hm) hdepth
        · rw [G.nodeDepth_of_not_mem hm]
          exact Nat.zero_le _
      have hd2Z : (G.nodeDepth p.2 : ℤ) ≤ (dMax : ℤ) := by exact_mod_cast hd2
      have hdk0 : (0 : ℤ) ≤ (G.nodeDepth k : ℤ) := Nat.cast_nonneg _
      simp only [Nat.cast_zero]
      linarith [hd2Z, hdk0]
  d_le_dMax_mul_x := fun k _ ↦ by
    dsimp [AdditionDAG.toILPD]
    by_cases hm : k ∈ G.nodes
    · rw [(G.toILPX_eq_one_iff k).mpr hm]
      simp only [Nat.cast_one, mul_one]
      exact_mod_cast le_trans (G.nodeDepth_le_depth hm) hdepth
    · rw [G.toILPX_eq_zero_of_not_mem hm, G.nodeDepth_of_not_mem hm]
      simp

/-- Exact optimization equivalence for the depth-constrained ILP (`main.tex:142-157`). -/
theorem minDepthILPObj_eq_minDepthBoundedOps {nMax dMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} (hsub : T ⊆ indexSetK nMax)
    (hfeas_dag : ∃ G : AdditionDAG, G.ComputesSet T ∧ G.depth ≤ dMax) :
    sInf { v : ℕ | ∃ x y d, IsDepthILPFeasible nMax dMax T x y d ∧ ilpObjY nMax y = v } =
      minDepthBoundedOps T dMax := by
  have hboundT : ∀ t ∈ T, t ≤ nMax := fun t ht ↦ (mem_indexSetK_iff.mp (hsub ht)).2
  obtain ⟨G₀, hG₀, hG₀d⟩ := hfeas_dag
  let G₀t := G₀.truncate nMax hn
  have hG₀t_comp : G₀t.ComputesSet T := G₀.truncate_computesSet hn hG₀ hboundT
  have hG₀t_le : ∀ k ∈ G₀t.nodes, k ≤ nMax := fun k hk ↦ by
    rw [G₀.truncate_nodes] at hk
    exact (Finset.mem_filter.mp hk).2
  have hG₀t_d : G₀t.depth ≤ dMax := le_trans (G₀.truncate_depth_le nMax hn) hG₀d
  have hILP_ne : { v : ℕ | ∃ x y d, IsDepthILPFeasible nMax dMax T x y d ∧
      ilpObjY nMax y = v }.Nonempty :=
    ⟨ilpObjY nMax G₀t.toILPY, G₀t.toILPX, G₀t.toILPY, G₀t.toILPD,
      G₀t.toDepthILP_feasible hG₀t_comp hG₀t_le hG₀t_d, rfl⟩
  apply le_antisymm
  · obtain ⟨G, hG, hGd, hGops⟩ := exists_dag_depth_ops_eq_min ⟨G₀, hG₀, hG₀d⟩
    let Gt := G.truncate nMax hn
    have hcomp : Gt.ComputesSet T := G.truncate_computesSet hn hG hboundT
    have hle : ∀ k ∈ Gt.nodes, k ≤ nMax := fun k hk ↦ by
      rw [G.truncate_nodes] at hk
      exact (Finset.mem_filter.mp hk).2
    have hd : Gt.depth ≤ dMax := le_trans (G.truncate_depth_le nMax hn) hGd
    have hfeas := Gt.toDepthILP_feasible hcomp hle hd
    calc sInf { v : ℕ | ∃ x y d, IsDepthILPFeasible nMax dMax T x y d ∧ ilpObjY nMax y = v }
        ≤ ilpObjY nMax Gt.toILPY := Nat.sInf_le ⟨Gt.toILPX, Gt.toILPY, Gt.toILPD, hfeas, rfl⟩
      _ = Gt.ops := Gt.toILP_objY_eq_ops hle
      _ ≤ G.ops := G.truncate_ops_le nMax hn
      _ = minDepthBoundedOps T dMax := hGops
  · apply le_csInf hILP_ne
    rintro v ⟨x, y, d, hfeas, rfl⟩
    rw [← hfeas.basic.toAdditionDAG_ops_eq hn]
    exact minDepthBoundedOps_le (hfeas.basic.toAdditionDAG_computesSet hn hsub)
      (hfeas.toAdditionDAG_depth_le hn)

/-! ### Exponential Growth, Repaired Depth Lower Bound, and Exact `d_min = ⌈log₂ n_r⌉` -/

/-- Every node `k` of an `AdditionDAG` satisfies `k ≤ 2 ^ G.nodeDepth k`. -/
theorem AdditionDAG.val_le_two_pow_nodeDepth (G : AdditionDAG) :
    ∀ k ∈ G.nodes, k ≤ 2 ^ G.nodeDepth k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases h1 : k = 1
    · subst h1
      simp
    · rw [G.nodeDepth_of_mem_ne_one hk h1]
      have hv := G.parents_valid k hk h1
      have hlt := G.parents_lt hk h1
      have h1_le : (G.parents k).1 ≤ 2 ^ G.nodeDepth (G.parents k).1 := ih _ hlt.1 hv.1
      have h2_le : (G.parents k).2 ≤ 2 ^ G.nodeDepth (G.parents k).2 := ih _ hlt.2 hv.2.1
      set m := max (G.nodeDepth (G.parents k).1) (G.nodeDepth (G.parents k).2)
      have hp1 : 2 ^ G.nodeDepth (G.parents k).1 ≤ 2 ^ m :=
        Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      have hp2 : 2 ^ G.nodeDepth (G.parents k).2 ≤ 2 ^ m :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      have hpow : 2 ^ m + 2 ^ m = 2 ^ (1 + m) := by
        rw [add_comm 1 m, pow_succ]
        omega
      omega

/-- Every active node `k` (`x k = 1`) in a feasible depth-ILP solution satisfies
`k ≤ 2 ^ (d k).toNat`. -/
theorem IsDepthILPFeasible.val_le_two_pow_d {nMax dMax : ℕ} (hn : 1 ≤ nMax) {T : Finset ℕ}
    {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} {d : ℕ → ℤ}
    (h : IsDepthILPFeasible nMax dMax T x y d) {k : ℕ} (hk : k ∈ indexSetK nMax)
    (hx : x k = 1) :
    k ≤ 2 ^ (d k).toNat := by
  have hkG : k ∈ (h.basic.toAdditionDAG hn).nodes :=
    (h.basic.mem_toAdditionDAG_iff hn k).mpr ⟨hk, hx⟩
  have h1 := (h.basic.toAdditionDAG hn).val_le_two_pow_nodeDepth k hkG
  have h2 := h.nodeDepth_le_d hn k hkG
  have hnonneg := h.d_nonneg k hk
  have hle_nat : (h.basic.toAdditionDAG hn).nodeDepth k ≤ (d k).toNat := by omega
  exact le_trans h1 (Nat.pow_le_pow_right (by decide) hle_nat)

/-- Validity of the repaired per-term depth lower bound (`main.tex:160-162`):
every feasible depth-ILP solution satisfies `x_k * ⌈log₂ k⌉ ≤ d_k` for all `k ∈ K`. -/
theorem IsDepthILPFeasible.satisfiesDepthLowerBound {nMax dMax : ℕ} (hn : 1 ≤ nMax)
    {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} {d : ℕ → ℤ}
    (h : IsDepthILPFeasible nMax dMax T x y d) :
    SatisfiesDepthLowerBound nMax x d := by
  rw [satisfiesDepthLowerBound_iff]
  intro k hk
  have hbin := h.basic.x_binary k hk
  by_cases hx0 : x k = 0
  · rw [hx0]
    simp only [Nat.cast_zero, zero_mul]
    exact h.d_nonneg k hk
  · have hx1 : x k = 1 := by omega
    rw [hx1]
    simp only [Nat.cast_one, one_mul]
    have hpow := h.val_le_two_pow_d hn hk hx1
    have hclog : Nat.clog 2 k ≤ (d k).toNat := (Nat.clog_le_iff_le_pow (by decide)).mpr hpow
    have hnonneg := h.d_nonneg k hk
    omega

/-- Minimum depth lower bound (`main.tex:162`): whenever `nMax ∈ T`, any feasible depth-ILP
solution requires `⌈log₂ nMax⌉ ≤ dMax`. -/
theorem IsDepthILPFeasible.clog_le_dMax {nMax dMax : ℕ} (hn : 1 ≤ nMax) {T : Finset ℕ}
    (hmax : nMax ∈ T) {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} {d : ℕ → ℤ}
    (h : IsDepthILPFeasible nMax dMax T x y d) :
    Nat.clog 2 nMax ≤ dMax := by
  have hlb := (satisfiesDepthLowerBound_iff nMax x d).mp (h.satisfiesDepthLowerBound hn)
    nMax (mem_indexSetK_iff.mpr ⟨hn, le_rfl⟩)
  rw [h.basic.target_eq nMax hmax] at hlb
  simp only [Nat.cast_one, one_mul] at hlb
  have hub := h.d_le_dMax (mem_indexSetK_iff.mpr ⟨hn, le_rfl⟩)
  exact_mod_cast le_trans hlb hub

private def fullDepthDAGAux : ∀ D : ℕ,
    { G : AdditionDAG // G.nodes = Finset.Icc 1 (2 ^ D) ∧ G.depth ≤ D }
  | 0 =>
    ⟨AdditionDAG.trivial,
      by rw [AdditionDAG.trivial_nodes]; decide,
      by
        rw [AdditionDAG.depth_le_iff, AdditionDAG.trivial_nodes]
        intro k hk
        simp only [Finset.mem_singleton] at hk
        subst hk
        simp⟩
  | D + 1 =>
    let r := fullDepthDAGAux D
    let G := r.1
    have hGn : G.nodes = Finset.Icc 1 (2 ^ D) := r.2.1
    have hGd : G.depth ≤ D := r.2.2
    let G' : AdditionDAG :=
      { nodes := Finset.Icc 1 (2 ^ (D + 1))
        one_mem := Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow _ _ (by decide)⟩
        pos_of_mem := fun k hk ↦ (Finset.mem_Icc.mp hk).1
        parents := fun k ↦
          if k ≤ 2 ^ D then G.parents k
          else if k ≤ 2 ^ (D + 1) then (k - 2 ^ D, 2 ^ D)
          else (0, 0)
        parents_valid := fun k hk hne ↦ by
          have hk' := Finset.mem_Icc.mp hk
          have hpow_le : 2 ^ D ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ D)
          have : 2 ^ (D + 1) = 2 ^ D + 2 ^ D := by rw [pow_succ]; omega
          split_ifs with hle1 hle2
          · have hkG : k ∈ G.nodes := by
              rw [hGn]; exact Finset.mem_Icc.mpr ⟨hk'.1, hle1⟩
            have hv := G.parents_valid k hkG hne
            rw [hGn] at hv
            have h1 := Finset.mem_Icc.mp hv.1
            have h2 := Finset.mem_Icc.mp hv.2.1
            exact ⟨Finset.mem_Icc.mpr ⟨h1.1, le_trans h1.2 hpow_le⟩,
              Finset.mem_Icc.mpr ⟨h2.1, le_trans h2.2 hpow_le⟩, hv.2.2.1, hv.2.2.2⟩
          · have h2D_pos : 1 ≤ 2 ^ D := Nat.one_le_pow _ _ (by decide)
            exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              Finset.mem_Icc.mpr ⟨h2D_pos, hpow_le⟩, by omega, by omega⟩
          · exact absurd hk'.2 hle2
        parents_default := fun k hk ↦ by
          have hpow_le : 2 ^ D ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ D)
          split_ifs with hle1 hle2
          · apply G.parents_default
            rw [hGn]
            rcases hk with hnot | rfl
            · left
              intro hmem
              have hm := Finset.mem_Icc.mp hmem
              exact hnot (Finset.mem_Icc.mpr ⟨hm.1, le_trans hm.2 hpow_le⟩)
            · exact Or.inr rfl
          · exfalso
            rcases hk with hnot | rfl
            · exact hnot (Finset.mem_Icc.mpr ⟨by omega, hle2⟩)
            · have : 1 ≤ 2 ^ D := Nat.one_le_pow _ _ (by decide)
              omega
          · rfl }
    have hagree : ∀ k, k ∈ G.nodes → G'.nodeDepth k = G.nodeDepth k := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        intro hkD
        by_cases h1 : k = 1
        · subst h1; simp
        · have hk' : 1 ≤ k ∧ k ≤ 2 ^ D := Finset.mem_Icc.mp (hGn ▸ hkD)
          have hpow_le : 2 ^ D ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ D)
          have hkD1 : k ∈ G'.nodes := Finset.mem_Icc.mpr ⟨hk'.1, le_trans hk'.2 hpow_le⟩
          rw [G'.nodeDepth_of_mem_ne_one hkD1 h1, G.nodeDepth_of_mem_ne_one hkD h1]
          have hpar : G'.parents k = G.parents k := by
            dsimp only [G']
            simp [hk'.2]
          rw [hpar]
          have hv := G.parents_valid k hkD h1
          have hlt := G.parents_lt hkD h1
          rw [ihk _ hlt.1 hv.1, ihk _ hlt.2 hv.2.1]
    have hG'd : G'.depth ≤ D + 1 := by
      rw [AdditionDAG.depth_le_iff]
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      by_cases hleD : k ≤ 2 ^ D
      · have hkD : k ∈ G.nodes := by rw [hGn]; exact Finset.mem_Icc.mpr ⟨hk'.1, hleD⟩
        rw [hagree k hkD]
        exact le_trans (le_trans (G.nodeDepth_le_depth hkD) hGd) (Nat.le_succ D)
      · have hne1 : k ≠ 1 := by
          have : 1 ≤ 2 ^ D := Nat.one_le_pow _ _ (by decide)
          omega
        rw [G'.nodeDepth_of_mem_ne_one hk hne1]
        have hpar : G'.parents k = (k - 2 ^ D, 2 ^ D) := by
          dsimp only [G']
          simp [hleD, hk'.2]
        rw [hpar]
        have : 2 ^ (D + 1) = 2 ^ D + 2 ^ D := by rw [pow_succ]; omega
        have hp1_mem : k - 2 ^ D ∈ G.nodes := by
          rw [hGn]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hp2_mem : 2 ^ D ∈ G.nodes := by
          rw [hGn]; exact Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ (by decide), le_rfl⟩
        rw [hagree _ hp1_mem, hagree _ hp2_mem]
        have hd1 := le_trans (G.nodeDepth_le_depth hp1_mem) hGd
        have hd2 := le_trans (G.nodeDepth_le_depth hp2_mem) hGd
        omega
    ⟨G', rfl, hG'd⟩

/-- Full binary-splitting `AdditionDAG` computing all integers `1, ..., 2 ^ D` in depth `≤ D`. -/
def AdditionDAG.fullDepthDAG (D : ℕ) : AdditionDAG :=
  (fullDepthDAGAux D).1

/-- Nodes of `AdditionDAG.fullDepthDAG D` are exactly `{1, ..., 2 ^ D}`. -/
theorem AdditionDAG.fullDepthDAG_nodes (D : ℕ) :
    (AdditionDAG.fullDepthDAG D).nodes = Finset.Icc 1 (2 ^ D) :=
  (fullDepthDAGAux D).2.1

/-- `AdditionDAG.fullDepthDAG D` has depth at most `D`. -/
theorem AdditionDAG.fullDepthDAG_depth_le (D : ℕ) :
    (AdditionDAG.fullDepthDAG D).depth ≤ D :=
  (fullDepthDAGAux D).2.2

/-- Achievability of `d_min = ⌈log₂ nMax⌉`: every `T ⊆ K` admits an `AdditionDAG` with nodes
in `K` and depth at most `Nat.clog 2 nMax`. -/
theorem exists_dag_at_dMin {nMax : ℕ} (hn : 1 ≤ nMax) {T : Finset ℕ}
    (hsub : T ⊆ indexSetK nMax) :
    ∃ G : AdditionDAG, G.ComputesSet T ∧ (∀ k ∈ G.nodes, k ≤ nMax) ∧
      G.depth ≤ Nat.clog 2 nMax := by
  let G := (AdditionDAG.fullDepthDAG (Nat.clog 2 nMax)).truncate nMax hn
  have hpow : nMax ≤ 2 ^ Nat.clog 2 nMax := Nat.le_pow_clog (by decide) nMax
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [AdditionDAG.computesSet_iff]
    intro t ht
    have ht' := mem_indexSetK_iff.mp (hsub ht)
    dsimp only [G]
    rw [AdditionDAG.truncate_nodes, Finset.mem_filter, AdditionDAG.fullDepthDAG_nodes]
    exact ⟨Finset.mem_Icc.mpr ⟨ht'.1, le_trans ht'.2 hpow⟩, ht'.2⟩
  · intro k hk
    dsimp only [G] at hk
    rw [AdditionDAG.truncate_nodes] at hk
    exact (Finset.mem_filter.mp hk).2
  · exact le_trans ((AdditionDAG.fullDepthDAG (Nat.clog 2 nMax)).truncate_depth_le nMax hn)
      (AdditionDAG.fullDepthDAG_depth_le (Nat.clog 2 nMax))

/-- Exact minimum-depth characterization (`main.tex:162`): when `nMax ∈ T ⊆ K` (`1 ≤ nMax`),
the depth-constrained ILP is feasible if and only if `⌈log₂ nMax⌉ ≤ dMax`. -/
theorem exists_depthILP_iff_clog_le {nMax dMax : ℕ} (hn : 1 ≤ nMax) {T : Finset ℕ}
    (hsub : T ⊆ indexSetK nMax) (hmax : nMax ∈ T) :
    (∃ x y d, IsDepthILPFeasible nMax dMax T x y d) ↔ Nat.clog 2 nMax ≤ dMax := by
  constructor
  · rintro ⟨x, y, d, h⟩
    exact h.clog_le_dMax hn hmax
  · intro hle
    obtain ⟨G, hcomp, hbound, hdepth⟩ := exists_dag_at_dMin hn hsub
    exact ⟨G.toILPX, G.toILPY, G.toILPD,
      G.toDepthILP_feasible hcomp hbound (le_trans hdepth hle)⟩

/-- Depth-operator trade-off monotonicity (`main.tex:172`): relaxing the allowed depth
`d₁ ≤ d₂` (above `d_min`) monotonically decreases or preserves the minimum operator count. -/
theorem minDepthBoundedOps_antitone {nMax d₁ d₂ : ℕ} (hn : 1 ≤ nMax) {T : Finset ℕ}
    (hsub : T ⊆ indexSetK nMax) (hd₁ : Nat.clog 2 nMax ≤ d₁) (hle : d₁ ≤ d₂) :
    minDepthBoundedOps T d₂ ≤ minDepthBoundedOps T d₁ := by
  obtain ⟨G₀, hG₀, _, hG₀d⟩ := exists_dag_at_dMin hn hsub
  obtain ⟨G, hG, hGd, hGops⟩ := exists_dag_depth_ops_eq_min ⟨G₀, hG₀, le_trans hG₀d hd₁⟩
  rw [← hGops]
  exact minDepthBoundedOps_le hG (le_trans hGd hle)

/-! ### Disproofs of Literal Depth Lower Bound `x_k * d_min ≤ d_k` (`main.tex:160-162`) -/

/-- Disproof of the literal depth lower bound (`main.tex:160-162`) quantified over all `k ∈ K`:
for every `nMax ≥ 2`, `k = 1` gives `1 * ⌈log₂ nMax⌉ ≤ d 1 = 0`, which is impossible. -/
theorem not_satisfiesLiteralDepthLowerBound {nMax dMax : ℕ} (hn : 2 ≤ nMax) {T : Finset ℕ}
    {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} {d : ℕ → ℤ}
    (h : IsDepthILPFeasible nMax dMax T x y d) :
    ¬ SatisfiesLiteralDepthLowerBound nMax x d := by
  intro hlit
  have h1 := (satisfiesLiteralDepthLowerBound_iff nMax x d).mp hlit 1
    (mem_indexSetK_iff.mpr ⟨le_rfl, by omega⟩)
  rw [h.basic.x_one, h.d_one] at h1
  simp only [Nat.cast_one, one_mul] at h1
  have hclog : 1 ≤ Nat.clog 2 nMax := by
    by_contra h0
    have hz : Nat.clog 2 nMax = 0 := Nat.eq_zero_of_not_pos (fun hpos ↦ h0 hpos)
    have hle : nMax ≤ 2 ^ 0 := hz ▸ Nat.le_pow_clog (by decide) nMax
    omega
  omega

/-- Stronger disproof of the literal depth lower bound (`main.tex:160-162`): even when restricted
to `2 ≤ k ≤ nMax`, using the global constant `d_min = ⌈log₂ nMax⌉` makes the minimum-depth
setting `dMax = d_min` infeasible for every `nMax ≥ 3` with `nMax ∈ T`. -/
theorem not_satisfiesLiteralDepthLowerBoundGeTwo_at_dMin {nMax : ℕ} (hn : 3 ≤ nMax)
    {T : Finset ℕ} (hmax : nMax ∈ T) {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ} {d : ℕ → ℤ}
    (h : IsDepthILPFeasible nMax (Nat.clog 2 nMax) T x y d) :
    ¬ SatisfiesLiteralDepthLowerBoundGeTwo nMax x d := by
  intro hlit
  have hn2 : nMax ∈ indexSetKGeTwo nMax := mem_indexSetKGeTwo_iff.mpr ⟨by omega, le_rfl⟩
  have hxn : x nMax = 1 := h.basic.target_eq nMax hmax
  obtain ⟨p, ⟨hp_sum, hyp1⟩, _⟩ := h.basic.existsUnique_parent hn2 hxn
  have hp_mem := mem_pairsSummingTo_iff.mp hp_sum
  have hp_P := mem_pairSetP_iff.mp hp_mem.1
  have hp2_ge2 : 2 ≤ p.2 := by omega
  have hp2_K2 : p.2 ∈ indexSetKGeTwo nMax := mem_indexSetKGeTwo_iff.mpr ⟨hp2_ge2, by omega⟩
  have hp2_K : p.2 ∈ indexSetK nMax := mem_indexSetK_iff.mpr ⟨by omega, by omega⟩
  have hxp2 : x p.2 = 1 := by
    have hav := h.basic.avail_snd p hp_mem.1
    have hbin := h.basic.x_binary p.2 hp2_K
    omega
  have hdp2 := (satisfiesLiteralDepthLowerBoundGeTwo_iff nMax x d).mp hlit p.2 hp2_K2
  rw [hxp2] at hdp2
  simp only [Nat.cast_one, one_mul] at hdp2
  have hstrict := h.depth_strict_of_y_eq_one hp_mem.1 hyp1
  rw [hp_mem.2] at hstrict
  have hdn_le := h.d_le_dMax (mem_indexSetK_iff.mpr ⟨by omega, le_rfl⟩)
  omega

end

end Papers.arxiv_2306_15002
