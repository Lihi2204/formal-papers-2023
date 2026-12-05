module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jing, Markus Meister, "A fast
   algorithm for All-Pairs-Shortest-Paths suitable for neural networks", arXiv:2308.07403,
   https://arxiv.org/abs/2308.07403. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07403.Unweighted

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix

/-!
# Positive Integer and Positive Real Weighted Directed Graphs (`arXiv:2308.07403`)

This module formalizes Sections 2.2 and 2.3 (and Eq. (2)) of Zeyu Jing and Markus Meister
(`arXiv:2308.07403`):

* **Section 2.2 (Positive integer weights)**:
  * Matrix-power walk expansion `[(X(γ))^k]_{ij} = ∑_d M_{ij}^{(k,d)} γ^d`
    (`intWeightStepMatrix_pow_apply`, `main.tex:231`).
  * Walk-count bound `intWalkCount W d i j ≤ Δ^d` (`intWalkCount_le_maxOutDeg_pow`) and total
    resolvent series `Y_{ij}(γ) = ∑' d, N_{ij}^{(d)} γ^d` (`intResolvent_hasSum_intWalkCount`,
    Eq. (11) / `eq:Y-series-integer`).
  * Bridge to `Cslib.Algorithms.ShortestPaths.IsShortestDistances` (`isShortestDistances_int`) and
    exact global recovery `⌈R_{ij}(γ)⌉ = D_{ij}` (`intResolvent_brackets_of_bound`,
    `exists_gamma_globallyCorrect_intWeighted`, Eqs. (13)–(14) / `main.tex:261-268`), plus the
    integer-weight counterexample for literal Eq. (`eq:gamma-max-integer`).
* **Section 2.3 & Eq. (2) (Positive real weights and `γ → 0⁺` limit)**:
  * Bridge to `Cslib.Algorithms.ShortestPaths.IsShortestDistances` (`isShortestDistances_real`) and
    walk-weight expansion `[(X(γ))^k]_{ij} = ∑_{l} γ^{wt(l)}` (`realWeightStepMatrix_pow_apply`,
    `realResolvent_hasSum_walks`, Eq. (`eq:Y-series-positive`)).
  * Exact asymptotic dominance `Y_{ij}(γ) / γ^{D_{ij}} → N_{ij}^{(D_{ij})}` as `γ → 0⁺`
    (`tendsto_realResolvent_div_rpow_dist`, generalizing `main.tex:281` to arbitrary multiplicity).
  * Convergence of the R-distance `R_{ij}(γ) → D_{ij}` as `γ → 0⁺` for every reachable pair in any
    finite positive-real-weighted directed graph (`tendsto_weightedRDist_zero`,
    `tendsto_unweightedRDist_zero`, Eqs. (`eq:zero-gamma-limit`),
    (`eq:distance function-positive`)).
-/

public section

namespace Papers.arxiv_2308_07403

open Matrix MinTropical Filter Topology

variable {V : Type*}

private lemma untopD_some_nat (d n : ℕ) : WithTop.untopD d (WithTop.some n) = n :=
  rfl

private lemma untopD_coe_nat (d n : ℕ) : WithTop.untopD d (n : WithTop ℕ) = n :=
  rfl

private lemma untopD_coe_real (d r : ℝ) : WithTop.untopD d (r : WithTop ℝ) = r :=
  rfl

/-! ### 1. Entrywise nonnegative domination for `Matrix.perronRoot` -/

/-- Entrywise comparison for powers of nonnegative matrices. -/
private lemma pow_entrywise_le_of_nonneg [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    ∀ k : ℕ, ∀ i j : V, 0 ≤ (A ^ k) i j ∧ (A ^ k) i j ≤ (B ^ k) i j
  | 0, i, j => by
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | k + 1, i, j => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine ⟨Finset.sum_nonneg fun v _ => mul_nonneg (pow_entrywise_le_of_nonneg hA hAB k i v).1
        (hA v j),
      Finset.sum_le_sum fun v _ => mul_le_mul (pow_entrywise_le_of_nonneg hA hAB k i v).2 (hAB v j)
        (hA v j) ((pow_entrywise_le_of_nonneg hA hAB k i v).1.trans
          (pow_entrywise_le_of_nonneg hA hAB k i v).2)⟩

private lemma map_ofReal_pow_mat [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (k : ℕ) :
    (M.map Complex.ofReal : Matrix V V ℂ) ^ k = (M ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

/-- Entrywise nonnegative comparison for `Matrix.perronRoot`: if `0 ≤ A ≤ B` entrywise, then
`Matrix.perronRoot A ≤ Matrix.perronRoot B`. -/
theorem perronRoot_le_of_entrywise_le_nonneg [Fintype V]
    {A B : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    Matrix.perronRoot A ≤ Matrix.perronRoot B := by
  classical
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius]
  refine gelfandRadius_le_of_norm_pow_le (C := 1) fun k => ?_
  rw [one_mul, map_ofReal_pow_mat, map_ofReal_pow_mat,
    Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  exact_mod_cast Finset.sup_mono_fun fun i _ => Finset.sum_le_sum fun j _ => by
    have ⟨h0, hle⟩ := pow_entrywise_le_of_nonneg hA hAB k i j
    rw [← NNReal.coe_le_coe]
    simp only [Matrix.map_apply, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg h0,
      Real.norm_of_nonneg (h0.trans hle)]
    exact hle

/-! ### 2. Positive-integer-weighted directed graphs (Section 2.2, `main.tex:197-269`) -/

/-- A walk has finite integer weight iff it follows edges of `intSupportDigraph W`. -/
theorem intWalkWeight_ne_top_iff (W : Matrix V V (WithTop ℕ)) :
    ∀ {j : V} {l : List V},
      intWalkWeight W j l ≠ ⊤ ↔ IsDirectedWalk (intSupportDigraph W) j l
  | j, [] => by simp
  | j, v :: l => by
    rw [intWalkWeight_cons, isDirectedWalk_cons, intSupportDigraph_adj_iff, WithTop.add_ne_top,
      intWalkWeight_ne_top_iff W]

/-- Under positive integer edge weights, every walk of finite weight `d` has length at most `d`. -/
theorem length_le_of_intWalkWeight_eq {W : Matrix V V (WithTop ℕ)} (hW : IsPosNatWeight W) :
    ∀ {j : V} {l : List V} {d : ℕ}, intWalkWeight W j l = (d : WithTop ℕ) → l.length ≤ d
  | j, [], d, h => by simp
  | j, v :: l, d, h => by
    rw [intWalkWeight_cons] at h
    cases hw : W v j with
    | top =>
      rw [hw, WithTop.top_add] at h
      exact absurd h WithTop.top_ne_coe
    | coe w =>
      cases hr : intWalkWeight W v l with
      | top =>
        rw [hw, hr, WithTop.add_top] at h
        exact absurd h WithTop.top_ne_coe
      | coe r =>
        rw [hw, hr, ← WithTop.coe_add] at h
        have hd : w + r = d := WithTop.coe_injective h
        have hw_pos : 0 < w := hW.pos hw
        have hlen := length_le_of_intWalkWeight_eq hW hr
        rw [List.length_cons]
        omega

/-- Under positive integer weights, `M_{ij}^{(k, d)} = 0` whenever `d < k`. -/
theorem intWalkCountStep_eq_zero_of_lt [Fintype V] [DecidableEq V]
    {W : Matrix V V (WithTop ℕ)} (hW : IsPosNatWeight W) {k d : ℕ} (hdk : d < k) (i j : V) :
    intWalkCountStep W k d i j = 0 := by
  rw [intWalkCountStep_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro l hl hwt
  have hlen : l.length = k := ((mem_walksOfLen_iff (intSupportDigraph W)).mp hl).1
  have hle := length_le_of_intWalkWeight_eq hW hwt
  omega

/-- Maximum finite edge weight in an integer-weighted matrix `W`. -/
def maxFiniteIntEdgeWeight [Fintype V] (W : Matrix V V (WithTop ℕ)) : ℕ :=
  Finset.univ.sup fun p : V × V => (W p.1 p.2).untopD 0

/-- Every valid walk of length `k` has integer weight at most `k * maxFiniteIntEdgeWeight W`. -/
private lemma intWalkWeight_le_length_mul [Fintype V] (W : Matrix V V (WithTop ℕ)) :
    ∀ {j : V} {l : List V}, IsDirectedWalk (intSupportDigraph W) j l →
      (intWalkWeight W j l).untopD 0 ≤ l.length * maxFiniteIntEdgeWeight W
  | j, [], _ => by simp
  | j, v :: l, h => by
    obtain ⟨hstep, hrest⟩ := (isDirectedWalk_cons (intSupportDigraph W) j v l).mp h
    rw [intSupportDigraph_adj_iff] at hstep
    have hrest_ne : intWalkWeight W v l ≠ ⊤ :=
      (intWalkWeight_ne_top_iff W).mpr hrest
    lift W v j to ℕ using hstep with w hw
    lift intWalkWeight W v l to ℕ using hrest_ne with r hr
    have hw_le : w ≤ maxFiniteIntEdgeWeight W := by
      have hsup := Finset.le_sup
        (f := fun p : V × V => (W p.1 p.2).untopD 0) (Finset.mem_univ (v, j))
      rw [← hw] at hsup
      exact hsup
    have ih := intWalkWeight_le_length_mul W hrest
    rw [← hr, untopD_some_nat] at ih
    rw [intWalkWeight_cons, ← hw, ← hr, ← WithTop.coe_add, untopD_some_nat, List.length_cons,
      Nat.add_mul, one_mul]
    omega

/-- Powers of the integer-weighted step matrix sum `γ^{wt(l)}` over all `k`-step walks. -/
theorem intWeightStepMatrix_pow_apply_sum_walks [Fintype V] [DecidableEq V]
    (W : Matrix V V (WithTop ℕ)) (γ : ℝ) :
    ∀ (k : ℕ) (i j : V),
      ((intWeightStepMatrix W γ) ^ k) i j =
        ∑ l ∈ walksOfLen (intSupportDigraph W) k j i, γ ^ ((intWalkWeight W j l).untopD 0)
  | 0, i, j => by
    rw [pow_zero, Matrix.one_apply, walksOfLen_zero]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply, walksOfLen_succ, Finset.sum_biUnion]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [intWeightStepMatrix_pow_apply_sum_walks W γ k i v]
      by_cases hadj : (intSupportDigraph W).Adj j v
      · simp only [hadj, ↓reduceIte]
        rw [intSupportDigraph_adj_iff] at hadj
        lift W v j to ℕ using hadj with w hw
        rw [intWeightStepMatrix_apply_coe W γ hw.symm, Finset.sum_mul,
          Finset.sum_image (fun _ _ _ _ heq => (List.cons.inj heq).2)]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hwalk : IsDirectedWalk (intSupportDigraph W) v l :=
          ((mem_walksOfLen_iff (intSupportDigraph W)).mp hl).2.1
        have hl_ne : intWalkWeight W v l ≠ ⊤ := (intWalkWeight_ne_top_iff W).mpr hwalk
        lift intWalkWeight W v l to ℕ using hl_ne with r hr
        rw [intWalkWeight_cons, ← hw, ← hr, ← WithTop.coe_add, untopD_some_nat, untopD_some_nat,
          pow_add, mul_comm]
      · simp only [hadj, ↓reduceIte]
        rw [intSupportDigraph_adj_iff, not_not] at hadj
        rw [intWeightStepMatrix_apply_top W γ hadj, mul_zero]
    · intro v₁ _ v₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro l hl₁ hl₂
      rw [Finset.mem_image] at hl₁ hl₂
      rcases hl₁ with ⟨l₁, _, rfl⟩
      rcases hl₂ with ⟨l₂, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

/-- Grouped weight expansion of `[(X(γ))^k]_{ij}` (`main.tex:231`):
`[(X(γ))^k]_{ij} = ∑_{d ≤ k W_max} M_{ij}^{(k,d)} γ^d`. -/
theorem intWeightStepMatrix_pow_apply [Fintype V] [DecidableEq V]
    (W : Matrix V V (WithTop ℕ)) (γ : ℝ) (k : ℕ) (i j : V) :
    ((intWeightStepMatrix W γ) ^ k) i j =
      ∑ d ∈ Finset.range (k * maxFiniteIntEdgeWeight W + 1),
        (intWalkCountStep W k d i j : ℝ) * γ ^ d := by
  rw [intWeightStepMatrix_pow_apply_sum_walks]
  have hmaps : ∀ l ∈ walksOfLen (intSupportDigraph W) k j i,
      (intWalkWeight W j l).untopD 0 ∈ Finset.range (k * maxFiniteIntEdgeWeight W + 1) := by
    intro l hl
    obtain ⟨hlen, hwalk, _⟩ := (mem_walksOfLen_iff (intSupportDigraph W)).mp hl
    rw [Finset.mem_range]
    have hle := intWalkWeight_le_length_mul W hwalk
    rw [hlen] at hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hfilter :
      (walksOfLen (intSupportDigraph W) k j i).filter
        (fun l => (intWalkWeight W j l).untopD 0 = d) =
      (walksOfLen (intSupportDigraph W) k j i).filter
        (fun l => intWalkWeight W j l = (d : WithTop ℕ)) := by
    ext l
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hl
    have hwalk := ((mem_walksOfLen_iff (intSupportDigraph W)).mp hl).2.1
    have hne : intWalkWeight W j l ≠ ⊤ := (intWalkWeight_ne_top_iff W).mpr hwalk
    lift intWalkWeight W j l to ℕ using hne with r hr
    rw [untopD_some_nat]
    exact ⟨fun h => by subst h; rfl, fun h => WithTop.coe_injective h⟩
  rw [hfilter, intWalkCountStep_eq_card]
  have hconst : ∀ l ∈ (walksOfLen (intSupportDigraph W) k j i).filter
      (fun l => intWalkWeight W j l = (d : WithTop ℕ)),
      γ ^ ((intWalkWeight W j l).untopD 0) = γ ^ d := by
    intro l hl
    rw [(Finset.mem_filter.mp hl).2, untopD_coe_nat]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Step-decomposition of `intWalkCount W d i j` for `d ≥ 1`. -/
private lemma intWalkCount_succ_eq [Fintype V] [DecidableEq V]
    {W : Matrix V V (WithTop ℕ)} (hW : IsPosNatWeight W) (d : ℕ) (i j : V) :
    intWalkCount W (d + 1) i j =
      ∑ v ∈ Finset.univ.filter (fun v => (intSupportDigraph W).Adj j v),
        if (W v j).untopD 0 ≤ d + 1 then
          intWalkCount W (d + 1 - (W v j).untopD 0) i v
        else 0 := by
  have hstep_zero : intWalkCountStep W 0 (d + 1) i j = 0 := by
    rw [intWalkCountStep_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l hl hwt
    have hlen : l.length = 0 := ((mem_walksOfLen_iff (intSupportDigraph W)).mp hl).1
    cases l with
    | nil =>
      rw [intWalkWeight_nil] at hwt
      have h0 : (0 : ℕ) = d + 1 := WithTop.coe_injective hwt
      omega
    | cons _ _ => simp at hlen
  have hstep_succ : ∀ k : ℕ, intWalkCountStep W (k + 1) (d + 1) i j =
      ∑ v ∈ Finset.univ.filter (fun v => (intSupportDigraph W).Adj j v),
        if (W v j).untopD 0 ≤ d + 1 then
          intWalkCountStep W k (d + 1 - (W v j).untopD 0) i v
        else 0 := by
    intro k
    rw [intWalkCountStep_eq_card, walksOfLen_succ, Finset.filter_biUnion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hadj : (intSupportDigraph W).Adj j v := (Finset.mem_filter.mp hv).2
      rw [intSupportDigraph_adj_iff] at hadj
      lift W v j to ℕ using hadj with w hw
      split_ifs with hle
      · simp only [untopD_some_nat] at hle ⊢
        rw [intWalkCountStep_eq_card, Finset.filter_image,
          Finset.card_image_of_injective _ List.cons_injective]
        refine congrArg Finset.card ?_
        ext l
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro hl
        have hwalk := ((mem_walksOfLen_iff (intSupportDigraph W)).mp hl).2.1
        have hl_ne : intWalkWeight W v l ≠ ⊤ := (intWalkWeight_ne_top_iff W).mpr hwalk
        lift intWalkWeight W v l to ℕ using hl_ne with r hr
        rw [intWalkWeight_cons, ← hw, ← hr, ← WithTop.coe_add]
        constructor
        · intro heq
          have : w + r = d + 1 := WithTop.coe_injective heq
          have : r = d + 1 - w := by omega
          subst this
          rfl
        · intro heq
          have : r = d + 1 - w := WithTop.coe_injective heq
          have : w + r = d + 1 := by omega
          rw [this]
          rfl
      · simp only [untopD_some_nat] at hle
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro l hl hwt
        rcases Finset.mem_image.mp hl with ⟨l', hl', rfl⟩
        have hwalk := ((mem_walksOfLen_iff (intSupportDigraph W)).mp hl').2.1
        have hl_ne : intWalkWeight W v l' ≠ ⊤ := (intWalkWeight_ne_top_iff W).mpr hwalk
        lift intWalkWeight W v l' to ℕ using hl_ne with r hr
        rw [intWalkWeight_cons, ← hw, ← hr, ← WithTop.coe_add] at hwt
        have heq : w + r = d + 1 := WithTop.coe_injective hwt
        omega
    · intro v₁ _ v₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro l hl₁ hl₂
      have hm₁ := (Finset.mem_filter.mp hl₁).1
      have hm₂ := (Finset.mem_filter.mp hl₂).1
      rcases Finset.mem_image.mp hm₁ with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp hm₂ with ⟨l₂, _, heq⟩
      exact hne (List.cons.inj heq).1.symm
  rw [intWalkCount_eq_sum, Finset.sum_range_succ', hstep_zero, add_zero]
  have hrew : ∑ k ∈ Finset.range (d + 1), intWalkCountStep W (k + 1) (d + 1) i j =
      ∑ v ∈ Finset.univ.filter (fun v => (intSupportDigraph W).Adj j v),
        ∑ k ∈ Finset.range (d + 1),
          if (W v j).untopD 0 ≤ d + 1 then
            intWalkCountStep W k (d + 1 - (W v j).untopD 0) i v
          else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hstep_succ k
  rw [hrew]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hadj : (intSupportDigraph W).Adj j v := (Finset.mem_filter.mp hv).2
  rw [intSupportDigraph_adj_iff] at hadj
  lift W v j to ℕ using hadj with w hw
  have hw_pos : 0 < w := hW.pos hw.symm
  by_cases hle : WithTop.untopD 0 (WithTop.some w) ≤ d + 1
  · simp only [hle, ↓reduceIte]
    rw [untopD_some_nat] at hle ⊢
    rw [intWalkCount_eq_sum]
    have hsub_le : d + 1 - w + 1 ≤ d + 1 := by omega
    refine (Finset.sum_subset (Finset.range_mono hsub_le) ?_).symm
    intro k hk hnot
    rw [Finset.mem_range] at hk hnot
    exact intWalkCountStep_eq_zero_of_lt hW (by omega) i v
  · simp only [hle, ↓reduceIte, Finset.sum_const_zero]

/-- Sharp exponential bound on integer-weighted walk counts:
`intWalkCount W d i j ≤ (maxOutDeg (intSupportDigraph W)) ^ d` for all `d : ℕ`. -/
theorem intWalkCount_le_maxOutDeg_pow [Fintype V] [DecidableEq V]
    {W : Matrix V V (WithTop ℕ)} (hW : IsPosNatWeight W) (d : ℕ) (i j : V) :
    intWalkCount W d i j ≤ maxOutDeg (intSupportDigraph W) ^ d := by
  induction d using Nat.strong_induction_on generalizing j with
  | _ d ih =>
    cases d with
    | zero =>
      rw [intWalkCount_eq_sum, Finset.sum_range_one, intWalkCountStep_eq_card, walksOfLen_zero,
        pow_zero]
      by_cases h : j = i
      · subst h
        simp only [↓reduceIte]
        exact (Finset.card_filter_le _ _).trans (by simp)
      · simp [h]
    | succ d =>
      rw [intWalkCount_succ_eq hW]
      set Δ := maxOutDeg (intSupportDigraph W)
      rcases Nat.eq_zero_or_pos Δ with hΔ0 | hΔpos
      · have hempty : Finset.univ.filter (fun v => (intSupportDigraph W).Adj j v) = ∅ := by
          have hcard : (Finset.univ.filter fun w => (intSupportDigraph W).Adj j w).card ≤ Δ :=
            outDeg_le_maxOutDeg (intSupportDigraph W) j
          rw [hΔ0] at hcard
          exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        rw [hempty, Finset.sum_empty]
        exact Nat.zero_le _
      · calc ∑ v ∈ Finset.univ.filter (fun v => (intSupportDigraph W).Adj j v),
              (if (W v j).untopD 0 ≤ d + 1 then
                intWalkCount W (d + 1 - (W v j).untopD 0) i v else 0)
            ≤ ∑ _v ∈ Finset.univ.filter (fun v => (intSupportDigraph W).Adj j v), Δ ^ d := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hadj : (intSupportDigraph W).Adj j v := (Finset.mem_filter.mp hv).2
              rw [intSupportDigraph_adj_iff] at hadj
              lift W v j to ℕ using hadj with w hw
              have hw_pos : 0 < w := hW.pos hw.symm
              split_ifs with hle
              · simp only [untopD_some_nat] at hle ⊢
                calc intWalkCount W (d + 1 - w) i v
                    ≤ Δ ^ (d + 1 - w) := ih (d + 1 - w) (by omega) v
                  _ ≤ Δ ^ d := Nat.pow_le_pow_right hΔpos (by omega)
              · exact Nat.zero_le _
          _ = (Finset.univ.filter (fun v => (intSupportDigraph W).Adj j v)).card * Δ ^ d := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ Δ * Δ ^ d := Nat.mul_le_mul_right _ (outDeg_le_maxOutDeg (intSupportDigraph W) j)
          _ = Δ ^ (d + 1) := (pow_succ' Δ d).symm

/-- Bridge to `Cslib.Algorithms.ShortestPaths.IsShortestDistances` for integer-weighted
digraphs. -/
theorem isShortestDistances_int [Fintype V] [DecidableEq V] (W : Matrix V V (WithTop ℕ)) :
    Cslib.Algorithms.ShortestPaths.IsShortestDistances (intTropMatrix W)
      (Matrix.of fun j i => MinTropical.trop (intDist W i j)) := by
  have h := Cslib.Algorithms.ShortestPaths.isShortestDistances_one_add_pow
    (noNegCycle_intTropMatrix W) le_rfl
  have heq : (Matrix.of fun j i => MinTropical.trop (intDist W i j)) =
      (1 + intTropMatrix W) ^ (Fintype.card V - 1) := by
    ext j i
    simp [intDist_eq_untrop]
  rwa [heq]

/-- Shortest-path distance characterization for positive integer weights (`main.tex:205,249`):
`D_{ij} = d` iff `N_{ij}^{(d)} > 0` and `N_{ij}^{(d')} = 0` for all `d' < d`. -/
theorem intDist_eq_coe_iff [Fintype V] [DecidableEq V]
    {W : Matrix V V (WithTop ℕ)} (hW : IsPosNatWeight W) (i j : V) (d : ℕ) :
    intDist W i j = (d : WithTop ℕ) ↔
      0 < intWalkCount W d i j ∧ ∀ d' < d, intWalkCount W d' i j = 0 := by
  have hsd := isShortestDistances_int W j i
  have hpos_iff : ∀ r : ℕ, 0 < intWalkCount W r i j ↔
      ∃ l : List V, l.getLastD j = i ∧ intWalkWeight W j l = (r : WithTop ℕ) := by
    intro r
    rw [intWalkCount_eq_sum, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    constructor
    · rintro ⟨k, _, hkpos⟩
      rw [intWalkCountStep_eq_card, Finset.card_pos] at hkpos
      obtain ⟨l, hl⟩ := hkpos
      obtain ⟨hlmem, hwt⟩ := Finset.mem_filter.mp hl
      exact ⟨l, ((mem_walksOfLen_iff (intSupportDigraph W)).mp hlmem).2.2, hwt⟩
    · rintro ⟨l, hlast, hwt⟩
      have hlen_le := length_le_of_intWalkWeight_eq hW hwt
      have hwalk : IsDirectedWalk (intSupportDigraph W) j l :=
        (intWalkWeight_ne_top_iff W).mp (by rw [hwt]; exact WithTop.coe_ne_top)
      refine ⟨l.length, Finset.mem_range.mpr (by omega), ?_⟩
      rw [intWalkCountStep_eq_card, Finset.card_pos]
      exact ⟨l, Finset.mem_filter.mpr
        ⟨(mem_walksOfLen_iff (intSupportDigraph W)).mpr ⟨rfl, hwalk, hlast⟩, hwt⟩⟩
  constructor
  · intro hd
    have hpow_ne : ((1 + intTropMatrix W) ^ (Fintype.card V - 1)) j i ≠ 0 := by
      intro h0
      have htop : intDist W i j = ⊤ := by
        rw [intDist_eq_untrop, h0, MinTropical.untrop_zero]
      rw [hd] at htop
      exact WithTop.coe_ne_top htop
    rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow
        (intTropMatrix W) (Fintype.card V - 1) j i with h0 | ⟨l, _, hlast, hw⟩
    · exact absurd h0 hpow_ne
    · have hwt : intWalkWeight W j l = (d : WithTop ℕ) := by
        rw [intWalkWeight_eq_untrop, hw, ← intDist_eq_untrop, hd]
      refine ⟨(hpos_iff d).mpr ⟨l, hlast, hwt⟩, ?_⟩
      intro d' hd'
      by_contra hne
      obtain ⟨l', hl'last, hl'wt⟩ := (hpos_iff d').mp (Nat.pos_of_ne_zero hne)
      have hle : MinTropical.trop (intDist W i j) ≤
          Cslib.Algorithms.ShortestPaths.walkWeight (intTropMatrix W) j l' :=
        hsd.1 ⟨l', hl'last, rfl⟩
      rw [← MinTropical.untrop_le_iff, MinTropical.untrop_trop, ← intWalkWeight_eq_untrop,
        hl'wt, hd] at hle
      exact not_le_of_gt hd' (WithTop.coe_le_coe.mp hle)
  · rintro ⟨hpos, hmin⟩
    obtain ⟨l, hlast, hwt⟩ := (hpos_iff d).mp hpos
    have hle : MinTropical.trop (intDist W i j) ≤
        Cslib.Algorithms.ShortestPaths.walkWeight (intTropMatrix W) j l :=
      hsd.1 ⟨l, hlast, rfl⟩
    rw [← MinTropical.untrop_le_iff, MinTropical.untrop_trop, ← intWalkWeight_eq_untrop, hwt] at hle
    cases hdist : intDist W i j with
    | top =>
      rw [hdist] at hle
      exact absurd hle (not_le_of_gt (WithTop.coe_lt_top d))
    | coe d' =>
      rw [hdist] at hle
      have hd'_le : d' ≤ d := WithTop.coe_le_coe.mp hle
      have hpow_ne : ((1 + intTropMatrix W) ^ (Fintype.card V - 1)) j i ≠ 0 := by
        intro h0
        have htop : intDist W i j = ⊤ := by
          rw [intDist_eq_untrop, h0, MinTropical.untrop_zero]
        rw [hdist] at htop
        exact WithTop.coe_ne_top htop
      rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow
          (intTropMatrix W) (Fintype.card V - 1) j i with h0 | ⟨l', _, hl'last, hw'⟩
      · exact absurd h0 hpow_ne
      · have hwt' : intWalkWeight W j l' = (d' : WithTop ℕ) := by
          rw [intWalkWeight_eq_untrop, hw', ← intDist_eq_untrop, hdist]
          rfl
        have hd'_pos : 0 < intWalkCount W d' i j := (hpos_iff d').mpr ⟨l', hl'last, hwt'⟩
        have hd_eq : d' = d := by
          by_contra hne
          exact (Nat.ne_of_gt hd'_pos) (hmin d' (lt_of_le_of_ne hd'_le hne))
        rw [hd_eq]
        rfl

/-- If `maxOutDeg (intSupportDigraph W) = 0`, then `maxFiniteIntDist W = 0`. -/
private lemma maxFiniteIntDist_eq_zero_of_maxOutDeg_eq_zero [Fintype V] [DecidableEq V]
    {W : Matrix V V (WithTop ℕ)} (hW : IsPosNatWeight W)
    (hΔ : maxOutDeg (intSupportDigraph W) = 0) :
    maxFiniteIntDist W = 0 := by
  rw [maxFiniteIntDist_eq_sup]
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun p _ => ?_
  cases hdist : intDist W p.1 p.2 with
  | top => exact le_rfl
  | coe d =>
    have hpos := ((intDist_eq_coe_iff hW p.1 p.2 d).mp hdist).1
    have hle := intWalkCount_le_maxOutDeg_pow hW d p.1 p.2
    rw [hΔ] at hle
    cases d with
    | zero => exact le_rfl
    | succ d' =>
      rw [zero_pow (Nat.succ_ne_zero d')] at hle
      omega

/-- Total weight-grouped resolvent series (Eq. (11) / `eq:Y-series-integer`, `main.tex:243`):
for `0 < γ < 1` with `(maxOutDeg (intSupportDigraph W) : ℝ) * γ < 1`, `1 - X(γ)` is invertible
and `Y_{ij}(γ) = ∑' d, N_{ij}^{(d)} γ^d`. -/
theorem intResolvent_hasSum_intWalkCount [Fintype V] [DecidableEq V]
    {W : Matrix V V (WithTop ℕ)} (hW : IsPosNatWeight W) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hγΔ : (maxOutDeg (intSupportDigraph W) : ℝ) * γ < 1) :
    IsUnit (1 - intWeightStepMatrix W γ) ∧
      (∀ i j : V, HasSum (fun d : ℕ => (intWalkCount W d i j : ℝ) * γ ^ d)
        (weightedResolvent (intWeightStepMatrix W γ) i j)) := by
  set G := intSupportDigraph W
  set X := intWeightStepMatrix W γ
  have hle_adj : ∀ u v : V, X u v ≤ (γ • paperAdjMatrix G) u v := by
    intro u v
    simp only [X, G, Matrix.smul_apply, smul_eq_mul, paperAdjMatrix_apply,
      intSupportDigraph_adj_iff]
    cases hw : W u v with
    | top =>
      rw [intWeightStepMatrix_apply_top W γ hw]
      simp
    | coe w =>
      rw [intWeightStepMatrix_apply_coe W γ hw]
      simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, ↓reduceIte, mul_one]
      have hw_pos : 1 ≤ w := hW.pos hw
      calc γ ^ w ≤ γ ^ (1 : ℕ) := pow_le_pow_of_le_one hγ0.le hγ1.le hw_pos
        _ = γ := pow_one γ
  have hρ_lt : Matrix.perronRoot X < 1 := by
    have h1 := perronRoot_le_of_entrywise_le_nonneg (intWeightStepMatrix_nonneg W hγ0.le) hle_adj
    rw [perronRoot_smul_of_nonneg (paperAdjMatrix G) hγ0.le] at h1
    have h2 := perronRoot_paperAdjMatrix_le_maxOutDeg G
    have h3 : γ * Matrix.perronRoot (paperAdjMatrix G) ≤ γ * (maxOutDeg G : ℝ) :=
      mul_le_mul_of_nonneg_left h2 hγ0.le
    linarith
  obtain ⟨hunit, hpow_sum⟩ := neumann_hasSum_of_perronRoot_lt_one hρ_lt
  refine ⟨hunit, fun i j => ?_⟩
  have hentry_sum : HasSum (fun k : ℕ => (X ^ k) i j) (weightedResolvent X i j) := by
    rw [weightedResolvent_eq_inv]
    exact Pi.hasSum.mp (Pi.hasSum.mp hpow_sum i) j
  have hS_tendsto : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (X ^ k) i j) atTop
      (nhds (weightedResolvent X i j)) :=
    hentry_sum.tendsto_sum_nat
  have hX_pow_nonneg : ∀ k : ℕ, 0 ≤ (X ^ k) i j := fun k =>
    (pow_entrywise_le_of_nonneg (intWeightStepMatrix_nonneg W hγ0.le) hle_adj k i j).1
  set Wmax := maxFiniteIntEdgeWeight W
  have hT_le_S : ∀ M : ℕ,
      ∑ d ∈ Finset.range M, (intWalkCount W d i j : ℝ) * γ ^ d ≤
        ∑ k ∈ Finset.range M, (X ^ k) i j := by
    intro M
    have hL : ∑ d ∈ Finset.range M, (intWalkCount W d i j : ℝ) * γ ^ d =
        ∑ d ∈ Finset.range M, ∑ k ∈ Finset.range M,
          (intWalkCountStep W k d i j : ℝ) * γ ^ d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [intWalkCount_eq_sum, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_subset (Finset.range_mono (by rw [Finset.mem_range] at hd; omega)) ?_
      intro k hk hnot
      rw [Finset.mem_range] at hk hnot
      rw [intWalkCountStep_eq_zero_of_lt hW (by omega) i j]
      simp
    rw [hL, Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [intWeightStepMatrix_pow_apply W γ k i j]
    have hsplit_le : ∑ d ∈ Finset.range M, (intWalkCountStep W k d i j : ℝ) * γ ^ d ≤
        ∑ d ∈ Finset.range (max M (k * Wmax + 1)), (intWalkCountStep W k d i j : ℝ) * γ ^ d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
        (fun d _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0.le d))
    have hbig_eq :
        ∑ d ∈ Finset.range (max M (k * Wmax + 1)), (intWalkCountStep W k d i j : ℝ) * γ ^ d =
        ∑ d ∈ Finset.range (k * Wmax + 1), (intWalkCountStep W k d i j : ℝ) * γ ^ d := by
      refine (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_).symm
      intro d hd hnot
      rw [Finset.mem_range] at hd hnot
      have hzero : intWalkCountStep W k d i j = 0 := by
        rw [intWalkCountStep_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro l hl hwt
        obtain ⟨hlen, hwalk, _⟩ := (mem_walksOfLen_iff (intSupportDigraph W)).mp hl
        have hle := intWalkWeight_le_length_mul W hwalk
        rw [hlen, hwt, untopD_coe_nat] at hle
        dsimp [Wmax] at hnot
        omega
      simp [hzero]
    exact hsplit_le.trans_eq hbig_eq
  have hS_le_T : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (X ^ k) i j ≤
        ∑ d ∈ Finset.range (N * Wmax + 1), (intWalkCount W d i j : ℝ) * γ ^ d := by
    intro N
    have hS_eq : ∑ k ∈ Finset.range N, (X ^ k) i j =
        ∑ k ∈ Finset.range N, ∑ d ∈ Finset.range (N * Wmax + 1),
          (intWalkCountStep W k d i j : ℝ) * γ ^ d := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [intWeightStepMatrix_pow_apply W γ k i j]
      have hle : k * Wmax + 1 ≤ N * Wmax + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right Wmax (Finset.mem_range.mp hk).le) 1
      refine Finset.sum_subset (Finset.range_mono hle) ?_
      intro d hd hnot
      rw [Finset.mem_range] at hd hnot
      have hzero : intWalkCountStep W k d i j = 0 := by
        rw [intWalkCountStep_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro l hl hwt
        obtain ⟨hlen, hwalk, _⟩ := (mem_walksOfLen_iff (intSupportDigraph W)).mp hl
        have hle' := intWalkWeight_le_length_mul W hwalk
        rw [hlen, hwt, untopD_coe_nat] at hle'
        omega
      simp [hzero]
    rw [hS_eq, Finset.sum_comm]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [intWalkCount_eq_sum, Nat.cast_sum, Finset.sum_mul]
    have hsplit_le : ∑ k ∈ Finset.range N, (intWalkCountStep W k d i j : ℝ) * γ ^ d ≤
        ∑ k ∈ Finset.range (max N (d + 1)), (intWalkCountStep W k d i j : ℝ) * γ ^ d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
        (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0.le d))
    have hbig_eq :
        ∑ k ∈ Finset.range (max N (d + 1)), (intWalkCountStep W k d i j : ℝ) * γ ^ d =
        ∑ k ∈ Finset.range (d + 1), (intWalkCountStep W k d i j : ℝ) * γ ^ d := by
      refine (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_).symm
      intro k hk hnot
      rw [Finset.mem_range] at hk hnot
      rw [intWalkCountStep_eq_zero_of_lt hW (by omega) i j]
      simp
    exact hsplit_le.trans_eq hbig_eq
  have hT_nonneg : ∀ d : ℕ, 0 ≤ (intWalkCount W d i j : ℝ) * γ ^ d :=
    fun d => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0.le d)
  rw [hasSum_iff_tendsto_nat_of_nonneg hT_nonneg]
  rw [Metric.tendsto_atTop] at hS_tendsto ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hS_tendsto ε hε
  refine ⟨N * Wmax + 1, fun M hM => ?_⟩
  have hS_le_Y : ∀ n : ℕ, ∑ k ∈ Finset.range n, (X ^ k) i j ≤ weightedResolvent X i j := by
    intro n
    rw [← hentry_sum.tsum_eq]
    exact hentry_sum.summable.sum_le_tsum (Finset.range n) fun k _ => hX_pow_nonneg k
  have hTM_le_Y : ∑ d ∈ Finset.range M, (intWalkCount W d i j : ℝ) * γ ^ d ≤
      weightedResolvent X i j := (hT_le_S M).trans (hS_le_Y M)
  have hSN_le_TM : ∑ k ∈ Finset.range N, (X ^ k) i j ≤
      ∑ d ∈ Finset.range M, (intWalkCount W d i j : ℝ) * γ ^ d :=
    (hS_le_T N).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM)
      fun d _ _ => hT_nonneg d)
  have hN_dist := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hS_le_Y N))] at hN_dist
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hTM_le_Y)]
  linarith

/-- **Section 2.2 Main Theorem (Eqs. (13)–(14), `main.tex:261-268`)**: for every positive-integer-
weighted directed graph `W` and every `γ > 0` with `γ * (Δ^{d_max} + Δ) < 1`, `1 - X(γ)` is
invertible and `γ^{D_{ij}} ≤ Y_{ij}(γ) < γ^{D_{ij} - 1}` and `⌈R_{ij}(γ)⌉ = D_{ij}` for every
reachable pair `(j, i)`. -/
theorem intResolvent_brackets_of_bound [Fintype V] [DecidableEq V]
    {W : Matrix V V (WithTop ℕ)} (hW : IsPosNatWeight W) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ_bound :
      γ * ((maxOutDeg (intSupportDigraph W) : ℝ) ^ maxFiniteIntDist W +
        (maxOutDeg (intSupportDigraph W) : ℝ)) < 1) :
    IsUnit (1 - intWeightStepMatrix W γ) ∧
      (∀ i j : V, ∀ d : ℕ, intDist W i j = (d : WithTop ℕ) →
        γ ^ (d : ℤ) ≤ weightedResolvent (intWeightStepMatrix W γ) i j ∧
          weightedResolvent (intWeightStepMatrix W γ) i j < γ ^ ((d : ℤ) - 1) ∧
          ⌈weightedRDist (intWeightStepMatrix W γ) γ i j⌉ = (d : ℤ)) := by
  set Δ : ℕ := maxOutDeg (intSupportDigraph W)
  set Dmax : ℕ := maxFiniteIntDist W
  have hγ1 : γ < 1 := by
    rcases Nat.eq_zero_or_pos Δ with hΔ0 | hΔpos
    · have hD0 : Dmax = 0 := maxFiniteIntDist_eq_zero_of_maxOutDeg_eq_zero hW hΔ0
      rw [hΔ0, hD0] at hγ_bound
      simpa using hγ_bound
    · have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔpos
      have hpow1 : (1 : ℝ) ≤ (Δ : ℝ) ^ Dmax := one_le_pow₀ hΔ1
      nlinarith
  have hγΔ : (Δ : ℝ) * γ < 1 := by
    rcases Nat.eq_zero_or_pos Δ with hΔ0 | hΔpos
    · simp [hΔ0]
    · have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔpos
      have hpow1 : (1 : ℝ) ≤ (Δ : ℝ) ^ Dmax := one_le_pow₀ hΔ1
      nlinarith
  obtain ⟨hunit, hseries⟩ := intResolvent_hasSum_intWalkCount hW hγ0 hγ1 hγΔ
  refine ⟨hunit, fun i j d hd => ?_⟩
  have hsum := hseries i j
  obtain ⟨hpos_d, hzero_lt⟩ := (intDist_eq_coe_iff hW i j d).mp hd
  have hnonneg_term : ∀ k : ℕ, 0 ≤ (intWalkCount W k i j : ℝ) * γ ^ k :=
    fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0.le k)
  have hlo : γ ^ (d : ℤ) ≤ weightedResolvent (intWeightStepMatrix W γ) i j := by
    have h1 : (1 : ℝ) ≤ (intWalkCount W d i j : ℝ) := by exact_mod_cast hpos_d
    calc γ ^ (d : ℤ) = γ ^ d := zpow_natCast γ d
      _ = 1 * γ ^ d := (one_mul _).symm
      _ ≤ (intWalkCount W d i j : ℝ) * γ ^ d :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hγ0.le d)
      _ ≤ ∑' k : ℕ, (intWalkCount W k i j : ℝ) * γ ^ k :=
          hsum.summable.le_tsum d (fun k _ => hnonneg_term k)
      _ = weightedResolvent (intWeightStepMatrix W γ) i j := hsum.tsum_eq
  have hhi : weightedResolvent (intWeightStepMatrix W γ) i j < γ ^ ((d : ℤ) - 1) := by
    have hsplit : ∑' k : ℕ, (intWalkCount W k i j : ℝ) * γ ^ k =
        ∑' m : ℕ, (intWalkCount W (m + d) i j : ℝ) * γ ^ (m + d) := by
      have h := hsum.summable.sum_add_tsum_nat_add d
      have hpre : ∑ k ∈ Finset.range d, (intWalkCount W k i j : ℝ) * γ ^ k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [hzero_lt k (Finset.mem_range.mp hk)]
        simp
      rw [hpre, zero_add] at h
      exact h.symm
    have hgeom : HasSum (fun m : ℕ => ((Δ : ℝ) * γ) ^ d * ((Δ : ℝ) * γ) ^ m)
        (((Δ : ℝ) * γ) ^ d * (1 - (Δ : ℝ) * γ)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) hγΔ).mul_left _
    have hshift_summable :
        Summable (fun m : ℕ => (intWalkCount W (m + d) i j : ℝ) * γ ^ (m + d)) :=
      (summable_nat_add_iff d).mpr hsum.summable
    have hle_geom : weightedResolvent (intWeightStepMatrix W γ) i j ≤
        ((Δ : ℝ) * γ) ^ d * (1 - (Δ : ℝ) * γ)⁻¹ := by
      rw [← hsum.tsum_eq, hsplit, ← hgeom.tsum_eq]
      refine hshift_summable.tsum_le_tsum (fun m => ?_) hgeom.summable
      have hwc : (intWalkCount W (m + d) i j : ℝ) ≤ (Δ : ℝ) ^ (m + d) := by
        exact_mod_cast intWalkCount_le_maxOutDeg_pow hW (m + d) i j
      calc (intWalkCount W (m + d) i j : ℝ) * γ ^ (m + d)
          ≤ (Δ : ℝ) ^ (m + d) * γ ^ (m + d) :=
            mul_le_mul_of_nonneg_right hwc (pow_nonneg hγ0.le _)
        _ = ((Δ : ℝ) * γ) ^ (m + d) := (mul_pow _ _ _).symm
        _ = ((Δ : ℝ) * γ) ^ d * ((Δ : ℝ) * γ) ^ m := by rw [pow_add, mul_comm]
    have hΔd_le : (Δ : ℝ) ^ d ≤ (Δ : ℝ) ^ Dmax := by
      have hd_le : d ≤ Dmax := le_maxFiniteIntDist W hd
      rcases Nat.eq_zero_or_pos Δ with hΔ0 | hΔpos
      · have hD0 : Dmax = 0 := maxFiniteIntDist_eq_zero_of_maxOutDeg_eq_zero hW hΔ0
        have hd0 : d = 0 := Nat.eq_zero_of_le_zero (hD0 ▸ hd_le)
        simp [hΔ0, hD0, hd0]
      · exact pow_le_pow_right₀ (by exact_mod_cast hΔpos) hd_le
    have h1m : 0 < 1 - (Δ : ℝ) * γ := sub_pos.mpr hγΔ
    have hγd : 0 < γ ^ d := pow_pos hγ0 d
    have hzpow : γ ^ ((d : ℤ) - 1) = γ ^ d * γ⁻¹ := by
      rw [zpow_sub₀ hγ0.ne', zpow_natCast, zpow_one, div_eq_mul_inv]
    have hkey : (Δ : ℝ) ^ d * γ < 1 - (Δ : ℝ) * γ := by
      have h1 : γ * ((Δ : ℝ) ^ d + (Δ : ℝ)) < 1 := by
        have hle : γ * ((Δ : ℝ) ^ d + (Δ : ℝ)) ≤ γ * ((Δ : ℝ) ^ Dmax + (Δ : ℝ)) := by gcongr
        exact lt_of_le_of_lt hle hγ_bound
      linarith
    have hdiv : (Δ : ℝ) ^ d * (1 - (Δ : ℝ) * γ)⁻¹ < γ⁻¹ := by
      rw [show γ⁻¹ = 1 / γ from (one_div γ).symm, lt_div_iff₀ hγ0]
      calc (Δ : ℝ) ^ d * (1 - (Δ : ℝ) * γ)⁻¹ * γ
          = ((Δ : ℝ) ^ d * γ) / (1 - (Δ : ℝ) * γ) := by ring
        _ < 1 := (div_lt_one h1m).mpr hkey
    have hstrict : ((Δ : ℝ) * γ) ^ d * (1 - (Δ : ℝ) * γ)⁻¹ < γ ^ ((d : ℤ) - 1) := by
      rw [hzpow, mul_pow, mul_assoc]
      calc (Δ : ℝ) ^ d * (γ ^ d * (1 - (Δ : ℝ) * γ)⁻¹)
          = γ ^ d * ((Δ : ℝ) ^ d * (1 - (Δ : ℝ) * γ)⁻¹) := by ring
        _ < γ ^ d * γ⁻¹ := mul_lt_mul_of_pos_left hdiv hγd
    exact lt_of_le_of_lt hle_geom hstrict
  refine ⟨hlo, hhi, ?_⟩
  rw [weightedRDist_eq_div_log]
  exact ceil_div_log_eq_of_brackets hγ0 hγ1 hlo hhi

/-- Existence of a globally accurate gain threshold for every finite positive-integer-weighted
directed graph (Section 2.2, `main.tex:267`). -/
theorem exists_gamma_globallyCorrect_intWeighted [Fintype V] [DecidableEq V]
    {W : Matrix V V (WithTop ℕ)} (hW : IsPosNatWeight W) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Set.Ioo (0 : ℝ) γ₀,
      IsUnit (1 - intWeightStepMatrix W γ) ∧
      ∀ i j : V, ∀ d : ℕ, intDist W i j = (d : WithTop ℕ) →
        ⌈weightedRDist (intWeightStepMatrix W γ) γ i j⌉ = (d : ℤ) := by
  let B : ℝ :=
    (maxOutDeg (intSupportDigraph W) : ℝ) ^ maxFiniteIntDist W +
      (maxOutDeg (intSupportDigraph W) : ℝ) + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨B⁻¹, inv_pos.mpr hB_pos, fun γ ⟨hγ0, hγ_lt⟩ => ?_⟩
  have hγ_bound :
      γ * ((maxOutDeg (intSupportDigraph W) : ℝ) ^ maxFiniteIntDist W +
        (maxOutDeg (intSupportDigraph W) : ℝ)) < 1 := by
    have h1 : γ * B < 1 := by
      rw [← one_div, lt_div_iff₀ hB_pos] at hγ_lt
      exact hγ_lt
    have hle : (maxOutDeg (intSupportDigraph W) : ℝ) ^ maxFiniteIntDist W +
        (maxOutDeg (intSupportDigraph W) : ℝ) ≤ B := by
      dsimp [B]; linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hγ0.le) h1
  obtain ⟨hunit, hbr⟩ := intResolvent_brackets_of_bound hW hγ0 hγ_bound
  exact ⟨hunit, fun i j d hd => (hbr i j d hd).2.2⟩

/-- **Formalization note counterexample (integer-weight Eq. `eq:gamma-max-integer`,
`main.tex:255`)**: embedding the 3-vertex acyclic digraph `dagThreeDigraph` with unit integer
weights `W_{ij} ∈ {1, ⊤}`, `γ = 3/4` satisfies `γ < 1 / N_{ij}^{(d)}` for all `i, j, d` with
`N_{ij}^{(d)} > 0`, yet `⌈R_{2,0}(3/4)⌉ ≠ D_{2,0} = 1`. -/
theorem counterexample_eq_gamma_max_integer_insufficient :
    let W := unweightedWeightMatrix dagThreeDigraph
    let γ : ℝ := 3 / 4
    IsPosNatWeight W ∧ 0 < γ ∧ γ < 1 ∧
      (∀ i j : Fin 3, ∀ d : ℕ, 0 < intWalkCount W d i j → γ < (intWalkCount W d i j : ℝ)⁻¹) ∧
      intDist W 2 0 = (1 : WithTop ℕ) ∧
      ⌈weightedRDist (intWeightStepMatrix W γ) γ 2 0⌉ ≠ (1 : ℤ) := by
  intro W γ
  have hW : IsPosNatWeight W := isPosNatWeight_unweightedWeightMatrix dagThreeDigraph
  obtain ⟨hγ0, hγ1, _, hwc_lt, hdist, _, _, hceil_ne⟩ := counterexample_eq_gamma_max_insufficient
  have hcount_eq :
      ∀ i j : Fin 3, ∀ d : ℕ, intWalkCount W d i j = walkCount dagThreeDigraph d i j := by
    intro i j d
    have hsup : intSupportDigraph W = dagThreeDigraph :=
      intSupportDigraph_unweightedWeightMatrix dagThreeDigraph
    rw [intWalkCount_eq_sum]
    have hother : ∀ k ∈ Finset.range (d + 1), k ≠ d → intWalkCountStep W k d i j = 0 := by
      intro k _ hne
      rw [intWalkCountStep_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l hl hwt
      obtain ⟨hlen, hwalk, _⟩ := (mem_walksOfLen_iff (intSupportDigraph W)).mp hl
      rw [hsup] at hwalk
      rw [intWalkWeight_unweighted_of_isDirectedWalk dagThreeDigraph hwalk, hlen] at hwt
      exact hne (WithTop.coe_injective hwt)
    rw [Finset.sum_eq_single d (fun k hk hne => hother k hk hne)
      (fun hnot => absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot)]
    rw [intWalkCountStep_eq_card, walkCount_eq_card]
    have hfilt :
        (walksOfLen (intSupportDigraph W) d j i).filter (fun l => intWalkWeight W j l = d) =
        walksOfLen (intSupportDigraph W) d j i := by
      rw [Finset.filter_eq_self]
      intro l hl
      obtain ⟨hlen, hwalk, _⟩ := (mem_walksOfLen_iff (intSupportDigraph W)).mp hl
      rw [hsup] at hwalk
      rw [intWalkWeight_unweighted_of_isDirectedWalk dagThreeDigraph hwalk, hlen]
    rw [hfilt]
    congr 1
    simp only [hsup]
  refine ⟨hW, hγ0, hγ1, ?_, ?_, ?_⟩
  · intro i j d hpos
    rw [hcount_eq i j d] at hpos ⊢
    exact hwc_lt i j d hpos
  · rw [← unweightedDist_eq_intDist]
    exact hdist
  · rw [intWeightStepMatrix_unweighted dagThreeDigraph γ, ← rDist_eq_weightedRDist,
      ← roundedRDist_eq_ceil]
    exact hceil_ne

/-! ### 3. Positive-real-weighted directed graphs and `γ → 0⁺` limit (Section 2.3, Eq. (2)) -/

/-- A walk has finite real weight iff it follows edges of `realSupportDigraph W`. -/
theorem realWalkWeight_ne_top_iff (W : Matrix V V (WithTop ℝ)) :
    ∀ {j : V} {l : List V},
      realWalkWeight W j l ≠ ⊤ ↔ IsDirectedWalk (realSupportDigraph W) j l
  | j, [] => by simp
  | j, v :: l => by
    rw [realWalkWeight_cons, isDirectedWalk_cons, realSupportDigraph_adj_iff, WithTop.add_ne_top,
      realWalkWeight_ne_top_iff W]

/-- Bridge to `Cslib.Algorithms.ShortestPaths.IsShortestDistances` for positive-real-weighted
digraphs. -/
theorem isShortestDistances_real [Fintype V] [DecidableEq V]
    {W : Matrix V V (WithTop ℝ)} (hW : IsPosRealWeight W) :
    Cslib.Algorithms.ShortestPaths.IsShortestDistances (realTropMatrix W)
      (Matrix.of fun j i => MinTropical.trop (realDist W i j)) := by
  have h := Cslib.Algorithms.ShortestPaths.isShortestDistances_one_add_pow
    (noNegCycle_realTropMatrix hW) le_rfl
  have heq : (Matrix.of fun j i => MinTropical.trop (realDist W i j)) =
      (1 + realTropMatrix W) ^ (Fintype.card V - 1) := by
    ext j i
    simp [realDist_eq_untrop]
  rwa [heq]

/-- Every finite positive-real-weighted matrix admits a positive lower bound `w_min > 0` on all
finite edge weights. -/
theorem exists_pos_lower_bound_edgeWeight [Finite V]
    {W : Matrix V V (WithTop ℝ)} (hW : IsPosRealWeight W) :
    ∃ wmin : ℝ, 0 < wmin ∧ ∀ i j : V, ∀ w : ℝ, W i j = (w : WithTop ℝ) → wmin ≤ w := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset (V × V) := Finset.univ.filter fun p => W p.1 p.2 ≠ ⊤
  by_cases hS : S.Nonempty
  · refine ⟨S.inf' hS fun p => (W p.1 p.2).untopD 1, ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro p hp
      have hne : W p.1 p.2 ≠ ⊤ := (Finset.mem_filter.mp hp).2
      lift W p.1 p.2 to ℝ using hne with w hw
      rw [untopD_coe_real]
      exact (isPosRealWeight_iff W).mp hW p.1 p.2 w hw.symm
    · intro i j w hw
      have hmem : (i, j) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hw]; exact WithTop.coe_ne_top⟩
      have hle := Finset.inf'_le (f := fun p : V × V => (W p.1 p.2).untopD 1) hmem
      rw [hw, untopD_coe_real] at hle
      exact hle
  · refine ⟨1, zero_lt_one, fun i j w hw => ?_⟩
    have hmem : (i, j) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hw]; exact WithTop.coe_ne_top⟩
    exact absurd ⟨(i, j), hmem⟩ hS

/-- Under a positive lower bound `wmin` on finite edge weights, any valid walk `l` has total weight
at least `l.length * wmin`. -/
private lemma length_mul_le_realWalkWeight {W : Matrix V V (WithTop ℝ)} {wmin : ℝ}
    (hwmin : ∀ i j : V, ∀ w : ℝ, W i j = (w : WithTop ℝ) → wmin ≤ w) :
    ∀ {j : V} {l : List V} {r : ℝ},
      realWalkWeight W j l = (r : WithTop ℝ) → (l.length : ℝ) * wmin ≤ r
  | j, [], r, h => by
    rw [realWalkWeight_nil] at h
    have hr : r = 0 := (WithTop.coe_injective h).symm
    simp [hr]
  | j, v :: l, r, h => by
    rw [realWalkWeight_cons] at h
    cases hw : W v j with
    | top =>
      rw [hw, WithTop.top_add] at h
      exact absurd h WithTop.top_ne_coe
    | coe w =>
      cases hrem : realWalkWeight W v l with
      | top =>
        rw [hw, hrem, WithTop.add_top] at h
        exact absurd h WithTop.top_ne_coe
      | coe r' =>
        rw [hw, hrem, ← WithTop.coe_add] at h
        have hr : w + r' = r := WithTop.coe_injective h
        have hw_ge := hwmin v j w hw
        have ih := length_mul_le_realWalkWeight hwmin hrem
        rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith

/-- Powers of the real-weighted step matrix sum `γ^{wt(l)}` over all `k`-step walks
(`main.tex:275`). -/
theorem realWeightStepMatrix_pow_apply [Fintype V] [DecidableEq V]
    (W : Matrix V V (WithTop ℝ)) [DecidableRel (realSupportDigraph W).Adj] {γ : ℝ} (hγ0 : 0 < γ) :
    ∀ (k : ℕ) (i j : V),
      ((realWeightStepMatrix W γ) ^ k) i j =
        ∑ l ∈ walksOfLen (realSupportDigraph W) k j i,
          γ ^ ((realWalkWeight W j l).untopD 0)
  | 0, i, j => by
    rw [pow_zero, Matrix.one_apply, walksOfLen_zero]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply, walksOfLen_succ, Finset.sum_biUnion]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [realWeightStepMatrix_pow_apply W hγ0 k i v]
      by_cases hadj : (realSupportDigraph W).Adj j v
      · simp only [hadj, ↓reduceIte]
        rw [realSupportDigraph_adj_iff] at hadj
        lift W v j to ℝ using hadj with w hw
        rw [realWeightStepMatrix_apply_coe W γ hw.symm, Finset.sum_mul,
          Finset.sum_image (fun _ _ _ _ heq => (List.cons.inj heq).2)]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hwalk := ((mem_walksOfLen_iff (realSupportDigraph W)).mp hl).2.1
        have hl_ne : realWalkWeight W v l ≠ ⊤ := (realWalkWeight_ne_top_iff W).mpr hwalk
        lift realWalkWeight W v l to ℝ using hl_ne with r hr
        rw [realWalkWeight_cons, ← hw, ← hr, ← WithTop.coe_add, untopD_coe_real,
          untopD_coe_real, Real.rpow_add hγ0, mul_comm]
      · simp only [hadj, ↓reduceIte]
        rw [realSupportDigraph_adj_iff, not_not] at hadj
        rw [realWeightStepMatrix_apply_top W γ hadj, mul_zero]
    · intro v₁ _ v₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro l hl₁ hl₂
      rw [Finset.mem_image] at hl₁ hl₂
      rcases hl₁ with ⟨l₁, _, rfl⟩
      rcases hl₂ with ⟨l₂, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

/-- Entrywise walk-weight series expansion (Eq. `eq:Y-series-positive`, `main.tex:275`): for
`0 < γ < 1` with `Δ · γ^{w_min} < 1`, `1 - X(γ)` is invertible and
`Y_{ij}(γ) = ∑' k, ∑_{l ∈ walks_k(j → i)} γ^{wt(l)}`. -/
theorem realResolvent_hasSum_walks [Fintype V] [DecidableEq V]
    (W : Matrix V V (WithTop ℝ)) [DecidableRel (realSupportDigraph W).Adj]
    {wmin : ℝ} (hwmin : ∀ i j : V, ∀ w : ℝ, W i j = (w : WithTop ℝ) → wmin ≤ w)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hγΔ : (maxOutDeg (realSupportDigraph W) : ℝ) * γ ^ wmin < 1) :
    IsUnit (1 - realWeightStepMatrix W γ) ∧
      (∀ i j : V,
        HasSum
          (fun k : ℕ =>
            ∑ l ∈ walksOfLen (realSupportDigraph W) k j i,
              γ ^ ((realWalkWeight W j l).untopD 0))
          (weightedResolvent (realWeightStepMatrix W γ) i j)) := by
  have hle_adj : ∀ u v : V,
      realWeightStepMatrix W γ u v ≤
        ((γ ^ wmin) • paperAdjMatrix (realSupportDigraph W)) u v := by
    intro u v
    simp only [Matrix.smul_apply, smul_eq_mul, paperAdjMatrix_apply, realSupportDigraph_adj_iff]
    cases hw : W u v with
    | top =>
      rw [realWeightStepMatrix_apply_top W γ hw]
      simp
    | coe w =>
      rw [realWeightStepMatrix_apply_coe W γ hw]
      simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, ↓reduceIte, mul_one]
      exact Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1.le (hwmin u v w hw)
  have hρ_lt : Matrix.perronRoot (realWeightStepMatrix W γ) < 1 := by
    have h1 := perronRoot_le_of_entrywise_le_nonneg (realWeightStepMatrix_nonneg W hγ0.le) hle_adj
    rw [perronRoot_smul_of_nonneg (paperAdjMatrix (realSupportDigraph W))
      (Real.rpow_nonneg hγ0.le wmin)] at h1
    have h2 := perronRoot_paperAdjMatrix_le_maxOutDeg (realSupportDigraph W)
    have h3 : γ ^ wmin * Matrix.perronRoot (paperAdjMatrix (realSupportDigraph W)) ≤
        γ ^ wmin * (maxOutDeg (realSupportDigraph W) : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hγ0.le wmin)
    linarith
  obtain ⟨hunit, hpow_sum⟩ := neumann_hasSum_of_perronRoot_lt_one hρ_lt
  refine ⟨hunit, fun i j => ?_⟩
  have hentry := Pi.hasSum.mp (Pi.hasSum.mp hpow_sum i) j
  rw [weightedResolvent_eq_inv]
  exact hentry.congr_fun fun k => (realWeightStepMatrix_pow_apply W hγ0 k i j).symm

/-- For a reachable pair `(j, i)` in a positive-real-weighted digraph, `realShortestWalkCount`
is positive and equals the finite sum of shortest-walk counts of lengths `< K` whenever
`d < K * wmin`. -/
private lemma realShortestWalkCount_eq_sum_range [Fintype V] [DecidableEq V]
    {W : Matrix V V (WithTop ℝ)} [DecidableRel (realSupportDigraph W).Adj]
    {wmin : ℝ} (hwmin0 : 0 < wmin)
    (hwmin : ∀ u v : V, ∀ w : ℝ, W u v = (w : WithTop ℝ) → wmin ≤ w)
    {i j : V} {d : ℝ} (hd : realDist W i j = (d : WithTop ℝ))
    {K : ℕ} (hK : d < (K : ℝ) * wmin) :
    0 < realShortestWalkCount W i j ∧
      realShortestWalkCount W i j =
        ∑ k ∈ Finset.range K,
          ((walksOfLen (realSupportDigraph W) k j i).filter
            fun l => realWalkWeight W j l = (d : WithTop ℝ)).card := by
  let S : Finset (List V) :=
    (Finset.range K).biUnion fun k =>
      (walksOfLen (realSupportDigraph W) k j i).filter
        fun l => realWalkWeight W j l = (d : WithTop ℝ)
  have hmem_S : ∀ l : List V, l ∈ S ↔
      IsDirectedWalk (realSupportDigraph W) j l ∧ l.getLastD j = i ∧
        realWalkWeight W j l = realDist W i j := by
    intro l
    rw [hd]
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_walksOfLen_iff]
    constructor
    · rintro ⟨k, _, ⟨_, hwalk, hlast⟩, hwt⟩
      exact ⟨hwalk, hlast, hwt⟩
    · rintro ⟨hwalk, hlast, hwt⟩
      have hlen_mul := length_mul_le_realWalkWeight hwmin hwt
      have hlt_K : (l.length : ℝ) < (K : ℝ) := by nlinarith
      have hlt_K' : l.length < K := by exact_mod_cast hlt_K
      exact ⟨l.length, hlt_K', ⟨rfl, hwalk, hlast⟩, hwt⟩
  have hcard_eq : realShortestWalkCount W i j = S.card := by
    rw [realShortestWalkCount_eq_natCard]
    have hequiv :
        { l : List V // IsDirectedWalk (realSupportDigraph W) j l ∧ l.getLastD j = i ∧
            realWalkWeight W j l = realDist W i j } ≃ { l : List V // l ∈ S } :=
      Equiv.subtypeEquivRight fun l => (hmem_S l).symm
    rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hS_card : S.card = ∑ k ∈ Finset.range K,
      ((walksOfLen (realSupportDigraph W) k j i).filter
        fun l => realWalkWeight W j l = (d : WithTop ℝ)).card := by
    rw [Finset.card_biUnion]
    intro k₁ _ k₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro l hl₁ hl₂
    have h1 := ((mem_walksOfLen_iff (realSupportDigraph W)).mp (Finset.mem_filter.mp hl₁).1).1
    have h2 := ((mem_walksOfLen_iff (realSupportDigraph W)).mp (Finset.mem_filter.mp hl₂).1).1
    exact hne (h1.symm.trans h2)
  have hpow_ne : ((1 + realTropMatrix W) ^ (Fintype.card V - 1)) j i ≠ 0 := by
    intro h0
    have htop : realDist W i j = ⊤ := by
      rw [realDist_eq_untrop, h0, MinTropical.untrop_zero]
    rw [hd] at htop
    exact WithTop.coe_ne_top htop
  have hpos : 0 < S.card := by
    rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow
        (realTropMatrix W) (Fintype.card V - 1) j i with h0 | ⟨l, _, hlast, hw⟩
    · exact absurd h0 hpow_ne
    · have hwt : realWalkWeight W j l = realDist W i j := by
        rw [realWalkWeight_eq_untrop, hw, ← realDist_eq_untrop]
      have hwalk : IsDirectedWalk (realSupportDigraph W) j l :=
        (realWalkWeight_ne_top_iff W).mp (by rw [hwt, hd]; exact WithTop.coe_ne_top)
      exact Finset.card_pos.mpr ⟨l, (hmem_S l).mpr ⟨hwalk, hlast, hwt⟩⟩
  rw [hcard_eq]
  exact ⟨hpos, hS_card⟩

/-- Finite sums preserve `Filter.Tendsto` into `ℝ`. -/
private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ x ∈ s, Tendsto (f x) l (𝓝 (a x))) :
    Tendsto (fun y => ∑ x ∈ s, f x y) l (𝓝 (∑ x ∈ s, a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

/-- **Asymptotic dominance for positive real weights (generalizing `main.tex:281`)**: for every
reachable pair `(j, i)` with shortest distance `D_{ij} = d`,
`Y_{ij}(γ) / γ^d → N_{ij}^{(d)}` as `γ → 0⁺`, where `N_{ij}^{(d)} ≥ 1` is the number of shortest
walks from `j` to `i` (recovering limit `1` when the shortest walk is unique). -/
theorem tendsto_realResolvent_div_rpow_dist [Fintype V] [DecidableEq V]
    {W : Matrix V V (WithTop ℝ)} (hW : IsPosRealWeight W)
    {i j : V} {d : ℝ} (hd : realDist W i j = (d : WithTop ℝ)) :
    0 < realShortestWalkCount W i j ∧
      Tendsto
        (fun γ : ℝ => weightedResolvent (realWeightStepMatrix W γ) i j / γ ^ d)
        (𝓝[>] (0 : ℝ)) (𝓝 (realShortestWalkCount W i j : ℝ)) := by
  classical
  set Δ : ℕ := maxOutDeg (realSupportDigraph W)
  obtain ⟨wmin, hwmin0, hwmin⟩ := exists_pos_lower_bound_edgeWeight hW
  let K : ℕ := Nat.floor (d / wmin) + 1
  have hK_gt : d < (K : ℝ) * wmin := by
    have hlt : d / wmin < (K : ℝ) := by
      dsimp [K]
      exact_mod_cast Nat.lt_floor_add_one (d / wmin)
    exact (div_lt_iff₀ hwmin0).mp hlt
  let ε : ℝ := (K : ℝ) * wmin - d
  have hε_pos : 0 < ε := sub_pos.mpr hK_gt
  obtain ⟨hm_pos, hm_sum⟩ := realShortestWalkCount_eq_sum_range hwmin0 hwmin hd hK_gt
  refine ⟨hm_pos, ?_⟩
  -- Step 1: Finite prefix (k < K) converges to realShortestWalkCount W i j.
  have hsd := isShortestDistances_real hW j i
  have hprefix_tendsto :
      Tendsto
        (fun γ : ℝ =>
          (∑ k ∈ Finset.range K,
            ∑ l ∈ walksOfLen (realSupportDigraph W) k j i,
              γ ^ ((realWalkWeight W j l).untopD 0)) / γ ^ d)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ k ∈ Finset.range K,
          (((walksOfLen (realSupportDigraph W) k j i).filter
            fun l => realWalkWeight W j l = (d : WithTop ℝ)).card : ℝ))) := by
    have heq_ev :
        (fun γ : ℝ =>
          (∑ k ∈ Finset.range K,
            ∑ l ∈ walksOfLen (realSupportDigraph W) k j i,
              γ ^ ((realWalkWeight W j l).untopD 0)) / γ ^ d) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun γ : ℝ =>
          ∑ k ∈ Finset.range K,
            ∑ l ∈ walksOfLen (realSupportDigraph W) k j i,
              γ ^ ((realWalkWeight W j l).untopD 0 - d)) := by
      filter_upwards [self_mem_nhdsWithin] with γ (hγ0 : 0 < γ)
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact (Real.rpow_sub hγ0 _ _).symm
    refine (Tendsto.congr' heq_ev.symm ?_)
    refine tendsto_finset_sum_real (Finset.range K) fun k _ => ?_
    have hsplit_card :
        (((walksOfLen (realSupportDigraph W) k j i).filter
          fun l => realWalkWeight W j l = (d : WithTop ℝ)).card : ℝ) =
        ∑ l ∈ walksOfLen (realSupportDigraph W) k j i,
          if realWalkWeight W j l = (d : WithTop ℝ) then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp
    rw [hsplit_card]
    refine tendsto_finset_sum_real (walksOfLen (realSupportDigraph W) k j i) fun l hl => ?_
    obtain ⟨_, hwalk, hlast⟩ := (mem_walksOfLen_iff (realSupportDigraph W)).mp hl
    have hne : realWalkWeight W j l ≠ ⊤ := (realWalkWeight_ne_top_iff W).mpr hwalk
    lift realWalkWeight W j l to ℝ using hne with r hr
    have hr_ge : d ≤ r := by
      have hle : MinTropical.trop (realDist W i j) ≤
          Cslib.Algorithms.ShortestPaths.walkWeight (realTropMatrix W) j l :=
        hsd.1 ⟨l, hlast, rfl⟩
      rw [← MinTropical.untrop_le_iff, MinTropical.untrop_trop, ← realWalkWeight_eq_untrop,
        ← hr, hd] at hle
      exact WithTop.coe_le_coe.mp hle
    simp only [untopD_coe_real, WithTop.coe_eq_coe]
    by_cases hrd : r = d
    · subst hrd
      simp only [sub_self, ↓reduceIte]
      have h1 : (fun γ : ℝ => γ ^ (0 : ℝ)) = fun _ => (1 : ℝ) := by
        ext γ; exact Real.rpow_zero γ
      rw [h1]
      exact tendsto_const_nhds
    · simp only [hrd, ↓reduceIte]
      have hpos_diff : 0 < r - d := sub_pos.mpr (lt_of_le_of_ne hr_ge (Ne.symm hrd))
      have hcont : ContinuousAt (fun γ : ℝ => γ ^ (r - d)) 0 :=
        (Real.continuous_rpow_const hpos_diff.le).continuousAt
      simpa [Real.zero_rpow hpos_diff.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  -- Step 2: Tail upper bound converges to 0 as γ → 0⁺.
  have hrpow_wmin_zero : Tendsto (fun γ : ℝ => γ ^ wmin) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun γ : ℝ => γ ^ wmin) 0 :=
      (Real.continuous_rpow_const hwmin0.le).continuousAt
    simpa [Real.zero_rpow hwmin0.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hrpow_eps_zero : Tendsto (fun γ : ℝ => γ ^ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun γ : ℝ => γ ^ ε) 0 :=
      (Real.continuous_rpow_const hε_pos.le).continuousAt
    simpa [Real.zero_rpow hε_pos.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htail_upper_tendsto :
      Tendsto
        (fun γ : ℝ => (Δ : ℝ) ^ K * γ ^ ε * (1 - (Δ : ℝ) * γ ^ wmin)⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnum : Tendsto (fun γ : ℝ => (Δ : ℝ) ^ K * γ ^ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hrpow_eps_zero.const_mul ((Δ : ℝ) ^ K)
    have hden : Tendsto (fun γ : ℝ => 1 - (Δ : ℝ) * γ ^ wmin) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 : Tendsto (fun γ : ℝ => (Δ : ℝ) * γ ^ wmin) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hrpow_wmin_zero.const_mul (Δ : ℝ)
      simpa using tendsto_const_nhds.sub h1
    have hinv : Tendsto (fun γ : ℝ => (1 - (Δ : ℝ) * γ ^ wmin)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using hden.inv₀ one_ne_zero
    simpa using hnum.mul hinv
  -- Step 3: Squeeze between prefix and prefix + tail upper bound on a right neighborhood of 0.
  have hev_small : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
      0 < γ ∧ γ < 1 ∧ (Δ : ℝ) * γ ^ wmin < 1 := by
    have h1 : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), 0 < γ := self_mem_nhdsWithin
    have h2 : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), γ < 1 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)
    have h3 : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), (Δ : ℝ) * γ ^ wmin < 1 := by
      have hlim : Tendsto (fun γ : ℝ => (Δ : ℝ) * γ ^ wmin) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hrpow_wmin_zero.const_mul (Δ : ℝ)
      exact hlim.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [h1, h2, h3] with γ hγ1 hγ2 hγ3
    exact ⟨hγ1, hγ2, hγ3⟩
  let prefixFn : ℝ → ℝ := fun γ =>
    (∑ k ∈ Finset.range K,
      ∑ l ∈ walksOfLen (realSupportDigraph W) k j i,
        γ ^ ((realWalkWeight W j l).untopD 0)) / γ ^ d
  let upperFn : ℝ → ℝ := fun γ =>
    prefixFn γ + (Δ : ℝ) ^ K * γ ^ ε * (1 - (Δ : ℝ) * γ ^ wmin)⁻¹
  have htarget_eq : (realShortestWalkCount W i j : ℝ) =
      ∑ k ∈ Finset.range K,
        (((walksOfLen (realSupportDigraph W) k j i).filter
          fun l => realWalkWeight W j l = (d : WithTop ℝ)).card : ℝ) := by
    rw [hm_sum, Nat.cast_sum]
  rw [htarget_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hprefix_tendsto
    (by simpa using hprefix_tendsto.add htail_upper_tendsto) ?_ ?_
  · filter_upwards [hev_small] with γ ⟨hγ0, hγ1, hγΔ⟩
    have hsum := (realResolvent_hasSum_walks W hwmin hγ0 hγ1 hγΔ).2 i j
    have hnonneg : ∀ k : ℕ, 0 ≤ ∑ l ∈ walksOfLen (realSupportDigraph W) k j i,
        γ ^ ((realWalkWeight W j l).untopD 0) :=
      fun k => Finset.sum_nonneg fun l _ => Real.rpow_nonneg hγ0.le _
    have hle : ∑ k ∈ Finset.range K,
        ∑ l ∈ walksOfLen (realSupportDigraph W) k j i, γ ^ ((realWalkWeight W j l).untopD 0) ≤
        weightedResolvent (realWeightStepMatrix W γ) i j := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum (Finset.range K) fun k _ => hnonneg k
    exact div_le_div_of_nonneg_right hle (Real.rpow_nonneg hγ0.le d)
  · filter_upwards [hev_small] with γ ⟨hγ0, hγ1, hγΔ⟩
    have hsum := (realResolvent_hasSum_walks W hwmin hγ0 hγ1 hγΔ).2 i j
    have hsplit := hsum.summable.sum_add_tsum_nat_add K
    rw [hsum.tsum_eq] at hsplit
    have hshift : Summable (fun m : ℕ =>
        ∑ l ∈ walksOfLen (realSupportDigraph W) (m + K) j i,
          γ ^ ((realWalkWeight W j l).untopD 0)) :=
      (summable_nat_add_iff K).mpr hsum.summable
    have hgeom : HasSum
        (fun m : ℕ => ((Δ : ℝ) * γ ^ wmin) ^ K * ((Δ : ℝ) * γ ^ wmin) ^ m)
        (((Δ : ℝ) * γ ^ wmin) ^ K * (1 - (Δ : ℝ) * γ ^ wmin)⁻¹) :=
      (hasSum_geometric_of_lt_one (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hγ0.le _))
        hγΔ).mul_left _
    have htail_le :
        (∑' m : ℕ, ∑ l ∈ walksOfLen (realSupportDigraph W) (m + K) j i,
          γ ^ ((realWalkWeight W j l).untopD 0)) ≤
        ((Δ : ℝ) * γ ^ wmin) ^ K * (1 - (Δ : ℝ) * γ ^ wmin)⁻¹ := by
      rw [← hgeom.tsum_eq]
      refine hshift.tsum_le_tsum (fun m => ?_) hgeom.summable
      have hterm_le :
          ∑ l ∈ walksOfLen (realSupportDigraph W) (m + K) j i,
            γ ^ ((realWalkWeight W j l).untopD 0) ≤
          ((walksOfLen (realSupportDigraph W) (m + K) j i).card : ℝ) *
            γ ^ (((m + K : ℕ) : ℝ) * wmin) := by
        calc ∑ l ∈ walksOfLen (realSupportDigraph W) (m + K) j i,
              γ ^ ((realWalkWeight W j l).untopD 0)
            ≤ ∑ _l ∈ walksOfLen (realSupportDigraph W) (m + K) j i,
                γ ^ (((m + K : ℕ) : ℝ) * wmin) := by
              refine Finset.sum_le_sum fun l hl => ?_
              obtain ⟨hlen, hwalk, _⟩ := (mem_walksOfLen_iff (realSupportDigraph W)).mp hl
              have hne : realWalkWeight W j l ≠ ⊤ := (realWalkWeight_ne_top_iff W).mpr hwalk
              lift realWalkWeight W j l to ℝ using hne with r hr
              rw [untopD_coe_real]
              have hle_wt := length_mul_le_realWalkWeight hwmin hr.symm
              rw [hlen] at hle_wt
              exact Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1.le hle_wt
          _ = ((walksOfLen (realSupportDigraph W) (m + K) j i).card : ℝ) *
                γ ^ (((m + K : ℕ) : ℝ) * wmin) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le :
          ((walksOfLen (realSupportDigraph W) (m + K) j i).card : ℝ) ≤ (Δ : ℝ) ^ (m + K) := by
        rw [← walkCount_eq_card]
        exact_mod_cast walkCount_le_maxOutDeg_pow (realSupportDigraph W) (m + K) i j
      have hrpow_eq : γ ^ (((m + K : ℕ) : ℝ) * wmin) = (γ ^ wmin) ^ (m + K) := by
        rw [mul_comm, Real.rpow_mul hγ0.le, Real.rpow_natCast]
      calc ∑ l ∈ walksOfLen (realSupportDigraph W) (m + K) j i,
            γ ^ ((realWalkWeight W j l).untopD 0)
          ≤ ((walksOfLen (realSupportDigraph W) (m + K) j i).card : ℝ) *
              γ ^ (((m + K : ℕ) : ℝ) * wmin) := hterm_le
        _ ≤ (Δ : ℝ) ^ (m + K) * (γ ^ wmin) ^ (m + K) := by
            rw [hrpow_eq]
            exact mul_le_mul_of_nonneg_right hcard_le (pow_nonneg (Real.rpow_nonneg hγ0.le wmin) _)
        _ = ((Δ : ℝ) * γ ^ wmin) ^ (m + K) := (mul_pow _ _ _).symm
        _ = ((Δ : ℝ) * γ ^ wmin) ^ K * ((Δ : ℝ) * γ ^ wmin) ^ m := by rw [pow_add, mul_comm]
    have hrpow_div : (γ ^ wmin) ^ K / γ ^ d = γ ^ ε := by
      rw [← Real.rpow_natCast (γ ^ wmin) K, ← Real.rpow_mul hγ0.le,
        ← Real.rpow_sub hγ0, mul_comm]
    calc weightedResolvent (realWeightStepMatrix W γ) i j / γ ^ d
        = prefixFn γ +
            (∑' m : ℕ, ∑ l ∈ walksOfLen (realSupportDigraph W) (m + K) j i,
              γ ^ ((realWalkWeight W j l).untopD 0)) / γ ^ d := by
          rw [← hsplit, add_div]
      _ ≤ prefixFn γ +
            (((Δ : ℝ) * γ ^ wmin) ^ K * (1 - (Δ : ℝ) * γ ^ wmin)⁻¹) / γ ^ d :=
          add_le_add le_rfl (div_le_div_of_nonneg_right htail_le (Real.rpow_nonneg hγ0.le d))
      _ = upperFn γ := by
          dsimp [upperFn]
          rw [mul_pow]
          have hrew : (Δ : ℝ) ^ K * (γ ^ wmin) ^ K * (1 - (Δ : ℝ) * γ ^ wmin)⁻¹ / γ ^ d =
              (Δ : ℝ) ^ K * ((γ ^ wmin) ^ K / γ ^ d) * (1 - (Δ : ℝ) * γ ^ wmin)⁻¹ := by ring
          rw [hrew, hrpow_div]

/-- **Section 2.3 & Eq. (2) Main Limit Theorem (`main.tex:122,287`)**: for every finite directed
graph with positive real edge weights `W` and every reachable pair `(j, i)` with shortest-path
distance `D_{ij} = d`, the R-distance converges to `D_{ij}` as `γ → 0⁺`:
`R_{ij}(γ) → D_{ij}`. -/
theorem tendsto_weightedRDist_zero [Fintype V] [DecidableEq V]
    {W : Matrix V V (WithTop ℝ)} (hW : IsPosRealWeight W)
    {i j : V} {d : ℝ} (hd : realDist W i j = (d : WithTop ℝ)) :
    Tendsto (fun γ : ℝ => weightedRDist (realWeightStepMatrix W γ) γ i j)
      (𝓝[>] (0 : ℝ)) (𝓝 d) := by
  obtain ⟨hm_pos, hratio⟩ := tendsto_realResolvent_div_rpow_dist hW hd
  have hm_real_pos : (0 : ℝ) < (realShortestWalkCount W i j : ℝ) := by exact_mod_cast hm_pos
  have hlog_ratio :
      Tendsto
        (fun γ : ℝ =>
          Real.log (weightedResolvent (realWeightStepMatrix W γ) i j / γ ^ d))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.log (realShortestWalkCount W i j : ℝ))) :=
    (Real.continuousAt_log hm_real_pos.ne').tendsto.comp hratio
  have hlog_inv : Tendsto (fun γ : ℝ => (Real.log γ)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have herr_zero :
      Tendsto
        (fun γ : ℝ =>
          Real.log (weightedResolvent (realWeightStepMatrix W γ) i j / γ ^ d) / Real.log γ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hprod := hlog_ratio.mul hlog_inv
    simpa [div_eq_mul_inv] using hprod
  have hev_eq :
      (fun γ : ℝ => weightedRDist (realWeightStepMatrix W γ) γ i j) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun γ : ℝ =>
        d + Real.log (weightedResolvent (realWeightStepMatrix W γ) i j / γ ^ d) / Real.log γ) := by
    have hpos_ratio :
        ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
          0 < weightedResolvent (realWeightStepMatrix W γ) i j / γ ^ d :=
      hratio.eventually (lt_mem_nhds hm_real_pos)
    have hlt1 : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), γ < 1 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hlt1, hpos_ratio] with γ (hγ0 : 0 < γ) hγ1 hrat_pos
    have hpow_pos : 0 < γ ^ d := Real.rpow_pos_of_pos hγ0 d
    have hlogγ_ne : Real.log γ ≠ 0 := (Real.log_neg hγ0 hγ1).ne
    have hY_eq : weightedResolvent (realWeightStepMatrix W γ) i j =
        γ ^ d * (weightedResolvent (realWeightStepMatrix W γ) i j / γ ^ d) := by
      field_simp [hpow_pos.ne']
    rw [weightedRDist_eq_div_log]
    calc Real.log (weightedResolvent (realWeightStepMatrix W γ) i j) / Real.log γ
        = Real.log (γ ^ d * (weightedResolvent (realWeightStepMatrix W γ) i j / γ ^ d)) /
            Real.log γ := by rw [← hY_eq]
      _ = (Real.log (γ ^ d) +
            Real.log (weightedResolvent (realWeightStepMatrix W γ) i j / γ ^ d)) /
            Real.log γ := by rw [Real.log_mul hpow_pos.ne' hrat_pos.ne']
      _ = (d * Real.log γ +
            Real.log (weightedResolvent (realWeightStepMatrix W γ) i j / γ ^ d)) /
            Real.log γ := by rw [Real.log_rpow hγ0]
      _ = d + Real.log (weightedResolvent (realWeightStepMatrix W γ) i j / γ ^ d) /
            Real.log γ := by rw [add_div, mul_div_cancel_right₀ d hlogγ_ne]
  have hsum_lim :
      Tendsto
        (fun γ : ℝ =>
          d + Real.log (weightedResolvent (realWeightStepMatrix W γ) i j / γ ^ d) / Real.log γ)
        (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    simpa using tendsto_const_nhds.add herr_zero
  exact hsum_lim.congr' hev_eq.symm

/-- **Unweighted `γ → 0⁺` limit (Eq. (2), `main.tex:122`)**: for every reachable pair `(j, i)` in
an unweighted directed graph `G` with distance `D_{ij} = d`, `R_{ij}(γ) → d` as `γ → 0⁺`. -/
theorem tendsto_unweightedRDist_zero [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    {i j : V} {d : ℕ} (hd : unweightedDist G i j = (d : WithTop ℕ)) :
    Tendsto (fun γ : ℝ => rDist (paperAdjMatrix G) γ i j) (𝓝[>] (0 : ℝ)) (𝓝 (d : ℝ)) := by
  let W : Matrix V V (WithTop ℝ) := Matrix.of fun u v => if G.Adj v u then (1 : WithTop ℝ) else ⊤
  have hW : IsPosRealWeight W := by
    rw [isPosRealWeight_iff]
    intro u v w hw
    simp only [W, Matrix.of_apply] at hw
    split_ifs at hw with h
    · have hw1 : (1 : ℝ) = w := WithTop.coe_injective hw
      linarith
    · exact absurd hw WithTop.top_ne_coe
  have hstep : ∀ γ : ℝ, 0 < γ → realWeightStepMatrix W γ = γ • paperAdjMatrix G := by
    intro γ hγ0
    ext u v
    rw [Matrix.smul_apply, smul_eq_mul, paperAdjMatrix_apply]
    by_cases h : G.Adj v u
    · have hWuv : W u v = ((1 : ℝ) : WithTop ℝ) := by simp [W, h]
      rw [realWeightStepMatrix_apply_coe W γ hWuv]
      simp [h]
    · have hWuv : W u v = ⊤ := by simp [W, h]
      rw [realWeightStepMatrix_apply_top W γ hWuv]
      simp [h]
  have hwalk_wt_pos : ∀ {u : V} {l : List V},
      IsDirectedWalk G u l → realWalkWeight W u l = ((l.length : ℝ) : WithTop ℝ) := by
    intro u l
    induction l generalizing u with
    | nil => intro _; simp
    | cons v l ih =>
      intro h
      obtain ⟨hstep_adj, hrest⟩ := (isDirectedWalk_cons G u v l).mp h
      rw [realWalkWeight_cons, ih hrest, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hWvu : W v u = ((1 : ℝ) : WithTop ℝ) := by simp [W, hstep_adj]
      rw [hWvu, ← WithTop.coe_add, add_comm]
  have hwalk_wt_neg : ∀ {u : V} {l : List V},
      ¬ IsDirectedWalk G u l → realWalkWeight W u l = ⊤ := by
    intro u l
    induction l generalizing u with
    | nil => intro h; exact absurd ((isDirectedWalk_nil G u).mpr trivial) h
    | cons v l ih =>
      intro h
      rw [isDirectedWalk_cons] at h
      rw [realWalkWeight_cons]
      by_cases hstep_adj : G.Adj u v
      · have hWvu : W v u = ((1 : ℝ) : WithTop ℝ) := by simp [W, hstep_adj]
        rw [hWvu, ih fun hr => h ⟨hstep_adj, hr⟩]
        exact WithTop.add_top _
      · have hWvu : W v u = ⊤ := by simp [W, hstep_adj]
        rw [hWvu]
        exact WithTop.top_add _
  have hdist_real : realDist W i j = ((d : ℝ) : WithTop ℝ) := by
    have hsd := isShortestDistances_real hW j i
    obtain ⟨hpos_d, hmin_d⟩ := (unweightedDist_eq_coe_iff G i j d).mp hd
    obtain ⟨l, hlen, hwalk, hlast⟩ := (walkCount_pos_iff_exists_walk G d i j).mp hpos_d
    have hle_d : realDist W i j ≤ ((d : ℝ) : WithTop ℝ) := by
      have h := hsd.1 ⟨l, hlast, rfl⟩
      rw [Matrix.of_apply, ← MinTropical.untrop_le_iff, MinTropical.untrop_trop,
        ← realWalkWeight_eq_untrop, hwalk_wt_pos hwalk, hlen] at h
      exact h
    have hpow_ne : ((1 + realTropMatrix W) ^ (Fintype.card V - 1)) j i ≠ 0 := by
      intro h0
      have htop : realDist W i j = ⊤ := by
        rw [realDist_eq_untrop, h0, MinTropical.untrop_zero]
      rw [htop] at hle_d
      exact not_le_of_gt (WithTop.coe_lt_top (d : ℝ)) hle_d
    rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow
        (realTropMatrix W) (Fintype.card V - 1) j i with h0 | ⟨l', _, hl'last, hw'⟩
    · exact absurd h0 hpow_ne
    · have hwt' : realWalkWeight W j l' = realDist W i j := by
        rw [realWalkWeight_eq_untrop, hw', ← realDist_eq_untrop]
      have hl'walk : IsDirectedWalk G j l' := by
        by_contra hnot
        rw [hwalk_wt_neg hnot] at hwt'
        rw [← hwt'] at hle_d
        exact not_le_of_gt (WithTop.coe_lt_top (d : ℝ)) hle_d
      have hpos' : 0 < walkCount G l'.length i j :=
        (walkCount_pos_iff_exists_walk G l'.length i j).mpr ⟨l', rfl, hl'walk, hl'last⟩
      have hd_le_len : d ≤ l'.length := by
        by_contra hlt
        exact (Nat.ne_of_gt hpos') (hmin_d l'.length (Nat.lt_of_not_le hlt))
      have hge_d : ((d : ℝ) : WithTop ℝ) ≤ realDist W i j := by
        rw [← hwt', hwalk_wt_pos hl'walk]
        exact WithTop.coe_le_coe.mpr (by exact_mod_cast hd_le_len)
      exact le_antisymm hle_d hge_d
  have hlim := tendsto_weightedRDist_zero hW hdist_real
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ0 : 0 < γ)
  rw [hstep γ hγ0, rDist_eq_weightedRDist]

end Papers.arxiv_2308_07403
