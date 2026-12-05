module

/- Source paper attribution (adapted work):
   Adapted from: Anas Mifrani, "A Counterexample and a Corrective to the Vector Extension of the
   Bellman Equations of a Markov Decision Process", arXiv:2306.16937 (2023-06-29),
   https://arxiv.org/abs/2306.16937. Copyright © 2023 Anas Mifrani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2306_16937.Sufficiency

import Mathlib.Tactic.FinCases

/-!
# State-History Policies and Exact Characterization of White's Equations

This module formalizes Section 5 of Mifrani (arXiv:2306.16937), resolving White's equations over
the augmented state-history policy space `M.HistoryPolicy` (`P`):

- **Glued state-history policies (Proposition 4)**: explicit construction `glueHistoryPolicy` and
  general tail-agreement identity `historyExpectedReward_eq_of_glue`, showing how a current action
  `a` and state-indexed continuation policies `(πs j)_{j ∈ S}` compose into a single policy in
  `P` attaining the one-step Bellman backup vector.
- **White's compact kernel theorem (Theorem 2)**: repaired statement requiring reflexivity,
  transitivity, and antisymmetry (`white1977_compact_kernel_repaired`), paired with explicit
  counterexamples (`theorem2_missing_refl_counterexample`, `theorem2_missing_trans_counterexample`,
  `theorem2_missing_antisymm_counterexample`) showing why each partial-order axiom is needed when
  upper cones are closed on a compact space.
- **Simultaneous subsequence extraction (Lemma 4)**: existence of a common strictly increasing index
  subsequence converging simultaneously for `k` sequences in `[0, 1]` and `k` compact-valued vector
  sequences in `ℝ^m` (`exists_strictMono_tendsto_weighted_sum`).
- **Compactness and efficiency of `V'_t(h_t)` (Lemma 3)**: continuity of `historyExpectedReward` on
  compact `M.HistoryPolicy`, compactness of `M.historyReturnSet t h`, and domination by elements
  of `Order.maximalElements (M.historyReturnSet t h)`.
- **Unconditional validity of `(P')` and characterization of `U_t(s)` (Proposition 5, Theorems
  3–5, Proposition 6, Corollary 3)**: proof that `M.HasPropertyP'` holds unconditionally for every
  `VectorMDP`, that `M.historyWhiteSet t h = Order.maximalElements (M.historyReturnSet t h)`, that
  `M.historyWhiteSet t h = M.whiteSet t (h (Fin.last t.val))`, and consequently that White's
  equations compute `e(V'_t(h_t))` in general and agree with `e(V_1(s))` under deterministic
  dynamics.

## Main declarations

- `ProbabilityTheory.VectorMDP.glueHistoryPolicy`,
  `ProbabilityTheory.VectorMDP.historyExpectedReward_eq_of_glue`,
  `ProbabilityTheory.VectorMDP.historyExpectedReward_glueHistoryPolicy`.
- `ProbabilityTheory.VectorMDP.white1977_compact_kernel_repaired`,
  `ProbabilityTheory.VectorMDP.theorem2_missing_refl_counterexample`,
  `ProbabilityTheory.VectorMDP.theorem2_missing_trans_counterexample`,
  `ProbabilityTheory.VectorMDP.theorem2_missing_antisymm_counterexample`.
- `ProbabilityTheory.VectorMDP.exists_strictMono_tendsto_weighted_sum`.
- `ProbabilityTheory.VectorMDP.continuous_historyExpectedReward`,
  `ProbabilityTheory.VectorMDP.historyReturnSet_isCompact`,
  `ProbabilityTheory.VectorMDP.exists_le_mem_maximalElements_historyReturnSet`.
- `ProbabilityTheory.VectorMDP.hasPropertyP'_all`,
- `ProbabilityTheory.VectorMDP.historyWhiteSet_eq_maximalElements_historyReturnSet_of_hasPropertyP'`
- `ProbabilityTheory.VectorMDP.historyWhiteSet_eq_maximalElements_historyReturnSet`,
  `ProbabilityTheory.VectorMDP.isHistoryWhiteSolution_maximalElements_historyReturnSet`,
  `ProbabilityTheory.VectorMDP.historyWhiteSet_eq_whiteSet`,
  `ProbabilityTheory.VectorMDP.whiteSet_eq_maximalElements_historyReturnSet`,
  `ProbabilityTheory.VectorMDP.IsDeterministic.maximalElements_markovReturnSet_eq_historyReturnSet`.

## Source correspondence

- `main.tex` (Section 5):
  - Proposition 4: `VectorMDP.glueHistoryPolicy`,
    `VectorMDP.historyExpectedReward_eq_of_glue`,
    `VectorMDP.historyExpectedReward_glueHistoryPolicy`.
  - Theorem 2 (repaired and missing-axiom disproofs):
    `VectorMDP.white1977_compact_kernel_repaired`,
    `VectorMDP.theorem2_missing_refl_counterexample`,
    `VectorMDP.theorem2_missing_trans_counterexample`,
    `VectorMDP.theorem2_missing_antisymm_counterexample`.
  - Lemma 4: `VectorMDP.exists_strictMono_tendsto_weighted_sum`.
  - Lemma 3: `VectorMDP.exists_le_mem_maximalElements_historyReturnSet`.
  - Proposition 5:
    `VectorMDP.historyWhiteSet_eq_maximalElements_historyReturnSet_of_hasPropertyP'`,
    `VectorMDP.isHistoryWhiteSolution_maximalElements_historyReturnSet_of_hasPropertyP'`.
  - Theorem 3: `VectorMDP.hasPropertyP'_all`.
  - Theorem 4: `VectorMDP.historyWhiteSet_eq_maximalElements_historyReturnSet`,
    `VectorMDP.isHistoryWhiteSolution_maximalElements_historyReturnSet`.
  - Proposition 6: `VectorMDP.historyWhiteSet_eq_whiteSet`.
  - Theorem 5: `VectorMDP.whiteSet_eq_maximalElements_historyReturnSet`.
  - Corollary 3:
    `VectorMDP.IsDeterministic.maximalElements_markovReturnSet_eq_historyReturnSet`.

## Formalization Notes

- Theorem 2 (`main.tex` lines 305–307) states White's 1977 compact kernel theorem for an arbitrary
  binary relation `R` with closed upper sections on a compact space, omitting reflexivity,
  transitivity, and antisymmetry. We formalize the repaired partial-order theorem
  `white1977_compact_kernel_repaired` and verify via `theorem2_missing_refl_counterexample`,
  `theorem2_missing_trans_counterexample`, and `theorem2_missing_antisymm_counterexample` that
  each omitted condition is independently necessary.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology

namespace ProbabilityTheory

namespace VectorMDP

section PropositionFour

variable {S A : Type*} {m N : ℕ} [Fintype S] [TopologicalSpace A]
variable (M : VectorMDP S A m N)

/-- Ambient action underlying the glued state-history policy `glueHistoryPolicy`. -/
def glueHistoryPolicyVal (t : Fin (N - 1)) (h : StateHistory S t.val)
    (πs : S → M.HistoryPolicy) (a : M.availAction (h (Fin.last t.val)))
    (k : Fin (N - 1)) (hk_hist : StateHistory S k.val) : A := by
  classical exact
    if h_kt : k.val = t.val then
      if ∀ i : Fin (t.val + 1), hk_hist ⟨i.val, by omega⟩ = h i then a.1
      else (πs (h (Fin.last t.val)) k hk_hist).1
    else if h_gt : t.val < k.val then (πs (hk_hist ⟨t.val + 1, by omega⟩) k hk_hist).1
    else (πs (h (Fin.last t.val)) k hk_hist).1

/-- Definitional unfolding of `VectorMDP.glueHistoryPolicyVal`. -/
lemma glueHistoryPolicyVal_def (t : Fin (N - 1)) (h : StateHistory S t.val)
    (πs : S → M.HistoryPolicy) (a : M.availAction (h (Fin.last t.val)))
    (k : Fin (N - 1)) (hk_hist : StateHistory S k.val) :
    M.glueHistoryPolicyVal t h πs a k hk_hist =
      (by
        classical exact
          if h_kt : k.val = t.val then
            if ∀ i : Fin (t.val + 1), hk_hist ⟨i.val, by omega⟩ = h i then a.1
            else (πs (h (Fin.last t.val)) k hk_hist).1
          else if h_gt : t.val < k.val then (πs (hk_hist ⟨t.val + 1, by omega⟩) k hk_hist).1
          else (πs (h (Fin.last t.val)) k hk_hist).1) := rfl

/-- Proof that `glueHistoryPolicyVal` remains in the available action set at the last state of
`hk_hist`. -/
lemma glueHistoryPolicyVal_mem (t : Fin (N - 1)) (h : StateHistory S t.val)
    (πs : S → M.HistoryPolicy) (a : M.availAction (h (Fin.last t.val)))
    (k : Fin (N - 1)) (hk_hist : StateHistory S k.val) :
    M.glueHistoryPolicyVal t h πs a k hk_hist ∈ M.avail (hk_hist (Fin.last k.val)) := by
  classical
  dsimp only [glueHistoryPolicyVal]
  split_ifs with h_kt h_pref h_gt
  · have hlast : hk_hist (Fin.last k.val) = h (Fin.last t.val) := by
      have hidx : (⟨t.val, by omega⟩ : Fin (k.val + 1)) = Fin.last k.val :=
        Fin.ext h_kt.symm
      rw [← hidx]
      exact h_pref (Fin.last t.val)
    rw [hlast]
    exact a.2
  · exact (πs (h (Fin.last t.val)) k hk_hist).2
  · exact (πs (hk_hist ⟨t.val + 1, by omega⟩) k hk_hist).2
  · exact (πs (h (Fin.last t.val)) k hk_hist).2

/-- Glued state-history policy selecting `a` at `(t, h)` and following `πs j` from epoch `t + 1`
onward whenever the observed state at epoch `t + 1` is `j`. -/
def glueHistoryPolicy (t : Fin (N - 1)) (h : StateHistory S t.val)
    (πs : S → M.HistoryPolicy) (a : M.availAction (h (Fin.last t.val))) : M.HistoryPolicy :=
  fun k hk_hist ↦
    ⟨M.glueHistoryPolicyVal t h πs a k hk_hist, M.glueHistoryPolicyVal_mem t h πs a k hk_hist⟩

/-- Definitional unfolding of `VectorMDP.glueHistoryPolicy`. -/
lemma glueHistoryPolicy_def (t : Fin (N - 1)) (h : StateHistory S t.val)
    (πs : S → M.HistoryPolicy) (a : M.availAction (h (Fin.last t.val))) :
    M.glueHistoryPolicy t h πs a =
      fun k hk_hist ↦
        ⟨M.glueHistoryPolicyVal t h πs a k hk_hist,
          M.glueHistoryPolicyVal_mem t h πs a k hk_hist⟩ := rfl

/-- At epoch `t` and history `h`, `M.glueHistoryPolicy t h πs a` chooses `a`. -/
@[simp]
lemma glueHistoryPolicy_self (t : Fin (N - 1)) (h : StateHistory S t.val)
    (πs : S → M.HistoryPolicy) (a : M.availAction (h (Fin.last t.val))) :
    M.glueHistoryPolicy t h πs a t h = a := by
  classical
  apply Subtype.ext
  change M.glueHistoryPolicyVal t h πs a t h = a.1
  simp [glueHistoryPolicyVal]

/-- At any future decision epoch `k > t`, `M.glueHistoryPolicy t h πs a` follows `πs` indexed by
the state observed at epoch `t + 1`. -/
lemma glueHistoryPolicy_of_gt (t : Fin (N - 1)) (h : StateHistory S t.val)
    (πs : S → M.HistoryPolicy) (a : M.availAction (h (Fin.last t.val)))
    {k : Fin (N - 1)} (hk : t.val < k.val) (hk_hist : StateHistory S k.val) :
    M.glueHistoryPolicy t h πs a k hk_hist = πs (hk_hist ⟨t.val + 1, by omega⟩) k hk_hist := by
  classical
  apply Subtype.ext
  change M.glueHistoryPolicyVal t h πs a k hk_hist =
    (πs (hk_hist ⟨t.val + 1, by omega⟩) k hk_hist).1
  have hne : k.val ≠ t.val := by omega
  simp [glueHistoryPolicyVal, hne, hk]

/-- Any state-history policy selecting `a` at `(t, h)` and agreeing with `πs` at future epochs
extending `h` attains the one-step Bellman backup vector at `(t, h)`. -/
theorem historyExpectedReward_eq_of_glue {t : Fin (N - 1)} {h : StateHistory S t.val}
    {πs : S → M.HistoryPolicy} {a : M.availAction (h (Fin.last t.val))} {π : M.HistoryPolicy}
    (h_at : π t h = a)
    (h_after : ∀ (k : Fin (N - 1)) (_hk : t.val < k.val) (hk_hist : StateHistory S k.val),
      (∀ i : Fin (t.val + 1), hk_hist ⟨i.val, by omega⟩ = h i) →
      π k hk_hist = πs (hk_hist ⟨t.val + 1, by omega⟩) k hk_hist) :
    M.historyExpectedReward π (M.epochCast t) h =
      M.reward t (h (Fin.last t.val)) a.1 +
        ∑ j : S, M.transition t (h (Fin.last t.val)) a.1 j •
          M.historyExpectedReward (πs j) (M.succEpoch t) (Fin.snoc h j) := by
  rw [M.historyExpectedReward_step π t h, h_at]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine M.historyExpectedReward_congr_tail (M.succEpoch t) fun k hk_ge hk_hist hpref ↦ ?_
  have hk_gt : t.val < k.val := by
    change t.val + 1 ≤ k.val at hk_ge
    omega
  have h_ext : ∀ i : Fin (t.val + 1), hk_hist ⟨i.val, by omega⟩ = h i := fun i ↦ by
    have h1 := hpref i.castSucc
    have h2 : Fin.snoc (α := fun _ ↦ S) h j i.castSucc = h i :=
      Fin.snoc_castSucc (α := fun _ ↦ S) j h i
    exact h1.trans h2
  have hj_eq : hk_hist ⟨t.val + 1, by omega⟩ = j := by
    have h1 := hpref (Fin.last (t.val + 1))
    have h2 : Fin.snoc (α := fun _ ↦ S) h j (Fin.last (t.val + 1)) = j :=
      Fin.snoc_last (α := fun _ ↦ S) j h
    exact h1.trans h2
  rw [h_after k hk_gt hk_hist h_ext, hj_eq]

/-- The glued state-history policy `M.glueHistoryPolicy t h πs a` attains the one-step Bellman
backup vector at `(t, h)`. -/
theorem historyExpectedReward_glueHistoryPolicy (t : Fin (N - 1)) (h : StateHistory S t.val)
    (πs : S → M.HistoryPolicy) (a : M.availAction (h (Fin.last t.val))) :
    M.historyExpectedReward (M.glueHistoryPolicy t h πs a) (M.epochCast t) h =
      M.reward t (h (Fin.last t.val)) a.1 +
        ∑ j : S, M.transition t (h (Fin.last t.val)) a.1 j •
          M.historyExpectedReward (πs j) (M.succEpoch t) (Fin.snoc h j) :=
  M.historyExpectedReward_eq_of_glue (M.glueHistoryPolicy_self t h πs a)
    fun _ hk hk_hist _ ↦ M.glueHistoryPolicy_of_gt t h πs a hk hk_hist

end PropositionFour

section TheoremTwoAndLemmaFour

/-- Compact kernel existence for partial orders: on a compact space `X`, if `r` is reflexive,
transitive, and antisymmetric with closed upper sections `{y | r y x}`, every `x : X` is
`r`-dominated by an element of `Order.relMaximalElements r Set.univ`. -/
theorem white1977_compact_kernel_repaired {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {r : X → X → Prop} (hrefl : ∀ x, r x x) (htrans : ∀ x y z, r x y → r y z → r x z)
    (hanti : ∀ x y, r x y → r y x → x = y) (hclosed : ∀ x : X, IsClosed {y : X | r y x})
    (x : X) :
    ∃ y ∈ Order.relMaximalElements r Set.univ, r y x :=
  Order.exists_mem_relMaximalElements_compactSpace hrefl htrans hanti hclosed x

/-- Sharpness witness for reflexivity in the compact kernel theorem: the empty relation on
compact `Unit` has closed upper sections and satisfies transitivity and antisymmetry, yet fails
`r`-domination by `Order.relMaximalElements r Set.univ`. -/
theorem theorem2_missing_refl_counterexample :
    let r : Unit → Unit → Prop := fun _ _ ↦ False
    CompactSpace Unit ∧ (∀ x : Unit, IsClosed {y : Unit | r y x}) ∧
      (∀ x y z : Unit, r x y → r y z → r x z) ∧ (∀ x y : Unit, r x y → r y x → x = y) ∧
      ¬ (∀ x : Unit, ∃ y ∈ Order.relMaximalElements r Set.univ, r y x) :=
  ⟨inferInstance, fun _ ↦ isClosed_empty, fun _ _ _ h _ ↦ h, fun _ _ h _ ↦ False.elim h,
    fun h ↦ Order.not_exists_mem_relMaximalElements_empty_rel (h ())⟩

/-- Sharpness witness for transitivity in the compact kernel theorem: `Order.cycleFinThree` on
compact `Fin 3` has closed upper sections and satisfies reflexivity and antisymmetry, yet its
`Order.relMaximalElements` set is empty. -/
theorem theorem2_missing_trans_counterexample :
    CompactSpace (Fin 3) ∧ (∀ x : Fin 3, IsClosed {y : Fin 3 | Order.cycleFinThree y x}) ∧
      (∀ x : Fin 3, Order.cycleFinThree x x) ∧
      (∀ x y : Fin 3, Order.cycleFinThree x y → Order.cycleFinThree y x → x = y) ∧
      ¬ (∀ x : Fin 3, ∃ y ∈ Order.relMaximalElements Order.cycleFinThree Set.univ,
        Order.cycleFinThree y x) := by
  refine ⟨inferInstance, fun _ ↦ isClosed_discrete _,
    fun _ ↦ Order.cycleFinThree_iff.mpr (Or.inl rfl), ?_, fun h ↦ ?_⟩
  · intro x y hxy hyx
    rw [Order.cycleFinThree_iff] at hxy hyx
    rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hyx with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | rfl | exact h.symm | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  · obtain ⟨y, hy, _⟩ := h 0
    rw [Order.relMaximalElements_cycle_fin_three] at hy
    exact hy

/-- Sharpness witness for antisymmetry in the compact kernel theorem: the universal preorder on
compact `Bool` has closed upper sections and satisfies reflexivity and transitivity, yet its
`Order.relMaximalElements` set is empty. -/
theorem theorem2_missing_antisymm_counterexample :
    let r : Bool → Bool → Prop := fun _ _ ↦ True
    CompactSpace Bool ∧ (∀ x : Bool, IsClosed {y : Bool | r y x}) ∧ (∀ x : Bool, r x x) ∧
      (∀ x y z : Bool, r x y → r y z → r x z) ∧
      ¬ (∀ x : Bool, ∃ y ∈ Order.relMaximalElements r Set.univ, r y x) := by
  refine ⟨inferInstance, fun _ ↦ isClosed_univ, fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial,
    fun h ↦ ?_⟩
  obtain ⟨y, hy, _⟩ := h false
  rw [Order.relMaximalElements_total_bool] at hy
  exact hy

/-- Simultaneous convergent subsequence extraction for `k` sequences in `[0, 1]` and `k` sequences
inside compact subsets `U i ⊆ ℝ^m`, preserving weighted finite sums. -/
theorem exists_strictMono_tendsto_weighted_sum {k m : ℕ} (U : Fin k → Set (Fin m → ℝ))
    (hU : ∀ i, IsCompact (U i)) (p : Fin k → ℕ → ℝ) (hp : ∀ i n, p i n ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin k → ℕ → Fin m → ℝ) (hx : ∀ i n, x i n ∈ U i) :
    ∃ (φ : ℕ → ℕ) (pStar : Fin k → ℝ) (xStar : Fin k → Fin m → ℝ),
      StrictMono φ ∧ (∀ i, pStar i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, xStar i ∈ U i) ∧
        (∀ i, Filter.Tendsto (fun n ↦ p i (φ n)) Filter.atTop (nhds (pStar i))) ∧
        (∀ i, Filter.Tendsto (fun n ↦ x i (φ n)) Filter.atTop (nhds (xStar i))) ∧
        Filter.Tendsto (fun n ↦ ∑ i : Fin k, p i (φ n) • x i (φ n)) Filter.atTop
          (nhds (∑ i : Fin k, pStar i • xStar i)) := by
  let K : Set (Fin k → ℝ × (Fin m → ℝ)) := Set.pi Set.univ fun i ↦ Set.Icc (0 : ℝ) 1 ×ˢ U i
  have hK : IsCompact K := isCompact_univ_pi fun i ↦ isCompact_Icc.prod (hU i)
  have hseq : ∀ n : ℕ, (fun i : Fin k ↦ (p i n, x i n)) ∈ K :=
    fun n i _ ↦ ⟨hp i n, hx i n⟩
  obtain ⟨y, hyK, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact hseq
  let pStar : Fin k → ℝ := fun i ↦ (y i).1
  let xStar : Fin k → Fin m → ℝ := fun i ↦ (y i).2
  have hp_lim : ∀ i, Filter.Tendsto (fun n ↦ p i (φ n)) Filter.atTop (nhds (pStar i)) := fun i ↦
    continuous_fst.continuousAt.tendsto.comp ((continuous_apply i).continuousAt.tendsto.comp hφ_lim)
  have hx_lim : ∀ i, Filter.Tendsto (fun n ↦ x i (φ n)) Filter.atTop (nhds (xStar i)) := fun i ↦
    continuous_snd.continuousAt.tendsto.comp ((continuous_apply i).continuousAt.tendsto.comp hφ_lim)
  refine ⟨φ, pStar, xStar, hφ_mono, fun i ↦ (hyK i (Set.mem_univ i)).1,
    fun i ↦ (hyK i (Set.mem_univ i)).2, hp_lim, hx_lim, ?_⟩
  exact tendsto_finsetSum Finset.univ fun i _ ↦ (hp_lim i).smul (hx_lim i)

end TheoremTwoAndLemmaFour

section HistoryWhiteEquations

variable {S A : Type*} {m N : ℕ} [Fintype S] [TopologicalSpace A]
variable (M : VectorMDP S A m N)

private lemma continuous_historyExpectedReward_aux :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r → ∀ h : StateHistory S t₀,
      Continuous (fun π : M.HistoryPolicy ↦ M.historyExpectedReward π ⟨t₀, ht₀⟩ h)
  | 0, t₀, ht₀, htr, h => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    change Continuous (fun π : M.HistoryPolicy ↦ M.historyExpectedReward π M.lastEpoch h)
    simp_rw [M.historyExpectedReward_lastEpoch]
    exact continuous_const
  | r + 1, t₀, ht₀, htr, h => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    change Continuous (fun π : M.HistoryPolicy ↦ M.historyExpectedReward π (M.epochCast t') h)
    simp_rw [M.historyExpectedReward_step _ t' h]
    have hact : Continuous (fun π : M.HistoryPolicy ↦ π t' h) :=
      (continuous_apply h).comp (continuous_apply t')
    have hrew : Continuous (fun a : M.availAction (h (Fin.last t'.val)) ↦
        M.reward t' (h (Fin.last t'.val)) a.1) :=
      (M.reward_continuous t' (h (Fin.last t'.val))).domRestrict
    have htr_cont : ∀ j : S, Continuous (fun a : M.availAction (h (Fin.last t'.val)) ↦
        M.transition t' (h (Fin.last t'.val)) a.1 j) :=
      fun j ↦ (M.transition_continuous t' (h (Fin.last t'.val)) j).domRestrict
    have hrec : ∀ j : S, Continuous (fun π : M.HistoryPolicy ↦
        M.historyExpectedReward π (M.succEpoch t') (Fin.snoc h j)) :=
      fun j ↦ continuous_historyExpectedReward_aux r (t₀ + 1) (by omega) (by omega)
        (Fin.snoc h j)
    exact (hrew.comp hact).add
      (continuous_finsetSum _ fun j _ ↦ ((htr_cont j).comp hact).smul (hrec j))

/-- Continuity of `π ↦ M.historyExpectedReward π t h` on the compact space `M.HistoryPolicy`
equipped with the topology of pointwise convergence. -/
theorem continuous_historyExpectedReward (t : Fin N) (h : StateHistory S t.val) :
    Continuous (fun π : M.HistoryPolicy ↦ M.historyExpectedReward π t h) :=
  M.continuous_historyExpectedReward_aux (N - 1 - t.val) t.val t.isLt rfl h

/-- Compactness of the set `M.historyReturnSet t h` of state-history policy returns. -/
theorem historyReturnSet_isCompact (t : Fin N) (h : StateHistory S t.val) :
    IsCompact (M.historyReturnSet t h) := by
  rw [M.historyReturnSet_def t h]
  exact isCompact_range (M.continuous_historyExpectedReward t h)

/-- Every state-history policy return `u ∈ M.historyReturnSet t h` is dominated by a
Pareto-efficient element `v ∈ Order.maximalElements (M.historyReturnSet t h)`. -/
theorem exists_le_mem_maximalElements_historyReturnSet {t : Fin N} {h : StateHistory S t.val}
    {u : Fin m → ℝ} (hu : u ∈ M.historyReturnSet t h) :
    ∃ v ∈ Order.maximalElements (M.historyReturnSet t h), u ≤ v :=
  Order.exists_mem_relMaximalElements_of_isCompact (r := fun y x ↦ x ≤ y)
    (fun _ ↦ le_rfl) (fun _ _ _ hab hbc ↦ le_trans hbc hab)
    (fun _ _ hab hba ↦ le_antisymm hba hab)
    (M.historyReturnSet_isCompact t h)
    (fun _ _ ↦ (M.historyReturnSet_isCompact t h).isClosed.inter isClosed_Ici)
    u hu

private lemma historyReturnSet_lastEpoch_eq (h : StateHistory S M.lastEpoch.val) :
    M.historyReturnSet M.lastEpoch h = {M.terminalReward (h (Fin.last M.lastEpoch.val))} := by
  ext v
  rw [M.mem_historyReturnSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨π, rfl⟩
    exact M.historyExpectedReward_lastEpoch π h
  · rintro rfl
    let π₀ : M.HistoryPolicy := fun k hk ↦ Classical.arbitrary (M.availAction (hk (Fin.last k.val)))
    exact ⟨π₀, M.historyExpectedReward_lastEpoch π₀ h⟩

private lemma historyWhiteSet_eq_maximalElements_historyReturnSet_aux (hP' : M.HasPropertyP') :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r → ∀ h : StateHistory S t₀,
      M.historyWhiteSet ⟨t₀, ht₀⟩ h = Order.maximalElements (M.historyReturnSet ⟨t₀, ht₀⟩ h)
  | 0, t₀, ht₀, htr, h => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    change M.historyWhiteSet M.lastEpoch h =
      Order.maximalElements (M.historyReturnSet M.lastEpoch h)
    rw [M.historyWhiteSet_lastEpoch h, M.historyReturnSet_lastEpoch_eq h]
    ext v
    simp only [Set.mem_singleton_iff, Order.mem_maximalElements_iff]
    exact ⟨fun hv ↦ ⟨hv, fun _ hy _ ↦ hy.trans hv.symm⟩, fun hv ↦ hv.1⟩
  | r + 1, t₀, ht₀, htr, h => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    change M.historyWhiteSet (M.epochCast t') h =
      Order.maximalElements (M.historyReturnSet (M.epochCast t') h)
    have hIH : ∀ j : S, M.historyWhiteSet (M.succEpoch t') (Fin.snoc h j) =
        Order.maximalElements (M.historyReturnSet (M.succEpoch t') (Fin.snoc h j)) :=
      fun j ↦ historyWhiteSet_eq_maximalElements_historyReturnSet_aux hP' r (t₀ + 1)
        (by omega) (by omega) (Fin.snoc h j)
    have hP'_t : M.historyWhitePreSet t' h ⊆ M.historyReturnSet (M.epochCast t') h :=
      M.hasPropertyP'_iff.mp hP' t' h
    have hsub₁ : Order.maximalElements (M.historyReturnSet (M.epochCast t') h) ⊆
        M.historyWhiteSet (M.epochCast t') h := by
      intro v hv
      obtain ⟨hvV, hvMax⟩ := Order.mem_maximalElements_iff.mp hv
      obtain ⟨π, rfl⟩ := M.mem_historyReturnSet_iff.mp hvV
      have hdom : ∀ j : S, ∃ wj ∈ Order.maximalElements
          (M.historyReturnSet (M.succEpoch t') (Fin.snoc h j)),
          M.historyExpectedReward π (M.succEpoch t') (Fin.snoc h j) ≤ wj :=
        fun j ↦ M.exists_le_mem_maximalElements_historyReturnSet ⟨π, rfl⟩
      choose w hw_mem hw_le using hdom
      let wTot : Fin m → ℝ := M.reward t' (h (Fin.last t'.val)) (π t' h).1 +
        ∑ j : S, M.transition t' (h (Fin.last t'.val)) (π t' h).1 j • w j
      have hw_white : ∀ j : S, w j ∈ M.historyWhiteSet (M.succEpoch t') (Fin.snoc h j) :=
        fun j ↦ by rw [hIH j]; exact hw_mem j
      have hwTot_pre : wTot ∈ M.historyWhitePreSet t' h :=
        M.mem_historyWhitePreSet_iff.mpr ⟨π t' h, w, hw_white, rfl⟩
      have hle : M.historyExpectedReward π (M.epochCast t') h ≤ wTot := by
        rw [M.historyExpectedReward_step π t' h]
        exact vec_add_le_add_left _ (sum_smul_le_sum_smul Finset.univ
          (fun j _ ↦ M.transition_nonneg t' (h (Fin.last t'.val)) (π t' h).1 j (π t' h).2)
          fun j _ ↦ hw_le j)
      have hwTot_eq : wTot = M.historyExpectedReward π (M.epochCast t') h :=
        hvMax wTot (hP'_t hwTot_pre) hle
      have hv_pre : M.historyExpectedReward π (M.epochCast t') h ∈ M.historyWhitePreSet t' h := by
        rw [← hwTot_eq]; exact hwTot_pre
      rw [M.historyWhiteSet_epochCast t' h, Order.mem_maximalElements_iff]
      exact ⟨hv_pre, fun y hy hle_y ↦ hvMax y (hP'_t hy) hle_y⟩
    have hsub₂ : M.historyWhiteSet (M.epochCast t') h ⊆
        Order.maximalElements (M.historyReturnSet (M.epochCast t') h) := by
      intro u hu
      rw [M.historyWhiteSet_epochCast t' h, Order.mem_maximalElements_iff] at hu
      rw [Order.mem_maximalElements_iff]
      refine ⟨hP'_t hu.1, fun y hy huy ↦ ?_⟩
      obtain ⟨v, hv_max, hyv⟩ := M.exists_le_mem_maximalElements_historyReturnSet hy
      have hv_pre : v ∈ M.historyWhitePreSet t' h :=
        M.historyWhiteSet_subset_historyWhitePreSet t' h (hsub₁ hv_max)
      have hvu : v = u := hu.2 v hv_pre (huy.trans hyv)
      exact le_antisymm (hyv.trans hvu.le) huy
    exact Set.Subset.antisymm hsub₂ hsub₁

/-- Under history-dependent backup feasibility `M.HasPropertyP'`, `M.historyWhiteSet t h` equals
`Order.maximalElements (M.historyReturnSet t h)` for all epochs `t` and histories `h`. -/
theorem historyWhiteSet_eq_maximalElements_historyReturnSet_of_hasPropertyP' (hP' : M.HasPropertyP')
    (t : Fin N) (h : StateHistory S t.val) :
    M.historyWhiteSet t h = Order.maximalElements (M.historyReturnSet t h) :=
  M.historyWhiteSet_eq_maximalElements_historyReturnSet_aux hP' (N - 1 - t.val) t.val t.isLt rfl h

/-- Under `M.HasPropertyP'`, `(t, h) ↦ Order.maximalElements (M.historyReturnSet t h)` solves the
history-dependent White equations. -/
theorem isHistoryWhiteSolution_maximalElements_historyReturnSet_of_hasPropertyP'
    (hP' : M.HasPropertyP') :
    M.IsHistoryWhiteSolution (fun t h ↦ Order.maximalElements (M.historyReturnSet t h)) := by
  have heq : (fun t h ↦ Order.maximalElements (M.historyReturnSet t h)) = M.historyWhiteSet := by
    funext t h
    exact (M.historyWhiteSet_eq_maximalElements_historyReturnSet_of_hasPropertyP' hP' t h).symm
  rw [heq]
  exact M.isHistoryWhiteSolution_historyWhiteSet

private lemma historyWhiteSet_eq_singleton_of_eq_lastEpoch {k : Fin N}
    (hk : k = M.lastEpoch) (h1 : StateHistory S k.val) :
    M.historyWhiteSet k h1 = {M.terminalReward (h1 (Fin.last k.val))} := by
  subst hk
  exact M.historyWhiteSet_lastEpoch h1

private lemma historyExpectedReward_eq_of_eq_lastEpoch (π : M.HistoryPolicy) {k : Fin N}
    (hk : k = M.lastEpoch) (h1 : StateHistory S k.val) :
    M.historyExpectedReward π k h1 = M.terminalReward (h1 (Fin.last k.val)) := by
  subst hk
  exact M.historyExpectedReward_lastEpoch π h1

private lemma hasPropertyP'_aux :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N - 1), N - 2 - t₀ = r → ∀ h : StateHistory S t₀,
      M.historyWhitePreSet ⟨t₀, ht₀⟩ h ⊆ M.historyReturnSet (M.epochCast ⟨t₀, ht₀⟩) h
  | 0, t₀, ht₀, htr, h => by
    let t' : Fin (N - 1) := ⟨t₀, ht₀⟩
    have htlast : M.succEpoch t' = M.lastEpoch := by
      apply Fin.ext
      change t₀ + 1 = N - 1
      omega
    intro w hw
    obtain ⟨a, v, hv, rfl⟩ := M.mem_historyWhitePreSet_iff.mp hw
    let π₀ : M.HistoryPolicy := fun k hk ↦ Classical.arbitrary (M.availAction (hk (Fin.last k.val)))
    let π : M.HistoryPolicy := M.glueHistoryPolicy t' h (fun _ ↦ π₀) a
    refine M.mem_historyReturnSet_iff.mpr ⟨π, ?_⟩
    rw [M.historyExpectedReward_glueHistoryPolicy t' h (fun _ ↦ π₀) a]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvj : v j = M.terminalReward j := by
      have hmem := hv j
      rw [M.historyWhiteSet_eq_singleton_of_eq_lastEpoch htlast (Fin.snoc h j),
        Set.mem_singleton_iff] at hmem
      simpa [Fin.snoc_last] using hmem
    have hπj : M.historyExpectedReward π₀ (M.succEpoch t') (Fin.snoc h j) =
        M.terminalReward j := by
      rw [M.historyExpectedReward_eq_of_eq_lastEpoch π₀ htlast (Fin.snoc h j)]
      simp [Fin.snoc_last]
    rw [hvj, hπj]
  | r + 1, t₀, ht₀, htr, h => by
    have ht1 : t₀ + 1 < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht₀⟩
    let t1 : Fin (N - 1) := ⟨t₀ + 1, ht1⟩
    intro w hw
    obtain ⟨a, v, hv, rfl⟩ := M.mem_historyWhitePreSet_iff.mp hw
    have hv_ret : ∀ j : S, ∃ πj : M.HistoryPolicy,
        M.historyExpectedReward πj (M.succEpoch t') (Fin.snoc h j) = v j := fun j ↦ by
      have hvj : v j ∈ M.historyWhiteSet (M.epochCast t1) (Fin.snoc h j) := hv j
      have hpre := M.historyWhiteSet_subset_historyWhitePreSet t1 (Fin.snoc h j) hvj
      have hmem := hasPropertyP'_aux r (t₀ + 1) ht1 (by omega) (Fin.snoc h j) hpre
      obtain ⟨πj, hπj⟩ := M.mem_historyReturnSet_iff.mp hmem
      exact ⟨πj, hπj⟩
    choose πs hπs using hv_ret
    refine M.mem_historyReturnSet_iff.mpr ⟨M.glueHistoryPolicy t' h πs a, ?_⟩
    rw [M.historyExpectedReward_glueHistoryPolicy t' h πs a]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hπs j]

/-- History-dependent backup feasibility `M.HasPropertyP'` holds unconditionally for every
finite-horizon vector MDP. -/
theorem hasPropertyP'_all : M.HasPropertyP' := by
  rw [M.hasPropertyP'_iff]
  intro t h
  exact M.hasPropertyP'_aux (N - 2 - t.val) t.val t.isLt rfl h

/-- Unconditional Pareto characterization for history-dependent policies: `M.historyWhiteSet t h`
equals `Order.maximalElements (M.historyReturnSet t h)` for all epochs `t` and histories `h`. -/
theorem historyWhiteSet_eq_maximalElements_historyReturnSet (t : Fin N) (h : StateHistory S t.val) :
    M.historyWhiteSet t h = Order.maximalElements (M.historyReturnSet t h) :=
  M.historyWhiteSet_eq_maximalElements_historyReturnSet_of_hasPropertyP' M.hasPropertyP'_all t h

/-- Unconditionally, `(t, h) ↦ Order.maximalElements (M.historyReturnSet t h)` solves the
history-dependent White equations (and is the unique solution via
`IsHistoryWhiteSolution.eq_historyWhiteSet`). -/
theorem isHistoryWhiteSolution_maximalElements_historyReturnSet :
    M.IsHistoryWhiteSolution (fun t h ↦ Order.maximalElements (M.historyReturnSet t h)) :=
  M.isHistoryWhiteSolution_maximalElements_historyReturnSet_of_hasPropertyP' M.hasPropertyP'_all

private lemma historyWhiteSet_eq_whiteSet_aux :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r → ∀ h : StateHistory S t₀,
      M.historyWhiteSet ⟨t₀, ht₀⟩ h = M.whiteSet ⟨t₀, ht₀⟩ (h (Fin.last t₀))
  | 0, t₀, ht₀, htr, h => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    change M.historyWhiteSet M.lastEpoch h = M.whiteSet M.lastEpoch (h (Fin.last M.lastEpoch.val))
    rw [M.historyWhiteSet_lastEpoch h, M.whiteSet_lastEpoch (h (Fin.last M.lastEpoch.val))]
  | r + 1, t₀, ht₀, htr, h => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    change M.historyWhiteSet (M.epochCast t') h =
      M.whiteSet (M.epochCast t') (h (Fin.last t'.val))
    have hIH : ∀ j : S,
        M.historyWhiteSet (M.succEpoch t') (Fin.snoc h j) = M.whiteSet (M.succEpoch t') j :=
      fun j ↦ by
        have h1 := historyWhiteSet_eq_whiteSet_aux r (t₀ + 1) (by omega) (by omega) (Fin.snoc h j)
        simpa [Fin.snoc_last] using h1
    have hpre : M.historyWhitePreSet t' h = M.whitePreSet t' (h (Fin.last t'.val)) := by
      ext w
      rw [M.mem_historyWhitePreSet_iff, M.mem_whitePreSet_iff]
      simp_rw [hIH]
    rw [M.historyWhiteSet_epochCast t' h, M.whiteSet_epochCast t' (h (Fin.last t'.val)), hpre]

/-- For every epoch `t` and state history `h`, `M.historyWhiteSet t h` coincides with
`M.whiteSet t (h (Fin.last t.val))`. -/
theorem historyWhiteSet_eq_whiteSet (t : Fin N) (h : StateHistory S t.val) :
    M.historyWhiteSet t h = M.whiteSet t (h (Fin.last t.val)) :=
  M.historyWhiteSet_eq_whiteSet_aux (N - 1 - t.val) t.val t.isLt rfl h

/-- For every finite-horizon vector MDP, `M.whiteSet t (h (Fin.last t.val))` equals
`Order.maximalElements (M.historyReturnSet t h)`, computing the Pareto-efficient set over
state-history policies. -/
theorem whiteSet_eq_maximalElements_historyReturnSet (t : Fin N) (h : StateHistory S t.val) :
    M.whiteSet t (h (Fin.last t.val)) = Order.maximalElements (M.historyReturnSet t h) :=
  (M.historyWhiteSet_eq_whiteSet t h).symm.trans
    (M.historyWhiteSet_eq_maximalElements_historyReturnSet t h)

/-- Under deterministic transition dynamics (`M.IsDeterministic`), Pareto-efficient returns over
Markovian policies coincide with Pareto-efficient returns over state-history policies at every
epoch `t` and state history `h`. -/
theorem IsDeterministic.maximalElements_markovReturnSet_eq_historyReturnSet_at
    {M : VectorMDP S A m N} (hdet : M.IsDeterministic) (t : Fin N) (h : StateHistory S t.val) :
    Order.maximalElements (M.markovReturnSet t (h (Fin.last t.val))) =
      Order.maximalElements (M.historyReturnSet t h) :=
  (hdet.whiteSet_eq_maximalElements_markovReturnSet t (h (Fin.last t.val))).symm.trans
    (M.whiteSet_eq_maximalElements_historyReturnSet t h)

/-- Under deterministic transition dynamics (`M.IsDeterministic`), Pareto-efficient Markovian
and state-history returns coincide at epoch `0` for every initial state `s : S`. -/
theorem IsDeterministic.maximalElements_markovReturnSet_eq_historyReturnSet
    {M : VectorMDP S A m N} (hdet : M.IsDeterministic) (s : S) :
    Order.maximalElements (M.markovReturnSet ⟨0, by have := M.horizon_ge; omega⟩ s) =
      Order.maximalElements
        (M.historyReturnSet ⟨0, by have := M.horizon_ge; omega⟩ (fun _ ↦ s)) := by
  have h := hdet.maximalElements_markovReturnSet_eq_historyReturnSet_at
    ⟨0, by have := M.horizon_ge; omega⟩ (fun _ ↦ s)
  simpa using h

end HistoryWhiteEquations

end VectorMDP

end ProbabilityTheory
