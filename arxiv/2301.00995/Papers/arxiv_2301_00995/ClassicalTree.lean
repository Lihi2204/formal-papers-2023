module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bene Watts, Natalie Parham,
   "Unconditional Quantum Advantage for Sampling with Shallow Circuits", arXiv:2301.00995,
   https://arxiv.org/abs/2301.00995, DOI: https://doi.org/10.22331/q-2026-08-12-2188. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00995.ClassicalGHZ
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8: Classical hardness of sampling `pmmajmod_p` — forest partition and explicit bounds

This module formalizes the core combinatorial and probabilistic machinery of Section 8 of
`arXiv:2301.00995`:
* Balanced binary tree partition into top tree `T_0` and small subtrees `smallTree m K r` of size
  at most `8 d`, with exact path-parity factorization across `T_0` and each small tree.
* `ForestDecomposition` and `lem_partition_inputs_tree` (Lemma 8.4): given any `d`-local function
  `f : {0, 1}^ℓ → {0, 1}^{2m + extra + 1}` with `ℓ ≥ 2m`, extracts `s ≥ m / (194 d^3)` input bits
  controlling pairwise disjoint forests `F_1, ..., F_s` of size `|V(F_i)| ≤ 48 d^2`, leaving `T_0`,
  the extra wire(s), and the target bit fixed by the remaining inputs `y`.
* `claim_unique_min_forest` (Claim 8.6): conditioned on `T_0`, each forest `F_i` has a unique
  assignment minimizing its contribution to `pmmajmodSum`.
* `prob_cond_pmmajmod_wrong_ge` (Claim 8.7 core): general bias `|b| ≤ 1/2` conditional error bound
  via `lem_MMP_of_sum_explicit` (directly reused in Appendix C `BiasedNoise`).
* `prob_targetDist_testTM_le` (Claim 8.9 `T_M` bound): Chernoff bound on minimal forests under the
  uniform target distribution (also directly reused in Appendix C `BiasedNoise`).
* `thm_classical_LB_tree_explicit`: explicit non-asymptotic TVD lower bound for both `pmmajmod`
  (`extra = 0`) and `pmmajmodOdd` (`extra = 1`).
-/

namespace Papers.arxiv_2301_00995

public section

open Finset
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped Cslib.Probability.PMF

/-! ### Balanced binary tree partition into top tree `T_0` and small trees -/

/-- Decidable subtree ancestry predicate on 0-indexed non-root vertices of `B_{m+1}`:
`isSubtreeOf r v = true` iff `r` is an ancestor of `v` (including `v = r`). -/
@[expose] def isSubtreeOf (r v : ℕ) : Bool :=
  if v = r then true
  else if v < 2 then false
  else isSubtreeOf r ((v - 2) / 2)
termination_by v
decreasing_by omega

theorem isSubtreeOf_self (r : ℕ) : isSubtreeOf r r = true := by
  unfold isSubtreeOf; simp

theorem le_of_isSubtreeOf {r v : ℕ} (h : isSubtreeOf r v = true) : r ≤ v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    unfold isSubtreeOf at h
    split_ifs at h with h1 h2
    · omega
    · have hlt := ih ((v - 2) / 2) (by omega) h
      omega

theorem isSubtreeOf_iff_exists_div_pow (r v : ℕ) :
    isSubtreeOf r v = true ↔ ∃ t : ℕ, (v + 2) / 2 ^ t = r + 2 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    unfold isSubtreeOf
    split_ifs with h1 h2
    · subst h1
      constructor
      · intro _; exact ⟨0, by simp⟩
      · intro _; rfl
    · constructor
      · intro h; simp at h
      · rintro ⟨t, ht⟩
        cases t with
        | zero => simp at ht; omega
        | succ t =>
          have hdiv : (v + 2) / 2 ^ (t + 1) ≤ 1 := by
            have hpow : 2 ≤ 2 ^ (t + 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have hlt : v + 2 < 2 * 2 ^ (t + 1) := by omega
            exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
          omega
    · rw [ih ((v - 2) / 2) (by omega)]
      have hstep : (v - 2) / 2 + 2 = (v + 2) / 2 := by omega
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨t + 1, ?_⟩
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← hstep, ht]
      · rintro ⟨t, ht⟩
        cases t with
        | zero => simp at ht; omega
        | succ t =>
          refine ⟨t, ?_⟩
          rw [hstep, Nat.div_div_eq_div_mul, ← pow_succ']
          exact ht

/-- Unique frontier root in `[K, 2K + 2)` above any vertex `v ≥ K`. -/
@[expose] def frontierRoot (K v : ℕ) : ℕ :=
  if v < 2 * K + 2 then v
  else frontierRoot K ((v - 2) / 2)
termination_by v
decreasing_by omega

theorem frontierRoot_ge {K v : ℕ} (hv : K ≤ v) : K ≤ frontierRoot K v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    unfold frontierRoot
    split_ifs with h
    · exact hv
    · exact ih ((v - 2) / 2) (by omega) (by omega)

theorem frontierRoot_lt (K v : ℕ) : frontierRoot K v < 2 * K + 2 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    unfold frontierRoot
    split_ifs with h
    · exact h
    · exact ih ((v - 2) / 2) (by omega)

theorem frontierRoot_le (K v : ℕ) : frontierRoot K v ≤ v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    unfold frontierRoot
    split_ifs with h
    · exact le_rfl
    · exact (ih ((v - 2) / 2) (by omega)).trans (by omega)

theorem isSubtreeOf_frontierRoot (K v : ℕ) : isSubtreeOf (frontierRoot K v) v = true := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    unfold frontierRoot
    split_ifs with h
    · exact isSubtreeOf_self v
    · have hih := ih ((v - 2) / 2) (by omega)
      unfold isSubtreeOf
      split_ifs with h1 h2
      · rfl
      · omega
      · exact hih

theorem frontierRoot_eq_of_isSubtreeOf {K r v : ℕ} (hr1 : K ≤ r) (hr2 : r < 2 * K + 2)
    (h : isSubtreeOf r v = true) : frontierRoot K v = r := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases hvr : v = r
    · subst hvr; unfold frontierRoot; simp [hr2]
    · unfold isSubtreeOf at h
      simp only [hvr, ↓reduceIte] at h
      split_ifs at h with h2
      have hrp : r ≤ (v - 2) / 2 := le_of_isSubtreeOf h
      have hvge : ¬ v < 2 * K + 2 := by omega
      unfold frontierRoot
      simp only [hvge, ↓reduceIte]
      exact ih ((v - 2) / 2) (by omega) h

/-- The small tree rooted at frontier vertex `r` inside `Fin m`. -/
@[expose] def smallTree (m K : ℕ) (r : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun v : Fin m => K ≤ v.1 ∧ frontierRoot K v.1 = r

/-- The set of frontier roots in `Fin m` for top-tree cutoff `K`. -/
@[expose] def frontierRoots (m K : ℕ) : Finset ℕ :=
  (Finset.Ico K (min m (2 * K + 2)))

theorem mem_smallTree_iff {m K r : ℕ} (hr1 : K ≤ r) (hr2 : r < 2 * K + 2) (v : Fin m) :
    v ∈ smallTree m K r ↔ isSubtreeOf r v.1 = true := by
  simp only [smallTree, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hfr⟩
    rw [← hfr]
    exact isSubtreeOf_frontierRoot K v.1
  · intro h
    exact ⟨hr1.trans (le_of_isSubtreeOf h), frontierRoot_eq_of_isSubtreeOf hr1 hr2 h⟩

theorem smallTree_disjoint {m K r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint (smallTree m K r₁) (smallTree m K r₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [smallTree, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
  exact hne (hv1.2.symm.trans hv2.2)

theorem frontierRoot_mem_frontierRoots {m K : ℕ} {v : Fin m} (hv : K ≤ v.1) :
    frontierRoot K v.1 ∈ frontierRoots m K := by
  simp only [frontierRoots, Finset.mem_Ico, lt_min_iff]
  exact ⟨frontierRoot_ge hv, (frontierRoot_le K v.1).trans_lt v.2, frontierRoot_lt K v.1⟩

/-- Every small tree `smallTree m K r` has at most `2 * ((m + 1) / (K + 2))` vertices
whenever `K < m`. -/
theorem card_smallTree_le {m K r : ℕ} (hKm : K < m) (hr1 : K ≤ r) (hr2 : r < 2 * K + 2) :
    (smallTree m K r).card ≤ 2 * ((m + 1) / (K + 2)) := by
  set Q : ℕ := (m + 1) / (K + 2)
  have hQpos : 0 < Q := Nat.div_pos (by omega) (by omega)
  set T : ℕ := Nat.log 2 Q + 1
  have hsub : smallTree m K r ⊆ (Finset.range T).biUnion fun t =>
      Finset.univ.filter fun v : Fin m => (v.1 + 2) / 2 ^ t = r + 2 := by
    intro v hv
    rw [mem_smallTree_iff hr1 hr2, isSubtreeOf_iff_exists_div_pow] at hv
    obtain ⟨t, ht⟩ := hv
    rw [Finset.mem_biUnion]
    refine ⟨t, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ht⟩⟩
    have hmul : 2 ^ t * (r + 2) ≤ v.1 + 2 := by
      rw [← ht, mul_comm]; exact Nat.div_mul_le_self _ _
    have hle1 : 2 ^ t * (K + 2) ≤ m + 1 := by
      have hv1 : v.1 + 2 ≤ m + 1 := by omega
      have h1 : 2 ^ t * (K + 2) ≤ 2 ^ t * (r + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hleQ : 2 ^ t ≤ Q := (Nat.le_div_iff_mul_le (by omega)).mpr hle1
    have hlog : t ≤ Nat.log 2 Q := Nat.le_log_of_pow_le (by norm_num) hleQ
    omega
  have hcard_t : ∀ t : ℕ,
      (Finset.univ.filter fun v : Fin m => (v.1 + 2) / 2 ^ t = r + 2).card ≤ 2 ^ t := by
    intro t
    have hinj : Set.InjOn (fun v : Fin m => v.1 + 2 - 2 ^ t * (r + 2))
        ((Finset.univ.filter fun v : Fin m => (v.1 + 2) / 2 ^ t = r + 2) : Set (Fin m)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have ha1 : 2 ^ t * (r + 2) ≤ a.1 + 2 := by rw [← ha, mul_comm]; exact Nat.div_mul_le_self _ _
      have hb1 : 2 ^ t * (r + 2) ≤ b.1 + 2 := by rw [← hb, mul_comm]; exact Nat.div_mul_le_self _ _
      dsimp only at hab
      exact Fin.ext (by omega)
    have himg : (Finset.univ.filter fun v : Fin m => (v.1 + 2) / 2 ^ t = r + 2).image
        (fun v : Fin m => v.1 + 2 - 2 ^ t * (r + 2)) ⊆ Finset.range (2 ^ t) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Finset.mem_range]
      have hlt : v.1 + 2 < (r + 2 + 1) * 2 ^ t := by
        have := Nat.lt_mul_div_succ (v.1 + 2) (by positivity : 0 < 2 ^ t)
        rw [hv, mul_comm] at this
        exact this
      have hle : 2 ^ t * (r + 2) ≤ v.1 + 2 := by rw [← hv, mul_comm]; exact Nat.div_mul_le_self _ _
      have hmul_eq : (r + 2 + 1) * 2 ^ t = 2 ^ t * (r + 2) + 2 ^ t := by ring
      have hlt2 : v.1 + 2 < 2 ^ t * (r + 2) + 2 ^ t := by rw [← hmul_eq]; exact hlt
      omega
    calc (Finset.univ.filter fun v : Fin m => (v.1 + 2) / 2 ^ t = r + 2).card
        = ((Finset.univ.filter fun v : Fin m => (v.1 + 2) / 2 ^ t = r + 2).image
            (fun v : Fin m => v.1 + 2 - 2 ^ t * (r + 2))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (2 ^ t)).card := Finset.card_le_card himg
      _ = 2 ^ t := Finset.card_range _
  have hsum : ∑ t ∈ Finset.range T, 2 ^ t = 2 ^ T - 1 := by
    clear hsub hcard_t
    induction T with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
      omega
  have hpow_le : 2 ^ (Nat.log 2 Q) ≤ Q := Nat.pow_log_le_self 2 (Nat.ne_of_gt hQpos)
  calc (smallTree m K r).card
      ≤ ((Finset.range T).biUnion fun t =>
          Finset.univ.filter fun v : Fin m => (v.1 + 2) / 2 ^ t = r + 2).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ t ∈ Finset.range T,
          (Finset.univ.filter fun v : Fin m => (v.1 + 2) / 2 ^ t = r + 2).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ t ∈ Finset.range T, 2 ^ t := Finset.sum_le_sum fun t _ => hcard_t t
    _ = 2 ^ T - 1 := hsum
    _ ≤ 2 * Q := by simp only [T, pow_succ']; omega

/-- For cutoff `K = m / (4 * d)` with `1 ≤ d` and `4 * d ≤ m`, every small tree has at most `8 * d`
vertices. -/
theorem card_smallTree_le_eight_mul {m d r : ℕ} (hd : 1 ≤ d) (hdm : 4 * d ≤ m)
    (hr1 : m / (4 * d) ≤ r) (hr2 : r < 2 * (m / (4 * d)) + 2) :
    (smallTree m (m / (4 * d)) r).card ≤ 8 * d := by
  have hKm : m / (4 * d) < m := Nat.div_lt_self (by omega) (by omega)
  have h := card_smallTree_le hKm hr1 hr2
  have hdiv : (m + 1) / (m / (4 * d) + 2) ≤ 4 * d := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have hrem := Nat.div_add_mod m (4 * d)
    have hmod : m % (4 * d) < 4 * d := Nat.mod_lt m (by omega)
    nlinarith
  omega

/-! ### Path-parity factorization across `T_0` and each small tree -/

/-- The path parity from root `0` to the parent of vertex `r` in `B_{m+1}` (false if `r < 2`). -/
@[expose] def parentPathParity {m : ℕ} (d : Fin m → Bool) (r : Fin m) : Bool :=
  if h : r.1 < 2 then false else treePathParity d ⟨(r.1 - 2) / 2, by omega⟩

theorem treePathParity_eq_xor_parentPathParity {m : ℕ} (d : Fin m → Bool) (r : Fin m) :
    treePathParity d r = xor (d r) (parentPathParity d r) := by
  rw [treePathParity_recurrence]
  unfold parentPathParity
  split_ifs with h1 h2 h3
  · simp
  · omega
  · omega
  · rfl

/-- `treePathParity d v` for any `v < K` depends only on `{d j | j.1 < K}`. -/
theorem treePathParity_top_congr {m K : ℕ} {d₁ d₂ : Fin m → Bool}
    (htop : ∀ j : Fin m, j.1 < K → d₁ j = d₂ j) (v : Fin m) (hv : v.1 < K) :
    treePathParity d₁ v = treePathParity d₂ v := by
  obtain ⟨k, hk⟩ := v
  dsimp only at hv
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [treePathParity_recurrence d₁, treePathParity_recurrence d₂]
    dsimp only
    split_ifs with h
    · exact htop ⟨k, hk⟩ hv
    · rw [htop ⟨k, hk⟩ hv, ih ((k - 2) / 2) (by omega) (by omega) (by omega)]

/-- For any frontier root `r ∈ [K, 2K + 2)`, `parentPathParity d r` depends only on
`{d j | j.1 < K}`. -/
theorem parentPathParity_congr_top {m K : ℕ} {d₁ d₂ : Fin m → Bool}
    (htop : ∀ j : Fin m, j.1 < K → d₁ j = d₂ j) (r : Fin m) (hr : r.1 < 2 * K + 2) :
    parentPathParity d₁ r = parentPathParity d₂ r := by
  unfold parentPathParity
  split_ifs with h
  · rfl
  · exact treePathParity_top_congr htop ⟨(r.1 - 2) / 2, by omega⟩ (by dsimp only; omega)

/-- For any `v ∈ smallTree m K r`, `treePathParity d v` depends only on `{d j | j.1 < K}` and
`{d j | j ∈ smallTree m K r}`. -/
theorem treePathParity_smallTree_congr {m K r : ℕ} (hr1 : K ≤ r) (hr2 : r < 2 * K + 2)
    {d₁ d₂ : Fin m → Bool}
    (htop : ∀ j : Fin m, j.1 < K → d₁ j = d₂ j)
    (htree : ∀ j ∈ smallTree m K r, d₁ j = d₂ j)
    {v : Fin m} (hv : v ∈ smallTree m K r) :
    treePathParity d₁ v = treePathParity d₂ v := by
  obtain ⟨k, hk⟩ := v
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hkr : k = r
    · rw [treePathParity_eq_xor_parentPathParity, treePathParity_eq_xor_parentPathParity,
        htree ⟨k, hk⟩ hv, parentPathParity_congr_top htop ⟨k, hk⟩ (by dsimp only; omega)]
    · have hsub : isSubtreeOf r k = true := (mem_smallTree_iff hr1 hr2 ⟨k, hk⟩).mp hv
      unfold isSubtreeOf at hsub
      simp only [hkr, ↓reduceIte] at hsub
      have hk2 : ¬ k < 2 := by
        intro h2; simp [h2] at hsub
      simp only [hk2, ↓reduceIte] at hsub
      have hp_mem : (⟨(k - 2) / 2, by omega⟩ : Fin m) ∈ smallTree m K r :=
        (mem_smallTree_iff hr1 hr2 _).mpr hsub
      rw [treePathParity_recurrence d₁, treePathParity_recurrence d₂]
      dsimp only
      have h01 : ¬ (k = 0 ∨ k = 1) := by omega
      simp only [h01, ↓reduceIte]
      rw [htree ⟨k, hk⟩ hv, ih ((k - 2) / 2) (by omega) (by omega) hp_mem]

/-! ### Claim 8.6: Unique minimal assignment for a forest of small trees -/

/-- Signed contribution of a vertex subset `V ⊆ Fin m` to `pmmajmodSum x d`. -/
@[expose] def vertexSetSum {m : ℕ} (d x : Fin m → Bool) (V : Finset (Fin m)) : ℤ :=
  ∑ v ∈ V, if x v then (if treePathParity d v then (-1 : ℤ) else 1) else 0

theorem vertexSetSum_eq {m : ℕ} (d x : Fin m → Bool) (V : Finset (Fin m)) :
    vertexSetSum d x V =
      ∑ v ∈ V, if x v then (if treePathParity d v then (-1 : ℤ) else 1) else 0 := rfl

theorem vertexSetSum_ge_neg_card {m : ℕ} (d x : Fin m → Bool) (V : Finset (Fin m)) :
    -(V.card : ℤ) ≤ vertexSetSum d x V := by
  unfold vertexSetSum
  calc -(V.card : ℤ) = ∑ _v ∈ V, (-1 : ℤ) := by simp
    _ ≤ ∑ v ∈ V, if x v then (if treePathParity d v then (-1 : ℤ) else 1) else 0 :=
        Finset.sum_le_sum fun v _ => by cases x v <;> cases treePathParity d v <;> simp

theorem vertexSetSum_le_card {m : ℕ} (d x : Fin m → Bool) (V : Finset (Fin m)) :
    vertexSetSum d x V ≤ (V.card : ℤ) := by
  unfold vertexSetSum
  calc vertexSetSum d x V
      ≤ ∑ _v ∈ V, (1 : ℤ) :=
        Finset.sum_le_sum fun v _ => by cases x v <;> cases treePathParity d v <;> simp
    _ = (V.card : ℤ) := by simp

theorem vertexSetSum_eq_neg_card_iff {m : ℕ} (d x : Fin m → Bool) (V : Finset (Fin m)) :
    vertexSetSum d x V = -(V.card : ℤ) ↔
      ∀ v ∈ V, x v = true ∧ treePathParity d v = true := by
  unfold vertexSetSum
  have hge : ∀ v ∈ V, (-1 : ℤ) ≤
      (if x v then (if treePathParity d v then (-1 : ℤ) else 1) else 0) :=
    fun v _ => by cases x v <;> cases treePathParity d v <;> simp
  constructor
  · intro heq v hv
    have hsum_eq : ∑ u ∈ V, (-1 : ℤ) =
        ∑ u ∈ V, if x u then (if treePathParity d u then (-1 : ℤ) else 1) else 0 := by
      simpa using heq.symm
    have hpt := (Finset.sum_eq_sum_iff_of_le hge).mp hsum_eq v hv
    cases hx : x v <;> cases hp : treePathParity d v <;> simp [hx, hp] at hpt ⊢
  · intro hall
    calc ∑ v ∈ V, (if x v then (if treePathParity d v then (-1 : ℤ) else 1) else 0)
        = ∑ _v ∈ V, (-1 : ℤ) := Finset.sum_congr rfl fun v hv => by
            obtain ⟨hx, hp⟩ := hall v hv; simp [hx, hp]
      _ = -(V.card : ℤ) := by simp

/-- The canonical unique minimizing edge assignment on a forest `V = ⋃_{r ∈ R} smallTree m K r`,
given edge bits `d` on `T_0`. -/
@[expose] def minEdgeAssign {m K : ℕ} (d : Fin m → Bool) (v : Fin m) : Bool :=
  if v.1 < 2 * K + 2 then !(parentPathParity d v) else false

/-- Claim 8.6 (`claim:unique_min_forest`): For any set of frontier roots `R ⊆ frontierRoots m K`
with vertex union `V = R.biUnion (smallTree m K)`, and any fixed edge bits `d_top` on `T_0`:
`vertexSetSum d x V` achieves its minimum `-(V.card : ℤ)` if and only if for every `v ∈ V`,
`x v = true` and `d v = minEdgeAssign d_top v`. In particular, the minimizer on `(d|_V, x|_V)` is
unique and exists for every assignment to `T_0`. -/
theorem claim_unique_min_forest {m K : ℕ} (R : Finset ℕ) (hR : R ⊆ frontierRoots m K)
    (d x : Fin m → Bool) :
    vertexSetSum d x (R.biUnion (smallTree m K)) =
        -((R.biUnion (smallTree m K)).card : ℤ) ↔
      ∀ v ∈ R.biUnion (smallTree m K), x v = true ∧ d v = minEdgeAssign (K := K) d v := by
  set V := R.biUnion (smallTree m K)
  rw [vertexSetSum_eq_neg_card_iff]
  have hmem_R : ∀ {v : Fin m}, v ∈ V →
      K ≤ v.1 ∧ frontierRoot K v.1 ∈ R ∧
        K ≤ frontierRoot K v.1 ∧ frontierRoot K v.1 < 2 * K + 2 := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨r, hrR, hvr⟩
    have hrF := Finset.mem_Ico.mp (hR hrR)
    have hv' := (Finset.mem_filter.mp hvr).2
    refine ⟨hv'.1, ?_, by omega, by omega⟩
    rw [hv'.2]; exact hrR
  constructor
  · intro hall v hv
    obtain ⟨hx, hpar⟩ := hall v hv
    refine ⟨hx, ?_⟩
    obtain ⟨hvK, hfrR, hfr1, hfr2⟩ := hmem_R hv
    unfold minEdgeAssign
    split_ifs with hlt
    · rw [treePathParity_eq_xor_parentPathParity] at hpar
      cases hd : d v <;> cases hp : parentPathParity d v <;> simp [hd, hp] at hpar ⊢
    · have hp_mem : (⟨(v.1 - 2) / 2, by omega⟩ : Fin m) ∈ V := by
        refine Finset.mem_biUnion.mpr ⟨frontierRoot K v.1, hfrR, ?_⟩
        rw [mem_smallTree_iff hfr1 hfr2]
        have hsub : isSubtreeOf (frontierRoot K v.1) v.1 = true := isSubtreeOf_frontierRoot K v.1
        unfold isSubtreeOf at hsub
        have hne : v.1 ≠ frontierRoot K v.1 := by omega
        have hge2 : ¬ v.1 < 2 := by omega
        simp only [hne, hge2, ↓reduceIte] at hsub
        exact hsub
      have hpar_p : treePathParity d ⟨(v.1 - 2) / 2, by omega⟩ = true := (hall _ hp_mem).2
      rw [treePathParity_recurrence] at hpar
      have h01 : ¬ (v.1 = 0 ∨ v.1 = 1) := by omega
      simp only [h01, ↓reduceIte, hpar_p] at hpar
      cases hd : d v <;> simp [hd] at hpar ⊢
  · intro hall v hv
    refine ⟨(hall v hv).1, ?_⟩
    obtain ⟨k, hk⟩ := v
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have hd := (hall ⟨k, hk⟩ hv).2
      unfold minEdgeAssign at hd
      dsimp only at hd
      split_ifs at hd with hlt
      · rw [treePathParity_eq_xor_parentPathParity, hd]
        cases parentPathParity d ⟨k, hk⟩ <;> simp
      · obtain ⟨hvK, hfrR, hfr1, hfr2⟩ := hmem_R hv
        dsimp only at hvK hfrR hfr1 hfr2
        have hp_mem : (⟨(k - 2) / 2, by omega⟩ : Fin m) ∈ V := by
          refine Finset.mem_biUnion.mpr ⟨frontierRoot K k, hfrR, ?_⟩
          rw [mem_smallTree_iff hfr1 hfr2]
          have hsub : isSubtreeOf (frontierRoot K k) k = true := isSubtreeOf_frontierRoot K k
          unfold isSubtreeOf at hsub
          have hne : k ≠ frontierRoot K k := by omega
          have hge2 : ¬ k < 2 := by omega
          simp only [hne, hge2, ↓reduceIte] at hsub
          exact hsub
        have hpar_p := ih ((k - 2) / 2) (by omega) (by omega) hp_mem
        rw [treePathParity_recurrence]
        dsimp only
        have h01 : ¬ (k = 0 ∨ k = 1) := by omega
        simp only [h01, ↓reduceIte, hd, hpar_p, Bool.false_xor]

/-- `minEdgeAssign d v` depends only on `d` restricted to `T_0` (`{j | j.1 < K}`). -/
theorem minEdgeAssign_congr_top {m K : ℕ} {d₁ d₂ : Fin m → Bool}
    (htop : ∀ j : Fin m, j.1 < K → d₁ j = d₂ j) (v : Fin m) :
    minEdgeAssign (K := K) d₁ v = minEdgeAssign (K := K) d₂ v := by
  unfold minEdgeAssign
  split_ifs with hlt
  · rw [parentPathParity_congr_top htop v hlt]
  · rfl

/-! ### Forest decomposition and Lemma 8.4 (`lem:partition_inputs_tree`) -/

/-- Edge output wire index `i` in `Fin (2 * m + extra + 1)`. -/
@[expose] def treeEdgeWire (m extra : ℕ) (i : Fin m) : Fin (2 * m + extra + 1) :=
  ⟨i.1, by omega⟩

theorem treeEdgeWire_eq (m extra : ℕ) (i : Fin m) :
    treeEdgeWire m extra i = ⟨i.1, by omega⟩ := rfl

/-- Vertex output wire index `m + i` in `Fin (2 * m + extra + 1)`. -/
@[expose] def treeVertexWire (m extra : ℕ) (i : Fin m) : Fin (2 * m + extra + 1) :=
  ⟨m + i.1, by omega⟩

theorem treeVertexWire_eq (m extra : ℕ) (i : Fin m) :
    treeVertexWire m extra i = ⟨m + i.1, by omega⟩ := rfl

/-- Forest decomposition of a `d`-local function `f : {0, 1}^ℓ → {0, 1}^{2m + extra + 1}`
(Lemma 8.4, `lem:partition_inputs_tree`). -/
structure ForestDecomposition {ℓ m extra : ℕ}
    (f : (Fin ℓ → Bool) → Fin (2 * m + extra + 1) → Bool) where
  /-- Top-tree cutoff `K`: vertices `< K` belong to `T_0`. -/
  K : ℕ
  /-- Number of independent input-controlled forests `F_1, ..., F_s`. -/
  s : ℕ
  /-- Upper bound on the number of vertices in each forest `F_i`. -/
  Vmax : ℕ
  /-- Chosen independent input indices `w_0, ..., w_{s-1} ∈ Fin ℓ`. -/
  wIdx : Fin s ↪ Fin ℓ
  /-- Frontier root set `R_i ⊆ frontierRoots m K` defining forest `F_i`. -/
  roots : Fin s → Finset ℕ
  /-- Each `R_i` consists of valid frontier roots. -/
  roots_subset : ∀ i : Fin s, roots i ⊆ frontierRoots m K
  /-- The frontier root sets `R_i` are pairwise disjoint across `i : Fin s`. -/
  roots_disjoint : Pairwise fun i j => Disjoint (roots i) (roots j)
  /-- Each forest has at most `Vmax` vertices (and hence at most `2 * Vmax` output bits). -/
  card_verts_le : ∀ i : Fin s, ((roots i).biUnion (smallTree m K)).card ≤ Vmax
  /-- No chosen input `w_i` affects any top-tree wire (`v < K`). -/
  no_dep_top : ∀ (i : Fin s) (v : Fin m), v.1 < K →
    wIdx i ∉ depInputs f (treeEdgeWire m extra v) ∧
    wIdx i ∉ depInputs f (treeVertexWire m extra v)
  /-- No chosen input `w_i` affects any extra wire or the target bit `b` (indices `≥ 2m`). -/
  no_dep_extra_last : ∀ (i : Fin s) (o : Fin (2 * m + extra + 1)), 2 * m ≤ o.1 →
    wIdx i ∉ depInputs f o
  /-- For `i ≠ j`, input `w_i` does not affect any edge or vertex wire in forest `F_j`. -/
  no_cross_dep : ∀ (i j : Fin s), i ≠ j →
    ∀ v ∈ (roots j).biUnion (smallTree m K),
      wIdx i ∉ depInputs f (treeEdgeWire m extra v) ∧
      wIdx i ∉ depInputs f (treeVertexWire m extra v)
  /-- No chosen input `w_i` affects any vertex outside `⋃_j V(F_j)` (so `F_0` is fixed by `y`). -/
  no_dep_outside : ∀ (i : Fin s) (v : Fin m),
    (∀ j : Fin s, v ∉ (roots j).biUnion (smallTree m K)) →
      wIdx i ∉ depInputs f (treeEdgeWire m extra v) ∧
      wIdx i ∉ depInputs f (treeVertexWire m extra v)

/-- Vertices of the `i`-th forest `F_i`. -/
@[expose] def ForestDecomposition.verts {ℓ m extra : ℕ}
    {f : (Fin ℓ → Bool) → Fin (2 * m + extra + 1) → Bool}
    (D : ForestDecomposition f) (i : Fin D.s) : Finset (Fin m) :=
  (D.roots i).biUnion (smallTree m D.K)

theorem ForestDecomposition.verts_eq {ℓ m extra : ℕ}
    {f : (Fin ℓ → Bool) → Fin (2 * m + extra + 1) → Bool}
    (D : ForestDecomposition f) (i : Fin D.s) :
    D.verts i = (D.roots i).biUnion (smallTree m D.K) := rfl

/-- The set of chosen input indices `{wIdx i}`. -/
@[expose] def ForestDecomposition.wSet {ℓ m extra : ℕ}
    {f : (Fin ℓ → Bool) → Fin (2 * m + extra + 1) → Bool}
    (D : ForestDecomposition f) : Finset (Fin ℓ) :=
  Finset.univ.map D.wIdx

theorem ForestDecomposition.wSet_eq {ℓ m extra : ℕ}
    {f : (Fin ℓ → Bool) → Fin (2 * m + extra + 1) → Bool}
    (D : ForestDecomposition f) :
    D.wSet = Finset.univ.map D.wIdx := rfl

theorem ForestDecomposition.verts_disjoint {ℓ m extra : ℕ}
    {f : (Fin ℓ → Bool) → Fin (2 * m + extra + 1) → Bool}
    (D : ForestDecomposition f) :
    Pairwise fun i j : Fin D.s => Disjoint (D.verts i) (D.verts j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rcases Finset.mem_biUnion.mp hvi with ⟨r₁, hr₁, hv₁⟩
  rcases Finset.mem_biUnion.mp hvj with ⟨r₂, hr₂, hv₂⟩
  have hneq : r₁ ≠ r₂ := by
    intro heq; subst heq
    exact Finset.disjoint_left.mp (D.roots_disjoint hij) hr₁ hr₂
  exact Finset.disjoint_left.mp (smallTree_disjoint hneq) hv₁ hv₂

theorem ForestDecomposition.verts_ge_K {ℓ m extra : ℕ}
    {f : (Fin ℓ → Bool) → Fin (2 * m + extra + 1) → Bool}
    (D : ForestDecomposition f) {i : Fin D.s} {v : Fin m} (hv : v ∈ D.verts i) :
    D.K ≤ v.1 := by
  rcases Finset.mem_biUnion.mp hv with ⟨_, _, hvr⟩
  exact (Finset.mem_filter.mp hvr).2.1

/-- Lemma 8.4 (`lem:partition_inputs_tree`): Any `d`-local function
`f : {0, 1}^ℓ → {0, 1}^{2m + extra + 1}` with `1 ≤ d`, `4 * d * (extra + 1) ≤ m`, and `2 * m ≤ ℓ`
admits a `ForestDecomposition` with `s ≥ m / (194 * d^3)` and `Vmax = 48 * d^2`. -/
theorem lem_partition_inputs_tree {ℓ m extra d : ℕ}
    (f : (Fin ℓ → Bool) → Fin (2 * m + extra + 1) → Bool)
    (hloc : IsLocalFunction d f) (hd : 1 ≤ d) (hdm : 4 * d * (extra + 1) ≤ m) (hℓ : 2 * m ≤ ℓ) :
    ∃ D : ForestDecomposition f,
      m / (194 * d ^ 3) ≤ D.s ∧ D.Vmax = 48 * d ^ 2 := by
  set K : ℕ := m / (4 * d)
  have h4dm : 4 * d ≤ m := by nlinarith
  have hKm : K < m := Nat.div_lt_self (by omega) (by omega)
  -- Top wires: d_v, x_v for v < K, plus all wires ≥ 2m (extra wires and target bit b)
  let topWires : Finset (Fin (2 * m + extra + 1)) :=
    Finset.univ.filter fun o =>
      o.1 < K ∨ (m ≤ o.1 ∧ o.1 < m + K) ∨ 2 * m ≤ o.1
  have htop_card : topWires.card ≤ 2 * K + extra + 1 := by
    let s1 : Finset (Fin (2 * m + extra + 1)) := Finset.univ.filter fun o => o.1 < K
    let s2 : Finset (Fin (2 * m + extra + 1)) :=
      Finset.univ.filter fun o => m ≤ o.1 ∧ o.1 < m + K
    let s3 : Finset (Fin (2 * m + extra + 1)) := Finset.univ.filter fun o => 2 * m ≤ o.1
    have hsub : topWires ⊆ s1 ∪ (s2 ∪ s3) := by
      intro o ho; simp only [topWires, s1, s2, s3, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union] at ho ⊢; exact ho
    have hc1 : s1.card ≤ K := by
      have hinj : Set.InjOn (Fin.val (n := 2 * m + extra + 1)) (s1 : Set _) :=
        fun _ _ _ _ h => Fin.ext h
      have himg : s1.image (Fin.val (n := 2 * m + extra + 1)) ⊆ Finset.range K := by
        intro k hk; rcases Finset.mem_image.mp hk with ⟨o, ho, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp ho).2
      calc s1.card = (s1.image (Fin.val (n := 2 * m + extra + 1))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range K).card := Finset.card_le_card himg
        _ = K := Finset.card_range K
    have hc2 : s2.card ≤ K := by
      have hinj : Set.InjOn (fun o : Fin (2 * m + extra + 1) => o.1 - m) (s2 : Set _) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab
        exact Fin.ext (by omega)
      have himg : s2.image (fun o => o.1 - m) ⊆ Finset.range K := by
        intro k hk; rcases Finset.mem_image.mp hk with ⟨o, ho, rfl⟩
        have ho' := (Finset.mem_filter.mp ho).2
        exact Finset.mem_range.mpr (by omega)
      calc s2.card = (s2.image (fun o => o.1 - m)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range K).card := Finset.card_le_card himg
        _ = K := Finset.card_range K
    have hc3 : s3.card ≤ extra + 1 := by
      have hinj : Set.InjOn (fun o : Fin (2 * m + extra + 1) => o.1 - 2 * m) (s3 : Set _) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab
        exact Fin.ext (by omega)
      have himg : s3.image (fun o => o.1 - 2 * m) ⊆ Finset.range (extra + 1) := by
        intro k hk; rcases Finset.mem_image.mp hk with ⟨o, ho, rfl⟩
        have ho' := (Finset.mem_filter.mp ho).2
        exact Finset.mem_range.mpr (by omega)
      calc s3.card = (s3.image (fun o => o.1 - 2 * m)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (extra + 1)).card := Finset.card_le_card himg
        _ = extra + 1 := Finset.card_range _
    calc topWires.card ≤ (s1 ∪ (s2 ∪ s3)).card := Finset.card_le_card hsub
      _ ≤ s1.card + (s2 ∪ s3).card := Finset.card_union_le _ _
      _ ≤ s1.card + (s2.card + s3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ 2 * K + extra + 1 := by omega
  -- Fixed inputs L = N_f(topWires)
  let L : Finset (Fin ℓ) := topWires.biUnion (fun o => depInputs f o)
  have hL_card : L.card ≤ m := by
    have hK2 : 2 * d * K ≤ m / 2 := by
      have h1 : 4 * d * K ≤ m := Nat.mul_div_le m (4 * d)
      have h2 : 2 * (2 * d * K) = 4 * d * K := by ring
      omega
    have hextra_m : d * (extra + 1) ≤ m / 4 := by
      have : 4 * (d * (extra + 1)) = 4 * d * (extra + 1) := by ring
      omega
    calc L.card ≤ ∑ o ∈ topWires, (depInputs f o).card := Finset.card_biUnion_le
      _ ≤ ∑ _o ∈ topWires, d := Finset.sum_le_sum fun o _ => hloc o
      _ = topWires.card * d := by simp
      _ ≤ (2 * K + extra + 1) * d := Nat.mul_le_mul_right d htop_card
      _ = 2 * d * K + d * (extra + 1) := by ring
      _ ≤ m := by omega
  let U : Finset (Fin ℓ) := Finset.univ \ L
  have hU_card : m ≤ U.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  -- Output neighborhood of each input bit u
  let outN (u : Fin ℓ) : Finset (Fin (2 * m + extra + 1)) :=
    Finset.univ.filter fun o => u ∈ depInputs f o
  -- Double counting edges: ∑_{u ∈ U} |outN u| ≤ d * (2m + extra + 1) ≤ 3 * d * m
  have hsum_deg : ∑ u ∈ U, (outN u).card ≤ 3 * d * m := by
    have hswap : ∑ u ∈ U, (outN u).card ≤
        ∑ o : Fin (2 * m + extra + 1), (depInputs f o).card := by
      calc ∑ u ∈ U, (outN u).card
          ≤ ∑ u : Fin ℓ, (outN u).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = ∑ u : Fin ℓ, ∑ o : Fin (2 * m + extra + 1),
              if u ∈ depInputs f o then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ => by simp [outN]
        _ = ∑ o : Fin (2 * m + extra + 1), ∑ u : Fin ℓ,
              if u ∈ depInputs f o then 1 else 0 := Finset.sum_comm
        _ = ∑ o : Fin (2 * m + extra + 1), (depInputs f o).card := by
            refine Finset.sum_congr rfl fun o _ => by simp
    have htot : ∑ o : Fin (2 * m + extra + 1), (depInputs f o).card ≤
        (2 * m + extra + 1) * d := by
      calc ∑ o : Fin (2 * m + extra + 1), (depInputs f o).card
          ≤ ∑ _o : Fin (2 * m + extra + 1), d := Finset.sum_le_sum fun o _ => hloc o
        _ = (2 * m + extra + 1) * d := by simp
    have hextra_le : extra + 1 ≤ m := by nlinarith
    calc ∑ u ∈ U, (outN u).card ≤ (2 * m + extra + 1) * d := hswap.trans htot
      _ ≤ (3 * m) * d := Nat.mul_le_mul_right d (by omega)
      _ = 3 * d * m := by ring
  -- Low-degree subset Ũ = {u ∈ U | |outN u| ≤ 6 * d} has |Ũ| ≥ m / 2
  let Utilde : Finset (Fin ℓ) := U.filter fun u => (outN u).card ≤ 6 * d
  have hUtilde_card : m / 2 ≤ Utilde.card := by
    let Uhi : Finset (Fin ℓ) := U.filter fun u => ¬ (outN u).card ≤ 6 * d
    have hsplit : Utilde.card + Uhi.card = U.card :=
      Finset.card_filter_add_card_filter_not (s := U) (p := fun u => (outN u).card ≤ 6 * d)
    have hhi_bound : Uhi.card * (6 * d) ≤ 3 * d * m := by
      calc Uhi.card * (6 * d)
          = ∑ _u ∈ Uhi, (6 * d) := by simp
        _ ≤ ∑ u ∈ Uhi, (outN u).card := Finset.sum_le_sum fun u hu => by
            have := (Finset.mem_filter.mp hu).2; omega
        _ ≤ ∑ u ∈ U, (outN u).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Nat.zero_le _
        _ ≤ 3 * d * m := hsum_deg
    have hhi_le : Uhi.card ≤ m / 2 := by
      have h2 : 2 * Uhi.card ≤ m := by nlinarith
      omega
    omega
  -- For any u ∈ U, every o ∈ outN u is in a small tree (since u ∉ L)
  have houtN_small : ∀ u ∈ U, ∀ o ∈ outN u,
      (K ≤ o.1 ∧ o.1 < m) ∨ (m + K ≤ o.1 ∧ o.1 < 2 * m) := by
    intro u hu o ho
    have huL : u ∉ L := (Finset.mem_sdiff.mp hu).2
    have hdep : u ∈ depInputs f o := (Finset.mem_filter.mp ho).2
    have hotop : o ∉ topWires := fun htop =>
      huL (Finset.mem_biUnion.mpr ⟨o, htop, hdep⟩)
    simp only [topWires, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and,
      not_lt, not_le] at hotop
    omega
  -- Map any small-tree output wire o to its vertex index in Fin m (0 if not small-tree)
  let wireToRoot (o : Fin (2 * m + extra + 1)) : ℕ :=
    if o.1 < m then frontierRoot K o.1 else frontierRoot K (o.1 - m)
  let treeN (u : Fin ℓ) : Finset ℕ := (outN u).image wireToRoot
  have htreeN_sub : ∀ u ∈ U, treeN u ⊆ frontierRoots m K := by
    intro u hu r hr
    rcases Finset.mem_image.mp hr with ⟨o, ho, rfl⟩
    rcases houtN_small u hu o ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [wireToRoot, h2, ↓reduceIte]
      exact frontierRoot_mem_frontierRoots (v := ⟨o.1, h2⟩) h1
    · have hnot : ¬ o.1 < m := by omega
      simp only [wireToRoot, hnot, ↓reduceIte]
      exact frontierRoot_mem_frontierRoots (v := ⟨o.1 - m, by omega⟩) (by dsimp only; omega)
  have htreeN_card : ∀ u ∈ Utilde, (treeN u).card ≤ 6 * d := by
    intro u hu
    calc (treeN u).card ≤ (outN u).card := Finset.card_image_le
      _ ≤ 6 * d := (Finset.mem_filter.mp hu).2
  -- Forest wires of u: all edge & vertex wires in ⋃_{r ∈ treeN u} smallTree m K r
  let forestVerts (u : Fin ℓ) : Finset (Fin m) := (treeN u).biUnion (smallTree m K)
  have hforestVerts_card : ∀ u ∈ Utilde, (forestVerts u).card ≤ 48 * d ^ 2 := by
    intro u hu
    have huU : u ∈ U := (Finset.mem_filter.mp hu).1
    calc (forestVerts u).card
        ≤ ∑ r ∈ treeN u, (smallTree m K r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ treeN u, (8 * d) := Finset.sum_le_sum fun r hr => by
            have hrF := Finset.mem_Ico.mp (htreeN_sub u huU hr)
            exact card_smallTree_le_eight_mul hd h4dm hrF.1 (lt_min_iff.mp hrF.2).2
      _ = (treeN u).card * (8 * d) := by simp
      _ ≤ (6 * d) * (8 * d) := Nat.mul_le_mul_right _ (htreeN_card u hu)
      _ = 48 * d ^ 2 := by ring
  let forestWires (u : Fin ℓ) : Finset (Fin (2 * m + extra + 1)) :=
    (forestVerts u).image (treeEdgeWire m extra) ∪ (forestVerts u).image (treeVertexWire m extra)
  have hforestWires_card : ∀ u ∈ Utilde, (forestWires u).card ≤ 96 * d ^ 2 := by
    intro u hu
    calc (forestWires u).card
        ≤ ((forestVerts u).image (treeEdgeWire m extra)).card +
            ((forestVerts u).image (treeVertexWire m extra)).card := Finset.card_union_le _ _
      _ ≤ (forestVerts u).card + (forestVerts u).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 48 * d ^ 2 + 48 * d ^ 2 :=
        Nat.add_le_add (hforestVerts_card u hu) (hforestVerts_card u hu)
      _ = 96 * d ^ 2 := by ring
  -- Conflict set: {u' ∈ Utilde | u' = u ∨ ¬ Disjoint (treeN u') (treeN u)}
  let conflict (u : Fin ℓ) : Finset (Fin ℓ) :=
    insert u ((forestWires u).biUnion (fun o => depInputs f o))
  have hconflict_card : ∀ u ∈ Utilde, (conflict u).card ≤ 97 * d ^ 3 := by
    intro u hu
    have hbi : ((forestWires u).biUnion (fun o => depInputs f o)).card ≤ 96 * d ^ 3 := by
      calc ((forestWires u).biUnion (fun o => depInputs f o)).card
          ≤ ∑ o ∈ forestWires u, (depInputs f o).card := Finset.card_biUnion_le
        _ ≤ ∑ _o ∈ forestWires u, d := Finset.sum_le_sum fun o _ => hloc o
        _ = (forestWires u).card * d := by simp
        _ ≤ (96 * d ^ 2) * d := Nat.mul_le_mul_right d (hforestWires_card u hu)
        _ = 96 * d ^ 3 := by ring
    have hd3 : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd
    calc (conflict u).card ≤ ((forestWires u).biUnion (fun o => depInputs f o)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ 96 * d ^ 3 + 1 := Nat.add_le_add_right hbi 1
      _ ≤ 97 * d ^ 3 := by nlinarith
  have hconflict_symm : ∀ u ∈ Utilde, ∀ u' ∈ Utilde,
      ¬ Disjoint (treeN u') (treeN u) → u' ∈ conflict u := by
    intro u hu u' hu' hnd
    have huU : u ∈ U := (Finset.mem_filter.mp hu).1
    have hu'U : u' ∈ U := (Finset.mem_filter.mp hu').1
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨r, hr', hr⟩ := hnd
    rcases Finset.mem_image.mp hr' with ⟨o, ho, rfl⟩
    have hdep : u' ∈ depInputs f o := (Finset.mem_filter.mp ho).2
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨o, ?_, hdep⟩)
    rcases houtN_small u' hu'U o ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hvr : (⟨o.1, h2⟩ : Fin m) ∈ smallTree m K (wireToRoot o) := by
        simp only [smallTree, Finset.mem_filter, Finset.mem_univ, true_and, wireToRoot, h2,
          ↓reduceIte]
        exact ⟨h1, trivial⟩
      have hvF : (⟨o.1, h2⟩ : Fin m) ∈ forestVerts u :=
        Finset.mem_biUnion.mpr ⟨wireToRoot o, hr, hvr⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨o.1, h2⟩, hvF, Fin.ext rfl⟩)
    · have hnot : ¬ o.1 < m := by omega
      have hvr : (⟨o.1 - m, by omega⟩ : Fin m) ∈ smallTree m K (wireToRoot o) := by
        simp only [smallTree, Finset.mem_filter, Finset.mem_univ, true_and, wireToRoot, hnot,
          ↓reduceIte]
        exact ⟨by omega, trivial⟩
      have hvF : (⟨o.1 - m, by omega⟩ : Fin m) ∈ forestVerts u :=
        Finset.mem_biUnion.mpr ⟨wireToRoot o, hr, hvr⟩
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨o.1 - m, by omega⟩, hvF, Fin.ext (by simp [treeVertexWire]; omega)⟩)
  -- Greedy maximal subset W ⊆ Utilde with pairwise disjoint treeN
  have hgreedy : ∀ S : Finset (Fin ℓ), S ⊆ Utilde →
      ∃ W : Finset (Fin ℓ), W ⊆ S ∧
        (∀ u ∈ W, ∀ v ∈ W, u ≠ v → Disjoint (treeN u) (treeN v)) ∧
        S.card ≤ W.card * (97 * d ^ 3) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hSU
      by_cases hne : S.Nonempty
      · obtain ⟨u, huS⟩ := hne
        let S' := S \ conflict u
        have hS'sub : S' ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩
          have huS' : u ∈ S' := heq.symm ▸ huS
          exact (Finset.mem_sdiff.mp huS').2 (Finset.mem_insert_self _ _)
        obtain ⟨W', hW'S', hW'disj, hW'card⟩ := ih S' hS'sub (Finset.sdiff_subset.trans hSU)
        refine ⟨insert u W', Finset.insert_subset huS (hW'S'.trans Finset.sdiff_subset), ?_, ?_⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with hau | ha' <;>
            rcases Finset.mem_insert.mp hb with hbu | hb'
          · exact absurd (hau.trans hbu.symm) hab
          · subst hau
            have hbS' := hW'S' hb'
            have hb_nc : b ∉ conflict a := (Finset.mem_sdiff.mp hbS').2
            by_contra hnd
            exact hb_nc (hconflict_symm a (hSU huS) b (hSU (Finset.sdiff_subset hbS'))
              (fun h => hnd h.symm))
          · subst hbu
            have haS' := hW'S' ha'
            have ha_nc : a ∉ conflict b := (Finset.mem_sdiff.mp haS').2
            by_contra hnd
            exact ha_nc (hconflict_symm b (hSU huS) a (hSU (Finset.sdiff_subset haS')) hnd)
          · exact hW'disj a ha' b hb' hab
        · have huW' : u ∉ W' :=
          fun h => (Finset.mem_sdiff.mp (hW'S' h)).2 (Finset.mem_insert_self _ _)
          rw [Finset.card_insert_of_notMem huW', add_mul, one_mul]
          have hcov : S ⊆ S' ∪ conflict u := fun x hx => by
            by_cases hxc : x ∈ conflict u
            · exact Finset.mem_union_right _ hxc
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxc⟩)
          calc S.card ≤ (S' ∪ conflict u).card := Finset.card_le_card hcov
            _ ≤ S'.card + (conflict u).card := Finset.card_union_le _ _
            _ ≤ W'.card * (97 * d ^ 3) + 97 * d ^ 3 :=
                Nat.add_le_add hW'card (hconflict_card u (hSU huS))
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  obtain ⟨W, hWU, hWdisj, hWcard⟩ := hgreedy Utilde (Finset.Subset.refl _)
  let eW : Fin W.card ≃ W := (Fintype.equivFinOfCardEq (by simp)).symm
  let wIdx : Fin W.card ↪ Fin ℓ :=
    ⟨fun i => (eW i).1, fun a b hab => eW.injective (Subtype.ext hab)⟩
  have hwU : ∀ i : Fin W.card, wIdx i ∈ Utilde := fun i => hWU (eW i).2
  have hwU0 : ∀ i : Fin W.card, wIdx i ∈ U := fun i => (Finset.mem_filter.mp (hwU i)).1
  have hno_dep_wire : ∀ (i : Fin W.card) (v : Fin m), v ∉ forestVerts (wIdx i) →
      wIdx i ∉ depInputs f (treeEdgeWire m extra v) ∧
      wIdx i ∉ depInputs f (treeVertexWire m extra v) := by
    intro i v hv
    constructor
    · intro hdep
      have ho : treeEdgeWire m extra v ∈ outN (wIdx i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdep⟩
      have hsmall := houtN_small (wIdx i) (hwU0 i) _ ho
      have hvK : K ≤ v.1 := by simp [treeEdgeWire] at hsmall; omega
      have hroot : frontierRoot K v.1 ∈ treeN (wIdx i) := by
        refine Finset.mem_image.mpr ⟨treeEdgeWire m extra v, ho, ?_⟩
        simp [wireToRoot, treeEdgeWire, v.2]
      exact hv (Finset.mem_biUnion.mpr ⟨frontierRoot K v.1, hroot,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvK, rfl⟩⟩)
    · intro hdep
      have ho : treeVertexWire m extra v ∈ outN (wIdx i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdep⟩
      have hsmall := houtN_small (wIdx i) (hwU0 i) _ ho
      have hvK : K ≤ v.1 := by simp [treeVertexWire] at hsmall; omega
      have hroot : frontierRoot K v.1 ∈ treeN (wIdx i) := by
        refine Finset.mem_image.mpr ⟨treeVertexWire m extra v, ho, ?_⟩
        simp only [wireToRoot, treeVertexWire, show ¬ m + v.1 < m by omega, ↓reduceIte,
          Nat.add_sub_cancel_left]
      exact hv (Finset.mem_biUnion.mpr ⟨frontierRoot K v.1, hroot,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvK, rfl⟩⟩)
  refine ⟨{
    K := K
    s := W.card
    Vmax := 48 * d ^ 2
    wIdx := wIdx
    roots := fun i => treeN (wIdx i)
    roots_subset := fun i => htreeN_sub (wIdx i) (hwU0 i)
    roots_disjoint := fun i j hij =>
      hWdisj (wIdx i) (eW i).2 (wIdx j) (eW j).2 (fun h => hij (wIdx.injective h))
    card_verts_le := fun i => hforestVerts_card (wIdx i) (hwU i)
    no_dep_top := fun i v hv => by
      have huL : wIdx i ∉ L := (Finset.mem_sdiff.mp (hwU0 i)).2
      constructor
      · intro hdep
        refine huL (Finset.mem_biUnion.mpr ⟨treeEdgeWire m extra v, ?_, hdep⟩)
        simp [topWires, treeEdgeWire, hv]
      · intro hdep
        refine huL (Finset.mem_biUnion.mpr ⟨treeVertexWire m extra v, ?_, hdep⟩)
        simp only [topWires, treeVertexWire, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    no_dep_extra_last := fun i o ho => by
      have huL : wIdx i ∉ L := (Finset.mem_sdiff.mp (hwU0 i)).2
      intro hdep
      refine huL (Finset.mem_biUnion.mpr ⟨o, ?_, hdep⟩)
      simp only [topWires, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ho)
    no_cross_dep := fun i j hij v hv => by
      refine hno_dep_wire i v fun hvi => ?_
      rcases Finset.mem_biUnion.mp hvi with ⟨r₁, hr₁, hv₁⟩
      rcases Finset.mem_biUnion.mp hv with ⟨r₂, hr₂, hv₂⟩
      have hneq : r₁ ≠ r₂ := by
        intro heq; subst heq
        exact Finset.disjoint_left.mp
          (hWdisj (wIdx i) (eW i).2 (wIdx j) (eW j).2 (fun h => hij (wIdx.injective h))) hr₁ hr₂
      exact Finset.disjoint_left.mp (smallTree_disjoint hneq) hv₁ hv₂
    no_dep_outside := fun i v hv => hno_dep_wire i v (hv i)
  }, ?_, rfl⟩
  dsimp only
  have h1 : m / 2 ≤ W.card * (97 * d ^ 3) := hUtilde_card.trans hWcard
  have h2 : m / (194 * d ^ 3) ≤ W.card := by
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have hmod := Nat.div_add_mod m 2
    have hrem : m % 2 ≤ 1 := by omega
    have hd3 : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd
    have hmul2 : 2 * (W.card * (97 * d ^ 3)) = 194 * d ^ 3 * W.card := by ring
    omega
  exact h2

end

end Papers.arxiv_2301_00995
