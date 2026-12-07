module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamalee Wickrama Arachchi, Nikolaj Tatti,
   "Jaccard-constrained dense subgraph discovery", arXiv:2308.15936,
   https://arxiv.org/abs/2308.15936. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15936.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithms `Itr` and `Grd`, Score-Gain Identity, and Vertex Grouping

This module formalizes Section 4 (`sec:algorithm`, `main.tex:803-896`) of Chamalee Wickrama
Arachchi and Nikolaj Tatti, *"Jaccard-constrained dense subgraph discovery"* (`arXiv:2308.15936`):

- **Equation (2) (`eq:gain`, `main.tex:880`)** with the missing weight factor `λ` restored
  (`jwdsScoreRat_erase_sub`, `jwdsScore_erase_sub`), together with a compiling counterexample
  (`eq_gain_literal_counterexample`) showing that omitting `λ` makes the literal formula false
  when `λ ≠ 1`.
- **Membership-signature grouping (`main.tex:883-894`)**: vertices in `S_i` with identical
  membership vector `(v ∈ S_j)_j` share the exact same Jaccard gain (`jaccardGain_eq_of_sig_eq`),
  so within each group `P ∈ P_i` a minimum-degree vertex maximizes the post-deletion score
  (`jwdsScoreRat_erase_ge_of_sig_eq`). We also prove exact counter-based evaluation from
  `|S_i ∩ S_j|` and `|S_i ∪ S_j|` (`jaccard_erase_eq_counter`), incremental update invariance
  (`jaccardGain_update_other_unchanged`, `main.tex:917-918`), and the group-count bound
  `|P_i| ≤ |S_i| ≤ |V|` (`card_snapshotGroups_le`, `main.tex:929`).
- **Algorithm 1 (`Itr`, `alg:soft-1`, `main.tex:829-850`)**: `itrPeelSnapshot`, `itrPass`, and
  `itrRun` with score monotonicity and finite-step convergence to a fixed point.
- **Algorithm 2 (`Grd`, `alg:soft-2`, `main.tex:862-871`)**: `grdTrace` and `grdRun` with exact
  `k * n` deletion count and best-tested optimality over the full peeling trace.
-/

public section

namespace Papers.arxiv_2308_15936

open Cslib.Probability

section ScoreGainAndGrouping

variable {V : Type*} [DecidableEq V]

/-- Updating a single snapshot `S_i ↦ A` changes `jaccardSumRat` by
`∑_{j ≠ i} (J(A, S_j) - J(S_i, S_j))`. -/
theorem jaccardSumRat_update_sub {k : ℕ} (S : Fin k → Finset V) (i : Fin k) (A : Finset V) :
    jaccardSumRat (Function.update S i A) - jaccardSumRat S =
      ∑ j ∈ Finset.univ.erase i, (jaccard A (S j) - jaccard (S i) (S j)) := by
  rw [jaccardSumRat_eq_sum, jaccardSumRat_eq_sum, ← Finset.sum_sub_distrib]
  have hrow : ∀ a : Fin k,
      (∑ b ∈ Finset.univ.filter (a < ·),
          jaccard (Function.update S i A a) (Function.update S i A b)) -
        (∑ b ∈ Finset.univ.filter (a < ·), jaccard (S a) (S b)) =
      if a = i then
        ∑ b ∈ Finset.univ.filter (i < ·), (jaccard A (S b) - jaccard (S i) (S b))
      else if a < i then
        jaccard A (S a) - jaccard (S i) (S a)
      else 0 := by
    intro a
    rw [← Finset.sum_sub_distrib]
    by_cases hai : a = i
    · subst hai
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbi : b ≠ a := ne_of_gt (Finset.mem_filter.mp hb).2
      simp [Function.update_self, Function.update_of_ne hbi]
    · simp only [hai, ↓reduceIte]
      by_cases hlt : a < i
      · simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp [Function.update_self, Function.update_of_ne hai, jaccard_comm]
        · intro b _ hbi
          simp [Function.update_of_ne hai, Function.update_of_ne hbi]
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
      · simp only [hlt, ↓reduceIte]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbi : b ≠ i := by
          have hab : a < b := (Finset.mem_filter.mp hb).2
          intro heq
          subst heq
          exact hlt hab
        simp [Function.update_of_ne hai, Function.update_of_ne hbi]
  simp_rw [hrow]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrest : ∑ a ∈ Finset.univ.erase i,
      (if a = i then
        ∑ b ∈ Finset.univ.filter (i < ·), (jaccard A (S b) - jaccard (S i) (S b))
      else if a < i then jaccard A (S a) - jaccard (S i) (S a) else 0) =
      ∑ a ∈ Finset.univ.filter (· < i), (jaccard A (S a) - jaccard (S i) (S a)) := by
    have hcongr : ∀ a ∈ Finset.univ.erase i,
        (if a = i then
          ∑ b ∈ Finset.univ.filter (i < ·), (jaccard A (S b) - jaccard (S i) (S b))
        else if a < i then jaccard A (S a) - jaccard (S i) (S a) else 0) =
        if a < i then jaccard A (S a) - jaccard (S i) (S a) else 0 := by
      intro a ha
      simp [(Finset.mem_erase.mp ha).1]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
  rw [hrest]
  have hdisj : Disjoint (Finset.univ.filter (i < · : Fin k → Prop))
      (Finset.univ.filter (· < i : Fin k → Prop)) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    exact lt_asymm ‹i < a› ‹a < i›
  have hunion : Finset.univ.filter (i < · : Fin k → Prop) ∪
      Finset.univ.filter (· < i : Fin k → Prop) = Finset.univ.erase i := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true]
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
  rw [← Finset.sum_union hdisj, hunion]

/-- Counter-based formula for `J(S_i \ {v}, S_j)` given `|S_i ∩ S_j|`, `|S_i ∪ S_j|`, and
whether `v ∈ S_j`. -/
def jaccardAfterErase (interCnt unionCnt : ℕ) (inOther : Bool) : ℚ :=
  if inOther then
    if unionCnt = 0 then 1 else ((interCnt - 1 : ℕ) : ℚ) / (unionCnt : ℚ)
  else
    if unionCnt - 1 = 0 then 1 else (interCnt : ℚ) / ((unionCnt - 1 : ℕ) : ℚ)

/-- Exact identity expressing `J(S_i \ {v}, S_j)` purely in terms of `|S_i ∩ S_j|`,
`|S_i ∪ S_j|`, and the membership bit `decide (v ∈ S_j)` (`main.tex:893`). -/
theorem jaccard_erase_eq_counter {A B : Finset V} {v : V} (hv : v ∈ A) :
    jaccard (A.erase v) B = jaccardAfterErase (A ∩ B).card (A ∪ B).card (decide (v ∈ B)) := by
  unfold jaccard jaccardAfterErase
  by_cases hvB : v ∈ B
  · simp only [hvB, decide_true, ↓reduceIte]
    have hunion : A.erase v ∪ B = A ∪ B := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨_, hx⟩ | hx)
        · exact Or.inl hx
        · exact Or.inr hx
      · rintro (hx | hx)
        · by_cases hxv : x = v
          · exact Or.inr (hxv ▸ hvB)
          · exact Or.inl ⟨hxv, hx⟩
        · exact Or.inr hx
    have hinter : A.erase v ∩ B = (A ∩ B).erase v := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      tauto
    have hvAB : v ∈ A ∩ B := Finset.mem_inter.mpr ⟨hv, hvB⟩
    have hne_ne : (A ∪ B).Nonempty := ⟨v, Finset.mem_union_left B hv⟩
    have hne : A ∪ B ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne_ne
    have hcard_ne : (A ∪ B).card ≠ 0 := Finset.card_ne_zero.mpr hne_ne
    rw [hunion, hinter, Finset.card_erase_of_mem hvAB]
    simp [hne, hcard_ne]
  · simp only [hvB, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hunion : A.erase v ∪ B = (A ∪ B).erase v := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨hxv, hx⟩ | hx)
        · exact ⟨hxv, Or.inl hx⟩
        · exact ⟨fun h => hvB (h ▸ hx), Or.inr hx⟩
      · rintro ⟨hxv, hx | hx⟩
        · exact Or.inl ⟨hxv, hx⟩
        · exact Or.inr hx
    have hinter : A.erase v ∩ B = A ∩ B := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hxA⟩, hxB⟩ => ⟨hxA, hxB⟩,
        fun ⟨hxA, hxB⟩ => ⟨⟨fun h => hvB (h ▸ hxB), hxA⟩, hxB⟩⟩
    have hvU : v ∈ A ∪ B := Finset.mem_union_left B hv
    rw [hunion, hinter, Finset.card_erase_of_mem hvU]
    by_cases h0 : (A ∪ B).card - 1 = 0
    · have hemp : (A ∪ B).erase v = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hvU]
        exact h0
      simp [h0, hemp]
    · have hne : (A ∪ B).erase v ≠ ∅ := by
        intro hemp
        have hcz : ((A ∪ B).erase v).card = 0 := by rw [hemp]; rfl
        rw [Finset.card_erase_of_mem hvU] at hcz
        exact h0 hcz
      simp [h0, hne]

/-- Membership signature of vertex `v` across all `k` snapshots (`main.tex:886-887`). -/
def membershipSig {k : ℕ} (S : Fin k → Finset V) (v : V) : Fin k → Bool :=
  fun j => decide (v ∈ S j)

/-- Explicit formula for `membershipSig`. -/
theorem membershipSig_eq {k : ℕ} (S : Fin k → Finset V) (v : V) :
    membershipSig S v = fun j => decide (v ∈ S j) := by
  rfl

/-- Collection of active equivalence groups `P_i` of `S_i`, indexed by their membership
signatures (`main.tex:886-888`). -/
def snapshotGroups {k : ℕ} (S : Fin k → Finset V) (i : Fin k) : Finset (Fin k → Bool) :=
  (S i).image (membershipSig S)

/-- Membership characterization for `snapshotGroups`. -/
theorem mem_snapshotGroups_iff {k : ℕ} (S : Fin k → Finset V) (i : Fin k) (σ : Fin k → Bool) :
    σ ∈ snapshotGroups S i ↔ ∃ v ∈ S i, membershipSig S v = σ :=
  Finset.mem_image

/-- Members of group `σ` inside snapshot `S_i`. -/
def groupMembers {k : ℕ} (S : Fin k → Finset V) (i : Fin k) (σ : Fin k → Bool) : Finset V :=
  (S i).filter fun v => membershipSig S v = σ

/-- Membership characterization for `groupMembers`. -/
theorem mem_groupMembers_iff {k : ℕ} (S : Fin k → Finset V) (i : Fin k) (σ : Fin k → Bool)
    (v : V) : v ∈ groupMembers S i σ ↔ v ∈ S i ∧ membershipSig S v = σ :=
  Finset.mem_filter

/-- Erasing `u` from snapshot `i` does not change the membership signature of any vertex `v ≠ u`. -/
theorem membershipSig_update_erase_of_ne {k : ℕ} (S : Fin k → Finset V) (i : Fin k) {u v : V}
    (hvu : v ≠ u) :
    membershipSig (Function.update S i ((S i).erase u)) v = membershipSig S v := by
  funext j
  unfold membershipSig
  by_cases hji : j = i
  · subst hji
    simp [Function.update_self, Finset.mem_erase, hvu]
  · simp [Function.update_of_ne hji]

/-- The number of groups in `S_i` is at most `|S_i|` (`main.tex:929`). -/
theorem card_snapshotGroups_le_card {k : ℕ} (S : Fin k → Finset V) (i : Fin k) :
    (snapshotGroups S i).card ≤ (S i).card :=
  Finset.card_image_le

/-- The number of groups in `S_i` is at most `n = |V|` (`main.tex:929`). -/
theorem card_snapshotGroups_le [Fintype V] {k : ℕ} (S : Fin k → Finset V) (i : Fin k) :
    (snapshotGroups S i).card ≤ Fintype.card V :=
  (card_snapshotGroups_le_card S i).trans (Finset.card_le_univ _)

/-- Group-level Jaccard gain `∑_{j ≠ i} (J(S_i \ {v}, S_j) - J(S_i, S_j))` determined solely
by the membership signature `σ` of `v` and the intersection/union sizes (`main.tex:890-893`). -/
def groupJaccardGain {k : ℕ} (S : Fin k → Finset V) (i : Fin k) (σ : Fin k → Bool) : ℚ :=
  ∑ j ∈ Finset.univ.erase i,
    (jaccardAfterErase (S i ∩ S j).card (S i ∪ S j).card (σ j) - jaccard (S i) (S j))

/-- Every vertex `v ∈ S_i` has Jaccard gain equal to `groupJaccardGain S i (membershipSig S v)`. -/
theorem jaccardGain_eq_groupJaccardGain {k : ℕ} (S : Fin k → Finset V) (i : Fin k) {v : V}
    (hv : v ∈ S i) :
    (∑ j ∈ Finset.univ.erase i, (jaccard ((S i).erase v) (S j) - jaccard (S i) (S j))) =
      groupJaccardGain S i (membershipSig S v) := by
  unfold groupJaccardGain
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [jaccard_erase_eq_counter hv]
  rfl

/-- Two vertices `u, v ∈ S_i` in the same group (`membershipSig S u = membershipSig S v`) yield the
exact same pairwise Jaccard gain (`main.tex:885-890`). -/
theorem jaccardGain_eq_of_sig_eq {k : ℕ} (S : Fin k → Finset V) (i : Fin k) {u v : V}
    (hu : u ∈ S i) (hv : v ∈ S i) (hsig : membershipSig S u = membershipSig S v) :
    (∑ j ∈ Finset.univ.erase i, (jaccard ((S i).erase u) (S j) - jaccard (S i) (S j))) =
      ∑ j ∈ Finset.univ.erase i, (jaccard ((S i).erase v) (S j) - jaccard (S i) (S j)) := by
  rw [jaccardGain_eq_groupJaccardGain S i hu, jaccardGain_eq_groupJaccardGain S i hv, hsig]

/-- Incremental Jaccard update invariance (`main.tex:917-918`): when vertex `u` is deleted from
`S_i` to form `S'`, for any other snapshot `i' ≠ i` and any third snapshot `j ∉ {i, i'}`, the
term `J(S_{i'} \ {v}, S_j) - J(S_{i'}, S_j)` is completely unchanged. -/
theorem jaccardGain_update_other_unchanged {k : ℕ} (S : Fin k → Finset V) {i i' j : Fin k}
    (hi' : i' ≠ i) (hji : j ≠ i) (u v : V) :
    let S' := Function.update S i ((S i).erase u)
    jaccard ((S' i').erase v) (S' j) - jaccard (S' i') (S' j) =
      jaccard ((S i').erase v) (S j) - jaccard (S i') (S j) := by
  simp [Function.update_of_ne hi', Function.update_of_ne hji]

/-- Incremental `O(1)` update identity for `groupJaccardGain` in snapshot `j ≠ i` when vertex `u`
is deleted from snapshot `i` (`main.tex:917-918`). -/
theorem groupJaccardGain_update_erase_sub {k : ℕ} (S : Fin k → Finset V) {i j : Fin k}
    (hji : j ≠ i) (u : V) (σ : Fin k → Bool) :
    let S' := Function.update S i ((S i).erase u)
    groupJaccardGain S' j σ - groupJaccardGain S j σ =
      (jaccardAfterErase (S' j ∩ S' i).card (S' j ∪ S' i).card (σ i) - jaccard (S' j) (S' i)) -
      (jaccardAfterErase (S j ∩ S i).card (S j ∪ S i).card (σ i) - jaccard (S j) (S i)) := by
  intro S'
  unfold groupJaccardGain
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · intro ℓ _ hℓi
    have hSj : S' j = S j := Function.update_of_ne hji _ _
    have hSℓ : S' ℓ = S ℓ := Function.update_of_ne hℓi _ _
    rw [hSj, hSℓ, sub_self]
  · intro hnot
    exact False.elim (hnot (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩))

section WithFintype

variable [Fintype V]

/-- **Equation (2) (`eq:gain`, `main.tex:880`) over `ℚ`, with the missing `λ` factor restored**:
for `v ∈ S_i` with `|S_i| ≥ 2`,
`q(S'; λ) - q(S; λ) = (|E_i(S_i)| - deg(v)) / (|S_i| - 1) - |E_i(S_i)| / |S_i| +
λ ∑_{j ≠ i} (J(S_i \ {v}, S_j) - J(S_i, S_j))`. -/
theorem jwdsScoreRat_erase_sub {k : ℕ} (G : Fin k → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset V) (lam : ℚ) (i : Fin k) {v : V} (hv : v ∈ S i) (hcard : 2 ≤ (S i).card) :
    jwdsScoreRat G (Function.update S i ((S i).erase v)) lam - jwdsScoreRat G S lam =
      (((inducedEdgeCount (G i) (S i) : ℚ) - (inducedDeg (G i) (S i) v : ℚ)) /
          ((S i).card - 1 : ℚ) -
        (inducedEdgeCount (G i) (S i) : ℚ) / (S i).card) +
        lam * ∑ j ∈ Finset.univ.erase i,
          (jaccard ((S i).erase v) (S j) - jaccard (S i) (S j)) := by
  rw [jwdsScoreRat_eq, jwdsScoreRat_eq]
  have hdens : totalDensityRat G (Function.update S i ((S i).erase v)) - totalDensityRat G S =
      subgraphDensityRat (G i) ((S i).erase v) - subgraphDensityRat (G i) (S i) := by
    rw [totalDensityRat_eq_sum, totalDensityRat_eq_sum, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Function.update_of_ne hji]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i))
  have hjac := jaccardSumRat_update_sub S i ((S i).erase v)
  have hedge := inducedEdgeCount_erase_add_deg (G i) hv
  have hdeg_le : inducedDeg (G i) (S i) v ≤ inducedEdgeCount (G i) (S i) := by omega
  have hcard_er : (((S i).erase v).card : ℚ) = (S i).card - 1 := by
    rw [Finset.card_erase_of_mem hv, Nat.cast_sub (by omega), Nat.cast_one]
  have hedge_q : (inducedEdgeCount (G i) ((S i).erase v) : ℚ) =
      (inducedEdgeCount (G i) (S i) : ℚ) - (inducedDeg (G i) (S i) v : ℚ) := by
    have : (inducedEdgeCount (G i) ((S i).erase v) : ℚ) + (inducedDeg (G i) (S i) v : ℚ) =
        (inducedEdgeCount (G i) (S i) : ℚ) := by exact_mod_cast hedge
    linarith
  have hd_eq : subgraphDensityRat (G i) ((S i).erase v) - subgraphDensityRat (G i) (S i) =
      ((inducedEdgeCount (G i) (S i) : ℚ) - (inducedDeg (G i) (S i) v : ℚ)) /
        ((S i).card - 1 : ℚ) -
      (inducedEdgeCount (G i) (S i) : ℚ) / (S i).card := by
    rw [subgraphDensityRat_eq_div, subgraphDensityRat_eq_div, hcard_er, hedge_q]
  calc (totalDensityRat G (Function.update S i ((S i).erase v)) +
          lam * jaccardSumRat (Function.update S i ((S i).erase v))) -
        (totalDensityRat G S + lam * jaccardSumRat S)
      = (totalDensityRat G (Function.update S i ((S i).erase v)) - totalDensityRat G S) +
          lam * (jaccardSumRat (Function.update S i ((S i).erase v)) - jaccardSumRat S) := by ring
    _ = _ := by rw [hdens, hd_eq, hjac]

/-- Real-valued version of Equation (2) (`eq:gain`, `main.tex:880`) with `λ` restored. -/
theorem jwdsScore_erase_sub {k : ℕ} (G : Fin k → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset V) (lam : ℝ) (i : Fin k) {v : V} (hv : v ∈ S i) (hcard : 2 ≤ (S i).card) :
    jwdsScore G (Function.update S i ((S i).erase v)) lam - jwdsScore G S lam =
      (((inducedEdgeCount (G i) (S i) : ℝ) - (inducedDeg (G i) (S i) v : ℝ)) /
          ((S i).card - 1 : ℝ) -
        (inducedEdgeCount (G i) (S i) : ℝ) / (S i).card) +
        lam * ∑ j ∈ Finset.univ.erase i,
          ((jaccard ((S i).erase v) (S j) : ℝ) - (jaccard (S i) (S j) : ℝ)) := by
  have hdens : (totalDensityRat G (Function.update S i ((S i).erase v)) : ℝ) -
      (totalDensityRat G S : ℝ) =
      (((inducedEdgeCount (G i) (S i) : ℝ) - (inducedDeg (G i) (S i) v : ℝ)) /
          ((S i).card - 1 : ℝ) -
        (inducedEdgeCount (G i) (S i) : ℝ) / (S i).card) := by
    have hq := jwdsScoreRat_erase_sub G S 0 i hv hcard
    simp only [jwdsScoreRat_eq, zero_mul, add_zero] at hq
    have hcast : ((totalDensityRat G (Function.update S i ((S i).erase v)) -
        totalDensityRat G S : ℚ) : ℝ) =
      ((((inducedEdgeCount (G i) (S i) : ℚ) - (inducedDeg (G i) (S i) v : ℚ)) /
          ((S i).card - 1 : ℚ) -
        (inducedEdgeCount (G i) (S i) : ℚ) / (S i).card : ℚ) : ℝ) := congrArg (Rat.cast) hq
    push_cast at hcast
    exact hcast
  have hjac : (jaccardSumRat (Function.update S i ((S i).erase v)) : ℝ) -
      (jaccardSumRat S : ℝ) =
      ∑ j ∈ Finset.univ.erase i,
        ((jaccard ((S i).erase v) (S j) : ℝ) - (jaccard (S i) (S j) : ℝ)) := by
    have hcast := congrArg (Rat.cast (K := ℝ)) (jaccardSumRat_update_sub S i ((S i).erase v))
    push_cast at hcast
    exact hcast
  rw [jwdsScore_eq, jwdsScore_eq]
  calc ((totalDensityRat G (Function.update S i ((S i).erase v)) : ℝ) +
          lam * (jaccardSumRat (Function.update S i ((S i).erase v)) : ℝ)) -
        ((totalDensityRat G S : ℝ) + lam * (jaccardSumRat S : ℝ))
      = ((totalDensityRat G (Function.update S i ((S i).erase v)) : ℝ) -
          (totalDensityRat G S : ℝ)) +
          lam * ((jaccardSumRat (Function.update S i ((S i).erase v)) : ℝ) -
            (jaccardSumRat S : ℝ)) := by ring
    _ = _ := by rw [hdens, hjac]

/-- Counterexample showing that the literal RHS of Equation (2) in `main.tex:880` (which omits the
factor `λ` before `∑_{j ≠ i}`) differs from `q(S'; λ) - q(S; λ)` when `λ = 2`. -/
theorem eq_gain_literal_counterexample :
    let G : Fin 2 → SimpleGraph (Fin 2) := fun _ => ⊥
    let S : Fin 2 → Finset (Fin 2) := fun _ => Finset.univ
    let lam : ℝ := 2
    let i : Fin 2 := 0
    let v : Fin 2 := 0
    let literalRHS : ℝ :=
      ((inducedEdgeCount (G i) (S i) : ℝ) - (inducedDeg (G i) (S i) v : ℝ)) /
        ((S i).card - 1 : ℝ) -
      (inducedEdgeCount (G i) (S i) : ℝ) / (S i).card +
      ∑ j ∈ Finset.univ.erase i,
        ((jaccard ((S i).erase v) (S j) : ℝ) - (jaccard (S i) (S j) : ℝ))
    jwdsScore G (Function.update S i ((S i).erase v)) lam - jwdsScore G S lam ≠ literalRHS := by
  intro G S lam i v literalRHS
  have htrue := jwdsScore_erase_sub G S lam i (Finset.mem_univ v) (by decide)
  have herase : Finset.univ.erase i = {(1 : Fin 2)} := by decide
  have hj1 : jaccard ((S i).erase v) (S 1) = 1 / 2 := by
    rw [jaccard_eq_div (by decide)]
    have h1 : ((S i).erase v ∩ S 1).card = 1 := by decide
    have h2 : ((S i).erase v ∪ S 1).card = 2 := by decide
    rw [h1, h2]; norm_num
  have hj2 : jaccard (S i) (S 1) = 1 := jaccard_self _
  have hsum : ∑ j ∈ Finset.univ.erase i,
      ((jaccard ((S i).erase v) (S j) : ℝ) - (jaccard (S i) (S j) : ℝ)) = -(1 / 2 : ℝ) := by
    rw [herase, Finset.sum_singleton]
    have her : (S i).erase v = ({1} : Finset (Fin 2)) := by decide
    have h1r : (jaccard ({1} : Finset (Fin 2)) (S 1) : ℝ) = (1 / 2 : ℝ) := by
      rw [← her, hj1]; norm_num
    have h2r : (jaccard (S i) (S 1) : ℝ) = (1 : ℝ) := by rw [hj2]; norm_num
    linarith
  have hdiff : jwdsScore G (Function.update S i ((S i).erase v)) lam - jwdsScore G S lam -
      literalRHS = (lam - 1) * ∑ j ∈ Finset.univ.erase i,
        ((jaccard ((S i).erase v) (S j) : ℝ) - (jaccard (S i) (S j) : ℝ)) := by
    rw [htrue]
    dsimp only [literalRHS]
    ring
  rw [hsum] at hdiff
  dsimp only [lam] at hdiff
  linarith

/-- Within any membership-signature group `P ∈ P_i`, deleting a vertex of smaller induced degree
yields a greater-or-equal JWDS score (`main.tex:890-891`). -/
theorem jwdsScoreRat_erase_ge_of_sig_eq {k : ℕ} (G : Fin k → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset V) (lam : ℚ) (i : Fin k) {u v : V}
    (hu : u ∈ S i) (hv : v ∈ S i) (hsig : membershipSig S u = membershipSig S v)
    (hdeg : inducedDeg (G i) (S i) u ≤ inducedDeg (G i) (S i) v) :
    jwdsScoreRat G (Function.update S i ((S i).erase v)) lam ≤
      jwdsScoreRat G (Function.update S i ((S i).erase u)) lam := by
  by_cases hcard : 2 ≤ (S i).card
  · have hu_eq := jwdsScoreRat_erase_sub G S lam i hu hcard
    have hv_eq := jwdsScoreRat_erase_sub G S lam i hv hcard
    have hjac := jaccardGain_eq_of_sig_eq S i hu hv hsig
    have hden_pos : (0 : ℚ) < ((S i).card - 1 : ℚ) := by
      have : (2 : ℚ) ≤ (S i).card := by exact_mod_cast hcard
      linarith
    have hdeg_q : (inducedDeg (G i) (S i) u : ℚ) ≤ (inducedDeg (G i) (S i) v : ℚ) := by
      exact_mod_cast hdeg
    have hdiv : ((inducedEdgeCount (G i) (S i) : ℚ) - (inducedDeg (G i) (S i) v : ℚ)) /
          ((S i).card - 1 : ℚ) ≤
        ((inducedEdgeCount (G i) (S i) : ℚ) - (inducedDeg (G i) (S i) u : ℚ)) /
          ((S i).card - 1 : ℚ) :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    rw [hjac] at hu_eq
    linarith
  · have hcard1 : (S i).card = 1 := by
      have hpos : 0 < (S i).card := Finset.card_pos.mpr ⟨u, hu⟩
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
    have huw : u = w := Finset.mem_singleton.mp (hw ▸ hu)
    have hvw : v = w := Finset.mem_singleton.mp (hw ▸ hv)
    subst huw; subst hvw
    exact le_rfl

/-- Group-minimum candidate optimality (`main.tex:890-894`): if `rep σ ∈ groupMembers S i σ`
achieves the minimum induced degree in group `σ` for every active group `σ ∈ snapshotGroups S i`,
then every `v ∈ S_i` has post-deletion score at most `rep (membershipSig S v)`. -/
theorem score_erase_le_groupRep {k : ℕ} (G : Fin k → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset V) (lam : ℚ) (i : Fin k) (rep : (Fin k → Bool) → V)
    (hrep_mem : ∀ σ ∈ snapshotGroups S i, rep σ ∈ groupMembers S i σ)
    (hrep_min : ∀ σ ∈ snapshotGroups S i, ∀ v ∈ groupMembers S i σ,
      inducedDeg (G i) (S i) (rep σ) ≤ inducedDeg (G i) (S i) v)
    {v : V} (hv : v ∈ S i) :
    jwdsScoreRat G (Function.update S i ((S i).erase v)) lam ≤
      jwdsScoreRat G (Function.update S i ((S i).erase (rep (membershipSig S v)))) lam := by
  have hσ : membershipSig S v ∈ snapshotGroups S i := Finset.mem_image_of_mem _ hv
  have hmem := hrep_mem _ hσ
  have hrep_in : rep (membershipSig S v) ∈ S i := (Finset.mem_filter.mp hmem).1
  have hrep_sig : membershipSig S (rep (membershipSig S v)) = membershipSig S v :=
    (Finset.mem_filter.mp hmem).2
  have hv_mem : v ∈ groupMembers S i (membershipSig S v) := Finset.mem_filter.mpr ⟨hv, rfl⟩
  exact jwdsScoreRat_erase_ge_of_sig_eq G S lam i hrep_in hv hrep_sig (hrep_min _ hσ v hv_mem)

/-- Exact score formula for deleting a vertex `v ∈ S_i` with degree `d` and group Jaccard gain
`g`, valid for all `v ∈ S_i` (both `|S_i| ≥ 2` and `|S_i| = 1`). -/
def candidateDelta (edgeCnt cardS deg : ℕ) (lam grpGain : ℚ) : ℚ :=
  (if cardS ≤ 1 then 0 else ((edgeCnt - deg : ℕ) : ℚ) / ((cardS - 1 : ℕ) : ℚ)) -
    (if cardS = 0 then 0 else (edgeCnt : ℚ) / (cardS : ℚ)) + lam * grpGain

/-- `candidateDelta` computes the exact score change `q(S[i ↦ S_i \ {v}]; λ) - q(S; λ)` for
every `v ∈ S_i`. -/
theorem jwdsScoreRat_erase_sub_eq_candidateDelta {k : ℕ} (G : Fin k → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset V) (lam : ℚ) (i : Fin k) {v : V}
    (hv : v ∈ S i) :
    jwdsScoreRat G (Function.update S i ((S i).erase v)) lam - jwdsScoreRat G S lam =
      candidateDelta (inducedEdgeCount (G i) (S i)) (S i).card (inducedDeg (G i) (S i) v) lam
        (groupJaccardGain S i (membershipSig S v)) := by
  by_cases hcard : 2 ≤ (S i).card
  · rw [jwdsScoreRat_erase_sub G S lam i hv hcard, jaccardGain_eq_groupJaccardGain S i hv]
    unfold candidateDelta
    have hnot1 : ¬(S i).card ≤ 1 := by omega
    have hnot0 : (S i).card ≠ 0 := by omega
    have hdeg_le : inducedDeg (G i) (S i) v ≤ inducedEdgeCount (G i) (S i) :=
      inducedDeg_le_inducedEdgeCount (G i) hv
    simp only [hnot1, hnot0, ↓reduceIte, Nat.cast_sub hdeg_le,
      Nat.cast_sub (by omega : 1 ≤ (S i).card), Nat.cast_one]
  · have hcard1 : (S i).card = 1 := by
      have hpos : 0 < (S i).card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
    have hvw : v = w := Finset.mem_singleton.mp (hw ▸ hv)
    subst hvw
    have herase : (S i).erase v = ∅ := by rw [hw]; simp
    have hd1 : subgraphDensityRat (G i) (S i) = 0 := by rw [hw, subgraphDensityRat_singleton]
    have hd2 : subgraphDensityRat (G i) ((S i).erase v) = 0 := by
      rw [herase, subgraphDensityRat_empty]
    have hdens : totalDensityRat G (Function.update S i ((S i).erase v)) -
        totalDensityRat G S = 0 := by
      rw [totalDensityRat_eq_sum, totalDensityRat_eq_sum, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single i]
      · simp [hd1, hd2]
      · intro j _ hji; simp [Function.update_of_ne hji]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    have hed0 : inducedEdgeCount (G i) (S i) = 0 := by rw [hw, inducedEdgeCount_singleton]
    rw [jwdsScoreRat_eq, jwdsScoreRat_eq]
    have hjac := jaccardSumRat_update_sub S i ((S i).erase v)
    rw [jaccardGain_eq_groupJaccardGain S i hv] at hjac
    unfold candidateDelta
    simp only [hcard1, le_refl, ↓reduceIte, Nat.one_ne_zero, hed0, Nat.cast_zero, zero_div,
      sub_self, zero_add]
    calc (totalDensityRat G (Function.update S i ((S i).erase v)) +
            lam * jaccardSumRat (Function.update S i ((S i).erase v))) -
          (totalDensityRat G S + lam * jaccardSumRat S)
        = (totalDensityRat G (Function.update S i ((S i).erase v)) - totalDensityRat G S) +
            lam * (jaccardSumRat (Function.update S i ((S i).erase v)) - jaccardSumRat S) := by ring
      _ = lam * groupJaccardGain S i (membershipSig S v) := by rw [hdens, hjac, zero_add]

end WithFintype

end ScoreGainAndGrouping

/-! ### Algorithm 1 (`Itr`, `alg:soft-1`) and Algorithm 2 (`Grd`, `alg:soft-2`) -/

section ConcreteAlgorithms

variable {k n : ℕ}

/-- Pick the vertex `u ∈ C` maximizing `q(S[i ↦ C \ {u}]; λ)` (breaking ties by smallest index in
`Fin n`). Returns `none` iff `C = ∅`. -/
def bestVertexInSnapshot (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset (Fin n)) (lam : ℚ) (i : Fin k) (C : Finset (Fin n)) : Option (Fin n) :=
  (List.finRange n).foldl (fun acc v =>
    if v ∈ C then
      match acc with
      | none => some v
      | some best =>
        if jwdsScoreRat G (Function.update S i (C.erase best)) lam <
            jwdsScoreRat G (Function.update S i (C.erase v)) lam then
          some v
        else some best
    else acc) none

private theorem foldl_bestVertex_spec (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) (lam : ℚ) (i : Fin k)
    (C : Finset (Fin n)) (l : List (Fin n)) (init : Option (Fin n))
    (hinit : ∀ u, init = some u → u ∈ C) :
    let res := l.foldl (fun acc v =>
      if v ∈ C then
        match acc with
        | none => some v
        | some best =>
          if jwdsScoreRat G (Function.update S i (C.erase best)) lam <
              jwdsScoreRat G (Function.update S i (C.erase v)) lam then
            some v
          else some best
      else acc) init
    (∀ u, res = some u → u ∈ C) ∧
      (∀ u, res = some u → ∀ v ∈ l, v ∈ C →
        jwdsScoreRat G (Function.update S i (C.erase v)) lam ≤
          jwdsScoreRat G (Function.update S i (C.erase u)) lam) ∧
      (∀ u₀, init = some u₀ → ∃ u, res = some u ∧
        jwdsScoreRat G (Function.update S i (C.erase u₀)) lam ≤
          jwdsScoreRat G (Function.update S i (C.erase u)) lam) ∧
      ((∃ v ∈ l, v ∈ C) → res.isSome) := by
  induction l generalizing init with
  | nil =>
    refine ⟨hinit, fun _ _ _ hv => False.elim (List.not_mem_nil hv),
      fun u₀ h0 => ⟨u₀, h0, le_rfl⟩, fun ⟨_, hv, _⟩ => False.elim (List.not_mem_nil hv)⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    by_cases ha : a ∈ C
    · simp only [ha, ↓reduceIte]
      cases hinit_eq : init with
      | none =>
        have ⟨h1, h2, h3, _⟩ := ih (some a) (fun u hu => Option.some.inj hu ▸ ha)
        obtain ⟨u, hu, hle⟩ := h3 a rfl
        refine ⟨h1, fun u' hu' v hv hvC => ?_, fun _ h => by simp at h, fun _ => by simp [hu]⟩
        rcases List.mem_cons.mp hv with rfl | hvt
        · rw [hu] at hu'
          exact (Option.some.inj hu') ▸ hle
        · exact h2 u' hu' v hvt hvC
      | some b =>
        have hbC : b ∈ C := hinit b hinit_eq
        dsimp only
        split_ifs with hlt
        · have ⟨h1, h2, h3, _⟩ := ih (some a) (fun u hu => Option.some.inj hu ▸ ha)
          obtain ⟨u, hu, hle⟩ := h3 a rfl
          refine ⟨h1, fun u' hu' v hv hvC => ?_,
            fun u₀ hu₀ => ⟨u, hu, (Option.some.inj hu₀ ▸ hlt.le).trans hle⟩,
            fun _ => by simp [hu]⟩
          rcases List.mem_cons.mp hv with rfl | hvt
          · rw [hu] at hu'
            exact (Option.some.inj hu') ▸ hle
          · exact h2 u' hu' v hvt hvC
        · have ⟨h1, h2, h3, _⟩ := ih (some b) (fun u hu => Option.some.inj hu ▸ hbC)
          obtain ⟨u, hu, hle⟩ := h3 b rfl
          refine ⟨h1, fun u' hu' v hv hvC => ?_,
            fun u₀ hu₀ => ⟨u, hu, Option.some.inj hu₀ ▸ hle⟩,
            fun _ => by simp [hu]⟩
          rcases List.mem_cons.mp hv with rfl | hvt
          · rw [hu] at hu'
            exact (le_of_not_gt hlt).trans ((Option.some.inj hu') ▸ hle)
          · exact h2 u' hu' v hvt hvC
    · simp only [ha, ↓reduceIte]
      have ⟨h1, h2, h3, h4⟩ := ih init hinit
      refine ⟨h1, fun u' hu' v hv hvC => ?_, h3, ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hvt
        · exact False.elim (ha hvC)
        · exact h2 u' hu' v hvt hvC
      · rintro ⟨v, hv, hvC⟩
        rcases List.mem_cons.mp hv with rfl | hvt
        · exact False.elim (ha hvC)
        · exact h4 ⟨v, hvt, hvC⟩

/-- `bestVertexInSnapshot` returns a vertex in `C` maximizing `q(S[i ↦ C \ {v}]; λ)` whenever `C`
is nonempty. -/
theorem bestVertexInSnapshot_spec (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset (Fin n)) (lam : ℚ) (i : Fin k) {C : Finset (Fin n)} (hC : C.Nonempty) :
    ∃ u ∈ C, bestVertexInSnapshot G S lam i C = some u ∧
      ∀ v ∈ C,
        jwdsScoreRat G (Function.update S i (C.erase v)) lam ≤
          jwdsScoreRat G (Function.update S i (C.erase u)) lam := by
  have ⟨h1, h2, _, h4⟩ := foldl_bestVertex_spec G S lam i C (List.finRange n) none
    (fun _ h => by simp at h)
  obtain ⟨w, hw⟩ := hC
  have hsome : (bestVertexInSnapshot G S lam i C).isSome = true :=
    h4 ⟨w, List.mem_finRange w, hw⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨u, h1 u hu, hu, fun v hv => h2 u hu v (List.mem_finRange v) hv⟩

/-- Single-snapshot peeling loop of Algorithm 1 (`alg:soft-1`, lines 840–846): starting from
`C = V`, peels `steps` vertices and returns `(finalC, bestC)`. -/
def itrPeelAux (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset (Fin n)) (lam : ℚ) (i : Fin k) :
    ℕ → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) × Finset (Fin n)
  | 0, C, best => (C, best)
  | s + 1, C, best =>
    match bestVertexInSnapshot G S lam i C with
    | none => (C, best)
    | some u =>
      let C' := C.erase u
      let best' :=
        if jwdsScoreRat G (Function.update S i best) lam <
            jwdsScoreRat G (Function.update S i C') lam then C' else best
      itrPeelAux G S lam i s C' best'

private theorem itrPeelAux_score_ge (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) (lam : ℚ) (i : Fin k) :
    ∀ s C best,
      jwdsScoreRat G (Function.update S i best) lam ≤
        jwdsScoreRat G (Function.update S i (itrPeelAux G S lam i s C best).2) lam
  | 0, _, _ => le_rfl
  | s + 1, C, best => by
    unfold itrPeelAux
    cases h : bestVertexInSnapshot G S lam i C with
    | none => exact le_rfl
    | some u =>
      dsimp only
      split_ifs with hlt
      · exact hlt.le.trans (itrPeelAux_score_ge G S lam i s (C.erase u) (C.erase u))
      · exact itrPeelAux_score_ge G S lam i s (C.erase u) best

/-- Inner update of snapshot `i` in Algorithm 1 (`alg:soft-1`, lines 840–846): peels from `V` for
`n - 1` steps and replaces `S i` with the best tested `C` if the score strictly improves. -/
def itrUpdateSnapshot (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) (S : Fin k → Finset (Fin n)) (i : Fin k) : Fin k → Finset (Fin n) :=
  let bestC := (itrPeelAux G S lam i (n - 1) Finset.univ Finset.univ).2
  if jwdsScoreRat G S lam < jwdsScoreRat G (Function.update S i bestC) lam then
    Function.update S i bestC
  else S

/-- `itrUpdateSnapshot` never decreases the JWDS score. -/
theorem itrUpdateSnapshot_score_ge (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (S : Fin k → Finset (Fin n)) (i : Fin k) :
    jwdsScoreRat G S lam ≤ jwdsScoreRat G (itrUpdateSnapshot G lam S i) lam := by
  unfold itrUpdateSnapshot
  dsimp only
  split_ifs with hlt
  · exact hlt.le
  · exact le_rfl

/-- If `itrUpdateSnapshot` changes `S`, the score strictly increases. -/
theorem itrUpdateSnapshot_score_lt_of_ne (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (S : Fin k → Finset (Fin n)) (i : Fin k)
    (hne : itrUpdateSnapshot G lam S i ≠ S) :
    jwdsScoreRat G S lam < jwdsScoreRat G (itrUpdateSnapshot G lam S i) lam := by
  unfold itrUpdateSnapshot at hne ⊢
  dsimp only at hne ⊢
  split_ifs at hne ⊢ with hlt
  · exact hlt
  · exact False.elim (hne rfl)

/-- One full outer pass of Algorithm 1 (`alg:soft-1`, lines 839–847) sweeping `i = 0, …, k - 1`. -/
def itrPass (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) (S : Fin k → Finset (Fin n)) : Fin k → Finset (Fin n) :=
  (List.finRange k).foldl (fun cur i => itrUpdateSnapshot G lam cur i) S

private theorem itrPass_foldl_spec (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (l : List (Fin k)) (S : Fin k → Finset (Fin n)) :
    jwdsScoreRat G S lam ≤
        jwdsScoreRat G (l.foldl (fun cur i => itrUpdateSnapshot G lam cur i) S) lam ∧
      (l.foldl (fun cur i => itrUpdateSnapshot G lam cur i) S ≠ S →
        jwdsScoreRat G S lam <
          jwdsScoreRat G (l.foldl (fun cur i => itrUpdateSnapshot G lam cur i) S) lam) := by
  induction l generalizing S with
  | nil => exact ⟨le_rfl, fun h => False.elim (h rfl)⟩
  | cons i t ih =>
    simp only [List.foldl_cons]
    have hstep := itrUpdateSnapshot_score_ge G lam S i
    have ⟨hge, hlt⟩ := ih (itrUpdateSnapshot G lam S i)
    refine ⟨hstep.trans hge, fun hne => ?_⟩
    by_cases h1 : itrUpdateSnapshot G lam S i = S
    · rw [h1] at hne hlt ⊢
      exact hlt hne
    · exact lt_of_lt_of_le (itrUpdateSnapshot_score_lt_of_ne G lam S i h1) hge

/-- A single pass of `Itr` never decreases the score. -/
theorem itrPass_score_ge (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) (S : Fin k → Finset (Fin n)) :
    jwdsScoreRat G S lam ≤ jwdsScoreRat G (itrPass G lam S) lam :=
  (itrPass_foldl_spec G lam (List.finRange k) S).1

/-- Whenever a pass of `Itr` modifies `S`, the score strictly increases. -/
theorem itrPass_score_lt_of_ne (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) (S : Fin k → Finset (Fin n)) (hne : itrPass G lam S ≠ S) :
    jwdsScoreRat G S lam < jwdsScoreRat G (itrPass G lam S) lam :=
  (itrPass_foldl_spec G lam (List.finRange k) S).2 hne

/-- Bounded-fuel iteration of `itrPass` stopping at a fixed point. -/
def itrLoop (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    ℕ → (Fin k → Finset (Fin n)) → (Fin k → Finset (Fin n))
  | 0, S => S
  | fuel + 1, S =>
    let S' := itrPass G lam S
    if S' = S then S else itrLoop G lam fuel S'

/-- Full Algorithm 1 (`Itr`, `alg:soft-1`, `main.tex:829-850`), run until convergence. -/
def itrRun (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ)
    (S₀ : Fin k → Finset (Fin n)) : Fin k → Finset (Fin n) :=
  itrLoop G lam (Fintype.card (Fin k → Finset (Fin n))) S₀

private theorem itrLoop_score_ge (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) :
    ∀ fuel S, jwdsScoreRat G S lam ≤ jwdsScoreRat G (itrLoop G lam fuel S) lam
  | 0, _ => le_rfl
  | fuel + 1, S => by
    unfold itrLoop
    dsimp only
    split_ifs
    · exact le_rfl
    · exact (itrPass_score_ge G lam S).trans (itrLoop_score_ge G lam fuel (itrPass G lam S))

/-- Algorithm 1 (`Itr`) never decreases the score relative to its initialization `S₀`. -/
theorem itrRun_score_ge (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) :
    jwdsScoreRat G S₀ lam ≤ jwdsScoreRat G (itrRun G lam S₀) lam :=
  itrLoop_score_ge G lam _ S₀

/-- Algorithm 1 (`Itr`) always converges to a fixed point of `itrPass` (no further outer pass
strictly improves the score). -/
theorem itrRun_fixedPoint (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) :
    itrPass G lam (itrRun G lam S₀) = itrRun G lam S₀ := by
  have haux : ∀ (fuel : ℕ) (S : Fin k → Finset (Fin n)),
      (Finset.univ.filter fun T : Fin k → Finset (Fin n) =>
        jwdsScoreRat G S lam < jwdsScoreRat G T lam).card ≤ fuel →
      itrPass G lam (itrLoop G lam fuel S) = itrLoop G lam fuel S := by
    intro fuel
    induction fuel with
    | zero =>
      intro S hle
      by_contra hne
      have hlt := itrPass_score_lt_of_ne G lam S hne
      have hpos : 0 < (Finset.univ.filter fun T : Fin k → Finset (Fin n) =>
          jwdsScoreRat G S lam < jwdsScoreRat G T lam).card :=
        Finset.card_pos.mpr ⟨itrPass G lam S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      omega
    | succ m ih =>
      intro S hle
      unfold itrLoop
      dsimp only
      split_ifs with heq
      · exact heq
      · have hlt := itrPass_score_lt_of_ne G lam S heq
        have hss : (Finset.univ.filter fun T : Fin k → Finset (Fin n) =>
              jwdsScoreRat G (itrPass G lam S) lam < jwdsScoreRat G T lam) ⊂
            (Finset.univ.filter fun T : Fin k → Finset (Fin n) =>
              jwdsScoreRat G S lam < jwdsScoreRat G T lam) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨itrPass G lam S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
            simp
          · intro T hT
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ T, lt_trans hlt (Finset.mem_filter.mp hT).2⟩
        have hcard_lt := Finset.card_lt_card hss
        exact ih (itrPass G lam S) (by omega)
  exact haux _ S₀ (Finset.card_le_univ _)

/-- Pick the `(j, u)` pair with `u ∈ S j` maximizing `q(S[j ↦ S_j \ {u}]; λ)` across all
snapshots (`alg:soft-2`, line 867). Returns `none` iff every `S j` is empty. -/
def bestPairGlobal (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset (Fin n)) (lam : ℚ) : Option (Fin k × Fin n) :=
  (List.finRange k).foldl (fun acc j =>
    match bestVertexInSnapshot G S lam j (S j) with
    | none => acc
    | some u =>
      match acc with
      | none => some (j, u)
      | some (jb, ub) =>
        if jwdsScoreRat G (Function.update S jb ((S jb).erase ub)) lam <
            jwdsScoreRat G (Function.update S j ((S j).erase u)) lam then
          some (j, u)
        else some (jb, ub)) none

private theorem foldl_bestPairGlobal_spec (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) (lam : ℚ) (l : List (Fin k))
    (init : Option (Fin k × Fin n)) (hinit : ∀ p, init = some p → p.2 ∈ S p.1) :
    let res := l.foldl (fun acc j =>
      match bestVertexInSnapshot G S lam j (S j) with
      | none => acc
      | some u =>
        match acc with
        | none => some (j, u)
        | some (jb, ub) =>
          if jwdsScoreRat G (Function.update S jb ((S jb).erase ub)) lam <
              jwdsScoreRat G (Function.update S j ((S j).erase u)) lam then
            some (j, u)
          else some (jb, ub)) init
    (∀ p, res = some p → p.2 ∈ S p.1) ∧
      (∀ p, res = some p → ∀ j ∈ l, ∀ v ∈ S j,
        jwdsScoreRat G (Function.update S j ((S j).erase v)) lam ≤
          jwdsScoreRat G (Function.update S p.1 ((S p.1).erase p.2)) lam) ∧
      (∀ p₀, init = some p₀ → ∃ p, res = some p ∧
        jwdsScoreRat G (Function.update S p₀.1 ((S p₀.1).erase p₀.2)) lam ≤
          jwdsScoreRat G (Function.update S p.1 ((S p.1).erase p.2)) lam) ∧
      ((∃ j ∈ l, (S j).Nonempty) → res.isSome) := by
  induction l generalizing init with
  | nil =>
    refine ⟨hinit, fun _ _ _ hj => False.elim (List.not_mem_nil hj),
      fun p₀ h0 => ⟨p₀, h0, le_rfl⟩, fun ⟨_, hj, _⟩ => False.elim (List.not_mem_nil hj)⟩
  | cons j t ih =>
    simp only [List.foldl_cons]
    by_cases hjne : (S j).Nonempty
    · obtain ⟨u, huS, hbest, hopt⟩ := bestVertexInSnapshot_spec G S lam j hjne
      rw [hbest]
      cases hinit_eq : init with
      | none =>
        have ⟨h1, h2, h3, _⟩ := ih (some (j, u)) (fun p hp => Option.some.inj hp ▸ huS)
        obtain ⟨p, hp, hle⟩ := h3 (j, u) rfl
        refine ⟨h1, fun p' hp' j' hj' v hv => ?_, fun _ h => by simp at h,
          fun _ => by simp [hp]⟩
        rcases List.mem_cons.mp hj' with rfl | hjt
        · rw [hp] at hp'
          exact (hopt v hv).trans ((Option.some.inj hp') ▸ hle)
        · exact h2 p' hp' j' hjt v hv
      | some p₀ =>
        have hp₀S : p₀.2 ∈ S p₀.1 := hinit p₀ hinit_eq
        dsimp only
        split_ifs with hlt
        · have ⟨h1, h2, h3, _⟩ := ih (some (j, u)) (fun p hp => Option.some.inj hp ▸ huS)
          obtain ⟨p, hp, hle⟩ := h3 (j, u) rfl
          refine ⟨h1, fun p' hp' j' hj' v hv => ?_,
            fun p₁ hp₁ => ⟨p, hp, (Option.some.inj hp₁ ▸ hlt.le).trans hle⟩,
            fun _ => by simp [hp]⟩
          rcases List.mem_cons.mp hj' with rfl | hjt
          · rw [hp] at hp'
            exact (hopt v hv).trans ((Option.some.inj hp') ▸ hle)
          · exact h2 p' hp' j' hjt v hv
        · have ⟨h1, h2, h3, _⟩ := ih (some p₀) (fun p hp => Option.some.inj hp ▸ hp₀S)
          obtain ⟨p, hp, hle⟩ := h3 p₀ rfl
          refine ⟨h1, fun p' hp' j' hj' v hv => ?_,
            fun p₁ hp₁ => ⟨p, hp, Option.some.inj hp₁ ▸ hle⟩,
            fun _ => by simp [hp]⟩
          rcases List.mem_cons.mp hj' with rfl | hjt
          · rw [hp] at hp'
            exact (hopt v hv).trans ((le_of_not_gt hlt).trans ((Option.some.inj hp') ▸ hle))
          · exact h2 p' hp' j' hjt v hv
    · have hnone : bestVertexInSnapshot G S lam j (S j) = none := by
        cases h : bestVertexInSnapshot G S lam j (S j) with
        | none => rfl
        | some u =>
          have ⟨h1, _, _, _⟩ := foldl_bestVertex_spec G S lam j (S j) (List.finRange n) none
            (fun _ h => by simp at h)
          exact False.elim (hjne ⟨u, h1 u h⟩)
      rw [hnone]
      have ⟨h1, h2, h3, h4⟩ := ih init hinit
      refine ⟨h1, fun p' hp' j' hj' v hv => ?_, h3, ?_⟩
      · rcases List.mem_cons.mp hj' with rfl | hjt
        · exact False.elim (hjne ⟨v, hv⟩)
        · exact h2 p' hp' j' hjt v hv
      · rintro ⟨j', hj', hne'⟩
        rcases List.mem_cons.mp hj' with rfl | hjt
        · exact False.elim (hjne hne')
        · exact h4 ⟨j', hjt, hne'⟩

/-- `bestPairGlobal` returns a globally optimal deletion `(j, u)` with `u ∈ S j` whenever at least
one snapshot is nonempty. -/
theorem bestPairGlobal_spec (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset (Fin n)) (lam : ℚ) (hne : ∃ j : Fin k, (S j).Nonempty) :
    ∃ j u, u ∈ S j ∧ bestPairGlobal G S lam = some (j, u) ∧
      ∀ j' : Fin k, ∀ v ∈ S j',
        jwdsScoreRat G (Function.update S j' ((S j').erase v)) lam ≤
          jwdsScoreRat G (Function.update S j ((S j).erase u)) lam := by
  have ⟨h1, h2, _, h4⟩ := foldl_bestPairGlobal_spec G S lam (List.finRange k) none
    (fun _ h => by simp at h)
  obtain ⟨j₀, hj₀⟩ := hne
  have hsome : (bestPairGlobal G S lam).isSome = true := h4 ⟨j₀, List.mem_finRange j₀, hj₀⟩
  obtain ⟨⟨j, u⟩, hp⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨j, u, h1 (j, u) hp, hp, fun j' v hv => h2 (j, u) hp j' (List.mem_finRange j') v hv⟩

/-- Trace of states visited by Algorithm 2 (`Grd`, `alg:soft-2`, `main.tex:862-871`) over `steps`
greedy deletions from state `S`. -/
def grdTraceAux (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    ℕ → (Fin k → Finset (Fin n)) → List (Fin k → Finset (Fin n))
  | 0, S => [S]
  | s + 1, S =>
    match bestPairGlobal G S lam with
    | none => [S]
    | some (j, u) => S :: grdTraceAux G lam s (Function.update S j ((S j).erase u))

/-- Full peeling trace of Algorithm 2 (`Grd`) starting from `S_i = V` for all `i`. -/
def grdTrace (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    List (Fin k → Finset (Fin n)) :=
  grdTraceAux G lam (k * n) (fun _ => Finset.univ)

/-- Total active vertex-snapshot pairs `∑_i |S_i|`. -/
def totalActiveSize (S : Fin k → Finset (Fin n)) : ℕ :=
  ∑ i : Fin k, (S i).card

/-- `totalActiveSize` on all-universal snapshots equals `k * n`. -/
theorem totalActiveSize_univ :
    totalActiveSize (fun _ : Fin k => (Finset.univ : Finset (Fin n))) = k * n := by
  simp [totalActiveSize]

/-- `totalActiveSize S = 0` iff every snapshot subset `S i` is empty. -/
theorem totalActiveSize_eq_zero_iff (S : Fin k → Finset (Fin n)) :
    totalActiveSize S = 0 ↔ ∀ i : Fin k, S i = ∅ := by
  unfold totalActiveSize
  rw [Finset.sum_eq_zero_iff]
  simp

/-- Deleting `u ∈ S j` reduces `totalActiveSize` by `1`. -/
theorem totalActiveSize_update_erase (S : Fin k → Finset (Fin n)) {j : Fin k} {u : Fin n}
    (huS : u ∈ S j) :
    totalActiveSize (Function.update S j ((S j).erase u)) + 1 = totalActiveSize S := by
  unfold totalActiveSize
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j, (Function.update S j ((S j).erase u) i).card =
      ∑ i ∈ Finset.univ.erase j, (S i).card :=
    Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [Function.update_self, hrest, Finset.card_erase_of_mem huS]
  have hpos : 0 < (S j).card := Finset.card_pos.mpr ⟨u, huS⟩
  omega

private theorem grdTraceAux_length_of_totalSize (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    ∀ s S, totalActiveSize S = s → (grdTraceAux G lam s S).length = s + 1
  | 0, S, _ => rfl
  | s + 1, S, hsz => by
    unfold grdTraceAux
    have hne : ∃ j : Fin k, (S j).Nonempty := by
      by_contra hall
      push Not at hall
      have h0 : totalActiveSize S = 0 := by
        unfold totalActiveSize
        exact Finset.sum_eq_zero fun j _ => Finset.card_eq_zero.mpr (hall j)
      omega
    obtain ⟨j, u, huS, hbest, _⟩ := bestPairGlobal_spec G S lam hne
    rw [hbest]
    simp only [List.length_cons]
    have hsz' : totalActiveSize (Function.update S j ((S j).erase u)) = s := by
      unfold totalActiveSize at hsz ⊢
      have hsub : ∑ i : Fin k, (Function.update S j ((S j).erase u) i).card + 1 =
          ∑ i : Fin k, (S i).card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hrest : ∑ i ∈ Finset.univ.erase j, (Function.update S j ((S j).erase u) i).card =
            ∑ i ∈ Finset.univ.erase j, (S i).card :=
          Finset.sum_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [Function.update_self, hrest, Finset.card_erase_of_mem huS]
        have hpos : 0 < (S j).card := Finset.card_pos.mpr ⟨u, huS⟩
        omega
      omega
    rw [grdTraceAux_length_of_totalSize G lam s _ hsz']

/-- `Grd` performs exactly `k * n` deletions, visiting `k * n + 1` subgraph sequences. -/
theorem grdTrace_length (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) : (grdTrace G lam).length = k * n + 1 :=
  grdTraceAux_length_of_totalSize G lam (k * n) (fun _ => Finset.univ) (by
    simp [totalActiveSize])

/-- Select the highest-scoring state from a nonempty list of candidate sequences. -/
def bestInTrace (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ)
    (init : Fin k → Finset (Fin n)) (l : List (Fin k → Finset (Fin n))) :
    Fin k → Finset (Fin n) :=
  l.foldl (fun best T =>
    if jwdsScoreRat G best lam < jwdsScoreRat G T lam then T else best) init

/-- Algorithm 2 (`Grd`, `alg:soft-2`, `main.tex:862-871`): returns the best tested subgraph
sequence across all `k * n + 1` states of `grdTrace`. -/
def grdRun (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    Fin k → Finset (Fin n) :=
  bestInTrace G lam (fun _ => Finset.univ) (grdTrace G lam)

private theorem bestInTrace_spec (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) (l : List (Fin k → Finset (Fin n))) (init : Fin k → Finset (Fin n)) :
    (bestInTrace G lam init l = init ∨ bestInTrace G lam init l ∈ l) ∧
      jwdsScoreRat G init lam ≤ jwdsScoreRat G (bestInTrace G lam init l) lam ∧
      ∀ T ∈ l, jwdsScoreRat G T lam ≤ jwdsScoreRat G (bestInTrace G lam init l) lam := by
  induction l generalizing init with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a t ih =>
    unfold bestInTrace
    simp only [List.foldl_cons]
    split_ifs with hlt
    · have ⟨h1, h2, h3⟩ := ih a
      refine ⟨?_, hlt.le.trans h2, fun T hT => ?_⟩
      · rcases h1 with h | ht
        · exact Or.inr (by change bestInTrace G lam a t ∈ a :: t; rw [h]; exact List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem a ht)
      · rcases List.mem_cons.mp hT with rfl | ht
        · exact h2
        · exact h3 T ht
    · have ⟨h1, h2, h3⟩ := ih init
      refine ⟨?_, h2, fun T hT => ?_⟩
      · rcases h1 with h | ht
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem a ht)
      · rcases List.mem_cons.mp hT with rfl | ht
        · exact (le_of_not_gt hlt).trans h2
        · exact h3 T ht

/-- `grdRun` returns a state visited in `grdTrace`. -/
theorem grdRun_mem_trace (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) : grdRun G lam ∈ grdTrace G lam := by
  have hhead : (fun _ : Fin k => (Finset.univ : Finset (Fin n))) ∈ grdTrace G lam := by
    unfold grdTrace
    cases hk : k * n with
    | zero => simp [grdTraceAux]
    | succ m =>
      unfold grdTraceAux
      cases bestPairGlobal G (fun _ => Finset.univ) lam <;> simp
  unfold grdRun
  rcases (bestInTrace_spec G lam (grdTrace G lam) (fun _ => Finset.univ)).1 with h | h
  · rw [h]; exact hhead
  · exact h

/-- `grdRun` achieves score at least that of every state visited during `grdTrace`
(`alg:soft-2`, line 870). -/
theorem grdRun_score_ge_trace (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) {T : Fin k → Finset (Fin n)} (hT : T ∈ grdTrace G lam) :
    jwdsScoreRat G T lam ≤ jwdsScoreRat G (grdRun G lam) lam :=
  (bestInTrace_spec G lam (grdTrace G lam) (fun _ => Finset.univ)).2.2 T hT

end ConcreteAlgorithms

end Papers.arxiv_2308_15936
