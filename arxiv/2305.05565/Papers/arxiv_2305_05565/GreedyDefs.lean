module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Arpino, Daniil Dmitriev, Nicolo
   Grometto, "Greedy Heuristics and Linear Relaxations for the Random Hitting Set Problem",
   arXiv:2305.05565 (v1), https://arxiv.org/abs/2305.05565v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05565.Defs

/-!
# Greedy and BlockGreedy Heuristics, Deterministic Coupling, and Uniform Permutations

Deterministic and randomized algorithmic definitions for Lovász's `Greedy` algorithm and the
partitioned `BlockGreedy` heuristic on binary hitting-set incidence matrices, stepwise uncovered-set
dynamics, column-prefix locality, deterministic prefix-block coupling
(`greedySteps_le_blockGreedySteps_of_prefix_mem` and `valGr_le_valBGr_of_prefix_mem`), and the
uniform probability measure `uniformPermMeasure` on `Equiv.Perm (Fin n)`.

## Main declarations

- `Papers.arxiv_2305_05565.pickGreedy`, `Papers.arxiv_2305_05565.greedyTrace`,
  `Papers.arxiv_2305_05565.greedyCover`, `Papers.arxiv_2305_05565.greedySteps`,
  `Papers.arxiv_2305_05565.valGr`, `Papers.arxiv_2305_05565.greedyAvailAt`,
  `Papers.arxiv_2305_05565.greedyUncoveredAt`
- `Papers.arxiv_2305_05565.blockOfPerm`, `Papers.arxiv_2305_05565.blockGreedyUncoveredAt`,
  `Papers.arxiv_2305_05565.blockGreedyLoopSteps`, `Papers.arxiv_2305_05565.blockGreedySteps`,
  `Papers.arxiv_2305_05565.valBGr`, `Papers.arxiv_2305_05565.blockGreedyFullCover`
- `Papers.arxiv_2305_05565.greedySteps_le_blockGreedySteps_of_prefix_mem`,
  `Papers.arxiv_2305_05565.valGr_le_valBGr_of_prefix_mem`,
  `Papers.arxiv_2305_05565.uniformPermMeasure`

## Source correspondence

- `arXiv:2305.05565v1`, Section 5.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Section 4: `Greedy`, `BlockGreedy`, Deterministic Coupling, and `uniformPermMeasure` -/

section GreedyAlgorithms

variable {m n : ℕ}

/-- Minimum index `j ∈ avail` maximizing `(inclusionSet A j ∩ U).card`. -/
def pickGreedy (A : Matrix (Fin m) (Fin n) (Fin 2)) (avail : Finset (Fin n)) (U : Finset (Fin m))
    (h : avail.Nonempty) : Fin n :=
  let M : ℕ := avail.sup' h (fun j ↦ (inclusionSet A j ∩ U).card)
  (avail.filter (fun j ↦ (inclusionSet A j ∩ U).card = M)).min' (by
    obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' h (fun j ↦ (inclusionSet A j ∩ U).card)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax.symm⟩⟩)
private lemma pickGreedy_mem_and_eq_sup' (A : Matrix (Fin m) (Fin n) (Fin 2))
    (avail : Finset (Fin n)) (U : Finset (Fin m)) (h : avail.Nonempty) :
    pickGreedy A avail U h ∈ avail ∧ (inclusionSet A (pickGreedy A avail U h) ∩ U).card =
        avail.sup' h (fun j ↦ (inclusionSet A j ∩ U).card) := by
  let M : ℕ := avail.sup' h (fun j ↦ (inclusionSet A j ∩ U).card)
  let S : Finset (Fin n) := avail.filter (fun j ↦ (inclusionSet A j ∩ U).card = M)
  have hS : S.Nonempty := by
    obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' h (fun j ↦ (inclusionSet A j ∩ U).card)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax.symm⟩⟩
  exact Finset.mem_filter.mp (Finset.min'_mem S hS)
/-- `pickGreedy A avail U h` belongs to `avail`. -/
theorem pickGreedy_mem (A : Matrix (Fin m) (Fin n) (Fin 2)) (avail : Finset (Fin n))
    (U : Finset (Fin m)) (h : avail.Nonempty) : pickGreedy A avail U h ∈ avail :=
  (pickGreedy_mem_and_eq_sup' A avail U h).1
/-- `pickGreedy A avail U h` maximizes `(inclusionSet A j ∩ U).card` over `j ∈ avail`. -/
theorem le_card_inter_pickGreedy (A : Matrix (Fin m) (Fin n) (Fin 2)) (avail : Finset (Fin n))
    (U : Finset (Fin m)) (h : avail.Nonempty) {j : Fin n} (hj : j ∈ avail) :
    (inclusionSet A j ∩ U).card ≤ (inclusionSet A (pickGreedy A avail U h) ∩ U).card := by
  rw [(pickGreedy_mem_and_eq_sup' A avail U h).2]
  exact Finset.le_sup' (fun k ↦ (inclusionSet A k ∩ U).card) hj
/-- Tie-breaking property: `pickGreedy` picks the least index among all maximizers in `avail`. -/
theorem pickGreedy_le_of_le_card_inter (A : Matrix (Fin m) (Fin n) (Fin 2))
    (avail : Finset (Fin n)) (U : Finset (Fin m)) (h : avail.Nonempty) {j : Fin n} (hj : j ∈ avail)
    (hcard : (inclusionSet A (pickGreedy A avail U h) ∩ U).card ≤ (inclusionSet A j ∩ U).card) :
    pickGreedy A avail U h ≤ j := by
  have heq : (inclusionSet A j ∩ U).card = avail.sup' h (fun k ↦ (inclusionSet A k ∩ U).card) := by
    rw [← (pickGreedy_mem_and_eq_sup' A avail U h).2]
    exact le_antisymm (le_card_inter_pickGreedy A avail U h hj) hcard
  unfold pickGreedy; exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hj, heq⟩)
/-- Tie-broken argmax characterization of `pickGreedy`. -/
theorem pickGreedy_eq_of_isMax (A : Matrix (Fin m) (Fin n) (Fin 2)) (avail : Finset (Fin n))
    (U : Finset (Fin m)) (h : avail.Nonempty) {j₀ : Fin n} (hj₀ : j₀ ∈ avail)
    (hmax : ∀ j ∈ avail, (inclusionSet A j ∩ U).card ≤ (inclusionSet A j₀ ∩ U).card)
    (htie : ∀ j ∈ avail, (inclusionSet A j ∩ U).card = (inclusionSet A j₀ ∩ U).card → j₀ ≤ j) :
    pickGreedy A avail U h = j₀ := by
  let p := pickGreedy A avail U h
  have hp_mem : p ∈ avail := pickGreedy_mem A avail U h
  have h1 := le_card_inter_pickGreedy A avail U h hj₀; have h2 := hmax p hp_mem
  exact le_antisymm (pickGreedy_le_of_le_card_inter A avail U h hj₀ h2)
    (htie p hp_mem (le_antisymm h2 h1))
/-- Subset-stability of `pickGreedy`: if `S ⊆ T` and `pickGreedy A T U hT ∈ S`, then `pickGreedy`
on `S` selects the same column. -/
theorem pickGreedy_subset_eq (A : Matrix (Fin m) (Fin n) (Fin 2)) {S T : Finset (Fin n)}
    (U : Finset (Fin m)) (hST : S ⊆ T) (hT : T.Nonempty) (hmem : pickGreedy A T U hT ∈ S) :
    pickGreedy A S U ⟨pickGreedy A T U hT, hmem⟩ = pickGreedy A T U hT := by
  let hS : S.Nonempty := ⟨pickGreedy A T U hT, hmem⟩
  have hpS_T : pickGreedy A S U hS ∈ T := hST (pickGreedy_mem A S U hS)
  exact le_antisymm
    (pickGreedy_le_of_le_card_inter A S U hS hmem (le_card_inter_pickGreedy A T U hT hpS_T))
    (pickGreedy_le_of_le_card_inter A T U hT hpS_T (le_card_inter_pickGreedy A S U hS hmem))
private lemma pickGreedy_congr {A₁ A₂ : Matrix (Fin m) (Fin n) (Fin 2)}
    (avail : Finset (Fin n)) (U : Finset (Fin m)) (h : avail.Nonempty)
    (hag : ∀ j ∈ avail, ∀ i : Fin m, A₁ i j = A₂ i j) :
    pickGreedy A₁ avail U h = pickGreedy A₂ avail U h := by
  have hinc : ∀ j ∈ avail, inclusionSet A₁ j = inclusionSet A₂ j := fun j hj ↦ by
    ext i; simp [hag j hj i]
  have hsup : avail.sup' h (fun j ↦ (inclusionSet A₁ j ∩ U).card) =
      avail.sup' h (fun j ↦ (inclusionSet A₂ j ∩ U).card) :=
    Finset.sup'_congr h rfl fun j hj ↦ by rw [hinc j hj]
  have hfilt : avail.filter (fun j ↦ (inclusionSet A₁ j ∩ U).card =
        avail.sup' h (fun k ↦ (inclusionSet A₁ k ∩ U).card)) =
      avail.filter (fun j ↦ (inclusionSet A₂ j ∩ U).card =
        avail.sup' h (fun k ↦ (inclusionSet A₂ k ∩ U).card)) :=
    Finset.filter_congr fun j hj ↦ by rw [hinc j hj, hsup]
  simp only [pickGreedy]; congr 1
private def greedyLoop (A : Matrix (Fin m) (Fin n) (Fin 2)) (avail : Finset (Fin n))
    (U : Finset (Fin m)) : List (Fin n) :=
  if _hU : U.Nonempty then if ha : avail.Nonempty then
      let j := pickGreedy A avail U ha
      j :: greedyLoop A (avail.erase j) (U \ inclusionSet A j)
    else []
  else []
termination_by avail.card
decreasing_by exact Finset.card_erase_lt_of_mem (pickGreedy_mem A avail U ha)
private lemma greedyLoop_props (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    ∀ (avail : Finset (Fin n)) (U : Finset (Fin m)),
      (greedyLoop A avail U).Nodup ∧ (greedyLoop A avail U).toFinset ⊆ avail := by
  intro avail U
  fun_induction greedyLoop A avail U with
  | case1 avail U _ ha j ih =>
    refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ (Finset.notMem_erase j avail)
      (ih.2 (List.mem_toFinset.mpr hm)), ih.1⟩, fun x hx ↦ ?_⟩
    rw [List.toFinset_cons] at hx
    rcases Finset.mem_insert.mp hx with rfl | htail
    · exact pickGreedy_mem A avail U ha
    · exact Finset.mem_of_mem_erase (ih.2 htail)
  | case2 => simp
  | case3 => simp

/-- Ordered list of columns selected by `Greedy` starting from `(Finset.univ, Finset.univ)`. -/
def greedyTrace (A : Matrix (Fin m) (Fin n) (Fin 2)) : List (Fin n) :=
  greedyLoop A Finset.univ Finset.univ
/-- `greedyTrace A` has no duplicate columns. -/
theorem nodup_greedyTrace (A : Matrix (Fin m) (Fin n) (Fin 2)) : (greedyTrace A).Nodup :=
  (greedyLoop_props A Finset.univ Finset.univ).1

/-- Set of columns selected by `Greedy` on `A`. -/
def greedyCover (A : Matrix (Fin m) (Fin n) (Fin 2)) : Finset (Fin n) := (greedyTrace A).toFinset
theorem greedyCover_def (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    greedyCover A = (greedyTrace A).toFinset := by rfl

/-- Number of steps executed by `Greedy` on `A`. -/
def greedySteps (A : Matrix (Fin m) (Fin n) (Fin 2)) : ℕ := (greedyTrace A).length
theorem greedySteps_def (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    greedySteps A = (greedyTrace A).length := by rfl
@[simp, grind =] theorem card_greedyCover (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    (greedyCover A).card = greedySteps A := List.toFinset_card_of_nodup (nodup_greedyTrace A)
/-- `Greedy` executes at most `n` steps. -/
theorem greedySteps_le_n (A : Matrix (Fin m) (Fin n) (Fin 2)) : greedySteps A ≤ n := by
  rw [← card_greedyCover]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Extended-nonnegative objective `val_Gr(A)` of `Greedy` (`greedySteps A` if feasible,
else `⊤`). -/
noncomputable def valGr (A : Matrix (Fin m) (Fin n) (Fin 2)) : ℝ≥0∞ :=
  if IsIPFeasible A then (greedySteps A : ℝ≥0∞) else ⊤
theorem valGr_def (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    valGr A = if IsIPFeasible A then (greedySteps A : ℝ≥0∞) else ⊤ := by rfl
/-- When `IsIPFeasible A`, `valGr A = greedySteps A`. -/
theorem valGr_of_isIPFeasible {A : Matrix (Fin m) (Fin n) (Fin 2)} (h : IsIPFeasible A) :
    valGr A = (greedySteps A : ℝ≥0∞) := by simp [valGr, h]
private def poolStep (A : Matrix (Fin m) (Fin n) (Fin 2)) (cand : Finset (Fin n))
    (st : Finset (Fin n) × Finset (Fin m) × List (Fin n)) :
    Finset (Fin n) × Finset (Fin m) × List (Fin n) :=
  if _hU : st.2.1.Nonempty then if hc : cand.Nonempty then
      let j := pickGreedy A cand st.2.1 hc
      (cand.erase j, st.2.1 \ inclusionSet A j, st.2.2 ++ [j])
    else st
  else st
private lemma poolStep_active (A : Matrix (Fin m) (Fin n) (Fin 2)) {cand : Finset (Fin n)}
    {st : Finset (Fin n) × Finset (Fin m) × List (Fin n)} (hU : st.2.1.Nonempty)
    (hc : cand.Nonempty) :
    poolStep A cand st =
      let j := pickGreedy A cand st.2.1 hc
      (cand.erase j, st.2.1 \ inclusionSet A j, st.2.2 ++ [j]) := by
  unfold poolStep; simp only [hU, hc, ↓reduceDIte]
private lemma poolStep_inactive (A : Matrix (Fin m) (Fin n) (Fin 2)) {cand : Finset (Fin n)}
    {st : Finset (Fin n) × Finset (Fin m) × List (Fin n)}
    (h : ¬ (st.2.1.Nonempty ∧ cand.Nonempty)) :
    poolStep A cand st = st := by
  unfold poolStep
  by_cases hU : st.2.1.Nonempty
  · simp [hU, show ¬ cand.Nonempty from fun hc ↦ h ⟨hU, hc⟩]
  · simp [hU]
private def greedyStateAt (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    ℕ → Finset (Fin n) × Finset (Fin m) × List (Fin n)
  | 0 => (Finset.univ, Finset.univ, [])
  | t + 1 => poolStep A (greedyStateAt A t).1 (greedyStateAt A t)

/-- Available columns before step `t` of `Greedy`. -/
def greedyAvailAt (A : Matrix (Fin m) (Fin n) (Fin 2)) (t : ℕ) : Finset (Fin n) :=
  (greedyStateAt A t).1

/-- Uncovered rows remaining after `t` steps of `Greedy`. -/
def greedyUncoveredAt (A : Matrix (Fin m) (Fin n) (Fin 2)) (t : ℕ) : Finset (Fin m) :=
  (greedyStateAt A t).2.1
@[simp] theorem greedyAvailAt_zero (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    greedyAvailAt A 0 = Finset.univ := by rfl
@[simp] theorem greedyUncoveredAt_zero (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    greedyUncoveredAt A 0 = Finset.univ := by rfl
/-- Stepwise transition of `greedyUncoveredAt` while both `U` and `avail` are nonempty. -/
theorem greedyUncoveredAt_succ_of_nonempty (A : Matrix (Fin m) (Fin n) (Fin 2)) {t : ℕ}
    (hU : (greedyUncoveredAt A t).Nonempty) (ha : (greedyAvailAt A t).Nonempty) :
    greedyUncoveredAt A (t + 1) = greedyUncoveredAt A t \
      inclusionSet A (pickGreedy A (greedyAvailAt A t) (greedyUncoveredAt A t) ha) :=
  congrArg (fun s ↦ s.2.1) (poolStep_active A hU ha)
/-- Stepwise transition of `greedyAvailAt` while both `U` and `avail` are nonempty. -/
theorem greedyAvailAt_succ_of_nonempty (A : Matrix (Fin m) (Fin n) (Fin 2)) {t : ℕ}
    (hU : (greedyUncoveredAt A t).Nonempty) (ha : (greedyAvailAt A t).Nonempty) :
    greedyAvailAt A (t + 1) =
      (greedyAvailAt A t).erase (pickGreedy A (greedyAvailAt A t) (greedyUncoveredAt A t) ha) :=
  congrArg Prod.fst (poolStep_active A hU ha)
private lemma drop_greedyTrace_eq_loop (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    ∀ t : ℕ, (greedyTrace A).drop t = greedyLoop A (greedyAvailAt A t) (greedyUncoveredAt A t)
  | 0 => rfl
  | t + 1 => by
    rw [← List.drop_drop, drop_greedyTrace_eq_loop A t]
    by_cases hact : (greedyUncoveredAt A t).Nonempty ∧ (greedyAvailAt A t).Nonempty
    · rw [greedyAvailAt_succ_of_nonempty A hact.1 hact.2,
        greedyUncoveredAt_succ_of_nonempty A hact.1 hact.2]
      conv_lhs => rw [greedyLoop]
      simp [hact.1, hact.2]
    · have hfr : greedyStateAt A (t + 1) = greedyStateAt A t := poolStep_inactive A hact
      rw [show greedyAvailAt A (t + 1) = greedyAvailAt A t from congrArg Prod.fst hfr,
        show greedyUncoveredAt A (t + 1) = greedyUncoveredAt A t from congrArg (fun s ↦ s.2.1) hfr]
      have hemp : greedyLoop A (greedyAvailAt A t) (greedyUncoveredAt A t) = [] := by
        rw [greedyLoop]
        by_cases hU : (greedyUncoveredAt A t).Nonempty
        · simp [hU, show ¬ (greedyAvailAt A t).Nonempty from fun ha ↦ hact ⟨hU, ha⟩]
        · simp [hU]
      simp [hemp]
private lemma greedy_step_spec (A : Matrix (Fin m) (Fin n) (Fin 2)) {t : ℕ}
    (ht : t < (greedyTrace A).length) :
    ∃ (_hU : (greedyUncoveredAt A t).Nonempty) (ha : (greedyAvailAt A t).Nonempty),
      (greedyTrace A)[t] = pickGreedy A (greedyAvailAt A t) (greedyUncoveredAt A t) ha ∧
        greedyAvailAt A (t + 1) = (greedyAvailAt A t).erase (greedyTrace A)[t] ∧
        greedyUncoveredAt A (t + 1) =
          greedyUncoveredAt A t \ inclusionSet A (greedyTrace A)[t] := by
  have hdrop := (List.drop_eq_getElem_cons ht).symm.trans (drop_greedyTrace_eq_loop A t)
  rw [greedyLoop] at hdrop
  by_cases hU : (greedyUncoveredAt A t).Nonempty
  · by_cases ha : (greedyAvailAt A t).Nonempty
    · simp only [hU, ha, ↓reduceDIte, List.cons.injEq] at hdrop
      exact ⟨hU, ha, hdrop.1, by rw [greedyAvailAt_succ_of_nonempty A hU ha, hdrop.1],
        by rw [greedyUncoveredAt_succ_of_nonempty A hU ha, hdrop.1]⟩
    · simp only [hU, ha, ↓reduceDIte] at hdrop; nomatch hdrop
  · simp only [hU, ↓reduceDIte] at hdrop; nomatch hdrop
private lemma greedy_prefix_invariant (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    ∀ t : ℕ, t ≤ (greedyTrace A).length →
      greedyAvailAt A t = Finset.univ \ ((greedyTrace A).take t).toFinset ∧
        ∀ i : Fin m, i ∈ greedyUncoveredAt A t ↔ ∀ j ∈ ((greedyTrace A).take t).toFinset, A i j ≠ 1
  | 0, _ => by simp
  | t + 1, ht => by
    have ht_lt : t < (greedyTrace A).length := Nat.lt_of_succ_le ht
    obtain ⟨_, _, _, hav, hunc⟩ := greedy_step_spec A ht_lt
    obtain ⟨ih_av, ih_unc⟩ := greedy_prefix_invariant A t ht_lt.le
    have htake := List.take_succ_eq_append_getElem ht_lt
    refine ⟨by rw [hav, ih_av, htake, List.toFinset_append]; ext x; simp, fun i ↦ ?_⟩
    rw [hunc, Finset.mem_sdiff, ih_unc i, mem_inclusionSet_iff, htake, List.toFinset_append]
    simp [and_comm]
/-- Under `IsIPFeasible A`, for `t ≤ greedySteps A`,
`greedySteps A ≤ t + |greedyUncoveredAt A t|`. -/
theorem greedySteps_le_add_card_greedyUncoveredAt {A : Matrix (Fin m) (Fin n) (Fin 2)}
    (hfeas : IsIPFeasible A) {t : ℕ} (ht : t ≤ greedySteps A) :
    greedySteps A ≤ t + (greedyUncoveredAt A t).card := by
  rw [greedySteps_def] at ht ⊢
  have hdec : ∀ s : ℕ, s < (greedyTrace A).length →
      (greedyUncoveredAt A (s + 1)).card < (greedyUncoveredAt A s).card := fun s hs ↦ by
    obtain ⟨⟨i₀, hi₀⟩, ha, hget, _, hunc⟩ := greedy_step_spec A hs
    obtain ⟨ih_av, ih_unc⟩ := greedy_prefix_invariant A s hs.le
    obtain ⟨j₀, hj₀⟩ := isIPFeasible_iff_forall_row_exists_one.mp hfeas i₀
    have hj₀_av : j₀ ∈ greedyAvailAt A s :=
      ih_av ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₀, fun hm ↦ (ih_unc i₀).mp hi₀ j₀ hm hj₀⟩
    have hi₀_in : i₀ ∈ inclusionSet A j₀ ∩ greedyUncoveredAt A s :=
      Finset.mem_inter.mpr ⟨mem_inclusionSet_iff.mpr hj₀, hi₀⟩
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (hget ▸ (Finset.card_pos.mpr ⟨i₀, hi₀_in⟩).trans_le
      (le_card_inter_pickGreedy A _ _ ha hj₀_av))
    rw [hunc]
    exact Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub ↦
      (Finset.mem_sdiff.mp (hsub (Finset.mem_inter.mp hi₁).2)).2 (Finset.mem_inter.mp hi₁).1⟩
  suffices ∀ k s : ℕ, s + k = (greedyTrace A).length →
      (greedyTrace A).length ≤ s + (greedyUncoveredAt A s).card from
    this ((greedyTrace A).length - t) t (Nat.add_sub_of_le ht)
  intro k; induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs; have := hdec s (by omega); have := ih (s + 1) (by omega); omega
/-- When `IsIPFeasible A`, `greedyUncoveredAt A (greedySteps A) = ∅`. -/
theorem greedyUncoveredAt_greedySteps_eq_empty {A : Matrix (Fin m) (Fin n) (Fin 2)}
    (hfeas : IsIPFeasible A) : greedyUncoveredAt A (greedySteps A) = ∅ := by
  have hdrop := (List.drop_length).symm.trans (drop_greedyTrace_eq_loop A (greedyTrace A).length)
  rw [greedyLoop, ← greedySteps_def] at hdrop
  by_contra hne
  have hU : (greedyUncoveredAt A (greedySteps A)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨ih_av, ih_unc⟩ := greedy_prefix_invariant A (greedyTrace A).length le_rfl
  obtain ⟨i₀, hi₀⟩ := hU
  obtain ⟨j₀, hj₀⟩ := isIPFeasible_iff_forall_row_exists_one.mp hfeas i₀
  have ha : (greedyAvailAt A (greedySteps A)).Nonempty :=
    ⟨j₀, by rw [greedySteps_def, ih_av, Finset.mem_sdiff]
            exact ⟨Finset.mem_univ j₀, fun hm ↦ (ih_unc i₀).mp hi₀ j₀ hm hj₀⟩⟩
  have hU' : (greedyUncoveredAt A (greedySteps A)).Nonempty := ⟨i₀, hi₀⟩
  simp only [hU', ha, ↓reduceDIte] at hdrop; nomatch hdrop
/-- When `IsIPFeasible A`, `greedyCover A` is a hitting set of `A`. -/
theorem isHittingSet_greedyCover {A : Matrix (Fin m) (Fin n) (Fin 2)} (hfeas : IsIPFeasible A) :
    IsHittingSet A (greedyCover A) := by
  obtain ⟨_, ih_unc⟩ := greedy_prefix_invariant A (greedyTrace A).length le_rfl
  have hemp := greedyUncoveredAt_greedySteps_eq_empty hfeas; rw [greedySteps_def] at hemp
  rw [isHittingSet_iff, greedyCover_def]
  intro i; by_contra hno; push Not at hno
  have hmem : i ∈ greedyUncoveredAt A (greedyTrace A).length := by
    rw [ih_unc i, List.take_length]; exact fun j hj ↦ hno j hj
  simp [hemp] at hmem
/-- When `IsIPFeasible A`, `greedySteps A ≤ m`. -/
theorem greedySteps_le_m {A : Matrix (Fin m) (Fin n) (Fin 2)} (hfeas : IsIPFeasible A) :
    greedySteps A ≤ m := by
  simpa [Finset.card_fin] using greedySteps_le_add_card_greedyUncoveredAt hfeas (Nat.zero_le _)
/-- For every `A`, `valIP A ≤ valGr A`. -/
theorem valIP_le_valGr (A : Matrix (Fin m) (Fin n) (Fin 2)) : valIP A ≤ valGr A := by
  by_cases hfeas : IsIPFeasible A
  · rw [valGr_of_isIPFeasible hfeas, ← card_greedyCover]
    exact valIP_le_card_of_isHittingSet (isHittingSet_greedyCover hfeas)
  · simp [valGr, hfeas]

/-- `t`-th column block `B_t` under permutation `π` (`∅` for `t ≥ K`). -/
def blockOfPerm (n K : ℕ) (π : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) := if t < K then
    (Finset.univ.filter fun i : Fin n ↦ t * (n / K) ≤ i.val ∧ i.val < (t + 1) * (n / K)).map
      π.toEmbedding
  else ∅
theorem blockOfPerm_def (n K : ℕ) (π : Equiv.Perm (Fin n)) (t : ℕ) : blockOfPerm n K π t =
      if t < K then
        (Finset.univ.filter fun i : Fin n ↦ t * (n / K) ≤ i.val ∧ i.val < (t + 1) * (n / K)).map
          π.toEmbedding
      else ∅ := by rfl
@[simp] theorem blockOfPerm_of_le {K : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht : K ≤ t) :
    blockOfPerm n K π t = ∅ := by simp [blockOfPerm_def, not_lt.mpr ht]
/-- For `t < K`, `(blockOfPerm n K π t).card = n / K`. -/
theorem card_blockOfPerm {K : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht : t < K) :
    (blockOfPerm n K π t).card = n / K := by
  simp only [blockOfPerm_def, ht, ↓reduceIte, Finset.card_map]
  have hub : (t + 1) * (n / K) ≤ n :=
    (Nat.mul_le_mul_right (n / K) (Nat.succ_le_of_lt ht)).trans (Nat.mul_div_le n K)
  have hbij : ((Finset.univ.filter fun i : Fin n ↦
        t * (n / K) ≤ i.val ∧ i.val < (t + 1) * (n / K)).map ⟨Fin.val, Fin.val_injective⟩) =
      Finset.Ico (t * (n / K)) ((t + 1) * (n / K)) := by
    ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_Ico]
    exact ⟨fun ⟨_, hi, heq⟩ ↦ heq ▸ hi, fun hk ↦ ⟨⟨k, lt_of_lt_of_le hk.2 hub⟩, hk, rfl⟩⟩
  have hcard := congrArg Finset.card hbij
  rw [Finset.card_map, Nat.card_Ico] at hcard
  exact hcard.trans (by rw [Nat.succ_mul, Nat.add_sub_cancel_left])
/-- Distinct blocks `blockOfPerm n K π t₁` and `blockOfPerm n K π t₂` are disjoint. -/
theorem disjoint_blockOfPerm {K : ℕ} (π : Equiv.Perm (Fin n)) {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    Disjoint (blockOfPerm n K π t₁) (blockOfPerm n K π t₂) := by
  rw [Finset.disjoint_left]; intro j hj₁ hj₂
  by_cases ht₁ : t₁ < K
  · by_cases ht₂ : t₂ < K
    · simp only [blockOfPerm_def, ht₁, ht₂, ↓reduceIte, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and] at hj₁ hj₂
      obtain ⟨i₁, hi₁, hπ₁⟩ := hj₁; obtain ⟨i₂, hi₂, hπ₂⟩ := hj₂
      have hi_eq : i₁ = i₂ := π.injective (hπ₁.trans hπ₂.symm); subst hi_eq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_le_mul_right (n / K) (Nat.add_one_le_iff.mpr hlt); omega
      · have := Nat.mul_le_mul_right (n / K) (Nat.add_one_le_iff.mpr hgt); omega
    · simp [not_lt.mp ht₂] at hj₂
  · simp [not_lt.mp ht₁] at hj₁
private lemma nonempty_blockOfPerm {K : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht : t < K)
    (hdiv : 0 < n / K) : (blockOfPerm n K π t).Nonempty := by
  rw [← Finset.card_pos, card_blockOfPerm π ht]; exact hdiv
private lemma poolStep_congr {A₁ A₂ : Matrix (Fin m) (Fin n) (Fin 2)} {cand : Finset (Fin n)}
    {st : Finset (Fin n) × Finset (Fin m) × List (Fin n)}
    (hag : ∀ j ∈ cand, ∀ i : Fin m, A₁ i j = A₂ i j) :
    poolStep A₁ cand st = poolStep A₂ cand st := by
  by_cases hact : st.2.1.Nonempty ∧ cand.Nonempty
  · rw [poolStep_active A₁ hact.1 hact.2, poolStep_active A₂ hact.1 hact.2]
    have hpick := pickGreedy_congr cand st.2.1 hact.2 hag
    have hp_mem := pickGreedy_mem A₂ cand st.2.1 hact.2
    have hinc : inclusionSet A₁ (pickGreedy A₂ cand st.2.1 hact.2) =
        inclusionSet A₂ (pickGreedy A₂ cand st.2.1 hact.2) := by ext i; simp [hag _ hp_mem i]
    dsimp only; rw [hpick, hinc]
  · rw [poolStep_inactive A₁ hact, poolStep_inactive A₂ hact]
private def bgrStep (A : Matrix (Fin m) (Fin n) (Fin 2)) (B : Finset (Fin n))
    (st : Finset (Fin n) × Finset (Fin m) × List (Fin n)) :
    Finset (Fin n) × Finset (Fin m) × List (Fin n) :=
  if B.Nonempty then poolStep A (st.1 ∪ B) st else st
private lemma bgrStep_active (A : Matrix (Fin m) (Fin n) (Fin 2)) {B : Finset (Fin n)}
    {st : Finset (Fin n) × Finset (Fin m) × List (Fin n)} (hU : st.2.1.Nonempty)
    (hb : B.Nonempty) :
    bgrStep A B st =
      let j := pickGreedy A (st.1 ∪ B) st.2.1 (hb.mono Finset.subset_union_right)
      ((st.1 ∪ B).erase j, st.2.1 \ inclusionSet A j, st.2.2 ++ [j]) := by
  simp only [bgrStep, hb, ↓reduceIte]
  exact poolStep_active A hU (hb.mono Finset.subset_union_right)
private lemma bgrStep_inactive (A : Matrix (Fin m) (Fin n) (Fin 2)) {B : Finset (Fin n)}
    {st : Finset (Fin n) × Finset (Fin m) × List (Fin n)} (h : ¬ (st.2.1.Nonempty ∧ B.Nonempty)) :
    bgrStep A B st = st := by
  simp only [bgrStep]
  by_cases hb : B.Nonempty
  · simp only [hb, ↓reduceIte]; exact poolStep_inactive A fun hc ↦ h ⟨hc.1, hb⟩
  · simp only [hb, ↓reduceIte]
private def blockGreedyState (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ) (π : Equiv.Perm (Fin n)) :
    ℕ → Finset (Fin n) × Finset (Fin m) × List (Fin n)
  | 0 => (∅, Finset.univ, [])
  | k + 1 => bgrStep A (blockOfPerm n K π k) (blockGreedyState A K π k)
private def blockGreedyAvailAt (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ)
    (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) := (blockGreedyState A K π k).1

/-- Uncovered row set after `k` steps of `BlockGreedy` (`0 ≤ k ≤ K`). -/
def blockGreedyUncoveredAt (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ) (π : Equiv.Perm (Fin n))
    (k : ℕ) : Finset (Fin m) := (blockGreedyState A K π k).2.1
private def blockGreedyTraceAt (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ)
    (π : Equiv.Perm (Fin n)) (k : ℕ) : List (Fin n) := (blockGreedyState A K π k).2.2

/-- Number of greedy loop iterations executed by `BlockGreedy`. -/
def blockGreedyLoopSteps (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ) (π : Equiv.Perm (Fin n)) :
    ℕ := (blockGreedyTraceAt A K π K).length

/-- Total cover size bound `t + |U|` produced by `BlockGreedy`. -/
def blockGreedySteps (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  blockGreedyLoopSteps A K π + (blockGreedyUncoveredAt A K π K).card
theorem blockGreedySteps_def (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ) (π : Equiv.Perm (Fin n)) :
    blockGreedySteps A K π =
      blockGreedyLoopSteps A K π + (blockGreedyUncoveredAt A K π K).card := by rfl

/-- Extended-nonnegative objective `val_Alg(A, K, π)` of `BlockGreedy` (`⊤` if infeasible). -/
noncomputable def valBGr (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ) (π : Equiv.Perm (Fin n)) :
    ℝ≥0∞ := if IsIPFeasible A then (blockGreedySteps A K π : ℝ≥0∞) else ⊤
theorem valBGr_def (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ) (π : Equiv.Perm (Fin n)) :
    valBGr A K π = if IsIPFeasible A then (blockGreedySteps A K π : ℝ≥0∞) else ⊤ := by rfl
/-- When `IsIPFeasible A`, `valBGr A K π = blockGreedySteps A K π`. -/
theorem valBGr_of_isIPFeasible {A : Matrix (Fin m) (Fin n) (Fin 2)} (K : ℕ)
    (π : Equiv.Perm (Fin n)) (h : IsIPFeasible A) :
    valBGr A K π = (blockGreedySteps A K π : ℝ≥0∞) := by simp [valBGr, h]
@[simp] theorem blockGreedyUncoveredAt_zero (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ)
    (π : Equiv.Perm (Fin n)) : blockGreedyUncoveredAt A K π 0 = Finset.univ := by rfl
private lemma blockGreedy_state_props (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ)
    (π : Equiv.Perm (Fin n)) :
    ∀ k : ℕ, (blockGreedyTraceAt A K π k).length ≤ k ∧
      blockGreedyAvailAt A K π k ⊆ (Finset.range k).biUnion (blockOfPerm n K π) ∧
      ∀ i : Fin m, i ∈ blockGreedyUncoveredAt A K π k ↔
        ∀ j ∈ (blockGreedyTraceAt A K π k).toFinset, A i j ≠ 1
  | 0 => by simp [blockGreedyTraceAt, blockGreedyAvailAt, blockGreedyUncoveredAt, blockGreedyState]
  | k + 1 => by
    obtain ⟨hlen, hav_sub, hunc⟩ := blockGreedy_state_props A K π k
    let st := blockGreedyState A K π k; let B := blockOfPerm n K π k
    by_cases hact : st.2.1.Nonempty ∧ B.Nonempty
    · have hstep : blockGreedyState A K π (k + 1) =
          let j := pickGreedy A (st.1 ∪ B) st.2.1 (hact.2.mono Finset.subset_union_right)
          ((st.1 ∪ B).erase j, st.2.1 \ inclusionSet A j, st.2.2 ++ [j]) :=
        bgrStep_active A hact.1 hact.2
      simp only [blockGreedyTraceAt, blockGreedyAvailAt, blockGreedyUncoveredAt, hstep,
        List.length_append, List.length_singleton]
      refine ⟨Nat.add_le_add_right hlen 1, fun x hx ↦ ?_, fun i ↦ ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.mem_union]
        exact (Finset.mem_union.mp (Finset.mem_of_mem_erase hx)).elim
          (fun h1 ↦ Or.inr (hav_sub h1)) Or.inl
      · rw [Finset.mem_sdiff, List.toFinset_append, mem_inclusionSet_iff]
        have hi := hunc i; unfold blockGreedyUncoveredAt blockGreedyTraceAt at hi
        rw [hi]; simp [st, and_comm]
    · have hstep : blockGreedyState A K π (k + 1) = st := bgrStep_inactive A hact
      simp only [blockGreedyTraceAt, blockGreedyAvailAt, blockGreedyUncoveredAt, hstep]
      exact ⟨hlen.trans (Nat.le_succ k), hav_sub.trans
        (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.le_succ k))), hunc⟩
/-- `blockGreedyLoopSteps A K π ≤ K`. -/
theorem blockGreedyLoopSteps_le (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ)
    (π : Equiv.Perm (Fin n)) : blockGreedyLoopSteps A K π ≤ K :=
  (blockGreedy_state_props A K π K).1
/-- `blockGreedySteps A K π ≤ K + (blockGreedyUncoveredAt A K π K).card`. -/
theorem blockGreedySteps_le_add_card_uncovered (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ)
    (π : Equiv.Perm (Fin n)) :
    blockGreedySteps A K π ≤ K + (blockGreedyUncoveredAt A K π K).card :=
  Nat.add_le_add_right (blockGreedyLoopSteps_le A K π) _
private def firstHittingCol (A : Matrix (Fin m) (Fin n) (Fin 2)) (h : IsIPFeasible A)
    (i : Fin m) : Fin n :=
  (Finset.univ.filter (fun j : Fin n ↦ A i j = 1)).min' (by
    obtain ⟨j, hj⟩ := isIPFeasible_iff_forall_row_exists_one.mp h i
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)

/-- Hitting set produced by `BlockGreedy` (loop selections plus singleton completion of `U_K`). -/
def blockGreedyFullCover (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ) (π : Equiv.Perm (Fin n))
    (h : IsIPFeasible A) : Finset (Fin n) :=
  (blockGreedyTraceAt A K π K).toFinset ∪
    (blockGreedyUncoveredAt A K π K).image (firstHittingCol A h)
/-- `blockGreedyFullCover A K π h` is a hitting set of `A`. -/
theorem isHittingSet_blockGreedyFullCover (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ)
    (π : Equiv.Perm (Fin n)) (h : IsIPFeasible A) :
    IsHittingSet A (blockGreedyFullCover A K π h) := by
  obtain ⟨_, _, hunc⟩ := blockGreedy_state_props A K π K
  rw [isHittingSet_iff, blockGreedyFullCover]
  intro i
  by_cases hi : i ∈ blockGreedyUncoveredAt A K π K
  · refine ⟨firstHittingCol A h i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi), ?_⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ A i j = 1)
    have hS : S.Nonempty := by
      obtain ⟨j, hj⟩ := isIPFeasible_iff_forall_row_exists_one.mp h i
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  · rw [hunc i] at hi; push Not at hi
    obtain ⟨j, hj, hij⟩ := hi; exact ⟨j, Finset.mem_union_left _ hj, hij⟩
/-- `(blockGreedyFullCover A K π h).card ≤ blockGreedySteps A K π`. -/
theorem card_blockGreedyFullCover_le (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ)
    (π : Equiv.Perm (Fin n)) (h : IsIPFeasible A) :
    (blockGreedyFullCover A K π h).card ≤ blockGreedySteps A K π :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (List.toFinset_card_le _) Finset.card_image_le)
/-- For every `A`, `K`, and `π`, `valIP A ≤ valBGr A K π`. -/
theorem valIP_le_valBGr (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ) (π : Equiv.Perm (Fin n)) :
    valIP A ≤ valBGr A K π := by
  by_cases h : IsIPFeasible A
  · rw [valBGr_of_isIPFeasible K π h]
    exact (valIP_le_card_of_isHittingSet (isHittingSet_blockGreedyFullCover A K π h)).trans
      (Nat.cast_le.mpr (card_blockGreedyFullCover_le A K π h))
  · simp [valBGr, h]
/-- Stepwise greedy progress of `BlockGreedy`: when `0 < n / K`, `k < K`, and
`j ∈ blockOfPerm n K π k`, step `k` decreases `|U|` by at least `|I_j ∩ U_k|`. -/
theorem card_blockGreedyUncoveredAt_succ_le (A : Matrix (Fin m) (Fin n) (Fin 2)) {K k : ℕ}
    (π : Equiv.Perm (Fin n)) (_hdiv : 0 < n / K) (_hk : k < K)
    {j : Fin n} (hj : j ∈ blockOfPerm n K π k) :
    (blockGreedyUncoveredAt A K π (k + 1)).card ≤ (blockGreedyUncoveredAt A K π k).card -
        (inclusionSet A j ∩ blockGreedyUncoveredAt A K π k).card := by
  have hb : (blockOfPerm n K π k).Nonempty := ⟨j, hj⟩
  by_cases hU : (blockGreedyState A K π k).2.1.Nonempty
  · have hstep : blockGreedyUncoveredAt A K π (k + 1) =
        blockGreedyUncoveredAt A K π k \
          inclusionSet A (pickGreedy A ((blockGreedyState A K π k).1 ∪ blockOfPerm n K π k)
            (blockGreedyUncoveredAt A K π k) (hb.mono Finset.subset_union_right)) :=
      congrArg (fun s ↦ s.2.1) (bgrStep_active A hU hb)
    rw [hstep, Finset.card_sdiff]
    exact Nat.sub_le_sub_left (le_card_inter_pickGreedy A _ _ _ (Finset.mem_union_right _ hj)) _
  · have hstep : blockGreedyUncoveredAt A K π (k + 1) = blockGreedyUncoveredAt A K π k :=
      congrArg (fun s ↦ s.2.1) (bgrStep_inactive A fun h ↦ hU h.1)
    have hemp : blockGreedyUncoveredAt A K π k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    simp [hstep, hemp]
private lemma blockGreedyState_congr_of_agree {A₁ A₂ : Matrix (Fin m) (Fin n) (Fin 2)} (K : ℕ)
    (π : Equiv.Perm (Fin n)) :
    ∀ k : ℕ, (∀ j ∈ (Finset.range k).biUnion (blockOfPerm n K π), ∀ i : Fin m, A₁ i j = A₂ i j) →
      blockGreedyState A₁ K π k = blockGreedyState A₂ K π k
  | 0, _ => rfl
  | k + 1, hag => by
    have ih := blockGreedyState_congr_of_agree K π k fun j hj ↦
      hag j (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.le_succ k)) hj)
    have hav₁ := (blockGreedy_state_props A₁ K π k).2.1
    change bgrStep A₁ (blockOfPerm n K π k) (blockGreedyState A₁ K π k) =
      bgrStep A₂ (blockOfPerm n K π k) (blockGreedyState A₂ K π k)
    rw [← ih]; unfold bgrStep
    split_ifs with hb
    · refine poolStep_congr fun j hj ↦ hag j ?_
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.mem_union]
      exact (Finset.mem_union.mp hj).elim (fun h1 ↦ Or.inr (hav₁ h1)) Or.inl
    · rfl
/-- Column-prefix locality: `blockGreedyUncoveredAt A K π k` depends only on columns in
`(Finset.range k).biUnion (blockOfPerm n K π)`. -/
theorem blockGreedyUncoveredAt_congr_of_agree {A₁ A₂ : Matrix (Fin m) (Fin n) (Fin 2)} (K : ℕ)
    (π : Equiv.Perm (Fin n)) (k : ℕ)
    (hag : ∀ j ∈ (Finset.range k).biUnion (blockOfPerm n K π), ∀ i : Fin m, A₁ i j = A₂ i j) :
    blockGreedyUncoveredAt A₁ K π k = blockGreedyUncoveredAt A₂ K π k :=
  congrArg (fun st ↦ st.2.1) (blockGreedyState_congr_of_agree K π k hag)
private lemma blockGreedy_coupled_prefix {A : Matrix (Fin m) (Fin n) (Fin 2)} {K : ℕ}
    {π : Equiv.Perm (Fin n)} (hdiv : 0 < n / K)
    (hmem : ∀ (s : ℕ) (hs : s < (greedyTrace A).length), s < K →
      (greedyTrace A)[s] ∈ (Finset.range (s + 1)).biUnion (blockOfPerm n K π)) :
    ∀ t : ℕ, t ≤ min (greedySteps A) K → blockGreedyUncoveredAt A K π t = greedyUncoveredAt A t ∧
        blockGreedyAvailAt A K π t =
          (Finset.range t).biUnion (blockOfPerm n K π) \ ((greedyTrace A).take t).toFinset ∧
        (blockGreedyTraceAt A K π t).length = t
  | 0, _ => by simp [blockGreedyAvailAt, blockGreedyTraceAt, blockGreedyState]
  | t + 1, ht => by
    have ht_min : t < min (greedySteps A) K := Nat.lt_of_succ_le ht
    have ht_gr : t < (greedyTrace A).length := lt_of_lt_of_le ht_min (Nat.min_le_left _ _)
    have ht_K : t < K := lt_of_lt_of_le ht_min (Nat.min_le_right _ _)
    obtain ⟨ih_U, ih_av, ih_len⟩ := blockGreedy_coupled_prefix hdiv hmem t ht_min.le
    obtain ⟨hU_gr, ha_gr, hget_gr, _, hunc_gr⟩ := greedy_step_spec A ht_gr
    have ih_gr_av := (greedy_prefix_invariant A t ht_gr.le).1
    have hb : (blockOfPerm n K π t).Nonempty := nonempty_blockOfPerm π ht_K hdiv
    have hU_bg : (blockGreedyState A K π t).2.1.Nonempty := by
      change (blockGreedyUncoveredAt A K π t).Nonempty; rwa [ih_U]
    have htaken_sub : ((greedyTrace A).take t).toFinset ⊆
        (Finset.range t).biUnion (blockOfPerm n K π) := fun x hx ↦ by
      obtain ⟨s, hs_take, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
      have hs_lt_t : s < t := by have := List.length_take_le t (greedyTrace A); omega
      have hxs := hmem s (lt_trans hs_lt_t ht_gr) (lt_trans hs_lt_t ht_K)
      simp only [List.getElem_take] at hxs ⊢
      exact Finset.biUnion_subset_biUnion_of_subset_left _
        (Finset.range_mono (Nat.succ_le_of_lt hs_lt_t)) hxs
    have hdisj_bt : Disjoint (blockOfPerm n K π t) ((greedyTrace A).take t).toFinset := by
      refine Disjoint.mono_right htaken_sub ?_
      rw [Finset.disjoint_biUnion_right]
      exact fun r hr ↦ disjoint_blockOfPerm π (ne_of_gt (Finset.mem_range.mp hr))
    let avail'_bg := blockGreedyAvailAt A K π t ∪ blockOfPerm n K π t
    have havail'_eq : avail'_bg = (Finset.range (t + 1)).biUnion (blockOfPerm n K π) \
          ((greedyTrace A).take t).toFinset := by
      ext x; simp only [avail'_bg, ih_av, Finset.mem_union, Finset.mem_sdiff,
        Finset.range_add_one, Finset.biUnion_insert]
      exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)
          (fun hbt ↦ ⟨Or.inl hbt, Finset.disjoint_left.mp hdisj_bt hbt⟩),
        fun ⟨h1, h2⟩ ↦ h1.elim Or.inr (fun h' ↦ Or.inl ⟨h', h2⟩)⟩
    have havail'_sub : avail'_bg ⊆ greedyAvailAt A t := by
      rw [havail'_eq, ih_gr_av]
      exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
    have hvt_in_avail' : pickGreedy A (greedyAvailAt A t) (greedyUncoveredAt A t) ha_gr ∈
        avail'_bg := by
      rw [← hget_gr, havail'_eq, Finset.mem_sdiff]
      refine ⟨hmem t ht_gr ht_K, fun hcontra ↦ ?_⟩
      obtain ⟨s, hs_len, hs_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hcontra)
      have hs_lt_t : s < t := by have := List.length_take_le t (greedyTrace A); omega
      rw [List.getElem_take] at hs_eq
      exact hs_lt_t.ne ((nodup_greedyTrace A).getElem_inj_iff.mp hs_eq)
    have hpick_eq : pickGreedy A avail'_bg (blockGreedyUncoveredAt A K π t)
        (hb.mono Finset.subset_union_right) = (greedyTrace A)[t] := by
      have hcongr_U : pickGreedy A avail'_bg (blockGreedyUncoveredAt A K π t)
          (hb.mono Finset.subset_union_right) =
          pickGreedy A avail'_bg (greedyUncoveredAt A t) ⟨_, hvt_in_avail'⟩ := by simp only [ih_U]
      rw [hcongr_U, pickGreedy_subset_eq A (greedyUncoveredAt A t) havail'_sub ha_gr hvt_in_avail',
        ← hget_gr]
    have hstep_bg : blockGreedyState A K π (t + 1) = (avail'_bg.erase (greedyTrace A)[t],
          greedyUncoveredAt A t \ inclusionSet A (greedyTrace A)[t],
          blockGreedyTraceAt A K π t ++ [(greedyTrace A)[t]]) := by
      change bgrStep A (blockOfPerm n K π t) (blockGreedyState A K π t) = _
      rw [bgrStep_active A hU_bg hb]; dsimp only
      change (avail'_bg.erase (pickGreedy A avail'_bg (blockGreedyUncoveredAt A K π t) _),
        blockGreedyUncoveredAt A K π t \
          inclusionSet A (pickGreedy A avail'_bg (blockGreedyUncoveredAt A K π t) _),
        blockGreedyTraceAt A K π t ++
          [pickGreedy A avail'_bg (blockGreedyUncoveredAt A K π t) _]) = _
      rw [hpick_eq, ih_U]
    have htake_succ := List.take_succ_eq_append_getElem ht_gr
    refine ⟨by rw [blockGreedyUncoveredAt, hstep_bg, hunc_gr], ?_,
      by rw [blockGreedyTraceAt, hstep_bg, List.length_append, ih_len, List.length_singleton]⟩
    rw [blockGreedyAvailAt, hstep_bg, havail'_eq, htake_succ, List.toFinset_append]
    ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset,
      List.mem_singleton]; tauto
private lemma blockGreedy_freeze_of_empty (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ)
    (π : Equiv.Perm (Fin n)) {t k : ℕ} (htk : t ≤ k)
    (hemp : blockGreedyUncoveredAt A K π t = ∅) :
    blockGreedyState A K π k = blockGreedyState A K π t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htk; clear htk
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ]
    change bgrStep A _ (blockGreedyState A K π (t + d)) = _; rw [ih]
    refine bgrStep_inactive A fun h ↦ ?_
    have h1 : (blockGreedyUncoveredAt A K π t).Nonempty := h.1; simp [hemp] at h1
/-- Deterministic coupling between `Greedy` and `BlockGreedy`: if `IsIPFeasible A`, `0 < n / K`,
and every greedy choice at step `s < min (greedySteps A) K` lies in `⋃_{r ≤ s} B_r`, then
`greedySteps A ≤ blockGreedySteps A K π`. -/
theorem greedySteps_le_blockGreedySteps_of_prefix_mem {A : Matrix (Fin m) (Fin n) (Fin 2)}
    {K : ℕ} {π : Equiv.Perm (Fin n)} (hfeas : IsIPFeasible A) (hdiv : 0 < n / K)
    (hmem : ∀ (s : ℕ) (hs : s < (greedyTrace A).length), s < K →
      (greedyTrace A)[s] ∈ (Finset.range (s + 1)).biUnion (blockOfPerm n K π)) :
    greedySteps A ≤ blockGreedySteps A K π := by
  by_cases hle : greedySteps A ≤ K
  · obtain ⟨hU, _, hlen⟩ :=
      blockGreedy_coupled_prefix hdiv hmem (greedySteps A) (le_min le_rfl hle)
    have hemp : blockGreedyUncoveredAt A K π (greedySteps A) = ∅ :=
      hU.trans (greedyUncoveredAt_greedySteps_eq_empty hfeas)
    have hfr := blockGreedy_freeze_of_empty A K π hle hemp
    have hU_K : blockGreedyUncoveredAt A K π K = ∅ := by
      rw [blockGreedyUncoveredAt, hfr]; exact hemp
    have hlen_K : blockGreedyLoopSteps A K π = greedySteps A := by
      rw [blockGreedyLoopSteps, blockGreedyTraceAt, hfr]; exact hlen
    simp [blockGreedySteps, hlen_K, hU_K]
  · push Not at hle
    obtain ⟨hU, _, hlen⟩ := blockGreedy_coupled_prefix hdiv hmem K (le_min hle.le le_rfl)
    rw [blockGreedySteps_def, blockGreedyLoopSteps, hlen, hU]
    exact greedySteps_le_add_card_greedyUncoveredAt hfeas hle.le
/-- `ℝ≥0∞` coupling corollary: `valGr A ≤ valBGr A K π` under the prefix-block condition. -/
theorem valGr_le_valBGr_of_prefix_mem {A : Matrix (Fin m) (Fin n) (Fin 2)} {K : ℕ}
    {π : Equiv.Perm (Fin n)} (hfeas : IsIPFeasible A) (hdiv : 0 < n / K)
    (hmem : ∀ (s : ℕ) (hs : s < (greedyTrace A).length), s < K →
      (greedyTrace A)[s] ∈ (Finset.range (s + 1)).biUnion (blockOfPerm n K π)) :
    valGr A ≤ valBGr A K π := by
  rw [valGr_of_isIPFeasible hfeas, valBGr_of_isIPFeasible K π hfeas]
  exact Nat.cast_le.mpr (greedySteps_le_blockGreedySteps_of_prefix_mem hfeas hdiv hmem)
/-- Discrete measurable-space instance on `Equiv.Perm (Fin n)`. -/
scoped instance instMeasurableSpacePermFin (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
/-- Discrete measurable-space property on `Equiv.Perm (Fin n)`. -/
scoped instance instDiscreteMeasurableSpacePermFin (n : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure over all `n!` permutations in `Equiv.Perm (Fin n)`. -/
noncomputable def uniformPermMeasure (n : ℕ) : Measure (Equiv.Perm (Fin n)) :=
  uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))
theorem uniformPermMeasure_def (n : ℕ) :
    uniformPermMeasure n = uniformOn (Set.univ : Set (Equiv.Perm (Fin n))) := by rfl
/-- `uniformPermMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureUniformPermMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformPermMeasure n) := by
  rw [uniformPermMeasure_def]; infer_instance
/-- Finset-probability formula `(uniformPermMeasure n).real F = F.card / n!`. -/
theorem uniformPermMeasure_real_coe_finset (n : ℕ) (F : Finset (Equiv.Perm (Fin n))) :
    (uniformPermMeasure n).real (F : Set (Equiv.Perm (Fin n))) =
      (F.card : ℝ) / (n.factorial : ℝ) := by
  have huniv : (Set.univ : Set (Equiv.Perm (Fin n))) =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))) := by ext π; simp
  have hmeas : uniformPermMeasure n (F : Set (Equiv.Perm (Fin n))) =
      (F.card : ℝ≥0∞) / (n.factorial : ℝ≥0∞) := by
    rw [uniformPermMeasure_def, huniv, uniformOn_apply_finset, Finset.univ_inter,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [measureReal_def, hmeas, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Set-probability formula `(uniformPermMeasure n).real S = Nat.card S / n!`. -/
theorem uniformPermMeasure_real_apply (n : ℕ) (S : Set (Equiv.Perm (Fin n))) :
    (uniformPermMeasure n).real S = (Nat.card S : ℝ) / (n.factorial : ℝ) := by
  classical
  let F : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (· ∈ S)
  have hcoe : S = (F : Set (Equiv.Perm (Fin n))) := by ext π; simp [F]
  have hcard : Nat.card S = F.card := by
    rw [hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcard, hcoe, uniformPermMeasure_real_coe_finset]

end GreedyAlgorithms

end Papers.arxiv_2305_05565
