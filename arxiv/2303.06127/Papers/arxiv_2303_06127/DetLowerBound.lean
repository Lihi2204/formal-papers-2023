module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Borodin, Christodoulos Karavasilis,
   "Any-Order Online Interval Selection", arXiv:2303.06127, https://arxiv.org/abs/2303.06127.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06127.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Any-Order Online Interval Selection: Deterministic Adversarial Lower Bounds

Formalization of the deterministic adversarial-order lower bounds in Section 3.1 of
Allan Borodin and Christodoulos Karavasilis, *Any-Order Online Interval Selection*
(`arXiv:2303.06127`, `main.tex:331-377`):

- Shared nested 4-interval chain gadget (`chainInterval`, `chainCore`, Figure `fig:base-ADV`).
- Theorem `theo:neg-2k` (`main.tex:332-377`): `2k` lower bound for all deterministic online
  algorithms (`theorem_neg_2k`, `not_det_competitive_lt_2k`).
- Disjoint-copy repetition (`theorem_neg_2k_repeated`, `main.tex:113`), eliminating additive
  constants.
-/

public section

namespace Papers.arxiv_2303_06127

/-! ### Nested 4-interval chain gadget (Figure `fig:base-ADV`) -/

/-- The `i`-th chain interval of length `R.length / 6` inside region `R`, shifted by step
`(3/4) * (R.length / 6)` so adjacent indices overlap by `1/4` of their length while indices at
distance `≥ 2` are disjoint (`main.tex:336-376`). -/
public noncomputable def chainInterval (R : HalfOpenInterval) (i : ℤ) : HalfOpenInterval where
  start := R.start + 2 * (R.length / 6) + (i : ℝ) * (3 / 4 * (R.length / 6))
  finish := R.start + 2 * (R.length / 6) + (i : ℝ) * (3 / 4 * (R.length / 6)) + R.length / 6
  start_lt_finish := by linarith [R.length_pos]

/-- The strict interior sub-region of length `R.length / 12` centered inside `chainInterval R i`,
disjoint from every `chainInterval R j` with `j ≠ i`. -/
public noncomputable def chainCore (R : HalfOpenInterval) (i : ℤ) : HalfOpenInterval where
  start := (chainInterval R i).start + 1 / 4 * (R.length / 6)
  finish := (chainInterval R i).start + 3 / 4 * (R.length / 6)
  start_lt_finish := by linarith [R.length_pos]

/-- Length of `chainInterval R i` is `R.length / 6`. -/
public theorem chainInterval_length (R : HalfOpenInterval) (i : ℤ) :
    (chainInterval R i).length = R.length / 6 := by
  rw [HalfOpenInterval.length_eq (chainInterval R i)]
  unfold chainInterval
  ring

/-- Length of `chainCore R i` is `R.length / 12`. -/
public theorem chainCore_length (R : HalfOpenInterval) (i : ℤ) :
    (chainCore R i).length = R.length / 12 := by
  rw [HalfOpenInterval.length_eq (chainCore R i)]
  unfold chainCore
  ring

/-- Every `chainInterval R i` for `-2 ≤ i ≤ 3` is properly subsumed by `R`. -/
public theorem chainInterval_properSubsumed (R : HalfOpenInterval) {i : ℤ}
    (hlo : -2 ≤ i) (hhi : i ≤ 3) :
    R.ProperSubsumes (chainInterval R i) := by
  rw [HalfOpenInterval.properSubsumes_iff, chainInterval_length]
  have hL : 0 < R.length := R.length_pos
  have hRlen : R.finish = R.start + R.length := by
    rw [HalfOpenInterval.length_eq]; ring
  have hlor : (-2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hlo
  have hhir : (i : ℝ) ≤ (3 : ℝ) := by exact_mod_cast hhi
  unfold chainInterval
  refine ⟨?_, ?_, by linarith⟩
  · nlinarith
  · nlinarith

/-- Adjacent chain intervals (`|i - j| ≤ 1`) conflict. -/
public theorem chainInterval_conflicts_adj (R : HalfOpenInterval) {i j : ℤ}
    (h1 : i - j ≤ 1) (h2 : j - i ≤ 1) :
    (chainInterval R i).Conflicts (chainInterval R j) := by
  rw [HalfOpenInterval.conflicts_iff]
  have hL : 0 < R.length := R.length_pos
  have h1r : (i : ℝ) - (j : ℝ) ≤ 1 := by exact_mod_cast h1
  have h2r : (j : ℝ) - (i : ℝ) ≤ 1 := by exact_mod_cast h2
  unfold chainInterval
  constructor <;> nlinarith

/-- Chain intervals at distance at least `2` are disjoint. -/
public theorem chainInterval_disjoint_of_dist_ge_two (R : HalfOpenInterval) {i j : ℤ}
    (h : i + 2 ≤ j) :
    ¬ (chainInterval R i).Conflicts (chainInterval R j) := by
  rw [HalfOpenInterval.not_conflicts_iff]
  left
  have hL : 0 < R.length := R.length_pos
  have hr : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast h
  unfold chainInterval
  nlinarith

/-- Chain intervals at distance at least `2` are distinct. -/
public theorem chainInterval_ne_of_dist_ge_two (R : HalfOpenInterval) {i j : ℤ}
    (h : i + 2 ≤ j) :
    chainInterval R i ≠ chainInterval R j := by
  intro heq
  exact chainInterval_disjoint_of_dist_ge_two R h (heq ▸ HalfOpenInterval.conflicts_self _)

/-- `chainCore R i` is properly subsumed by `chainInterval R i`. -/
public theorem chainCore_properSubsumed (R : HalfOpenInterval) (i : ℤ) :
    (chainInterval R i).ProperSubsumes (chainCore R i) := by
  rw [HalfOpenInterval.properSubsumes_iff, chainInterval_length, chainCore_length]
  have hL : 0 < R.length := R.length_pos
  unfold chainCore chainInterval
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `chainCore R i` is disjoint from every `chainInterval R j` with `j ≠ i`. -/
public theorem chainCore_disjoint_other (R : HalfOpenInterval) {i j : ℤ} (hne : i ≠ j) :
    ¬ (chainInterval R j).Conflicts (chainCore R i) := by
  rw [HalfOpenInterval.not_conflicts_iff]
  have hL : 0 < R.length := R.length_pos
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    have hr : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
    unfold chainCore chainInterval
    nlinarith
  · left
    have hr : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i)
    unfold chainCore chainInterval
    nlinarith

/-- Any feasible set whose intervals all subsume a common interval `R` has size at most `1`. -/
public theorem card_le_one_of_all_subsumes {S : Finset HalfOpenInterval} (hS : IsFeasible S)
    {R : HalfOpenInterval} (hsub : ∀ J ∈ S, J.Subsumes R) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro A hA B hB
  by_contra hne
  have hA' := (HalfOpenInterval.subsumes_iff A R).mp (hsub A hA)
  have hB' := (HalfOpenInterval.subsumes_iff B R).mp (hsub B hB)
  have hc : A.Conflicts B := by
    rw [HalfOpenInterval.conflicts_iff]
    exact ⟨lt_of_le_of_lt hA'.1 (lt_of_lt_of_le R.start_lt_finish hB'.2),
      lt_of_le_of_lt hB'.1 (lt_of_lt_of_le R.start_lt_finish hA'.2)⟩
  exact hS.not_conflicts hA hB hne hc

/-- The `k` geometric lengths `1 / (6 * 12^r)` (`0 ≤ r < k`) are pairwise distinct. -/
public theorem card_image_inv_pow (k : ℕ) :
    ((Finset.range k).image (fun r ↦ (1 : ℝ) / (6 * (12 : ℝ) ^ r))).card = k := by
  classical
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro r₁ r₂ heq
  have hpos1 : (0 : ℝ) < 6 * (12 : ℝ) ^ r₁ := by positivity
  have hpos2 : (0 : ℝ) < 6 * (12 : ℝ) ^ r₂ := by positivity
  have hpow : (12 : ℝ) ^ r₁ = (12 : ℝ) ^ r₂ := by
    have hmul : 6 * (12 : ℝ) ^ r₁ = 6 * (12 : ℝ) ^ r₂ := by
      have := congrArg (fun x ↦ x * (6 * (12 : ℝ) ^ r₁) * (6 * (12 : ℝ) ^ r₂)) heq
      field_simp at this
      linarith
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hpow (ne_of_lt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 12) hlt))
  · exact absurd hpow (ne_of_gt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 12) hgt))

private theorem step_cases_of_conflicts_all (A : DetAlg) (hist : List HalfOpenInterval)
    {S : Finset HalfOpenInterval} (hS : IsFeasible S) {I : HalfOpenInterval}
    (hconf : ∀ J ∈ S, J.Conflicts I) :
    (I ∈ A.step hist S I ∧ A.step hist S I = {I}) ∨
      (I ∉ A.step hist S I ∧ ∀ J ∈ A.step hist S I, J ∈ S) := by
  by_cases hmem : I ∈ A.step hist S I
  · left
    refine ⟨hmem, ?_⟩
    ext J
    rw [Finset.mem_singleton]
    constructor
    · intro hJ
      rcases A.step_subset hist S I hS J hJ with rfl | hJS
      · rfl
      · by_contra hne
        exact (A.step_feasible hist S I hS).not_conflicts hJ hmem hne (hconf J hJS)
    · rintro rfl
      exact hmem
  · right
    refine ⟨hmem, ?_⟩
    intro J hJ
    rcases A.step_subset hist S I hS J hJ with rfl | hJS
    · exact absurd hJ hmem
    · exact hJS

/-! ### Theorem `theo:neg-2k`: Deterministic `2k` Lower Bound (`main.tex:332-377`) -/

/-- One level of the adversarial construction of Theorem `theo:neg-2k` (`main.tex:336-376`),
presenting at most `4` intervals of length `R.length / 6` inside region `R`. -/
private theorem det_gadget_level (A : DetAlg) (hist : List HalfOpenInterval)
    {S : Finset HalfOpenInterval} (hS : IsFeasible S) (R : HalfOpenInterval)
    (hsub : ∀ J ∈ S, J.Subsumes R) :
    ∃ (seq : List HalfOpenInterval) (O₁ O₂ nextR : HalfOpenInterval),
      seq ≠ [] ∧
      (∀ I ∈ seq, I.length = R.length / 6 ∧ R.ProperSubsumes I) ∧
      O₁ ∈ seq ∧ O₂ ∈ seq ∧ O₁ ≠ O₂ ∧ ¬ O₁.Conflicts O₂ ∧
      ¬ O₁.Conflicts nextR ∧ ¬ O₂.Conflicts nextR ∧
      R.ProperSubsumes nextR ∧ nextR.length = R.length / 12 ∧
      ∀ J ∈ A.runFrom hist S seq, J.Subsumes nextR := by
  let P : ℤ → HalfOpenInterval := chainInterval R
  let C : ℤ → HalfOpenInterval := chainCore R
  have hPsub : ∀ i : ℤ, -2 ≤ i → i ≤ 3 → R.ProperSubsumes (P i) :=
    fun i h1 h2 ↦ chainInterval_properSubsumed R h1 h2
  have hPlen : ∀ i : ℤ, (P i).length = R.length / 6 := fun i ↦ chainInterval_length R i
  have hCsub : ∀ i : ℤ, -2 ≤ i → i ≤ 3 → R.ProperSubsumes (C i) :=
    fun i h1 h2 ↦ (hPsub i h1 h2).trans (chainCore_properSubsumed R i)
  have hSconf : ∀ i : ℤ, -2 ≤ i → i ≤ 3 → ∀ J ∈ S, J.Conflicts (P i) := by
    intro i h1 h2 J hJ
    exact ((hsub J hJ).trans (hPsub i h1 h2).subsumes).conflicts
  -- Shared right-chain continuation from state `{P 1}` after `[P 0, P 1]`
  have hRightFromP1 : ∀ (hist' : List HalfOpenInterval),
      ∃ (tail : List HalfOpenInterval) (O₁ O₂ nextR : HalfOpenInterval),
        (∀ I ∈ tail, I.length = R.length / 6 ∧ R.ProperSubsumes I) ∧
        O₁ ∈ [P 0, P 1] ++ tail ∧ O₂ ∈ [P 0, P 1] ++ tail ∧
        O₁ ≠ O₂ ∧ ¬ O₁.Conflicts O₂ ∧
        ¬ O₁.Conflicts nextR ∧ ¬ O₂.Conflicts nextR ∧
        R.ProperSubsumes nextR ∧ nextR.length = R.length / 12 ∧
        ∀ J ∈ A.runFrom hist' {P 1} tail, J.Subsumes nextR := by
    intro hist'
    have hconf12 : ∀ J ∈ ({P 1} : Finset HalfOpenInterval), J.Conflicts (P 2) := by
      intro J hJ; rw [Finset.mem_singleton.mp hJ]
      exact chainInterval_conflicts_adj R (by omega) (by omega)
    rcases step_cases_of_conflicts_all A hist' (isFeasible_singleton (P 1)) hconf12 with
      ⟨_, hS3eq⟩ | ⟨_, hS3sub⟩
    · have hconf23 : ∀ J ∈ ({P 2} : Finset HalfOpenInterval), J.Conflicts (P 3) := by
        intro J hJ; rw [Finset.mem_singleton.mp hJ]
        exact chainInterval_conflicts_adj R (by omega) (by omega)
      rcases step_cases_of_conflicts_all A (hist' ++ [P 2]) (isFeasible_singleton (P 2)) hconf23
        with ⟨_, hS4eq⟩ | ⟨_, hS4sub⟩
      · refine ⟨[P 2, P 3], P 0, P 2, C 3, ?_, by simp, by simp,
          chainInterval_ne_of_dist_ge_two R (by omega),
          chainInterval_disjoint_of_dist_ge_two R (by omega),
          chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
          hCsub 3 (by omega) (by omega), chainCore_length R 3, ?_⟩
        · intro I hI; simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
          rcases hI with rfl | rfl
          · exact ⟨hPlen 2, hPsub 2 (by omega) (by omega)⟩
          · exact ⟨hPlen 3, hPsub 3 (by omega) (by omega)⟩
        · intro J hJ
          simp only [DetAlg.runFrom_cons, DetAlg.runFrom_nil, hS3eq, hS4eq,
            Finset.mem_singleton] at hJ
          rw [hJ]
          exact (chainCore_properSubsumed R 3).subsumes
      · refine ⟨[P 2, P 3], P 1, P 3, C 2, ?_, by simp, by simp,
          chainInterval_ne_of_dist_ge_two R (by omega),
          chainInterval_disjoint_of_dist_ge_two R (by omega),
          chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
          hCsub 2 (by omega) (by omega), chainCore_length R 2, ?_⟩
        · intro I hI; simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
          rcases hI with rfl | rfl
          · exact ⟨hPlen 2, hPsub 2 (by omega) (by omega)⟩
          · exact ⟨hPlen 3, hPsub 3 (by omega) (by omega)⟩
        · intro J hJ
          simp only [DetAlg.runFrom_cons, DetAlg.runFrom_nil, hS3eq] at hJ
          have hJ2 := Finset.mem_singleton.mp (hS4sub J hJ)
          rw [hJ2]
          exact (chainCore_properSubsumed R 2).subsumes
    · refine ⟨[P 2], P 0, P 2, C 1, ?_, by simp, by simp,
        chainInterval_ne_of_dist_ge_two R (by omega),
        chainInterval_disjoint_of_dist_ge_two R (by omega),
        chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
        hCsub 1 (by omega) (by omega), chainCore_length R 1, ?_⟩
      · intro I hI; rw [List.mem_singleton.mp hI]
        exact ⟨hPlen 2, hPsub 2 (by omega) (by omega)⟩
      · intro J hJ
        simp only [DetAlg.runFrom_cons, DetAlg.runFrom_nil] at hJ
        have hJ1 := Finset.mem_singleton.mp (hS3sub J hJ)
        rw [hJ1]
        exact (chainCore_properSubsumed R 1).subsumes
  -- Step 1: present P 0
  rcases step_cases_of_conflicts_all A hist hS (hSconf 0 (by omega) (by omega)) with
    ⟨_, hS1eq⟩ | ⟨_, hS1sub⟩
  · -- Branch 1: state after P 0 is `{P 0}`
    have hconf01 : ∀ J ∈ ({P 0} : Finset HalfOpenInterval), J.Conflicts (P 1) := by
      intro J hJ; rw [Finset.mem_singleton.mp hJ]
      exact chainInterval_conflicts_adj R (by omega) (by omega)
    rcases step_cases_of_conflicts_all A (hist ++ [P 0]) (isFeasible_singleton (P 0)) hconf01 with
      ⟨_, hS2eq⟩ | ⟨_, hS2sub⟩
    · -- Subcase 1a: P 1 replaces P 0
      obtain ⟨tail, O₁, O₂, nextR, htl, hO₁, hO₂, hne, hdisj, h1, h2, hRsub, hRlen, hrun⟩ :=
        hRightFromP1 (hist ++ [P 0, P 1])
      refine ⟨[P 0, P 1] ++ tail, O₁, O₂, nextR, by simp, ?_, hO₁, hO₂, hne, hdisj, h1, h2,
        hRsub, hRlen, ?_⟩
      · intro I hI
        rw [List.mem_append] at hI
        rcases hI with hpre | hpost
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
          rcases hpre with rfl | rfl
          · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
          · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
        · exact htl I hpost
      · intro J hJ
        rw [DetAlg.runFrom_append] at hJ
        have hpre_run : A.runFrom hist S [P 0, P 1] = {P 1} := by
          simp only [DetAlg.runFrom_cons, DetAlg.runFrom_nil, hS1eq, hS2eq]
        rw [hpre_run] at hJ
        exact hrun J hJ
    · -- Subcase 1b: P 1 rejected (`S₂ ⊆ {P 0}`), grow left with `P (-1)` and `P (-2)`
      have hS2fe : IsFeasible (A.step (hist ++ [P 0]) {P 0} (P 1)) :=
        A.step_feasible _ _ _ (isFeasible_singleton (P 0))
      have hconf0m1 : ∀ J ∈ A.step (hist ++ [P 0]) {P 0} (P 1), J.Conflicts (P (-1)) := by
        intro J hJ
        rw [Finset.mem_singleton.mp (hS2sub J hJ)]
        exact chainInterval_conflicts_adj R (by omega) (by omega)
      rcases step_cases_of_conflicts_all A (hist ++ [P 0, P 1]) hS2fe hconf0m1 with
        ⟨_, hS3eq⟩ | ⟨_, hS3sub⟩
      · have hconfm1m2 : ∀ J ∈ ({P (-1)} : Finset HalfOpenInterval), J.Conflicts (P (-2)) := by
          intro J hJ; rw [Finset.mem_singleton.mp hJ]
          exact chainInterval_conflicts_adj R (by omega) (by omega)
        rcases step_cases_of_conflicts_all A (hist ++ [P 0, P 1, P (-1)])
            (isFeasible_singleton (P (-1))) hconfm1m2 with
          ⟨_, hS4eq⟩ | ⟨_, hS4sub⟩
        · refine ⟨[P 0, P 1, P (-1), P (-2)], P (-1), P 1, C (-2), by simp, ?_, by simp, by simp,
            chainInterval_ne_of_dist_ge_two R (by omega),
            chainInterval_disjoint_of_dist_ge_two R (by omega),
            chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
            hCsub (-2) (by omega) (by omega), chainCore_length R (-2), ?_⟩
          · intro I hI; simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
            rcases hI with rfl | rfl | rfl | rfl
            · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
            · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
            · exact ⟨hPlen (-1), hPsub (-1) (by omega) (by omega)⟩
            · exact ⟨hPlen (-2), hPsub (-2) (by omega) (by omega)⟩
          · intro J hJ
            simp only [DetAlg.runFrom_cons, DetAlg.runFrom_nil, hS1eq, List.append_assoc,
              List.cons_append, List.nil_append, hS3eq, hS4eq, Finset.mem_singleton] at hJ
            rw [hJ]
            exact (chainCore_properSubsumed R (-2)).subsumes
        · refine ⟨[P 0, P 1, P (-1), P (-2)], P (-2), P 0, C (-1), by simp, ?_, by simp, by simp,
            chainInterval_ne_of_dist_ge_two R (by omega),
            chainInterval_disjoint_of_dist_ge_two R (by omega),
            chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
            hCsub (-1) (by omega) (by omega), chainCore_length R (-1), ?_⟩
          · intro I hI; simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
            rcases hI with rfl | rfl | rfl | rfl
            · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
            · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
            · exact ⟨hPlen (-1), hPsub (-1) (by omega) (by omega)⟩
            · exact ⟨hPlen (-2), hPsub (-2) (by omega) (by omega)⟩
          · intro J hJ
            simp only [DetAlg.runFrom_cons, DetAlg.runFrom_nil, hS1eq, List.append_assoc,
              List.cons_append, List.nil_append, hS3eq] at hJ
            have hJm1 := Finset.mem_singleton.mp (hS4sub J hJ)
            rw [hJm1]
            exact (chainCore_properSubsumed R (-1)).subsumes
      · refine ⟨[P 0, P 1, P (-1)], P (-1), P 1, C 0, by simp, ?_, by simp, by simp,
          chainInterval_ne_of_dist_ge_two R (by omega),
          chainInterval_disjoint_of_dist_ge_two R (by omega),
          chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
          hCsub 0 (by omega) (by omega), chainCore_length R 0, ?_⟩
        · intro I hI; simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
          rcases hI with rfl | rfl | rfl
          · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
          · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
          · exact ⟨hPlen (-1), hPsub (-1) (by omega) (by omega)⟩
        · intro J hJ
          simp only [DetAlg.runFrom_cons, DetAlg.runFrom_nil, hS1eq, List.append_assoc,
            List.cons_append, List.nil_append] at hJ
          have hJ0 := Finset.mem_singleton.mp (hS2sub J (hS3sub J hJ))
          rw [hJ0]
          exact (chainCore_properSubsumed R 0).subsumes
  · -- Branch 2: P 0 not accepted (`S₁ ⊆ S`)
    have hS1fe : IsFeasible (A.step hist S (P 0)) := A.step_feasible hist S (P 0) hS
    have hS1conf : ∀ i : ℤ, -2 ≤ i → i ≤ 3 → ∀ J ∈ A.step hist S (P 0), J.Conflicts (P i) :=
      fun i h1 h2 J hJ ↦ hSconf i h1 h2 J (hS1sub J hJ)
    rcases step_cases_of_conflicts_all A (hist ++ [P 0]) hS1fe (hS1conf 1 (by omega) (by omega))
      with ⟨_, hS2eq⟩ | ⟨_, hS2sub⟩
    · obtain ⟨tail, O₁, O₂, nextR, htl, hO₁, hO₂, hne, hdisj, h1, h2, hRsub, hRlen, hrun⟩ :=
        hRightFromP1 (hist ++ [P 0, P 1])
      refine ⟨[P 0, P 1] ++ tail, O₁, O₂, nextR, by simp, ?_, hO₁, hO₂, hne, hdisj, h1, h2,
        hRsub, hRlen, ?_⟩
      · intro I hI
        rw [List.mem_append] at hI
        rcases hI with hpre | hpost
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
          rcases hpre with rfl | rfl
          · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
          · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
        · exact htl I hpost
      · intro J hJ
        rw [DetAlg.runFrom_append] at hJ
        have hpre_run : A.runFrom hist S [P 0, P 1] = {P 1} := by
          simp only [DetAlg.runFrom_cons, DetAlg.runFrom_nil, hS2eq]
        rw [hpre_run] at hJ
        exact hrun J hJ
    · have hS2fe : IsFeasible (A.step (hist ++ [P 0]) (A.step hist S (P 0)) (P 1)) :=
        A.step_feasible _ _ _ hS1fe
      have hS2conf : ∀ J ∈ A.step (hist ++ [P 0]) (A.step hist S (P 0)) (P 1),
          J.Conflicts (P 2) :=
        fun J hJ ↦ hS1conf 2 (by omega) (by omega) J (hS2sub J hJ)
      rcases step_cases_of_conflicts_all A (hist ++ [P 0, P 1]) hS2fe hS2conf with
        ⟨_, hS3eq⟩ | ⟨_, hS3sub⟩
      · have hconf23 : ∀ J ∈ ({P 2} : Finset HalfOpenInterval), J.Conflicts (P 3) := by
          intro J hJ; rw [Finset.mem_singleton.mp hJ]
          exact chainInterval_conflicts_adj R (by omega) (by omega)
        rcases step_cases_of_conflicts_all A (hist ++ [P 0, P 1, P 2])
            (isFeasible_singleton (P 2)) hconf23 with
          ⟨_, hS4eq⟩ | ⟨_, hS4sub⟩
        · refine ⟨[P 0, P 1, P 2, P 3], P 0, P 2, C 3, by simp, ?_, by simp, by simp,
            chainInterval_ne_of_dist_ge_two R (by omega),
            chainInterval_disjoint_of_dist_ge_two R (by omega),
            chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
            hCsub 3 (by omega) (by omega), chainCore_length R 3, ?_⟩
          · intro I hI; simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
            rcases hI with rfl | rfl | rfl | rfl
            · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
            · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
            · exact ⟨hPlen 2, hPsub 2 (by omega) (by omega)⟩
            · exact ⟨hPlen 3, hPsub 3 (by omega) (by omega)⟩
          · intro J hJ
            simp only [DetAlg.runFrom_cons, DetAlg.runFrom_nil, List.append_assoc,
              List.cons_append, List.nil_append, hS3eq, hS4eq, Finset.mem_singleton] at hJ
            rw [hJ]
            exact (chainCore_properSubsumed R 3).subsumes
        · refine ⟨[P 0, P 1, P 2, P 3], P 1, P 3, C 2, by simp, ?_, by simp, by simp,
            chainInterval_ne_of_dist_ge_two R (by omega),
            chainInterval_disjoint_of_dist_ge_two R (by omega),
            chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
            hCsub 2 (by omega) (by omega), chainCore_length R 2, ?_⟩
          · intro I hI; simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
            rcases hI with rfl | rfl | rfl | rfl
            · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
            · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
            · exact ⟨hPlen 2, hPsub 2 (by omega) (by omega)⟩
            · exact ⟨hPlen 3, hPsub 3 (by omega) (by omega)⟩
          · intro J hJ
            simp only [DetAlg.runFrom_cons, DetAlg.runFrom_nil, List.append_assoc,
              List.cons_append, List.nil_append, hS3eq] at hJ
            have hJ2 := Finset.mem_singleton.mp (hS4sub J hJ)
            rw [hJ2]
            exact (chainCore_properSubsumed R 2).subsumes
      · refine ⟨[P 0, P 1, P 2], P 0, P 2, C 1, by simp, ?_, by simp, by simp,
          chainInterval_ne_of_dist_ge_two R (by omega),
          chainInterval_disjoint_of_dist_ge_two R (by omega),
          chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
          hCsub 1 (by omega) (by omega), chainCore_length R 1, ?_⟩
        · intro I hI; simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
          rcases hI with rfl | rfl | rfl
          · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
          · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
          · exact ⟨hPlen 2, hPsub 2 (by omega) (by omega)⟩
        · intro J hJ
          simp only [DetAlg.runFrom_cons, DetAlg.runFrom_nil, List.append_assoc,
            List.cons_append, List.nil_append] at hJ
          have hJS := hS1sub J (hS2sub J (hS3sub J hJ))
          exact (hsub J hJS).trans (hCsub 1 (by omega) (by omega)).subsumes

/-- Multi-level induction for Theorem `theo:neg-2k` starting inside an arbitrary region `R₀`
(also used for disjoint-copy repetition). -/
private theorem det_gadget_multi (A : DetAlg) (hist : List HalfOpenInterval)
    {S : Finset HalfOpenInterval} (hS : IsFeasible S) (R₀ : HalfOpenInterval)
    (hsub : ∀ J ∈ S, J.Subsumes R₀) (k : ℕ) :
    ∃ (inst : List HalfOpenInterval) (opt : Finset HalfOpenInterval) (Rfin : HalfOpenInterval),
      (∀ I ∈ inst, R₀.ProperSubsumes I) ∧
      distinctLengths inst = (Finset.range k).image (fun r ↦ R₀.length / (6 * 12 ^ r)) ∧
      IsFeasibleFor inst opt ∧ opt.card = 2 * k ∧
      (∀ O ∈ opt, ¬ O.Conflicts Rfin) ∧
      R₀.Subsumes Rfin ∧ Rfin.length = R₀.length / 12 ^ k ∧
      ∀ J ∈ A.runFrom hist S inst, J.Subsumes Rfin := by
  classical
  induction k with
  | zero =>
    refine ⟨[], ∅, R₀, fun _ h ↦ absurd h List.not_mem_nil, ?_, isFeasibleFor_empty [],
      by simp, fun _ h ↦ absurd h (Finset.notMem_empty _),
      HalfOpenInterval.subsumes_refl R₀, by simp, fun J hJ ↦ ?_⟩
    · ext L
      simp [mem_distinctLengths_iff]
    · rw [DetAlg.runFrom_nil] at hJ
      exact hsub J hJ
  | succ m ih =>
    obtain ⟨inst₁, opt₁, R₁, hinst₁_sub, hlen₁, hopt₁, hcard₁, hdisj₁, hR₁sub, hR₁len, hrun₁⟩ := ih
    have hS₁fe : IsFeasible (A.runFrom hist S inst₁) :=
      (A.runFrom_isFeasible_and_subset hist S inst₁ hS).1
    obtain ⟨seq, O₁, O₂, R₂, hseq_ne, hseq_prop, hO₁, hO₂, hne12, hdisj12, hO₁R₂, hO₂R₂,
      hR₂sub, hR₂len, hrun₂⟩ :=
      det_gadget_level A (hist ++ inst₁) hS₁fe R₁ hrun₁
    let inst := inst₁ ++ seq
    let opt := insert O₁ (insert O₂ opt₁)
    have hO₁_not : O₁ ∉ opt₁ := by
      intro hmem
      have hdis := hdisj₁ O₁ hmem
      have hc : O₁.Conflicts R₁ := ((hseq_prop O₁ hO₁).2.conflicts).symm
      exact hdis hc
    have hO₂_not : O₂ ∉ opt₁ := by
      intro hmem
      have hdis := hdisj₁ O₂ hmem
      have hc : O₂.Conflicts R₁ := ((hseq_prop O₂ hO₂).2.conflicts).symm
      exact hdis hc
    have hdisj_old : ∀ O ∈ opt₁, ∀ I ∈ seq, ¬ O.Conflicts I := by
      intro O hO I hI hc
      have hsubI := (HalfOpenInterval.subsumes_iff R₁ I).mp (hseq_prop I hI).2.subsumes
      rw [HalfOpenInterval.conflicts_iff] at hc
      have hcR : O.Conflicts R₁ :=
        (HalfOpenInterval.conflicts_iff O R₁).mpr
          ⟨lt_of_lt_of_le hc.1 hsubI.2, lt_of_le_of_lt hsubI.1 hc.2⟩
      exact hdisj₁ O hO hcR
    refine ⟨inst, opt, R₂, ?_, ?_, ?_, ?_, ?_, hR₁sub.trans hR₂sub.subsumes, ?_, ?_⟩
    · intro I hI
      rw [List.mem_append] at hI
      rcases hI with h1 | h2
      · exact hinst₁_sub I h1
      · have hps := (hseq_prop I h2).2
        rw [HalfOpenInterval.properSubsumes_iff] at hps ⊢
        have h1 := (HalfOpenInterval.subsumes_iff R₀ R₁).mp hR₁sub
        have hlen_le := hR₁sub.length_le
        exact ⟨le_trans h1.1 hps.1, le_trans hps.2.1 h1.2, lt_of_lt_of_le hps.2.2 hlen_le⟩
    · ext L
      rw [mem_distinctLengths_iff, Finset.range_add_one, Finset.image_insert, Finset.mem_insert,
        ← hlen₁, mem_distinctLengths_iff]
      constructor
      · rintro ⟨I, hI, rfl⟩
        rw [List.mem_append] at hI
        rcases hI with h1 | h2
        · exact Or.inr ⟨I, h1, rfl⟩
        · left
          rw [(hseq_prop I h2).1, hR₁len]
          ring
      · rintro (rfl | ⟨I, hI, rfl⟩)
        · obtain ⟨I₀, rest, hseq_eq⟩ := List.exists_cons_of_ne_nil hseq_ne
          refine ⟨I₀, List.mem_append_right _ (hseq_eq ▸ List.mem_cons_self), ?_⟩
          rw [(hseq_prop I₀ (hseq_eq ▸ List.mem_cons_self)).1, hR₁len]
          ring
        · exact ⟨I, List.mem_append_left _ hI, rfl⟩
    · refine IsFeasibleFor.mk ?_ ?_
      · intro X hX
        simp only [opt, Finset.mem_insert] at hX
        rcases hX with rfl | rfl | hX1
        · exact List.mem_append_right _ hO₁
        · exact List.mem_append_right _ hO₂
        · exact List.mem_append_left _ (hopt₁.mem hX1)
      · rw [isFeasible_iff]
        intro X hX Y hY hne
        simp only [opt, Finset.mem_insert] at hX hY
        rcases hX with rfl | rfl | hX1 <;> rcases hY with rfl | rfl | hY1
        · exact absurd rfl hne
        · exact hdisj12
        · exact fun hc ↦ hdisj_old Y hY1 X hO₁ hc.symm
        · exact fun hc ↦ hdisj12 hc.symm
        · exact absurd rfl hne
        · exact fun hc ↦ hdisj_old Y hY1 X hO₂ hc.symm
        · exact hdisj_old X hX1 Y hO₁
        · exact hdisj_old X hX1 Y hO₂
        · exact hopt₁.feasible.not_conflicts hX1 hY1 hne
    · have hO₁_not2 : O₁ ∉ insert O₂ opt₁ := by
        rw [Finset.mem_insert]; push Not; exact ⟨hne12, hO₁_not⟩
      rw [Finset.card_insert_of_notMem hO₁_not2, Finset.card_insert_of_notMem hO₂_not, hcard₁]
      omega
    · intro O hO
      simp only [opt, Finset.mem_insert] at hO
      rcases hO with rfl | rfl | hO1
      · exact hO₁R₂
      · exact hO₂R₂
      · intro hc
        have hsub2 := (HalfOpenInterval.subsumes_iff R₁ R₂).mp hR₂sub.subsumes
        rw [HalfOpenInterval.conflicts_iff] at hc
        exact hdisj₁ O hO1 ((HalfOpenInterval.conflicts_iff O R₁).mpr
          ⟨lt_of_lt_of_le hc.1 hsub2.2, lt_of_le_of_lt hsub2.1 hc.2⟩)
    · rw [hR₂len, hR₁len]
      ring
    · intro J hJ
      rw [DetAlg.runFrom_append] at hJ
      exact hrun₂ J hJ

/-- Theorem `theo:neg-2k` (`main.tex:332-377`): for every `k` and every deterministic online
algorithm `A`, there exists an instance with `k` distinct lengths such that `OPT ≥ 2k` while
`A` outputs at most `1` interval. -/
public theorem theorem_neg_2k (A : DetAlg) (k : ℕ) :
    ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = k ∧
      2 * k ≤ optSize inst ∧
      (A.run inst).card ≤ 1 := by
  classical
  let R₀ : HalfOpenInterval := ⟨0, 1, by norm_num⟩
  have hR₀len : R₀.length = 1 := by rw [HalfOpenInterval.length_eq]; norm_num [R₀]
  obtain ⟨inst, opt, Rfin, _, hlen, hopt, hcard, _, _, _, hrun⟩ :=
    det_gadget_multi A [] isFeasible_empty R₀ (fun _ h ↦ absurd h (Finset.notMem_empty _)) k
  refine ⟨inst, ?_, ?_, ?_⟩
  · rw [numDistinctLengths_eq, hlen, hR₀len, card_image_inv_pow]
  · rw [← hcard]
    exact card_le_optSize_of_isFeasibleFor hopt
  · have hfe := (A.run_isFeasibleFor inst).feasible
    rw [DetAlg.run_eq]
    exact card_le_one_of_all_subsumes (by rwa [← DetAlg.run_eq]) hrun

/-- Corollary of Theorem `theo:neg-2k` (`main.tex:332-335`): no deterministic online algorithm
achieves competitive ratio strictly better than `2k` for `k ≥ 1` distinct lengths. -/
public theorem not_det_competitive_lt_2k (A : DetAlg) {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c < (2 * k : ℝ)) : ¬ A.IsCompetitive c k := by
  rw [DetAlg.isCompetitive_iff]
  push Not
  obtain ⟨inst, hlen, hopt, halg⟩ := theorem_neg_2k A k
  refine ⟨inst, le_of_eq hlen, ?_⟩
  have hopt_r : (2 * k : ℝ) ≤ (optSize inst : ℝ) := by exact_mod_cast hopt
  by_cases h0 : (A.run inst).card = 0
  · rw [h0]
    simp only [Nat.cast_zero, mul_zero]
    have hk_pos : (0 : ℝ) < (2 * k : ℝ) := by positivity
    linarith
  · have h1 : (A.run inst).card = 1 := by omega
    rw [h1]
    simp only [Nat.cast_one, mul_one]
    linarith

/-- Disjoint-copy repetition of Theorem `theo:neg-2k` (`main.tex:113`): repeating `m` spatially
disjoint copies forces `OPT ≥ 2 * k * m` while `|ALG| ≤ m`, eliminating additive constants. -/
public theorem theorem_neg_2k_repeated (A : DetAlg) (k m : ℕ) :
    ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst ≤ k ∧
      2 * k * m ≤ optSize inst ∧
      (A.run inst).card ≤ m := by
  classical
  have hrec : ∀ n : ℕ, ∃ (inst : List HalfOpenInterval) (opt : Finset HalfOpenInterval),
      (∀ I ∈ inst, I.finish ≤ (n : ℝ)) ∧
      (∀ L ∈ distinctLengths inst, ∃ r < k, L = 1 / (6 * (12 : ℝ) ^ r)) ∧
      IsFeasibleFor inst opt ∧ opt.card = 2 * k * n ∧ (A.run inst).card ≤ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨[], ∅, fun _ h ↦ absurd h List.not_mem_nil, ?_, isFeasibleFor_empty [],
        by simp, by simp⟩
      intro L hL
      rw [mem_distinctLengths_iff] at hL
      rcases hL with ⟨_, h, _⟩
      exact absurd h List.not_mem_nil
    | succ t ih =>
      obtain ⟨inst₁, opt₁, hfin₁, hlen₁, hopt₁, hcard₁, halg₁⟩ := ih
      let R : HalfOpenInterval := ⟨(t : ℝ), (t + 1 : ℝ), by linarith⟩
      have hRlen : R.length = 1 := by rw [HalfOpenInterval.length_eq]; unfold R; ring
      have hS₁ := A.run_isFeasibleFor inst₁
      let A' : DetAlg :=
        { step := fun h S I ↦
            (A.step (inst₁ ++ h) (A.run (inst₁ ++ h)) I).filter (fun J ↦ J = I ∨ J ∈ S)
          step_subset := fun _ S I _ J hJ ↦ (Finset.mem_filter.mp hJ).2
          step_feasible := fun h _ I _ ↦
            (A.step_feasible (inst₁ ++ h) (A.run (inst₁ ++ h)) I
              (A.run_isFeasibleFor (inst₁ ++ h)).feasible).subset (Finset.filter_subset _ _) }
      have hA'_run : ∀ seq : List HalfOpenInterval, (∀ I ∈ seq, R.ProperSubsumes I) →
          A'.run seq = (A.run (inst₁ ++ seq)).filter (fun J ↦ R.ProperSubsumes J) := by
        intro seq hseq
        induction seq using List.reverseRecOn with
        | nil =>
          simp only [DetAlg.run_nil, List.append_nil]
          ext J
          simp only [Finset.notMem_empty, Finset.mem_filter, false_iff, not_and]
          intro hJ hsubR
          have hfinJ : J.finish ≤ (t : ℝ) := hfin₁ J (hS₁.mem hJ)
          have hsub' := (HalfOpenInterval.subsumes_iff R J).mp hsubR.subsumes
          have hRstart : R.start = (t : ℝ) := rfl
          linarith [J.start_lt_finish]
        | append_singleton xs I ih =>
          have hxs : ∀ J ∈ xs, R.ProperSubsumes J :=
            fun J hJ ↦ hseq J (List.mem_append_left _ hJ)
          have hI : R.ProperSubsumes I := hseq I (List.mem_append_right _ List.mem_cons_self)
          have hih := ih hxs
          have hstepL : A'.run (xs ++ [I]) = A'.step xs (A'.run xs) I := by
            rw [DetAlg.run_append, DetAlg.runFrom_cons, DetAlg.runFrom_nil]
          have hstepR : A.run (inst₁ ++ (xs ++ [I])) =
              A.step (inst₁ ++ xs) (A.run (inst₁ ++ xs)) I := by
            rw [← List.append_assoc, DetAlg.run_append, DetAlg.runFrom_cons, DetAlg.runFrom_nil]
          rw [hstepL, hstepR]
          ext J
          simp only [A', Finset.mem_filter]
          constructor
          · rintro ⟨hJT', hJeq | hJprev⟩
            · exact ⟨hJT', hJeq ▸ hI⟩
            · rw [hih, Finset.mem_filter] at hJprev
              exact ⟨hJT', hJprev.2⟩
          · rintro ⟨hJT', hJR⟩
            refine ⟨hJT', ?_⟩
            rcases A.step_subset (inst₁ ++ xs) (A.run (inst₁ ++ xs)) I
                (A.run_isFeasibleFor (inst₁ ++ xs)).feasible J hJT' with rfl | hJT
            · exact Or.inl rfl
            · right
              rw [hih, Finset.mem_filter]
              exact ⟨hJT, hJR⟩
      obtain ⟨inst₂, opt₂, Rfin, hinst₂_sub, hlen₂, hopt₂, hcard₂, _, _, _, hrun₂⟩ :=
        det_gadget_multi A' [] isFeasible_empty R (fun _ h ↦ absurd h (Finset.notMem_empty _)) k
      have hA'_card : (A'.run inst₂).card ≤ 1 := by
        have hfe := (A'.run_isFeasibleFor inst₂).feasible
        rw [DetAlg.run_eq] at hfe ⊢
        exact card_le_one_of_all_subsumes hfe hrun₂
      have hdisj_12 : ∀ I ∈ inst₁, ∀ J ∈ inst₂, ¬ I.Conflicts J := by
        intro I hI J hJ
        have hfinI : I.finish ≤ (t : ℝ) := hfin₁ I hI
        have hsubJ := (HalfOpenInterval.subsumes_iff R J).mp (hinst₂_sub J hJ).subsumes
        have hRstart : R.start = (t : ℝ) := rfl
        exact HalfOpenInterval.not_conflicts_of_finish_le_start (le_trans hfinI (hRstart ▸ hsubJ.1))
      refine ⟨inst₁ ++ inst₂, opt₁ ∪ opt₂, ?_, ?_, ?_, ?_, ?_⟩
      · intro I hI
        rw [List.mem_append] at hI
        rcases hI with h1 | h2
        · have := hfin₁ I h1; push_cast; linarith
        · have hsubI := (HalfOpenInterval.subsumes_iff R I).mp (hinst₂_sub I h2).subsumes
          have hRfin : R.finish = ((t + 1 : ℕ) : ℝ) := by push_cast; rfl
          exact le_trans hsubI.2 (le_of_eq hRfin)
      · intro L hL
        rw [mem_distinctLengths_iff] at hL
        rcases hL with ⟨I, hI, rfl⟩
        rw [List.mem_append] at hI
        rcases hI with h1 | h2
        · exact hlen₁ I.length ((mem_distinctLengths_iff _ _).mpr ⟨I, h1, rfl⟩)
        · have hL2 : I.length ∈ distinctLengths inst₂ :=
            (mem_distinctLengths_iff _ _).mpr ⟨I, h2, rfl⟩
          rw [hlen₂, Finset.mem_image] at hL2
          rcases hL2 with ⟨r, hr, hEq⟩
          exact ⟨r, Finset.mem_range.mp hr, by rw [← hEq, hRlen]⟩
      · refine IsFeasibleFor.mk ?_ ?_
        · intro X hX
          rw [Finset.mem_union] at hX
          rcases hX with h1 | h2
          · exact List.mem_append_left _ (hopt₁.mem h1)
          · exact List.mem_append_right _ (hopt₂.mem h2)
        · rw [isFeasible_iff]
          intro X hX Y hY hne
          rw [Finset.mem_union] at hX hY
          rcases hX with hX1 | hX2 <;> rcases hY with hY1 | hY2
          · exact hopt₁.feasible.not_conflicts hX1 hY1 hne
          · exact hdisj_12 X (hopt₁.mem hX1) Y (hopt₂.mem hY2)
          · exact fun hc ↦ hdisj_12 Y (hopt₁.mem hY1) X (hopt₂.mem hX2) hc.symm
          · exact hopt₂.feasible.not_conflicts hX2 hY2 hne
      · have hdisj_opt : Disjoint opt₁ opt₂ := by
          rw [Finset.disjoint_left]
          intro X hX1 hX2
          exact hdisj_12 X (hopt₁.mem hX1) X (hopt₂.mem hX2) (HalfOpenInterval.conflicts_self X)
        rw [Finset.card_union_of_disjoint hdisj_opt, hcard₁, hcard₂]
        ring
      · have hsub_union : A.run (inst₁ ++ inst₂) ⊆ A.run inst₁ ∪ A'.run inst₂ := by
          intro J hJ
          rw [Finset.mem_union, hA'_run inst₂ hinst₂_sub, Finset.mem_filter]
          rw [DetAlg.run_append] at hJ
          rcases (A.runFrom_isFeasible_and_subset inst₁ (A.run inst₁) inst₂ hS₁.feasible).2 J hJ
            with hJ1 | hJ2
          · exact Or.inl hJ1
          · exact Or.inr ⟨by rwa [DetAlg.run_append], hinst₂_sub J hJ2⟩
        have hle := le_trans (Finset.card_le_card hsub_union) (Finset.card_union_le _ _)
        omega
  obtain ⟨inst, opt, _, hlen, hopt, hcard, halg⟩ := hrec m
  refine ⟨inst, ?_, ?_, halg⟩
  · have hsub : distinctLengths inst ⊆ (Finset.range k).image (fun r ↦ 1 / (6 * (12 : ℝ) ^ r)) := by
      intro L hL
      obtain ⟨r, hr, rfl⟩ := hlen L hL
      exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩
    rw [numDistinctLengths_eq]
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
  · rw [← hcard]
    exact card_le_optSize_of_isFeasibleFor hopt

end Papers.arxiv_2303_06127

end
