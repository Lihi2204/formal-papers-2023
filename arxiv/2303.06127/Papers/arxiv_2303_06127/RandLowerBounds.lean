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
public import Papers.arxiv_2303_06127.RandDefs
import Papers.arxiv_2303_06127.DetLowerBound
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Any-Order Online Interval Selection: Randomized Adversarial Lower Bounds

Formalization of the randomized adversarial-order lower bounds in Section 3.1 of
Allan Borodin and Christodoulos Karavasilis, *Any-Order Online Interval Selection*
(`arXiv:2303.06127`, `main.tex:380-435`):

- Memoryless randomized `2k` lower bound (`main.tex:385-391`): both high-probability
  (`theorem_memRand_neg_2k_whp`) and expected competitive ratio (`theorem_memRand_neg_2k_expected`).
- General randomized `4/3` lower bound for instances with no proper inclusions
  (`main.tex:428-434`): proved for both history-dependent behavioral randomized algorithms
  (`lemma_rand_lower_bound_four_thirds`) and mixtures of deterministic algorithms
  (`lemma_rand_lower_bound_four_thirds_pmf`).
-/

public section

namespace Papers.arxiv_2303_06127

open scoped ENNReal

/-! ### Memoryless Randomized `2k` Lower Bound (`main.tex:385-391`) -/

private theorem mem_replicate_of_pos {α : Type*} {m : ℕ} (hm : 1 ≤ m) (x : α) :
    x ∈ List.replicate m x :=
  List.mem_replicate.mpr ⟨by omega, rfl⟩

private theorem replicate_ne_nil_of_pos {α : Type*} {m : ℕ} (hm : 1 ≤ m) (x : α) :
    List.replicate m x ≠ [] := by
  simp only [ne_eq, List.replicate_eq_nil_iff]
  omega

private theorem bernoulli_ineq {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    1 + (m : ℝ) * a ≤ (1 + a) ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have ha0 : 0 ≤ (n : ℝ) * a * a := by positivity
    nlinarith

private theorem exists_pow_le_of_lt_one {p η : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η) :
    ∃ m : ℕ, 1 ≤ m ∧ (1 - p) ^ m ≤ η := by
  by_cases hp_eq : p = 1
  · refine ⟨1, le_rfl, ?_⟩
    rw [hp_eq]
    simp [le_of_lt hη]
  · have hr0 : 0 < 1 - p := by
      have : p < 1 := lt_of_le_of_ne hp1 hp_eq
      linarith
    set a := p / (1 - p)
    have ha : 0 < a := div_pos hp0 hr0
    obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / (a * η)) 1)
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
      exact_mod_cast le_of_lt this
    have hma : 1 / (a * η) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    have hmul : 1 < (m : ℝ) * a * η := by
      have hpos : 0 < a * η := mul_pos ha hη
      have h1 : 1 < (m : ℝ) * (a * η) := (div_lt_iff₀ hpos).mp hma
      linarith
    have hprod : (1 - p) * (1 + a) = 1 := by
      unfold a
      field_simp [ne_of_gt hr0]
      ring
    have hpow_prod : (1 - p) ^ m * (1 + a) ^ m = 1 := by
      rw [← mul_pow, hprod, one_pow]
    have hbern : 1 + (m : ℝ) * a ≤ (1 + a) ^ m := bernoulli_ineq (le_of_lt ha) m
    have hpos_pow : 0 < (1 + a) ^ m := pow_pos (by linarith) m
    refine ⟨m, hm1, ?_⟩
    have h1 : (1 - p) ^ m * (1 + (m : ℝ) * a) ≤ 1 := by
      have h0 : 0 ≤ (1 - p) ^ m := pow_nonneg (le_of_lt hr0) m
      nlinarith
    nlinarith

/-- One adversary stage for a memoryless randomized algorithm: either `prob I S = 0` (send `1`
copy and stay in `S` with probability `1`), or `prob I S > 0` (send `m ≥ 1` copies and move to
`{I}` with probability at least `1 - η`). -/
private theorem memRand_stage_step (A : MemRandAlg) {S : Finset HalfOpenInterval}
    {I : HalfOpenInterval} (hconf : ∀ J ∈ S, J.Conflicts I) {η : ℝ} (hη : 0 < η) :
    (A.prob I S = 0 ∧ A.runFromPMF S [I] S = 1) ∨
      (0 < A.prob I S ∧ ∃ m : ℕ, 1 ≤ m ∧
        ENNReal.ofReal (1 - η) ≤ A.runFromPMF S (List.replicate m I) {I}) := by
  by_cases h0 : A.prob I S = 0
  · left
    refine ⟨h0, ?_⟩
    rw [MemRandAlg.runFromPMF_cons, A.stepPMF_eq_pure_of_prob_zero S I h0, PMF.pure_bind,
      MemRandAlg.runFromPMF_nil, PMF.pure_apply_self]
  · right
    have hpos : 0 < A.prob I S := lt_of_le_of_ne (A.prob_nonneg I S) (Ne.symm h0)
    obtain ⟨m, hm1, hpow⟩ := exists_pow_le_of_lt_one hpos (A.prob_le_one I S) hη
    refine ⟨hpos, m, hm1, ?_⟩
    have hle : 1 - η ≤ 1 - (1 - A.prob I S) ^ m := by linarith
    refine le_trans (ENNReal.ofReal_le_ofReal hle) ?_
    exact A.runFromPMF_replicate_apply_singleton hconf m

private theorem bind_apply_ge_mul {α β : Type*} (μ : PMF α) (κ : α → PMF β) (a : α) (b : β) :
    μ a * κ a b ≤ (μ.bind κ) b := by
  rw [PMF.bind_apply]
  have h : ∑ x ∈ ({a} : Finset α), μ x * κ x b ≤ ∑' x : α, μ x * κ x b :=
    sum_le_tsum {a}
  simpa using h

private theorem ofReal_sub_le_mul {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 ≤ η) :
    ENNReal.ofReal (p - η) ≤ ENNReal.ofReal p * ENNReal.ofReal (1 - η) := by
  rw [← ENNReal.ofReal_mul hp0]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

/-- One level of the memoryless randomized adversarial construction (`main.tex:389-391`), losing
at most `4 * η` probability mass while advancing to a smaller nested region `nextR` and adding
`2` disjoint optimal intervals. -/
private theorem memRand_gadget_level (A : MemRandAlg) {S : Finset HalfOpenInterval}
    (hS : IsFeasible S) (R : HalfOpenInterval) (hsub : ∀ J ∈ S, J.Subsumes R)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ (seq : List HalfOpenInterval) (O₁ O₂ nextR : HalfOpenInterval)
      (S' : Finset HalfOpenInterval),
      seq ≠ [] ∧
      (∀ I ∈ seq, I.length = R.length / 6 ∧ R.ProperSubsumes I) ∧
      O₁ ∈ seq ∧ O₂ ∈ seq ∧ O₁ ≠ O₂ ∧ ¬ O₁.Conflicts O₂ ∧
      ¬ O₁.Conflicts nextR ∧ ¬ O₂.Conflicts nextR ∧
      R.ProperSubsumes nextR ∧ nextR.length = R.length / 12 ∧
      IsFeasible S' ∧ (∀ J ∈ S', J.Subsumes nextR) ∧
      ENNReal.ofReal (1 - 4 * η) ≤ A.runFromPMF S seq S' := by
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
  have hchain_prob : ∀ {S₁ S₂ S₃ : Finset HalfOpenInterval} {l₁ l₂ : List HalfOpenInterval}
      {a b : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b →
      ENNReal.ofReal (1 - a) ≤ A.runFromPMF S₁ l₁ S₂ →
      ENNReal.ofReal (1 - b) ≤ A.runFromPMF S₂ l₂ S₃ →
      ENNReal.ofReal (1 - (a + b)) ≤ A.runFromPMF S₁ (l₁ ++ l₂) S₃ := by
    intro S₁ S₂ S₃ l₁ l₂ a b ha0 ha1 hb0 h1 h2
    rw [A.runFromPMF_append]
    refine le_trans ?_ (bind_apply_ge_mul (A.runFromPMF S₁ l₁)
      (fun T ↦ A.runFromPMF T l₂) S₂ S₃)
    have hmul := mul_le_mul' h1 h2
    refine le_trans ?_ hmul
    have hstep := ofReal_sub_le_mul (p := 1 - a) (η := b) (by linarith) (by linarith) hb0
    have heq : 1 - a - b = 1 - (a + b) := by ring
    rw [heq] at hstep
    exact hstep
  have hstep_from_P1 :
      ∃ (tail : List HalfOpenInterval) (O₁ O₂ nextR : HalfOpenInterval)
        (S' : Finset HalfOpenInterval),
        (∀ I ∈ tail, I.length = R.length / 6 ∧ R.ProperSubsumes I) ∧
        (O₁ = P 0 ∨ O₁ = P 1 ∨ O₁ ∈ tail) ∧ (O₂ = P 0 ∨ O₂ = P 1 ∨ O₂ ∈ tail) ∧
        O₁ ≠ O₂ ∧ ¬ O₁.Conflicts O₂ ∧
        ¬ O₁.Conflicts nextR ∧ ¬ O₂.Conflicts nextR ∧
        R.ProperSubsumes nextR ∧ nextR.length = R.length / 12 ∧
        IsFeasible S' ∧ (∀ J ∈ S', J.Subsumes nextR) ∧
        ENNReal.ofReal (1 - 2 * η) ≤ A.runFromPMF {P 1} tail S' := by
    have hconf12 : ∀ J ∈ ({P 1} : Finset HalfOpenInterval), J.Conflicts (P 2) := by
      intro J hJ; rw [Finset.mem_singleton.mp hJ]
      exact chainInterval_conflicts_adj R (by omega) (by omega)
    rcases memRand_stage_step A hconf12 hη0 with ⟨_, hstay⟩ | ⟨_, m₂, hm₂, hmove₂⟩
    · refine ⟨[P 2], P 0, P 2, C 1, {P 1}, ?_, Or.inl rfl, Or.inr (Or.inr (by simp)),
        chainInterval_ne_of_dist_ge_two R (by omega),
        chainInterval_disjoint_of_dist_ge_two R (by omega),
        chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
        hCsub 1 (by omega) (by omega), chainCore_length R 1, isFeasible_singleton _, ?_, ?_⟩
      · intro I hI; rw [List.mem_singleton.mp hI]
        exact ⟨hPlen 2, hPsub 2 (by omega) (by omega)⟩
      · intro J hJ; rw [Finset.mem_singleton.mp hJ]
        exact (chainCore_properSubsumed R 1).subsumes
      · rw [hstay]
        exact ENNReal.ofReal_le_one.mpr (by linarith)
    · have hconf23 : ∀ J ∈ ({P 2} : Finset HalfOpenInterval), J.Conflicts (P 3) := by
        intro J hJ; rw [Finset.mem_singleton.mp hJ]
        exact chainInterval_conflicts_adj R (by omega) (by omega)
      rcases memRand_stage_step A hconf23 hη0 with ⟨_, hstay3⟩ | ⟨_, m₃, hm₃, hmove₃⟩
      · refine ⟨List.replicate m₂ (P 2) ++ [P 3], P 1, P 3, C 2, {P 2}, ?_,
          Or.inr (Or.inl rfl), Or.inr (Or.inr (by simp)),
          chainInterval_ne_of_dist_ge_two R (by omega),
          chainInterval_disjoint_of_dist_ge_two R (by omega),
          chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
          hCsub 2 (by omega) (by omega), chainCore_length R 2, isFeasible_singleton _, ?_, ?_⟩
        · intro I hI
          rw [List.mem_append, List.mem_replicate, List.mem_singleton] at hI
          rcases hI with ⟨_, rfl⟩ | rfl
          · exact ⟨hPlen 2, hPsub 2 (by omega) (by omega)⟩
          · exact ⟨hPlen 3, hPsub 3 (by omega) (by omega)⟩
        · intro J hJ; rw [Finset.mem_singleton.mp hJ]
          exact (chainCore_properSubsumed R 2).subsumes
        · have hge := hchain_prob (le_of_lt hη0) hη1 (le_of_lt hη0) hmove₂
            (hstay3 ▸ ENNReal.ofReal_le_one.mpr (by linarith))
          simpa [two_mul] using hge
      · refine ⟨List.replicate m₂ (P 2) ++ List.replicate m₃ (P 3), P 0, P 2, C 3, {P 3}, ?_,
          Or.inl rfl, Or.inr (Or.inr (List.mem_append_left _ (mem_replicate_of_pos hm₂ _))),
          chainInterval_ne_of_dist_ge_two R (by omega),
          chainInterval_disjoint_of_dist_ge_two R (by omega),
          chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
          hCsub 3 (by omega) (by omega), chainCore_length R 3, isFeasible_singleton _, ?_, ?_⟩
        · intro I hI
          rw [List.mem_append, List.mem_replicate, List.mem_replicate] at hI
          rcases hI with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact ⟨hPlen 2, hPsub 2 (by omega) (by omega)⟩
          · exact ⟨hPlen 3, hPsub 3 (by omega) (by omega)⟩
        · intro J hJ; rw [Finset.mem_singleton.mp hJ]
          exact (chainCore_properSubsumed R 3).subsumes
        · have hge := hchain_prob (le_of_lt hη0) hη1 (le_of_lt hη0) hmove₂ hmove₃
          simpa [two_mul] using hge
  -- Helper to lift `1 - 2η` after `[l₀, l₁]` (total loss `≤ 2η`) to `1 - 4η`
  have hlift4 : ∀ {S₁ S₂ S₃ : Finset HalfOpenInterval} {l₁ l₂ : List HalfOpenInterval},
      ENNReal.ofReal (1 - 2 * η) ≤ A.runFromPMF S₁ l₁ S₂ →
      ENNReal.ofReal (1 - 2 * η) ≤ A.runFromPMF S₂ l₂ S₃ →
      ENNReal.ofReal (1 - 4 * η) ≤ A.runFromPMF S₁ (l₁ ++ l₂) S₃ := by
    intro S₁ S₂ S₃ l₁ l₂ h1 h2
    by_cases h2η : 2 * η ≤ 1
    · have hge := hchain_prob (by linarith) h2η (by linarith) h1 h2
      have heq : 1 - (2 * η + 2 * η) = 1 - 4 * η := by ring
      rw [heq] at hge
      exact hge
    · have hle0 : 1 - 4 * η ≤ 0 := by linarith
      rw [ENNReal.ofReal_eq_zero.mpr hle0]
      exact bot_le
  -- Stage 1: P 0
  rcases memRand_stage_step A (hSconf 0 (by omega) (by omega)) hη0 with
    ⟨_, hstay0⟩ | ⟨_, m₀, hm₀, hmove₀⟩
  · -- Branch 2: P 0 rejected with prob 1 (`S` unchanged)
    rcases memRand_stage_step A (hSconf 1 (by omega) (by omega)) hη0 with
      ⟨_, hstay1⟩ | ⟨_, m₁, hm₁, hmove₁⟩
    · rcases memRand_stage_step A (hSconf 2 (by omega) (by omega)) hη0 with
        ⟨_, hstay2⟩ | ⟨_, m₂, hm₂, hmove₂⟩
      · -- All of P 0, P 1, P 2 rejected with prob 1!
        refine ⟨[P 0, P 1, P 2], P 0, P 2, C 1, S, by simp, ?_, by simp, by simp,
          chainInterval_ne_of_dist_ge_two R (by omega),
          chainInterval_disjoint_of_dist_ge_two R (by omega),
          chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
          hCsub 1 (by omega) (by omega), chainCore_length R 1, hS,
          fun J hJ ↦ (hsub J hJ).trans (hCsub 1 (by omega) (by omega)).subsumes, ?_⟩
        · intro I hI; simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
          rcases hI with rfl | rfl | rfl
          · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
          · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
          · exact ⟨hPlen 2, hPsub 2 (by omega) (by omega)⟩
        · have h01 : A.runFromPMF S ([P 0] ++ [P 1]) S = 1 := by
            rw [A.runFromPMF_append]
            have hle := bind_apply_ge_mul (A.runFromPMF S [P 0]) (fun T ↦ A.runFromPMF T [P 1]) S S
            rw [hstay0, hstay1, mul_one] at hle
            exact le_antisymm (PMF.coe_le_one _ _) hle
          have h012 : A.runFromPMF S (([P 0] ++ [P 1]) ++ [P 2]) S = 1 := by
            rw [A.runFromPMF_append]
            have hle := bind_apply_ge_mul (A.runFromPMF S ([P 0] ++ [P 1]))
              (fun T ↦ A.runFromPMF T [P 2]) S S
            rw [h01, hstay2, mul_one] at hle
            exact le_antisymm (PMF.coe_le_one _ _) hle
          have hlist : ([P 0] ++ [P 1]) ++ [P 2] = [P 0, P 1, P 2] := rfl
          rw [← hlist, h012]
          exact ENNReal.ofReal_le_one.mpr (by linarith)
      · -- P 0, P 1 rejected, P 2 accepted (`{P 2}` with prob `≥ 1 - η`)
        have hconf23 : ∀ J ∈ ({P 2} : Finset HalfOpenInterval), J.Conflicts (P 3) := by
          intro J hJ; rw [Finset.mem_singleton.mp hJ]
          exact chainInterval_conflicts_adj R (by omega) (by omega)
        have h012 : ENNReal.ofReal (1 - 2 * η) ≤
            A.runFromPMF S (([P 0] ++ [P 1]) ++ List.replicate m₂ (P 2)) {P 2} := by
          have h01 : ENNReal.ofReal (1 - η) ≤ A.runFromPMF S ([P 0] ++ [P 1]) S := by
            rw [A.runFromPMF_append]
            have hle := bind_apply_ge_mul (A.runFromPMF S [P 0]) (fun T ↦ A.runFromPMF T [P 1]) S S
            rw [hstay0, hstay1, mul_one] at hle
            exact le_trans (ENNReal.ofReal_le_one.mpr (by linarith)) hle
          have hge := hchain_prob (le_of_lt hη0) hη1 (le_of_lt hη0) h01 hmove₂
          simpa [two_mul] using hge
        rcases memRand_stage_step A hconf23 hη0 with ⟨_, hstay3⟩ | ⟨_, m₃, hm₃, hmove₃⟩
        · refine ⟨(([P 0] ++ [P 1]) ++ List.replicate m₂ (P 2)) ++ [P 3], P 1, P 3, C 2, {P 2},
            by simp, ?_, by simp, by simp,
            chainInterval_ne_of_dist_ge_two R (by omega),
            chainInterval_disjoint_of_dist_ge_two R (by omega),
            chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
            hCsub 2 (by omega) (by omega), chainCore_length R 2, isFeasible_singleton _,
            fun J hJ ↦ (Finset.mem_singleton.mp hJ) ▸ (chainCore_properSubsumed R 2).subsumes,
            hlift4 h012 (hstay3 ▸ ENNReal.ofReal_le_one.mpr (by linarith))⟩
          intro I hI
          simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hI
          rcases hI with ((rfl | rfl) | ⟨_, rfl⟩) | rfl
          · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
          · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
          · exact ⟨hPlen 2, hPsub 2 (by omega) (by omega)⟩
          · exact ⟨hPlen 3, hPsub 3 (by omega) (by omega)⟩
        · refine ⟨(([P 0] ++ [P 1]) ++ List.replicate m₂ (P 2)) ++ List.replicate m₃ (P 3),
            P 0, P 2, C 3, {P 3}, by simp, ?_, by simp,
            List.mem_append_left _ (List.mem_append_right _ (mem_replicate_of_pos hm₂ _)),
            chainInterval_ne_of_dist_ge_two R (by omega),
            chainInterval_disjoint_of_dist_ge_two R (by omega),
            chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
            hCsub 3 (by omega) (by omega), chainCore_length R 3, isFeasible_singleton _,
            fun J hJ ↦ (Finset.mem_singleton.mp hJ) ▸ (chainCore_properSubsumed R 3).subsumes,
            hlift4 h012 (le_trans (ENNReal.ofReal_le_ofReal (by linarith)) hmove₃)⟩
          intro I hI
          simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hI
          rcases hI with ((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩
          · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
          · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
          · exact ⟨hPlen 2, hPsub 2 (by omega) (by omega)⟩
          · exact ⟨hPlen 3, hPsub 3 (by omega) (by omega)⟩
    · -- P 0 rejected, P 1 accepted (`{P 1}` with prob `≥ 1 - η`), continue with `hstep_from_P1`
      obtain ⟨tail, O₁, O₂, nextR, S', htl, hO₁, hO₂, hne, hdisj, h1, h2, hRsub, hRlen, hS'fe,
        hS'sub, htail_prob⟩ := hstep_from_P1
      have h01 : ENNReal.ofReal (1 - 2 * η) ≤
          A.runFromPMF S ([P 0] ++ List.replicate m₁ (P 1)) {P 1} := by
        have hge := hchain_prob (le_of_lt hη0) hη1 (le_of_lt hη0)
          (hstay0 ▸ ENNReal.ofReal_le_one.mpr (by linarith)) hmove₁
        simpa [two_mul] using hge
      refine ⟨([P 0] ++ List.replicate m₁ (P 1)) ++ tail, O₁, O₂, nextR, S', by simp, ?_, ?_, ?_,
        hne, hdisj, h1, h2, hRsub, hRlen, hS'fe, hS'sub, hlift4 h01 htail_prob⟩
      · intro I hI
        simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hI
        rcases hI with (rfl | ⟨_, rfl⟩) | hpost
        · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
        · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
        · exact htl I hpost
      · rcases hO₁ with rfl | rfl | hm
        · simp
        · exact List.mem_append_left _ (List.mem_append_right _ (mem_replicate_of_pos hm₁ _))
        · exact List.mem_append_right _ hm
      · rcases hO₂ with rfl | rfl | hm
        · simp
        · exact List.mem_append_left _ (List.mem_append_right _ (mem_replicate_of_pos hm₁ _))
        · exact List.mem_append_right _ hm
  · -- Branch 1: P 0 accepted (`{P 0}` with prob `≥ 1 - η`)
    have hconf01 : ∀ J ∈ ({P 0} : Finset HalfOpenInterval), J.Conflicts (P 1) := by
      intro J hJ; rw [Finset.mem_singleton.mp hJ]
      exact chainInterval_conflicts_adj R (by omega) (by omega)
    rcases memRand_stage_step A hconf01 hη0 with ⟨_, hstay1⟩ | ⟨_, m₁, hm₁, hmove₁⟩
    · -- Subcase 1b: P 1 rejected from `{P 0}`, grow left with `P (-1)` and `P (-2)`
      have h01 : ENNReal.ofReal (1 - 2 * η) ≤
          A.runFromPMF S (List.replicate m₀ (P 0) ++ [P 1]) {P 0} := by
        have hge := hchain_prob (le_of_lt hη0) hη1 (le_of_lt hη0) hmove₀
          (hstay1 ▸ ENNReal.ofReal_le_one.mpr (by linarith))
        simpa [two_mul] using hge
      have hconf0m1 : ∀ J ∈ ({P 0} : Finset HalfOpenInterval), J.Conflicts (P (-1)) := by
        intro J hJ; rw [Finset.mem_singleton.mp hJ]
        exact chainInterval_conflicts_adj R (by omega) (by omega)
      rcases memRand_stage_step A hconf0m1 hη0 with ⟨_, hstaym1⟩ | ⟨_, mm1, hmm1, hmovem1⟩
      · refine ⟨(List.replicate m₀ (P 0) ++ [P 1]) ++ [P (-1)], P (-1), P 1, C 0, {P 0},
          by simp, ?_, by simp, by simp,
          chainInterval_ne_of_dist_ge_two R (by omega),
          chainInterval_disjoint_of_dist_ge_two R (by omega),
          chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
          hCsub 0 (by omega) (by omega), chainCore_length R 0, isFeasible_singleton _,
          fun J hJ ↦ (Finset.mem_singleton.mp hJ) ▸ (chainCore_properSubsumed R 0).subsumes,
          hlift4 h01 (hstaym1 ▸ ENNReal.ofReal_le_one.mpr (by linarith))⟩
        intro I hI
        simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hI
        rcases hI with (⟨_, rfl⟩ | rfl) | rfl
        · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
        · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
        · exact ⟨hPlen (-1), hPsub (-1) (by omega) (by omega)⟩
      · have hconfm1m2 : ∀ J ∈ ({P (-1)} : Finset HalfOpenInterval), J.Conflicts (P (-2)) := by
          intro J hJ; rw [Finset.mem_singleton.mp hJ]
          exact chainInterval_conflicts_adj R (by omega) (by omega)
        rcases memRand_stage_step A hconfm1m2 hη0 with ⟨_, hstaym2⟩ | ⟨_, mm2, hmm2, hmovem2⟩
        · have htail : ENNReal.ofReal (1 - 2 * η) ≤
              A.runFromPMF {P 0} (List.replicate mm1 (P (-1)) ++ [P (-2)]) {P (-1)} := by
            have hge := hchain_prob (le_of_lt hη0) hη1 (le_of_lt hη0) hmovem1
              (hstaym2 ▸ ENNReal.ofReal_le_one.mpr (by linarith))
            simpa [two_mul] using hge
          refine ⟨(List.replicate m₀ (P 0) ++ [P 1]) ++ (List.replicate mm1 (P (-1)) ++ [P (-2)]),
            P (-2), P 0, C (-1), {P (-1)}, by simp, ?_, by simp,
            List.mem_append_left _ (List.mem_append_left _ (mem_replicate_of_pos hm₀ _)),
            chainInterval_ne_of_dist_ge_two R (by omega),
            chainInterval_disjoint_of_dist_ge_two R (by omega),
            chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
            hCsub (-1) (by omega) (by omega), chainCore_length R (-1), isFeasible_singleton _,
            fun J hJ ↦ (Finset.mem_singleton.mp hJ) ▸ (chainCore_properSubsumed R (-1)).subsumes,
            hlift4 h01 htail⟩
          intro I hI
          simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hI
          rcases hI with (⟨_, rfl⟩ | rfl) | (⟨_, rfl⟩ | rfl)
          · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
          · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
          · exact ⟨hPlen (-1), hPsub (-1) (by omega) (by omega)⟩
          · exact ⟨hPlen (-2), hPsub (-2) (by omega) (by omega)⟩
        · have htail : ENNReal.ofReal (1 - 2 * η) ≤
              A.runFromPMF {P 0} (List.replicate mm1 (P (-1)) ++ List.replicate mm2 (P (-2)))
                {P (-2)} := by
            have hge := hchain_prob (le_of_lt hη0) hη1 (le_of_lt hη0) hmovem1 hmovem2
            simpa [two_mul] using hge
          refine ⟨(List.replicate m₀ (P 0) ++ [P 1]) ++
              (List.replicate mm1 (P (-1)) ++ List.replicate mm2 (P (-2))),
            P (-1), P 1, C (-2), {P (-2)}, by simp, ?_,
            List.mem_append_right _ (List.mem_append_left _ (mem_replicate_of_pos hmm1 _)),
            by simp,
            chainInterval_ne_of_dist_ge_two R (by omega),
            chainInterval_disjoint_of_dist_ge_two R (by omega),
            chainCore_disjoint_other R (by omega), chainCore_disjoint_other R (by omega),
            hCsub (-2) (by omega) (by omega), chainCore_length R (-2), isFeasible_singleton _,
            fun J hJ ↦ (Finset.mem_singleton.mp hJ) ▸ (chainCore_properSubsumed R (-2)).subsumes,
            hlift4 h01 htail⟩
          intro I hI
          simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hI
          rcases hI with (⟨_, rfl⟩ | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)
          · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
          · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
          · exact ⟨hPlen (-1), hPsub (-1) (by omega) (by omega)⟩
          · exact ⟨hPlen (-2), hPsub (-2) (by omega) (by omega)⟩
    · -- Subcase 1a: P 1 replaces P 0 (`{P 1}` with prob `≥ 1 - 2η`), continue with `hstep_from_P1`
      obtain ⟨tail, O₁, O₂, nextR, S', htl, hO₁, hO₂, hne, hdisj, h1, h2, hRsub, hRlen, hS'fe,
        hS'sub, htail_prob⟩ := hstep_from_P1
      have h01 : ENNReal.ofReal (1 - 2 * η) ≤
          A.runFromPMF S (List.replicate m₀ (P 0) ++ List.replicate m₁ (P 1)) {P 1} := by
        have hge := hchain_prob (le_of_lt hη0) hη1 (le_of_lt hη0) hmove₀ hmove₁
        simpa [two_mul] using hge
      refine ⟨(List.replicate m₀ (P 0) ++ List.replicate m₁ (P 1)) ++ tail, O₁, O₂, nextR, S',
        by
          intro hnil
          simp only [List.append_eq_nil_iff] at hnil
          exact replicate_ne_nil_of_pos hm₀ _ hnil.1.1,
        ?_, ?_, ?_, hne, hdisj, h1, h2, hRsub, hRlen, hS'fe, hS'sub, hlift4 h01 htail_prob⟩
      · intro I hI
        simp only [List.mem_append, List.mem_replicate] at hI
        rcases hI with (⟨_, rfl⟩ | ⟨_, rfl⟩) | hpost
        · exact ⟨hPlen 0, hPsub 0 (by omega) (by omega)⟩
        · exact ⟨hPlen 1, hPsub 1 (by omega) (by omega)⟩
        · exact htl I hpost
      · rcases hO₁ with rfl | rfl | hm
        · exact List.mem_append_left _ (List.mem_append_left _ (mem_replicate_of_pos hm₀ _))
        · exact List.mem_append_left _ (List.mem_append_right _ (mem_replicate_of_pos hm₁ _))
        · exact List.mem_append_right _ hm
      · rcases hO₂ with rfl | rfl | hm
        · exact List.mem_append_left _ (List.mem_append_left _ (mem_replicate_of_pos hm₀ _))
        · exact List.mem_append_left _ (List.mem_append_right _ (mem_replicate_of_pos hm₁ _))
        · exact List.mem_append_right _ hm

/-- Multi-level memoryless randomized adversarial construction achieving target single-interval
state with probability at least `1 - 4 * k * η`. -/
private theorem memRand_gadget_multi (A : MemRandAlg) {η : ℝ} (hη0 : 0 < η) (hη1 : 4 * η ≤ 1)
    (k : ℕ) :
    ∃ (inst : List HalfOpenInterval) (opt : Finset HalfOpenInterval) (Rfin : HalfOpenInterval)
      (Sfin : Finset HalfOpenInterval),
      distinctLengths inst = (Finset.range k).image (fun r ↦ (1 : ℝ) / (6 * 12 ^ r)) ∧
      IsFeasibleFor inst opt ∧ opt.card = 2 * k ∧
      (∀ O ∈ opt, ¬ O.Conflicts Rfin) ∧
      Rfin.length = (1 : ℝ) / 12 ^ k ∧
      IsFeasible Sfin ∧ (∀ J ∈ Sfin, J.Subsumes Rfin) ∧
      ENNReal.ofReal (1 - (4 * k : ℝ) * η) ≤ A.runPMF inst Sfin := by
  classical
  let R₀ : HalfOpenInterval := ⟨0, 1, by norm_num⟩
  have hR₀len : R₀.length = 1 := by rw [HalfOpenInterval.length_eq]; norm_num [R₀]
  induction k with
  | zero =>
    refine ⟨[], ∅, R₀, ∅, ?_, isFeasibleFor_empty [], by simp,
      fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [hR₀len], isFeasible_empty,
      fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
    · ext L; simp [mem_distinctLengths_iff]
    · simp [MemRandAlg.runPMF_eq]
  | succ m ih =>
    obtain ⟨inst₁, opt₁, R₁, S₁, hlen₁, hopt₁, hcard₁, hdisj₁, hR₁len, hS₁fe, hS₁sub, hprob₁⟩ := ih
    obtain ⟨seq, O₁, O₂, R₂, S₂, hseq_ne, hseq_prop, hO₁, hO₂, hne12, hdisj12, hO₁R₂, hO₂R₂,
      hR₂sub, hR₂len, hS₂fe, hS₂sub, hprob₂⟩ :=
      memRand_gadget_level A hS₁fe R₁ hS₁sub hη0 (by linarith)
    let inst := inst₁ ++ seq
    let opt := insert O₁ (insert O₂ opt₁)
    have hO₁_not : O₁ ∉ opt₁ := fun hmem ↦
      hdisj₁ O₁ hmem ((hseq_prop O₁ hO₁).2.conflicts).symm
    have hO₂_not : O₂ ∉ opt₁ := fun hmem ↦
      hdisj₁ O₂ hmem ((hseq_prop O₂ hO₂).2.conflicts).symm
    have hdisj_old : ∀ O ∈ opt₁, ∀ I ∈ seq, ¬ O.Conflicts I := by
      intro O hO I hI hc
      have hsubI := (HalfOpenInterval.subsumes_iff R₁ I).mp (hseq_prop I hI).2.subsumes
      rw [HalfOpenInterval.conflicts_iff] at hc
      exact hdisj₁ O hO ((HalfOpenInterval.conflicts_iff O R₁).mpr
        ⟨lt_of_lt_of_le hc.1 hsubI.2, lt_of_le_of_lt hsubI.1 hc.2⟩)
    refine ⟨inst, opt, R₂, S₂, ?_, ?_, ?_, ?_, ?_, hS₂fe, hS₂sub, ?_⟩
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
        · obtain ⟨I₀, _, hseq_eq⟩ := List.exists_cons_of_ne_nil hseq_ne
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
    · rw [A.runPMF_append]
      refine le_trans ?_ (bind_apply_ge_mul (A.runPMF inst₁) (fun T ↦ A.runFromPMF T seq) S₁ S₂)
      by_cases hpos : 0 ≤ 1 - (4 * (m : ℝ)) * η
      · refine le_trans ?_ (mul_le_mul' hprob₁ hprob₂)
        have h4m : 0 ≤ (4 * (m : ℝ)) * η := by positivity
        have hstep := ofReal_sub_le_mul (p := 1 - (4 * (m : ℝ)) * η) (η := 4 * η) hpos
          (by linarith) (by linarith)
        have heq : 1 - (4 * (m : ℝ)) * η - 4 * η = 1 - (4 * ((m + 1 : ℕ) : ℝ)) * η := by
          push_cast; ring
        rw [heq] at hstep
        exact hstep
      · have hle0 : 1 - (4 * ((m + 1 : ℕ) : ℝ)) * η ≤ 0 := by push_cast; linarith
        rw [ENNReal.ofReal_eq_zero.mpr hle0]
        exact bot_le

/-- High-probability `2k` lower bound for memoryless randomized algorithms (`main.tex:385-391`):
for every `k ≥ 1`, every memoryless randomized algorithm `A`, and every `p < 1`, there exists an
instance with `k` distinct lengths such that `OPT ≥ 2k` and `Pr[|ALG| ≤ 1] ≥ p` (so competitive
ratio is at least `2k` with probability at least `p`). -/
public theorem theorem_memRand_neg_2k_whp (A : MemRandAlg) {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : p < 1) :
    ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = k ∧
      2 * k ≤ optSize inst ∧
      ENNReal.ofReal p ≤ (A.runPMF inst).toOuterMeasure {S | S.card ≤ 1} := by
  let δ := min (1 - p) 1
  have hδ0 : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδp : δ ≤ 1 - p := min_le_left _ _
  let η := δ / (4 * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hη0 : 0 < η := div_pos hδ0 (by positivity)
  have hη1 : 4 * η ≤ 1 := by
    unfold η
    have h1 : 4 * (δ / (4 * (k : ℝ))) = δ / (k : ℝ) := by field_simp
    rw [h1, div_le_one hk_pos]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨inst, opt, Rfin, Sfin, hlen, hopt, hcard, _, _, hSfe, hSsub, hprob⟩ :=
    memRand_gadget_multi A hη0 hη1 k
  have h4kη : (4 * (k : ℝ)) * η = δ := by unfold η; field_simp
  rw [h4kη] at hprob
  refine ⟨inst, ?_, ?_, ?_⟩
  · rw [numDistinctLengths_eq, hlen, card_image_inv_pow]
  · rw [← hcard]
    exact card_le_optSize_of_isFeasibleFor hopt
  · have hScard : Sfin.card ≤ 1 := card_le_one_of_all_subsumes hSfe hSsub
    have hmono : A.runPMF inst Sfin ≤ (A.runPMF inst).toOuterMeasure {S | S.card ≤ 1} := by
      rw [← PMF.toOuterMeasure_apply_singleton]
      exact (A.runPMF inst).toOuterMeasure.mono (Set.singleton_subset_iff.mpr hScard)
    exact le_trans (ENNReal.ofReal_le_ofReal (by linarith)) (le_trans hprob hmono)

/-- Expected-value `2k` lower bound for memoryless randomized algorithms (`main.tex:385-391`):
no memoryless randomized algorithm achieves expected competitive ratio strictly better than `2k`
on instances with `k ≥ 1` distinct lengths. -/
public theorem theorem_memRand_neg_2k_expected (A : MemRandAlg) {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c < (2 * k : ℝ)) :
    ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = k ∧
      c * A.expectedSize inst < (optSize inst : ℝ) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  by_cases hc0 : c ≤ 0
  · obtain ⟨inst, hlen, hopt, _⟩ := theorem_memRand_neg_2k_whp A hk (p := 1 / 2) (by norm_num)
    refine ⟨inst, hlen, ?_⟩
    have hexp0 : 0 ≤ A.expectedSize inst := by
      rw [MemRandAlg.expectedSize_eq]
      exact expectedCard_nonneg _
    have hopt_pos : (0 : ℝ) < (optSize inst : ℝ) := by
      have : 0 < optSize inst := by omega
      exact Nat.cast_pos.mpr this
    have hmul : c * A.expectedSize inst ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 hexp0
    linarith
  · push Not at hc0
    let δ := min ((1 / c - 1 / (2 * (k : ℝ))) / 2) (1 / 2)
    have hgap : 0 < 1 / c - 1 / (2 * (k : ℝ)) := by
      have h1 : 1 / (2 * (k : ℝ)) < 1 / c := one_div_lt_one_div_of_lt hc0 hc
      linarith
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
    let η := δ / (4 * (k : ℝ))
    have hη0 : 0 < η := div_pos hδ0 (by positivity)
    have hη1 : 4 * η ≤ 1 := by
      unfold η
      have h1 : 4 * (δ / (4 * (k : ℝ))) = δ / (k : ℝ) := by field_simp
      rw [h1, div_le_one hk_pos]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    obtain ⟨inst, opt, Rfin, Sfin, hlen, hopt, hcard, _, _, hSfe, hSsub, hprob⟩ :=
      memRand_gadget_multi A hη0 hη1 k
    have h4kη : (4 * (k : ℝ)) * η = δ := by unfold η; field_simp
    rw [h4kη] at hprob
    have hopt_ge : 2 * k ≤ optSize inst := hcard ▸ card_le_optSize_of_isFeasibleFor hopt
    have hopt_pos : (0 : ℝ) < (optSize inst : ℝ) := by
      have : 0 < optSize inst := by omega
      exact Nat.cast_pos.mpr this
    have hScard : Sfin.card ≤ 1 := card_le_one_of_all_subsumes hSfe hSsub
    let U : Finset (Finset HalfOpenInterval) := insert Sfin inst.toFinset.powerset
    have hsupp : ∀ S ∈ (A.runPMF inst).support, S ∈ U := by
      intro S hS
      rw [Finset.mem_insert]
      right
      rw [Finset.mem_powerset]
      intro I hI
      exact List.mem_toFinset.mpr ((A.runPMF_support_isFeasibleFor inst S hS).mem hI)
    have hexp_sum : A.expectedSize inst = ∑ S ∈ U, ((A.runPMF inst) S).toReal * (S.card : ℝ) := by
      rw [MemRandAlg.expectedSize_eq]
      exact expectedCard_eq_sum_of_support_subset hsupp
    have hsum1 : ∑ S ∈ U, ((A.runPMF inst) S).toReal = 1 :=
      sum_toReal_eq_one_of_support_subset hsupp
    have hprob_real : 1 - δ ≤ ((A.runPMF inst) Sfin).toReal := by
      have hne : (A.runPMF inst) Sfin ≠ ⊤ := PMF.apply_ne_top _ Sfin
      have h1 := ENNReal.toReal_mono hne hprob
      rw [ENNReal.toReal_ofReal (by linarith)] at h1
      exact h1
    have hSfinU : Sfin ∈ U := Finset.mem_insert_self _ _
    have hrest_le : ∑ S ∈ U.erase Sfin, ((A.runPMF inst) S).toReal * (S.card : ℝ) ≤
        ∑ S ∈ U.erase Sfin, ((A.runPMF inst) S).toReal * (optSize inst : ℝ) := by
      apply Finset.sum_le_sum
      intro S hS
      by_cases hzero : (A.runPMF inst) S = 0
      · simp [hzero]
      · have hSmem : S ∈ (A.runPMF inst).support := (PMF.mem_support_iff _ S).mpr hzero
        have hle : S.card ≤ optSize inst :=
          card_le_optSize_of_isFeasibleFor (A.runPMF_support_isFeasibleFor inst S hSmem)
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) ENNReal.toReal_nonneg
    have hsplit_sum : A.expectedSize inst =
        ((A.runPMF inst) Sfin).toReal * (Sfin.card : ℝ) +
        ∑ S ∈ U.erase Sfin, ((A.runPMF inst) S).toReal * (S.card : ℝ) := by
      rw [hexp_sum, ← Finset.add_sum_erase U _ hSfinU]
    have hrest_prob : ∑ S ∈ U.erase Sfin, ((A.runPMF inst) S).toReal =
        1 - ((A.runPMF inst) Sfin).toReal := by
      have hadd := Finset.add_sum_erase U (fun S ↦ ((A.runPMF inst) S).toReal) hSfinU
      linarith
    have hexp_bound : A.expectedSize inst ≤ 1 + δ * (optSize inst : ℝ) := by
      have h1 : ((A.runPMF inst) Sfin).toReal * (Sfin.card : ℝ) ≤ 1 := by
        have hp1 : ((A.runPMF inst) Sfin).toReal ≤ 1 :=
          Cslib.Probability.PMF.toReal_apply_le_one (A.runPMF inst) Sfin
        have hc1 : (Sfin.card : ℝ) ≤ 1 := by exact_mod_cast hScard
        nlinarith [ENNReal.toReal_nonneg (a := (A.runPMF inst) Sfin)]
      have h2 : ∑ S ∈ U.erase Sfin, ((A.runPMF inst) S).toReal * (optSize inst : ℝ) =
          (1 - ((A.runPMF inst) Sfin).toReal) * (optSize inst : ℝ) := by
        rw [← Finset.sum_mul, hrest_prob]
      have h3 : (1 - ((A.runPMF inst) Sfin).toReal) * (optSize inst : ℝ) ≤ δ * (optSize inst : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hopt_pos)
      linarith
    refine ⟨inst, ?_, ?_⟩
    · rw [numDistinctLengths_eq, hlen, card_image_inv_pow]
    · have hopt_2k : (2 * k : ℝ) ≤ (optSize inst : ℝ) := by exact_mod_cast hopt_ge
      have hinv : 1 ≤ (optSize inst : ℝ) / (2 * (k : ℝ)) :=
        (one_le_div (by positivity)).mpr hopt_2k
      have hδ_lt : δ < 1 / c - 1 / (2 * (k : ℝ)) :=
        lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hc_bound : c * (1 / (2 * (k : ℝ)) + δ) < 1 := by
        have h1 : 1 / (2 * (k : ℝ)) + δ < 1 / c := by linarith
        have h2 := mul_lt_mul_of_pos_left h1 hc0
        rwa [mul_one_div_cancel (ne_of_gt hc0)] at h2
      have hexp_ratio : A.expectedSize inst ≤ (1 / (2 * (k : ℝ)) + δ) * (optSize inst : ℝ) := by
        have h1 : (1 / (2 * (k : ℝ))) * (optSize inst : ℝ) =
            (optSize inst : ℝ) / (2 * (k : ℝ)) := by
          ring
        linarith
      have hfinal : c * A.expectedSize inst ≤
          (c * (1 / (2 * (k : ℝ)) + δ)) * (optSize inst : ℝ) := by
        nlinarith
      nlinarith

/-! ### Randomized `4/3` Lower Bound for Proper-Interval Instances (`main.tex:428-434`) -/

private def ftI1 : HalfOpenInterval := ⟨0, 2, by norm_num⟩
private def ftI2 : HalfOpenInterval := ⟨1, 3, by norm_num⟩
private def ftI3a : HalfOpenInterval := ⟨2, 4, by norm_num⟩
private def ftI3b : HalfOpenInterval := ⟨-1, 1, by norm_num⟩

private def ftS1 : List HalfOpenInterval := [ftI1, ftI2, ftI3a]
private def ftS2 : List HalfOpenInterval := [ftI1, ftI2, ftI3b]

private theorem ft_lengths :
    numDistinctLengths ftS1 = 1 ∧ numDistinctLengths ftS2 = 1 := by
  classical
  have h1 : distinctLengths ftS1 = {(2 : ℝ)} := by
    ext L
    simp only [mem_distinctLengths_iff, ftS1, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_singleton]
    constructor
    · rintro ⟨I, rfl | rfl | rfl, rfl⟩ <;>
        (rw [HalfOpenInterval.length_eq]; simp only [ftI1, ftI2, ftI3a]; norm_num)
    · rintro rfl
      exact ⟨ftI1, Or.inl rfl, by rw [HalfOpenInterval.length_eq]; simp only [ftI1]; norm_num⟩
  have h2 : distinctLengths ftS2 = {(2 : ℝ)} := by
    ext L
    simp only [mem_distinctLengths_iff, ftS2, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_singleton]
    constructor
    · rintro ⟨I, rfl | rfl | rfl, rfl⟩ <;>
        (rw [HalfOpenInterval.length_eq]; simp only [ftI1, ftI2, ftI3b]; norm_num)
    · rintro rfl
      exact ⟨ftI1, Or.inl rfl, by rw [HalfOpenInterval.length_eq]; simp only [ftI1]; norm_num⟩
  rw [numDistinctLengths_eq, numDistinctLengths_eq, h1, h2]
  simp

private theorem ft_opts : optSize ftS1 = 2 ∧ optSize ftS2 = 2 := by
  classical
  have h12 : ftI1.Conflicts ftI2 :=
    (HalfOpenInterval.conflicts_iff _ _).mpr (by simp only [ftI1, ftI2]; norm_num)
  have h23a : ftI2.Conflicts ftI3a :=
    (HalfOpenInterval.conflicts_iff _ _).mpr (by simp only [ftI2, ftI3a]; norm_num)
  have h13b : ftI1.Conflicts ftI3b :=
    (HalfOpenInterval.conflicts_iff _ _).mpr (by simp only [ftI1, ftI3b]; norm_num)
  have hne13a : ftI1 ≠ ftI3a := fun h ↦ by
    have := congrArg HalfOpenInterval.start h; simp only [ftI1, ftI3a] at this; norm_num at this
  have hne23b : ftI2 ≠ ftI3b := fun h ↦ by
    have := congrArg HalfOpenInterval.start h; simp only [ftI2, ftI3b] at this; norm_num at this
  have hne12 : ftI1 ≠ ftI2 := fun h ↦ by
    have := congrArg HalfOpenInterval.start h; simp only [ftI1, ftI2] at this; norm_num at this
  have hne23a : ftI2 ≠ ftI3a := fun h ↦ by
    have := congrArg HalfOpenInterval.start h; simp only [ftI2, ftI3a] at this; norm_num at this
  have hne13b : ftI1 ≠ ftI3b := fun h ↦ by
    have := congrArg HalfOpenInterval.start h; simp only [ftI1, ftI3b] at this; norm_num at this
  constructor
  · apply le_antisymm
    · obtain ⟨S, hS, hcard⟩ := exists_opt_isFeasibleFor ftS1
      rw [← hcard]
      by_cases h2 : ftI2 ∈ S
      · have hsub : S ⊆ {ftI2} := by
          intro X hX
          rw [Finset.mem_singleton]
          have hm := hS.mem hX
          simp only [ftS1, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact absurd h12 (hS.feasible.not_conflicts hX h2 hne12)
          · rfl
          · exact absurd h23a.symm (hS.feasible.not_conflicts hX h2 (Ne.symm hne23a))
        exact le_trans (Finset.card_le_card hsub) (by simp)
      · have hsub : S ⊆ {ftI1, ftI3a} := by
          intro X hX
          have hm := hS.mem hX
          simp only [ftS1, List.mem_cons, List.not_mem_nil, or_false] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hm with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hX h2
          · exact Or.inr rfl
        exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_pair hne13a])
    · have hfe : IsFeasibleFor ftS1 {ftI1, ftI3a} := by
        refine IsFeasibleFor.mk ?_ ?_
        · intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          simp only [ftS1, List.mem_cons, List.not_mem_nil, or_false]
          rcases hX with rfl | rfl <;> tauto
        · rw [isFeasible_iff]
          intro X hX Y hY hne
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
          rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
          · exact absurd rfl hne
          · exact HalfOpenInterval.not_conflicts_of_finish_le_start
              (by simp only [ftI1, ftI3a]; norm_num)
          · exact fun hc ↦ HalfOpenInterval.not_conflicts_of_finish_le_start
              (by simp only [ftI1, ftI3a]; norm_num) hc.symm
          · exact absurd rfl hne
      have hcard := card_le_optSize_of_isFeasibleFor hfe
      rwa [Finset.card_pair hne13a] at hcard
  · apply le_antisymm
    · obtain ⟨S, hS, hcard⟩ := exists_opt_isFeasibleFor ftS2
      rw [← hcard]
      by_cases h1 : ftI1 ∈ S
      · have hsub : S ⊆ {ftI1} := by
          intro X hX
          rw [Finset.mem_singleton]
          have hm := hS.mem hX
          simp only [ftS2, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · rfl
          · exact absurd h12.symm (hS.feasible.not_conflicts hX h1 (Ne.symm hne12))
          · exact absurd h13b.symm (hS.feasible.not_conflicts hX h1 (Ne.symm hne13b))
        exact le_trans (Finset.card_le_card hsub) (by simp)
      · have hsub : S ⊆ {ftI2, ftI3b} := by
          intro X hX
          have hm := hS.mem hX
          simp only [ftS2, List.mem_cons, List.not_mem_nil, or_false] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hm with rfl | rfl | rfl
          · exact absurd hX h1
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_pair hne23b])
    · have hfe : IsFeasibleFor ftS2 {ftI2, ftI3b} := by
        refine IsFeasibleFor.mk ?_ ?_
        · intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          simp only [ftS2, List.mem_cons, List.not_mem_nil, or_false]
          rcases hX with rfl | rfl <;> tauto
        · rw [isFeasible_iff]
          intro X hX Y hY hne
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
          rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
          · exact absurd rfl hne
          · exact fun hc ↦ HalfOpenInterval.not_conflicts_of_finish_le_start
              (by simp only [ftI3b, ftI2]; norm_num) hc.symm
          · exact HalfOpenInterval.not_conflicts_of_finish_le_start
              (by simp only [ftI3b, ftI2]; norm_num)
          · exact absurd rfl hne
      have hcard := card_le_optSize_of_isFeasibleFor hfe
      rwa [Finset.card_pair hne23b] at hcard

private theorem ft_state_sum_le_three {S S₁ S₂ : Finset HalfOpenInterval}
    (hS : IsFeasibleFor [ftI1, ftI2] S)
    (h1 : (∀ J ∈ S₁, J = ftI3a ∨ J ∈ S) ∧ IsFeasible S₁)
    (h2 : (∀ J ∈ S₂, J = ftI3b ∨ J ∈ S) ∧ IsFeasible S₂) :
    S₁.card + S₂.card ≤ 3 := by
  classical
  have h12 : ftI1.Conflicts ftI2 :=
    (HalfOpenInterval.conflicts_iff _ _).mpr (by simp only [ftI1, ftI2]; norm_num)
  have h23a : ftI2.Conflicts ftI3a :=
    (HalfOpenInterval.conflicts_iff _ _).mpr (by simp only [ftI2, ftI3a]; norm_num)
  have h13b : ftI1.Conflicts ftI3b :=
    (HalfOpenInterval.conflicts_iff _ _).mpr (by simp only [ftI1, ftI3b]; norm_num)
  have hne12 : ftI1 ≠ ftI2 := fun h ↦ by
    have := congrArg HalfOpenInterval.start h; simp only [ftI1, ftI2] at this; norm_num at this
  have hne23a : ftI2 ≠ ftI3a := fun h ↦ by
    have := congrArg HalfOpenInterval.start h; simp only [ftI2, ftI3a] at this; norm_num at this
  have hne13b : ftI1 ≠ ftI3b := fun h ↦ by
    have := congrArg HalfOpenInterval.start h; simp only [ftI1, ftI3b] at this; norm_num at this
  have hS_cases : S = ∅ ∨ S = {ftI1} ∨ S = {ftI2} := by
    by_cases hm1 : ftI1 ∈ S
    · right; left
      ext J; rw [Finset.mem_singleton]
      constructor
      · intro hJ
        have hm := hS.mem hJ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · rfl
        · exact absurd h12.symm (hS.feasible.not_conflicts hJ hm1 (Ne.symm hne12))
      · rintro rfl; exact hm1
    · by_cases hm2 : ftI2 ∈ S
      · right; right
        ext J; rw [Finset.mem_singleton]
        constructor
        · intro hJ
          have hm := hS.mem hJ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact absurd hJ hm1
          · rfl
        · rintro rfl; exact hm2
      · left
        ext J; simp only [Finset.notMem_empty, iff_false]
        intro hJ
        have hm := hS.mem hJ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact hm1 hJ
        · exact hm2 hJ
  rcases hS_cases with rfl | rfl | rfl
  · have hc1 : S₁.card ≤ 1 := by
      have hsub : S₁ ⊆ {ftI3a} := fun J hJ ↦ by
        rcases h1.1 J hJ with rfl | hE
        · exact Finset.mem_singleton_self _
        · exact absurd hE (Finset.notMem_empty _)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hc2 : S₂.card ≤ 1 := by
      have hsub : S₂ ⊆ {ftI3b} := fun J hJ ↦ by
        rcases h2.1 J hJ with rfl | hE
        · exact Finset.mem_singleton_self _
        · exact absurd hE (Finset.notMem_empty _)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    omega
  · have hc1 : S₁.card ≤ 2 := by
      have hsub : S₁ ⊆ {ftI3a, ftI1} := fun J hJ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h1.1 J hJ with rfl | hJ1
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_singleton.mp hJ1)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    have hc2 : S₂.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro X hX Y hY
      by_contra hne
      rcases h2.1 X hX with rfl | hX1 <;> rcases h2.1 Y hY with rfl | hY1
      · exact hne rfl
      · rw [Finset.mem_singleton.mp hY1] at hY hne
        exact h2.2.not_conflicts hX hY hne h13b.symm
      · rw [Finset.mem_singleton.mp hX1] at hX hne
        exact h2.2.not_conflicts hX hY hne h13b
      · exact hne ((Finset.mem_singleton.mp hX1).trans (Finset.mem_singleton.mp hY1).symm)
    omega
  · have hc1 : S₁.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro X hX Y hY
      by_contra hne
      rcases h1.1 X hX with rfl | hX2 <;> rcases h1.1 Y hY with rfl | hY2
      · exact hne rfl
      · rw [Finset.mem_singleton.mp hY2] at hY hne
        exact h1.2.not_conflicts hX hY hne h23a.symm
      · rw [Finset.mem_singleton.mp hX2] at hX hne
        exact h1.2.not_conflicts hX hY hne h23a
      · exact hne ((Finset.mem_singleton.mp hX2).trans (Finset.mem_singleton.mp hY2).symm)
    have hc2 : S₂.card ≤ 2 := by
      have hsub : S₂ ⊆ {ftI3b, ftI2} := fun J hJ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h2.1 J hJ with rfl | hJ2
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_singleton.mp hJ2)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    omega

/-- Lemma (`main.tex:428-434`, behavioral randomized algorithms): no randomized online algorithm
achieves expected competitive ratio strictly better than `4/3` on unweighted instances with no
proper inclusions (even with `1` distinct interval length). -/
public theorem lemma_rand_lower_bound_four_thirds (A : BehavioralRandAlg) {c : ℝ}
    (hc : c < (4 / 3 : ℝ)) :
    ∃ inst : List HalfOpenInterval,
      NoProperInclusions inst ∧
      numDistinctLengths inst = 1 ∧
      c * A.expectedSize inst < (optSize inst : ℝ) := by
  classical
  let pref : List HalfOpenInterval := [ftI1, ftI2]
  have hS1_eq : ftS1 = pref ++ [ftI3a] := rfl
  have hS2_eq : ftS2 = pref ++ [ftI3b] := rfl
  let μ := A.runPMF pref
  let U : Finset (Finset HalfOpenInterval) := pref.toFinset.powerset.filter IsFeasible
  have hμ_supp : ∀ S ∈ μ.support, S ∈ U := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset]
    have hfe := A.runPMF_support_isFeasibleFor pref S hS
    exact ⟨fun I hI ↦ List.mem_toFinset.mpr (hfe.mem hI), hfe.feasible⟩
  have hbind_exp : ∀ (I₃ : HalfOpenInterval),
      A.expectedSize (pref ++ [I₃]) =
        ∑ S ∈ U, (μ S).toReal * expectedCard (A.stepPMF pref S I₃) := by
    intro I₃
    rw [BehavioralRandAlg.expectedSize_eq, A.runPMF_append]
    have hstep_eq : (fun S' ↦ A.runFromPMF pref S' [I₃]) = (fun S' ↦ A.stepPMF pref S' I₃) := by
      funext S'
      simp only [BehavioralRandAlg.runFromPMF_cons, BehavioralRandAlg.runFromPMF_nil, PMF.bind_pure]
    rw [hstep_eq]
    have htsum : (∑' T : Finset HalfOpenInterval,
        (μ.bind (fun S' ↦ A.stepPMF pref S' I₃) T) * (T.card : ℝ≥0∞)) =
        ∑' S : Finset HalfOpenInterval,
          μ S * ∑' T : Finset HalfOpenInterval, A.stepPMF pref S I₃ T * (T.card : ℝ≥0∞) :=
      Cslib.Probability.PMF.tsum_bind_mul μ (fun S' ↦ A.stepPMF pref S' I₃)
        (fun T ↦ (T.card : ℝ≥0∞))
    have hfin_step : ∀ S ∈ U,
        (∑' T : Finset HalfOpenInterval, A.stepPMF pref S I₃ T * (T.card : ℝ≥0∞)) ≠ ⊤ := by
      intro S hS
      have hSfe : IsFeasible S := (Finset.mem_filter.mp hS).2
      let V : Finset (Finset HalfOpenInterval) := (insert I₃ S).powerset
      have hsupp_s : ∀ T ∈ (A.stepPMF pref S I₃).support, T ∈ V := by
        intro T hT
        rw [Finset.mem_powerset]
        intro J hJ
        rw [Finset.mem_insert]
        exact (A.stepPMF_support pref S I₃ hSfe T hT).1 J hJ
      have hEq : (∑' T, A.stepPMF pref S I₃ T * (T.card : ℝ≥0∞)) =
          ∑ T ∈ V, A.stepPMF pref S I₃ T * (T.card : ℝ≥0∞) := by
        apply tsum_eq_sum
        intro T hTV
        have h0 : A.stepPMF pref S I₃ T = 0 := by
          by_contra hne
          exact hTV (hsupp_s T ((PMF.mem_support_iff _ T).mpr hne))
        simp [h0]
      rw [hEq]
      exact ENNReal.sum_ne_top.mpr (fun T _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ T) (ENNReal.natCast_ne_top _))
    have hLHS : expectedCard (μ.bind (fun S' ↦ A.stepPMF pref S' I₃)) =
        (∑' T : Finset HalfOpenInterval,
          (μ.bind (fun S' ↦ A.stepPMF pref S' I₃) T) * (T.card : ℝ≥0∞)).toReal := by
      rw [expectedCard_eq, ENNReal.tsum_toReal_eq (fun T ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ T) (ENNReal.natCast_ne_top _))]
      congr 1; funext T; rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rw [hLHS, htsum]
    have houter : (∑' S : Finset HalfOpenInterval,
        μ S * ∑' T : Finset HalfOpenInterval, A.stepPMF pref S I₃ T * (T.card : ℝ≥0∞)) =
        ∑ S ∈ U, μ S * ∑' T : Finset HalfOpenInterval, A.stepPMF pref S I₃ T * (T.card : ℝ≥0∞) := by
      apply tsum_eq_sum
      intro S hSU
      have h0 : μ S = 0 := by
        by_contra hne
        exact hSU (hμ_supp S ((PMF.mem_support_iff μ S).mpr hne))
      simp [h0]
    rw [houter, ENNReal.toReal_sum (fun S hS ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top μ S) (hfin_step S hS))]
    apply Finset.sum_congr rfl
    intro S hS
    rw [ENNReal.toReal_mul, expectedCard_eq, ENNReal.tsum_toReal_eq (fun T ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ T) (ENNReal.natCast_ne_top _))]
    congr 2; funext T; rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hpointwise : ∀ S ∈ U,
      expectedCard (A.stepPMF pref S ftI3a) + expectedCard (A.stepPMF pref S ftI3b) ≤ 3 := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    have hSfe : IsFeasibleFor pref S :=
      IsFeasibleFor.mk (fun I hI ↦ List.mem_toFinset.mp (hS.1 hI)) hS.2
    let Va : Finset (Finset HalfOpenInterval) := (insert ftI3a S).powerset
    let Vb : Finset (Finset HalfOpenInterval) := (insert ftI3b S).powerset
    have hsuppa : ∀ T ∈ (A.stepPMF pref S ftI3a).support, T ∈ Va := by
      intro T hT; rw [Finset.mem_powerset]; intro J hJ; rw [Finset.mem_insert]
      exact (A.stepPMF_support pref S ftI3a hS.2 T hT).1 J hJ
    have hsuppb : ∀ T ∈ (A.stepPMF pref S ftI3b).support, T ∈ Vb := by
      intro T hT; rw [Finset.mem_powerset]; intro J hJ; rw [Finset.mem_insert]
      exact (A.stepPMF_support pref S ftI3b hS.2 T hT).1 J hJ
    rw [expectedCard_eq_sum_of_support_subset hsuppa, expectedCard_eq_sum_of_support_subset hsuppb]
    have h1a : ∑ T ∈ Va, (A.stepPMF pref S ftI3a T).toReal = 1 :=
      sum_toReal_eq_one_of_support_subset hsuppa
    have h1b : ∑ T ∈ Vb, (A.stepPMF pref S ftI3b T).toReal = 1 :=
      sum_toReal_eq_one_of_support_subset hsuppb
    have hprod : (∑ T₁ ∈ Va, (A.stepPMF pref S ftI3a T₁).toReal * (T₁.card : ℝ)) +
        (∑ T₂ ∈ Vb, (A.stepPMF pref S ftI3b T₂).toReal * (T₂.card : ℝ)) =
        ∑ T₁ ∈ Va, ∑ T₂ ∈ Vb,
          (A.stepPMF pref S ftI3a T₁).toReal * (A.stepPMF pref S ftI3b T₂).toReal *
            ((T₁.card : ℝ) + (T₂.card : ℝ)) := by
      have hA : ∑ T₁ ∈ Va, ∑ T₂ ∈ Vb,
          (A.stepPMF pref S ftI3a T₁).toReal * (A.stepPMF pref S ftI3b T₂).toReal *
            (T₁.card : ℝ) =
          ∑ T₁ ∈ Va, (A.stepPMF pref S ftI3a T₁).toReal * (T₁.card : ℝ) := by
        apply Finset.sum_congr rfl
        intro T₁ _
        have : ∑ T₂ ∈ Vb, (A.stepPMF pref S ftI3a T₁).toReal * (A.stepPMF pref S ftI3b T₂).toReal *
            (T₁.card : ℝ) =
            ((A.stepPMF pref S ftI3a T₁).toReal * (T₁.card : ℝ)) *
              ∑ T₂ ∈ Vb, (A.stepPMF pref S ftI3b T₂).toReal := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro T₂ _; ring
        rw [this, h1b, mul_one]
      have hB : ∑ T₁ ∈ Va, ∑ T₂ ∈ Vb,
          (A.stepPMF pref S ftI3a T₁).toReal * (A.stepPMF pref S ftI3b T₂).toReal *
            (T₂.card : ℝ) =
          ∑ T₂ ∈ Vb, (A.stepPMF pref S ftI3b T₂).toReal * (T₂.card : ℝ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro T₂ _
        have : ∑ T₁ ∈ Va, (A.stepPMF pref S ftI3a T₁).toReal * (A.stepPMF pref S ftI3b T₂).toReal *
            (T₂.card : ℝ) =
            ((A.stepPMF pref S ftI3b T₂).toReal * (T₂.card : ℝ)) *
              ∑ T₁ ∈ Va, (A.stepPMF pref S ftI3a T₁).toReal := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro T₁ _; ring
        rw [this, h1a, mul_one]
      rw [← hA, ← hB, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro T₁ _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro T₂ _
      ring
    rw [hprod]
    calc
      ∑ T₁ ∈ Va, ∑ T₂ ∈ Vb,
          (A.stepPMF pref S ftI3a T₁).toReal * (A.stepPMF pref S ftI3b T₂).toReal *
            ((T₁.card : ℝ) + (T₂.card : ℝ))
          ≤ ∑ T₁ ∈ Va, ∑ T₂ ∈ Vb,
            (A.stepPMF pref S ftI3a T₁).toReal * (A.stepPMF pref S ftI3b T₂).toReal * 3 := by
            apply Finset.sum_le_sum; intro T₁ _
            apply Finset.sum_le_sum; intro T₂ _
            by_cases h0a : A.stepPMF pref S ftI3a T₁ = 0
            · simp [h0a]
            · by_cases h0b : A.stepPMF pref S ftI3b T₂ = 0
              · simp [h0b]
              · have h1 := A.stepPMF_support pref S ftI3a hS.2 T₁
                  ((PMF.mem_support_iff _ _).mpr h0a)
                have h2 := A.stepPMF_support pref S ftI3b hS.2 T₂
                  ((PMF.mem_support_iff _ _).mpr h0b)
                have h3 : (T₁.card : ℝ) + (T₂.card : ℝ) ≤ 3 := by
                  exact_mod_cast ft_state_sum_le_three hSfe h1 h2
                exact mul_le_mul_of_nonneg_left h3
                  (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      _ = 3 := by
            have h3 : ∑ T₁ ∈ Va, ∑ T₂ ∈ Vb,
                (A.stepPMF pref S ftI3a T₁).toReal * (A.stepPMF pref S ftI3b T₂).toReal * 3 =
                (∑ T₁ ∈ Va, (A.stepPMF pref S ftI3a T₁).toReal) *
                  (∑ T₂ ∈ Vb, (A.stepPMF pref S ftI3b T₂).toReal) * 3 := by
              rw [Finset.sum_mul, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro T₁ _
              rw [Finset.mul_sum, Finset.sum_mul]
            rw [h3, h1a, h1b, mul_one, one_mul]
  have hsum_exp : A.expectedSize ftS1 + A.expectedSize ftS2 ≤ 3 := by
    rw [hS1_eq, hS2_eq, hbind_exp ftI3a, hbind_exp ftI3b, ← Finset.sum_add_distrib]
    calc
      ∑ S ∈ U, ((μ S).toReal * expectedCard (A.stepPMF pref S ftI3a) +
          (μ S).toReal * expectedCard (A.stepPMF pref S ftI3b))
          = ∑ S ∈ U, (μ S).toReal *
              (expectedCard (A.stepPMF pref S ftI3a) + expectedCard (A.stepPMF pref S ftI3b)) := by
            apply Finset.sum_congr rfl; intro S _; ring
      _ ≤ ∑ S ∈ U, (μ S).toReal * 3 := by
            apply Finset.sum_le_sum; intro S hS
            exact mul_le_mul_of_nonneg_left (hpointwise S hS) ENNReal.toReal_nonneg
      _ = (∑ S ∈ U, (μ S).toReal) * 3 := (Finset.sum_mul U _ 3).symm
      _ = 3 := by rw [sum_toReal_eq_one_of_support_subset hμ_supp, one_mul]
  have hmin : A.expectedSize ftS1 ≤ (3 / 2 : ℝ) ∨ A.expectedSize ftS2 ≤ (3 / 2 : ℝ) := by
    by_contra h
    push Not at h
    linarith
  obtain ⟨hlen1, hlen2⟩ := ft_lengths
  obtain ⟨hopt1, hopt2⟩ := ft_opts
  rcases hmin with hle | hle
  · refine ⟨ftS1, noProperInclusions_of_single_length (le_of_eq hlen1), hlen1, ?_⟩
    rw [hopt1]
    have h0 : 0 ≤ A.expectedSize ftS1 := by
      rw [BehavioralRandAlg.expectedSize_eq]
      exact expectedCard_nonneg _
    push_cast
    by_cases hx : 0 = A.expectedSize ftS1
    · rw [← hx]; norm_num
    · have hpos : 0 < A.expectedSize ftS1 := lt_of_le_of_ne h0 hx
      nlinarith
  · refine ⟨ftS2, noProperInclusions_of_single_length (le_of_eq hlen2), hlen2, ?_⟩
    rw [hopt2]
    have h0 : 0 ≤ A.expectedSize ftS2 := by
      rw [BehavioralRandAlg.expectedSize_eq]
      exact expectedCard_nonneg _
    push_cast
    by_cases hx : 0 = A.expectedSize ftS2
    · rw [← hx]; norm_num
    · have hpos : 0 < A.expectedSize ftS2 := lt_of_le_of_ne h0 hx
      nlinarith

/-- Lemma (`main.tex:428-434`, mixed randomized algorithms `PMF DetAlg`): no distribution over
deterministic online algorithms achieves expected competitive ratio strictly better than `4/3`
on unweighted instances with no proper inclusions. -/
public theorem lemma_rand_lower_bound_four_thirds_pmf (μ : RandAlg) {c : ℝ}
    (hc : c < (4 / 3 : ℝ)) :
    ∃ inst : List HalfOpenInterval,
      NoProperInclusions inst ∧
      numDistinctLengths inst = 1 ∧
      c * RandAlg.expectedSize μ inst < (optSize inst : ℝ) := by
  have hsum_det : ∀ A : DetAlg, (A.run ftS1).card + (A.run ftS2).card ≤ 3 := by
    intro A
    let pref : List HalfOpenInterval := [ftI1, ftI2]
    have hS : IsFeasibleFor pref (A.run pref) := A.run_isFeasibleFor pref
    have h1 : (∀ J ∈ A.run ftS1, J = ftI3a ∨ J ∈ A.run pref) ∧ IsFeasible (A.run ftS1) := by
      have hEq : A.run ftS1 = A.step pref (A.run pref) ftI3a := by
        change A.run (pref ++ [ftI3a]) = _
        rw [DetAlg.run_append, DetAlg.runFrom_cons, DetAlg.runFrom_nil]
      rw [hEq]
      exact ⟨A.step_subset pref (A.run pref) ftI3a hS.feasible,
        A.step_feasible pref (A.run pref) ftI3a hS.feasible⟩
    have h2 : (∀ J ∈ A.run ftS2, J = ftI3b ∨ J ∈ A.run pref) ∧ IsFeasible (A.run ftS2) := by
      have hEq : A.run ftS2 = A.step pref (A.run pref) ftI3b := by
        change A.run (pref ++ [ftI3b]) = _
        rw [DetAlg.run_append, DetAlg.runFrom_cons, DetAlg.runFrom_nil]
      rw [hEq]
      exact ⟨A.step_subset pref (A.run pref) ftI3b hS.feasible,
        A.step_feasible pref (A.run pref) ftI3b hS.feasible⟩
    exact ft_state_sum_le_three hS h1 h2
  have hsum_exp : RandAlg.expectedSize μ ftS1 + RandAlg.expectedSize μ ftS2 ≤ 3 := by
    rw [RandAlg.expectedSize_eq_tsum, RandAlg.expectedSize_eq_tsum]
    have hsum_le : (∑' A : DetAlg, μ A * ((A.run ftS1).card : ℝ≥0∞)) +
        (∑' A : DetAlg, μ A * ((A.run ftS2).card : ℝ≥0∞)) ≤ (3 : ℝ≥0∞) := by
      rw [← CompleteLattice.summable.tsum_add CompleteLattice.summable]
      calc
        ∑' A : DetAlg, (μ A * ((A.run ftS1).card : ℝ≥0∞) + μ A * ((A.run ftS2).card : ℝ≥0∞))
            = ∑' A : DetAlg, μ A * (((A.run ftS1).card + (A.run ftS2).card : ℕ) : ℝ≥0∞) := by
              congr 1; funext A; rw [Nat.cast_add, mul_add]
        _ ≤ ∑' A : DetAlg, μ A * (3 : ℝ≥0∞) := by
              refine tsum_le_tsum (fun A ↦ ?_)
              gcongr
              exact_mod_cast hsum_det A
        _ = (∑' A : DetAlg, μ A) * (3 : ℝ≥0∞) := ENNReal.tsum_mul_right
        _ = 3 := by rw [μ.tsum_coe, one_mul]
    have hLHS : ∀ inst : List HalfOpenInterval,
        ∑' A : DetAlg, (μ A).toReal * ((A.run inst).card : ℝ) =
        (∑' A : DetAlg, μ A * ((A.run inst).card : ℝ≥0∞)).toReal := by
      intro inst
      rw [ENNReal.tsum_toReal_eq (fun A ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top μ A) (ENNReal.natCast_ne_top _))]
      congr 1; funext A; rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rw [hLHS ftS1, hLHS ftS2]
    have hne1 : (∑' A : DetAlg, μ A * ((A.run ftS1).card : ℝ≥0∞)) ≠ ⊤ := by
      have h1 : (∑' A : DetAlg, μ A * ((A.run ftS1).card : ℝ≥0∞)) ≤ 3 :=
        le_trans le_self_add hsum_le
      exact ne_top_of_le_ne_top (by simp) h1
    have hne2 : (∑' A : DetAlg, μ A * ((A.run ftS2).card : ℝ≥0∞)) ≠ ⊤ := by
      have h2 : (∑' A : DetAlg, μ A * ((A.run ftS2).card : ℝ≥0∞)) ≤ 3 :=
        le_trans le_add_self hsum_le
      exact ne_top_of_le_ne_top (by simp) h2
    rw [← ENNReal.toReal_add hne1 hne2]
    have h3 : ((∑' A : DetAlg, μ A * ((A.run ftS1).card : ℝ≥0∞)) +
        (∑' A : DetAlg, μ A * ((A.run ftS2).card : ℝ≥0∞))).toReal ≤ (3 : ℝ≥0∞).toReal :=
      ENNReal.toReal_mono (by simp) hsum_le
    simpa using h3
  have hmin : RandAlg.expectedSize μ ftS1 ≤ (3 / 2 : ℝ) ∨
      RandAlg.expectedSize μ ftS2 ≤ (3 / 2 : ℝ) := by
    by_contra h
    push Not at h
    linarith
  obtain ⟨hlen1, hlen2⟩ := ft_lengths
  obtain ⟨hopt1, hopt2⟩ := ft_opts
  rcases hmin with hle | hle
  · refine ⟨ftS1, noProperInclusions_of_single_length (le_of_eq hlen1), hlen1, ?_⟩
    rw [hopt1]
    have h0 : 0 ≤ RandAlg.expectedSize μ ftS1 := by
      rw [RandAlg.expectedSize_eq]
      exact expectedCard_nonneg _
    push_cast
    by_cases hx : 0 = RandAlg.expectedSize μ ftS1
    · rw [← hx]; norm_num
    · have hpos : 0 < RandAlg.expectedSize μ ftS1 := lt_of_le_of_ne h0 hx
      nlinarith
  · refine ⟨ftS2, noProperInclusions_of_single_length (le_of_eq hlen2), hlen2, ?_⟩
    rw [hopt2]
    have h0 : 0 ≤ RandAlg.expectedSize μ ftS2 := by
      rw [RandAlg.expectedSize_eq]
      exact expectedCard_nonneg _
    push_cast
    by_cases hx : 0 = RandAlg.expectedSize μ ftS2
    · rw [← hx]; norm_num
    · have hpos : 0 < RandAlg.expectedSize μ ftS2 := lt_of_le_of_ne h0 hx
      nlinarith

end Papers.arxiv_2303_06127

end
