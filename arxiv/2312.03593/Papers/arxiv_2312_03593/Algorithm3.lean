module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqi Wang, Gregory Gutin, Yaping Mao,
   Donglei Du, Xiaoyan Zhang, "Streaming Algorithms for the $k$-Submodular Cover Problem",
   arXiv:2312.03593, https://arxiv.org/abs/2312.03593. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03593.Algorithm2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: One-Pass Streaming Algorithm (Algorithm 3 & Theorem 3)

This module formalizes Section 5 of `arXiv:2312.03593` (`main.tex`,
lines 669–750):

* **Algorithm 3** (`AL3`, lines 679–731) instantiated as a deterministic one-pass streaming
  algorithm `Cslib.Streaming.Algorithm` (`alg3Streaming`), using the intended `L := +∞`
  initialization (represented via running maximum density `κ_curr = 0`, matching `L = ε τ / κ` at
  line 748) and immediate pruning of guesses exceeding `U` (matching line 731).
* **Per-element `Cslib.FreeM` query implementation** (`alg3StepQuery`) matching `alg3Streaming`
  under `KValueQuery.oracleOf g` and proving the per-element query bound.
* **Theorem 3** (`thm3`, lines 734–749):
  - `theorem3_monotone`: `((3 - ε) / (2 * ε * (1 - ε)), (1 - ε) / 2)`-bicriteria approximation.
  - `theorem3_nonmonotone`: `((4 - ε) / (3 * ε * (1 - ε)), (1 - ε) / 3)`-bicriteria approximation
    for `k ≥ 2`.
  - `theorem3_memory_le`: memory bound `≤ n * (ln(ε τ / (B κ)) / ln(1 - ε) + 1)` at every step.
  - `theorem3_queries_per_elem_le`: per-element query bound
    `≤ k * (ln(ε τ / (B κ)) / ln(1 - ε) + 2)`.
  - `alg3_guess_count_off_by_one`: concrete witness showing `|Λ| = 2 > 1 = ln(ε τ / (B κ)) /
    ln(1 - ε)` due to the `j = 0` term.
-/

public section

namespace Papers.arxiv_2312_03593

universe u

section Alg3Def

variable {α : Type u} {k : ℕ}

/-- The `j`-th dynamic guess `λ_j = (1 - ε)^j * B` in Algorithm 3 (`main.tex`, line 691). -/
@[expose] noncomputable def alg3Guess (B ε : ℝ) (j : ℕ) : ℝ :=
  (1 - ε) ^ j * B

/-- Upper index bound `⌊ln(ε * τ / (B * κ)) / ln(1 - ε)⌋` on `j ∈ ℕ` satisfying
`ε * τ / κ ≤ (1 - ε)^j * B`. -/
noncomputable def alg3MaxIdx (τ B ε κ : ℝ) : ℕ :=
  Nat.floor (Real.log (ε * τ / (B * κ)) / Real.log (1 - ε))

/-- Active guess index list `{ j ∈ ℕ | L ≤ (1 - ε)^j B ≤ U }` sorted in increasing order of `j`
(decreasing order of `λ_j`), where `L = +∞` when `kappa ≤ 0` and `L = ε * τ / kappa` otherwise
(`main.tex`, line 691). -/
noncomputable def alg3ActiveIndices (τ B ε kappa upper : ℝ) : List ℕ := by
  classical
  exact if kappa ≤ 0 ∨ B < ε * τ / kappa then []
  else
    (List.range (alg3MaxIdx τ B ε kappa + 1)).filter fun j ↦
      decide (ε * τ / kappa ≤ alg3Guess B ε j ∧ alg3Guess B ε j ≤ upper)

/-- Exact membership characterization of `alg3ActiveIndices` for positive parameters. -/
theorem mem_alg3ActiveIndices_iff {τ B ε kappa upper : ℝ} (hτ : 0 < τ) (hB : 0 < B)
    (hε0 : 0 < ε) (hε1 : ε < 1) (j : ℕ) :
    j ∈ alg3ActiveIndices τ B ε kappa upper ↔
      0 < kappa ∧ ε * τ / kappa ≤ alg3Guess B ε j ∧ alg3Guess B ε j ≤ upper := by
  classical
  unfold alg3ActiveIndices
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1ε_lt1 : 1 - ε < 1 := by linarith
  have hlog1ε_neg : Real.log (1 - ε) < 0 := Real.log_neg h1ε_pos h1ε_lt1
  split_ifs with hstop
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨hκpos, hlo, _⟩
    rcases hstop with hle | hBlt
    · linarith
    · have hpow_le : (1 - ε) ^ j ≤ 1 := pow_le_one₀ (le_of_lt h1ε_pos) (le_of_lt h1ε_lt1)
      have hlam_le : alg3Guess B ε j ≤ B := by
        simpa only [alg3Guess, one_mul] using mul_le_mul_of_nonneg_right hpow_le (le_of_lt hB)
      linarith
  · push Not at hstop
    rcases hstop with ⟨hκpos, hleB⟩
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hlo, hhi⟩
      exact ⟨hκpos, hlo, hhi⟩
    · rintro ⟨_, hlo, hhi⟩
      refine ⟨?_, hlo, hhi⟩
      have hBκ_pos : 0 < B * kappa := mul_pos hB hκpos
      have hratio_pos : 0 < ε * τ / (B * kappa) := div_pos (mul_pos hε0 hτ) hBκ_pos
      have hratio_le_pow : ε * τ / (B * kappa) ≤ (1 - ε) ^ j := by
        rw [div_le_iff₀ hBκ_pos]
        have hmul : ε * τ ≤ alg3Guess B ε j * kappa := (div_le_iff₀ hκpos).mp hlo
        dsimp only [alg3Guess] at hmul
        linarith
      have hlog_le : Real.log (ε * τ / (B * kappa)) ≤ Real.log ((1 - ε) ^ j) :=
        Real.log_le_log hratio_pos hratio_le_pow
      rw [Real.log_pow] at hlog_le
      have hj_le : (j : ℝ) ≤ Real.log (ε * τ / (B * kappa)) / Real.log (1 - ε) := by
        rw [le_div_iff_of_neg hlog1ε_neg]
        exact hlog_le
      have hfl : j ≤ alg3MaxIdx τ B ε kappa := Nat.le_floor hj_le
      omega

/-- Cardinality of `alg3ActiveIndices` never exceeds `alg3MaxIdx τ B ε κ + 1` whenever
`kappa ≤ κ`. -/
theorem length_alg3ActiveIndices_le {τ B ε kappa κ upper : ℝ} (hτ : 0 < τ) (hB : 0 < B)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hκ : 0 < κ) (hkappa_le : kappa ≤ κ) :
    (alg3ActiveIndices τ B ε kappa upper).length ≤ alg3MaxIdx τ B ε κ + 1 := by
  classical
  unfold alg3ActiveIndices
  split_ifs with hstop
  · simp only [List.length_nil, Nat.zero_le]
  · push Not at hstop
    rcases hstop with ⟨hkappa_pos, hleB⟩
    have h1ε_pos : 0 < 1 - ε := by linarith
    have h1ε_lt1 : 1 - ε < 1 := by linarith
    have hlog1ε_neg : Real.log (1 - ε) < 0 := Real.log_neg h1ε_pos h1ε_lt1
    have hBκ_pos : 0 < B * κ := mul_pos hB hκ
    have hBkappa_pos : 0 < B * kappa := mul_pos hB hkappa_pos
    have hratio_le : ε * τ / (B * κ) ≤ ε * τ / (B * kappa) := by
      refine div_le_div_of_nonneg_left (le_of_lt (mul_pos hε0 hτ)) hBkappa_pos ?_
      exact mul_le_mul_of_nonneg_left hkappa_le (le_of_lt hB)
    have hlog_le : Real.log (ε * τ / (B * κ)) ≤ Real.log (ε * τ / (B * kappa)) :=
      Real.log_le_log (div_pos (mul_pos hε0 hτ) hBκ_pos) hratio_le
    have hdiv_le : Real.log (ε * τ / (B * kappa)) / Real.log (1 - ε) ≤
        Real.log (ε * τ / (B * κ)) / Real.log (1 - ε) := by
      rw [div_le_iff_of_neg hlog1ε_neg, div_mul_cancel₀ _ (ne_of_lt hlog1ε_neg)]
      exact hlog_le
    have hfl : alg3MaxIdx τ B ε kappa ≤ alg3MaxIdx τ B ε κ := Nat.floor_mono hdiv_le
    have hfilt := List.length_filter_le
      (fun j ↦ decide (ε * τ / kappa ≤ alg3Guess B ε j ∧ alg3Guess B ε j ≤ upper))
      (List.range (alg3MaxIdx τ B ε kappa + 1))
    rw [List.length_range] at hfilt
    omega

/-- State of the one-pass streaming Algorithm 3 (`AL3`). -/
structure Alg3State (α : Type u) (k : ℕ) where
  /-- Running maximum singleton density `κ_curr` (`0` represents `L = +∞`). -/
  kappa : ℝ
  /-- Running upper bound `U` on guesses in `Λ` (initialized to `B`, non-increasing). -/
  upper : ℝ
  /-- Currently active guess indices `j` in `Λ`. -/
  active : List ℕ
  /-- Current $k$-set `x_j` for each guess index `j`. -/
  sols : ℕ → KSet α k

/-- Total number of stored ground-set elements across all active guesses in an `Alg3State`. -/
def alg3StateMemory [Fintype α] (st : Alg3State α k) : ℕ :=
  (st.active.map fun j ↦ (st.sols j).support.card).sum

/-- Helper picking the highest-utility $k$-set from a nonempty list (returns `⊥` on empty). -/
private noncomputable def argmaxUtilAux (g : KSet α k → ℝ) :
    List (KSet α k) → KSet α k → KSet α k
  | [], best => best
  | s :: rest, best => by
    classical
    exact argmaxUtilAux g rest (if g best < g s then s else best)

private theorem argmaxUtilAux_mem (g : KSet α k → ℝ) (l : List (KSet α k)) (best : KSet α k) :
    argmaxUtilAux g l best = best ∨ argmaxUtilAux g l best ∈ l := by
  induction l generalizing best with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    classical
    simp only [argmaxUtilAux]
    split_ifs with hlt
    · rcases ih a with h | h
      · exact Or.inr (by rw [h]; exact List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem a h)
    · rcases ih best with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem a h)

private theorem le_argmaxUtilAux (g : KSet α k → ℝ) (l : List (KSet α k)) (best : KSet α k) :
    g best ≤ g (argmaxUtilAux g l best) ∧ ∀ s ∈ l, g s ≤ g (argmaxUtilAux g l best) := by
  induction l generalizing best with
  | nil => exact ⟨le_rfl, fun _ h ↦ nomatch h⟩
  | cons a rest ih =>
    classical
    simp only [argmaxUtilAux]
    set next := if g best < g a then a else best
    have hbest : g best ≤ g next := by
      dsimp only [next]
      split_ifs with h
      · exact le_of_lt h
      · exact le_rfl
    have ha : g a ≤ g next := by
      dsimp only [next]
      split_ifs with h
      · exact le_rfl
      · exact le_of_not_gt h
    obtain ⟨h1, h2⟩ := ih next
    refine ⟨hbest.trans h1, fun s hs ↦ ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact ha.trans h1
    · exact h2 s hs'

/-- Maximum-utility element of a list of $k$-sets, or `⊥` if empty. -/
noncomputable def argmaxUtil (g : KSet α k → ℝ) : List (KSet α k) → KSet α k
  | [] => ⊥
  | s :: rest => argmaxUtilAux g rest s

/-- If `l` is nonempty, `argmaxUtil g l` belongs to `l`. -/
theorem argmaxUtil_mem (g : KSet α k → ℝ) {l : List (KSet α k)} (hl : l ≠ []) :
    argmaxUtil g l ∈ l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a rest =>
    simp only [argmaxUtil]
    rcases argmaxUtilAux_mem g rest a with h | h
    · rw [h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a h

/-- Every element of `l` has utility at most `g (argmaxUtil g l)`. -/
theorem le_argmaxUtil (g : KSet α k → ℝ) {l : List (KSet α k)} {s : KSet α k} (hs : s ∈ l) :
    g s ≤ g (argmaxUtil g l) := by
  cases l with
  | nil => exact nomatch hs
  | cons a rest =>
    simp only [argmaxUtil]
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact (le_argmaxUtilAux g rest s).1
    · exact (le_argmaxUtilAux g rest a).2 s hs'

/-- Helper updating the upper bound `U` across a list of active guess indices `cand`
(`main.tex`, lines 706–708, 729). -/
private noncomputable def alg3UpdateUpper (g : KSet α k → ℝ) (τ B ε : ℝ) (isMonotone : Bool)
    (sols : ℕ → KSet α k) : List ℕ → ℝ → ℝ
  | [], u => u
  | j :: rest, u => by
    classical
    let u' :=
      if (1 - ε) * τ / alg1RatioDenom isMonotone ≤ g (sols j) then
        min u (alg3Guess B ε j)
      else u
    exact alg3UpdateUpper g τ B ε isMonotone sols rest u'

private theorem alg3UpdateUpper_le (g : KSet α k → ℝ) (τ B ε : ℝ) (isMonotone : Bool)
    (sols : ℕ → KSet α k) (l : List ℕ) (u : ℝ) :
    alg3UpdateUpper g τ B ε isMonotone sols l u ≤ u ∧
      (∀ j ∈ l, (1 - ε) * τ / alg1RatioDenom isMonotone ≤ g (sols j) →
        alg3UpdateUpper g τ B ε isMonotone sols l u ≤ alg3Guess B ε j) ∧
      (alg3UpdateUpper g τ B ε isMonotone sols l u = u ∨
        ∃ j ∈ l, alg3Guess B ε j = alg3UpdateUpper g τ B ε isMonotone sols l u ∧
          (1 - ε) * τ / alg1RatioDenom isMonotone ≤ g (sols j)) := by
  induction l generalizing u with
  | nil =>
    exact ⟨le_rfl, (fun _ h ↦ nomatch h), Or.inl rfl⟩
  | cons j rest ih =>
    classical
    simp only [alg3UpdateUpper]
    set u' := if (1 - ε) * τ / alg1RatioDenom isMonotone ≤ g (sols j) then
      min u (alg3Guess B ε j) else u
    have hu'_le : u' ≤ u := by
      dsimp only [u']
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    obtain ⟨h1, h2, h3⟩ := ih u'
    refine ⟨h1.trans hu'_le, fun j' hj' hge ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hj' with rfl | hj''
      · have hu'_j : u' ≤ alg3Guess B ε j' := by
          dsimp only [u']
          rw [ite_eq_left hge]
          exact min_le_right _ _
        exact h1.trans hu'_j
      · exact h2 j' hj'' hge
    · rcases h3 with heq | ⟨j', hj', hjeq, hjge⟩
      · dsimp only [u'] at heq ⊢
        split_ifs at heq ⊢ with hge
        · rcases min_choice u (alg3Guess B ε j) with hm | hm
          · exact Or.inl (heq.trans hm)
          · exact Or.inr ⟨j, List.mem_cons_self .., (heq.trans hm).symm, hge⟩
        · exact Or.inl heq
      · exact Or.inr ⟨j', List.mem_cons_of_mem j hj', hjeq, hjge⟩

/-- One-element transition of Algorithm 3 (`AL3`, `main.tex`, lines 686–710). -/
noncomputable def alg3Step [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ B ε : ℝ) (isMonotone : Bool) (st : Alg3State α k) (x : α) : Alg3State α k := by
  classical
  let i₁ := argmaxFin hk (fun i ↦ g (KSet.single x i))
  let kappa' := max st.kappa (g (KSet.single x i₁) / w x)
  let cand := alg3ActiveIndices τ B ε kappa' st.upper
  let sols' : ℕ → KSet α k := fun j ↦
    if j ∈ cand then alg1Step hk g w τ (alg3Guess B ε j) ε isMonotone (st.sols j) x
    else st.sols j
  let upper' := alg3UpdateUpper g τ B ε isMonotone sols' cand st.upper
  let active' := alg3ActiveIndices τ B ε kappa' upper'
  exact ⟨kappa', upper', active', sols'⟩

/-- **Algorithm 3** (`AL3`, `main.tex`, lines 679–731) as a deterministic one-pass streaming
algorithm `Cslib.Streaming.Algorithm`. -/
noncomputable def alg3Streaming [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ B ε : ℝ) (isMonotone : Bool) :
    Cslib.Streaming.Algorithm (Alg3State α k) α (KSet α k) where
  init := ⟨0, B, [], fun _ ↦ ⊥⟩
  update := alg3Step hk g w τ B ε isMonotone
  output st := argmaxUtil g (st.active.map st.sols)

/-- Maximum singleton density `κ = max_{x ∈ α, i ∈ Fin k} g((x, i)) / w(x)`
(`main.tex`, line 735). -/
noncomputable def alg3MaxDensity [Fintype α] [Nonempty α] [DecidableEq α] (hk : 0 < k)
    (g : KSet α k → ℝ) (w : α → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(Nonempty.some ‹Nonempty α›, ⟨0, hk⟩), Finset.mem_univ _⟩
    (fun p : α × Fin k ↦ g (KSet.single p.1 p.2) / w p.1)

/-- Every singleton density is at most `alg3MaxDensity`. -/
theorem le_alg3MaxDensity [Fintype α] [Nonempty α] [DecidableEq α] (hk : 0 < k)
    (g : KSet α k → ℝ) (w : α → ℝ) (x : α) (i : Fin k) :
    g (KSet.single x i) / w x ≤ alg3MaxDensity hk g w :=
  Finset.le_sup' (fun p : α × Fin k ↦ g (KSet.single p.1 p.2) / w p.1) (Finset.mem_univ (x, i))

end Alg3Def

/-! ## Invariants and Theorem 3 (Bicriteria Approximation & Memory) -/

section Alg3Analysis

variable {α : Type u} {k : ℕ}

/-- Core state invariants of `alg3Streaming` maintained across any duplicate-free prefix `seen`. -/
private theorem alg3_state_invariants [Fintype α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} {w : α → ℝ} (hw : ∀ x, 0 < w x)
    {τ B ε : ℝ} (hτ : 0 < τ) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (isMonotone : Bool) (q : ℕ) {seen : List α} (hnd : seen.Nodup) :
    let st := (alg3Streaming hk g w τ B ε isMonotone).state seen
    let lamQ := alg3Guess B ε q
    0 ≤ st.kappa ∧
    st.upper ≤ B ∧
    st.active = alg3ActiveIndices τ B ε st.kappa st.upper ∧
    (∀ y ∈ seen, ∀ i : Fin k, g (KSet.single y i) / w y ≤ st.kappa) ∧
    (∀ j : ℕ, (st.sols j).support ⊆ seen.toFinset) ∧
    (∀ j : ℕ, (st.sols j).weight w ≤ alg1CostBound isMonotone (alg3Guess B ε j) ε) ∧
    (st.upper = B ∨
      ∃ jStar ∈ st.active, alg3Guess B ε jStar = st.upper ∧
        (1 - ε) * τ / alg1RatioDenom isMonotone ≤ g (st.sols jStar)) ∧
    (lamQ ≤ st.upper →
      ((st.kappa = 0 ∨ lamQ < ε * τ / st.kappa) ∧ st.sols q = ⊥ ∧
        ∀ y ∈ seen, ∀ i : Fin k, g (KSet.single y i) < alg1Threshold τ lamQ ε * w y) ∨
      (0 < st.kappa ∧ ε * τ / st.kappa ≤ lamQ ∧
        ∃ xs₁ xs₂ : List α, seen = xs₁ ++ xs₂ ∧
          (∀ y ∈ xs₁, ∀ i : Fin k, g (KSet.single y i) < alg1Threshold τ lamQ ε * w y) ∧
          st.sols q = (alg1Streaming hk g w τ lamQ ε isMonotone).run xs₂)) := by
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1ε_lt1 : 1 - ε < 1 := by linarith
  have hguess_pos : ∀ j : ℕ, 0 < alg3Guess B ε j :=
    fun j ↦ mul_pos (pow_pos h1ε_pos j) hB
  have hcost_nonneg : ∀ j : ℕ, 0 ≤ alg1CostBound isMonotone (alg3Guess B ε j) ε := fun j ↦
    (le_of_lt (hguess_pos j)).trans
      (le_alg1CostBound isMonotone (le_of_lt (hguess_pos j)) hε0 (le_of_lt hε1))
  have hb_le_tau : (1 - ε) * τ / alg1RatioDenom isMonotone ≤ τ := by
    have hr := one_le_alg1RatioDenom isMonotone
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  induction seen using List.reverseRecOn with
  | nil =>
    have hact0 : ([] : List ℕ) = alg3ActiveIndices τ B ε 0 B := by
      classical
      unfold alg3ActiveIndices
      rw [ite_eq_left (Or.inl le_rfl)]
    refine ⟨le_rfl, le_rfl, hact0, (fun _ h ↦ nomatch h),
      (fun _ ↦ by change (⊥ : KSet α k).support ⊆ ([] : List α).toFinset; simp),
      (fun j ↦ by change (⊥ : KSet α k).weight w ≤ _; rw [KSet.weight_bot]; exact hcost_nonneg j),
      Or.inl rfl, fun _ ↦ Or.inl ⟨Or.inl rfl, rfl, fun _ h ↦ nomatch h⟩⟩
  | append_singleton pre x ih =>
    have hnd_pre : pre.Nodup := (List.nodup_append.mp hnd).1
    have hx_not_pre : x ∉ pre := by
      intro hx
      exact (List.nodup_append.mp hnd).2.2 x hx x (List.mem_cons_self ..) rfl
    obtain ⟨hκ0, hU_leB, hact_pre, hκ_ge, hsupp_pre, hw_pre, hU_wit, hq_track⟩ := ih hnd_pre
    set alg := alg3Streaming hk g w τ B ε isMonotone
    set st := alg.state pre
    have hstate_eq : alg.state (pre ++ [x]) = alg3Step hk g w τ B ε isMonotone st x := by
      rw [Cslib.Streaming.Algorithm.state_append, Cslib.Streaming.Algorithm.stateFrom_cons,
        Cslib.Streaming.Algorithm.stateFrom_nil]
      rfl
    dsimp only
    rw [hstate_eq]
    classical
    unfold alg3Step
    dsimp only
    set i₁ := argmaxFin hk (fun i ↦ g (KSet.single x i))
    set kappa' := max st.kappa (g (KSet.single x i₁) / w x)
    set cand := alg3ActiveIndices τ B ε kappa' st.upper
    set sols' : ℕ → KSet α k := fun j ↦
      if j ∈ cand then alg1Step hk g w τ (alg3Guess B ε j) ε isMonotone (st.sols j) x
      else st.sols j
    set upper' := alg3UpdateUpper g τ B ε isMonotone sols' cand st.upper
    set active' := alg3ActiveIndices τ B ε kappa' upper'
    have hκ_le : st.kappa ≤ kappa' := le_max_left _ _
    have hκ'0 : 0 ≤ kappa' := hκ0.trans hκ_le
    obtain ⟨hU'_le, _, hU'_cases⟩ :=
      alg3UpdateUpper_le g τ B ε isMonotone sols' cand st.upper
    have hx_none_all : ∀ j : ℕ, st.sols j x = none := by
      intro j
      rw [← KSet.not_mem_support_iff]
      intro hmem
      have := hsupp_pre j hmem
      rw [List.mem_toFinset] at this
      exact hx_not_pre this
    refine ⟨hκ'0, hU'_le.trans hU_leB, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · -- (1) `kappa'` bounds all singleton densities in `pre ++ [x]`.
      intro y hy i
      rcases List.mem_append.mp hy with hy_pre | hy_x
      · exact (hκ_ge y hy_pre i).trans hκ_le
      · rw [List.mem_singleton] at hy_x
        subst hy_x
        have hi := le_argmaxFin hk (fun j ↦ g (KSet.single y j)) i
        exact (div_le_div_of_nonneg_right hi (le_of_lt (hw y))).trans (le_max_right _ _)
    · -- (2) Support stays inside `(pre ++ [x]).toFinset`.
      intro j y hy
      split_ifs at hy with hj
      · have hsub := alg1Step_support_subset hk g w τ (alg3Guess B ε j) ε isMonotone (st.sols j) x
          hy
        rw [Finset.mem_insert] at hsub
        rw [List.mem_toFinset, List.mem_append, List.mem_singleton]
        rcases hsub with rfl | hy_old
        · exact Or.inr rfl
        · exact Or.inl (List.mem_toFinset.mp (hsupp_pre j hy_old))
      · rw [List.mem_toFinset, List.mem_append]
        exact Or.inl (List.mem_toFinset.mp (hsupp_pre j hy))
    · -- (3) Weight bound `w(sols' j) ≤ A_j`.
      intro j
      split_ifs with hj
      · exact alg1Step_weight_le hk g w τ (alg3Guess B ε j) ε isMonotone (hx_none_all j) (hw_pre j)
      · exact hw_pre j
    · -- (4) Witness invariant for `upper'`.
      rcases hU'_cases with hU'_eq | ⟨jStar, hj_cand, hj_eq, hj_ge⟩
      · rcases hU_wit with hUB | ⟨jStar, hj_act, hj_eq, hj_ge⟩
        · exact Or.inl (hU'_eq.trans hUB)
        · right
          rw [hact_pre] at hj_act
          have hj_props := (mem_alg3ActiveIndices_iff hτ hB hε0 hε1 jStar).mp hj_act
          have hκ'_pos : 0 < kappa' := lt_of_lt_of_le hj_props.1 hκ_le
          have hlo' : ε * τ / kappa' ≤ alg3Guess B ε jStar :=
            (div_le_div_of_nonneg_left (le_of_lt (mul_pos hε0 hτ)) hj_props.1 hκ_le).trans
              hj_props.2.1
          have hj_cand : jStar ∈ cand :=
            (mem_alg3ActiveIndices_iff hτ hB hε0 hε1 jStar).mpr
              ⟨hκ'_pos, hlo', hj_props.2.2⟩
          have hj_act' : jStar ∈ active' :=
            (mem_alg3ActiveIndices_iff hτ hB hε0 hε1 jStar).mpr
              ⟨hκ'_pos, hlo', by dsimp only [upper']; rw [hU'_eq]; exact hj_props.2.2⟩
          refine ⟨jStar, hj_act', hj_eq.trans hU'_eq.symm, ?_⟩
          rw [ite_eq_left hj_cand]
          have hθj : 0 ≤ alg1Threshold τ (alg3Guess B ε jStar) ε :=
            div_nonneg (mul_nonneg (le_of_lt hε0) (le_of_lt hτ)) (le_of_lt (hguess_pos jStar))
          exact alg1Step_ge_of_le_tau hk g isMonotone hθj hb_le_tau (hw x) hj_ge
      · right
        have hj_props := (mem_alg3ActiveIndices_iff hτ hB hε0 hε1 jStar).mp hj_cand
        have hj_act' : jStar ∈ active' :=
          (mem_alg3ActiveIndices_iff hτ hB hε0 hε1 jStar).mpr
            ⟨hj_props.1, hj_props.2.1, le_of_eq hj_eq⟩
        exact ⟨jStar, hj_act', hj_eq, hj_ge⟩
    · -- (5) Tracking index `q` while `lamQ ≤ upper'`.
      intro hlamQ_le_U'
      have hlamQ_le_U : alg3Guess B ε q ≤ st.upper := hlamQ_le_U'.trans hU'_le
      rcases hq_track hlamQ_le_U with ⟨hinact, hbot, hskip⟩ | ⟨hκpos, hlo, xs₁, xs₂, hsp, hsk, hrun⟩
      · -- Previously inactive (`st.sols q = ⊥`).
        by_cases hnow : 0 < kappa' ∧ ε * τ / kappa' ≤ alg3Guess B ε q
        · right
          have hq_cand : q ∈ cand :=
            (mem_alg3ActiveIndices_iff hτ hB hε0 hε1 q).mpr ⟨hnow.1, hnow.2, hlamQ_le_U⟩
          refine ⟨hnow.1, hnow.2, pre, [x], rfl, hskip, ?_⟩
          rw [ite_eq_left hq_cand, hbot]
          simp only [Cslib.Streaming.Algorithm.run, Cslib.Streaming.Algorithm.state,
            Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil,
            alg1Streaming_init, alg1Streaming_update, alg1Streaming_output, id_eq]
        · left
          have hq_not_cand : q ∉ cand := fun hmem ↦
            hnow ⟨((mem_alg3ActiveIndices_iff hτ hB hε0 hε1 q).mp hmem).1,
              ((mem_alg3ActiveIndices_iff hτ hB hε0 hε1 q).mp hmem).2.1⟩
          have hinact' : kappa' = 0 ∨ alg3Guess B ε q < ε * τ / kappa' := by
            by_cases hk0 : kappa' = 0
            · exact Or.inl hk0
            · right
              have hkpos : 0 < kappa' := lt_of_le_of_ne hκ'0 (Ne.symm hk0)
              by_contra hge
              push Not at hge
              exact hnow ⟨hkpos, hge⟩
          refine ⟨hinact', by rw [ite_eq_right hq_not_cand]; exact hbot, ?_⟩
          intro y hy i
          rcases List.mem_append.mp hy with hy_pre | hy_x
          · exact hskip y hy_pre i
          · rw [List.mem_singleton] at hy_x
            subst hy_x
            have hdens_le : g (KSet.single y i) / w y ≤ kappa' :=
              (div_le_div_of_nonneg_right (le_argmaxFin hk (fun j ↦ g (KSet.single y j)) i)
                (le_of_lt (hw y))).trans (le_max_right _ _)
            have hlt_θ : g (KSet.single y i) / w y < alg1Threshold τ (alg3Guess B ε q) ε := by
              rcases hinact' with hk0 | hlt
              · have hθpos : 0 < alg1Threshold τ (alg3Guess B ε q) ε :=
                  div_pos (mul_pos hε0 hτ) (hguess_pos q)
                linarith
              · have hkpos : 0 < kappa' := by
                  by_contra hle
                  push Not at hle
                  have h0 : kappa' = 0 := le_antisymm hle hκ'0
                  rw [h0, div_zero] at hlt
                  linarith [hguess_pos q]
                have h1 : kappa' < ε * τ / alg3Guess B ε q := by
                  rw [lt_div_iff₀ (hguess_pos q)]
                  have := (lt_div_iff₀ hkpos).mp hlt
                  linarith
                exact lt_of_le_of_lt hdens_le h1
            exact (div_lt_iff₀ (hw y)).mp hlt_θ
      · -- Previously active: `q ∈ cand`, append `x` to `xs₂`.
        right
        have hκ'pos : 0 < kappa' := lt_of_lt_of_le hκpos hκ_le
        have hlo' : ε * τ / kappa' ≤ alg3Guess B ε q :=
          (div_le_div_of_nonneg_left (le_of_lt (mul_pos hε0 hτ)) hκpos hκ_le).trans hlo
        have hq_cand : q ∈ cand :=
          (mem_alg3ActiveIndices_iff hτ hB hε0 hε1 q).mpr ⟨hκ'pos, hlo', hlamQ_le_U⟩
        refine ⟨hκ'pos, hlo', xs₁, xs₂ ++ [x], by rw [hsp, List.append_assoc], hsk, ?_⟩
        rw [ite_eq_left hq_cand, hrun]
        simp only [Cslib.Streaming.Algorithm.run, Cslib.Streaming.Algorithm.state,
          Cslib.Streaming.Algorithm.stateFrom_append, Cslib.Streaming.Algorithm.stateFrom_cons,
          Cslib.Streaming.Algorithm.stateFrom_nil, alg1Streaming_update, alg1Streaming_output,
          id_eq]

/-- Unified Theorem 3 bicriteria guarantee covering both monotone (`isMonotone = true`) and
non-monotone (`isMonotone = false`, `k ≥ 2`) cases. -/
theorem alg3_bicriteria [Fintype α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ B ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (isMonotone : Bool)
    (hmode : (isMonotone = true ∧ Monotone g) ∨ (isMonotone = false ∧ 2 ≤ k))
    (hfeas : ∃ s : KSet α k, IsFeasible g τ s)
    (hB_ge : ∀ v : KSet α k, IsOptimalCover g w τ v → v.weight w ≤ B)
    {xs : List α} (hstream : IsStream xs) :
    IsBicriteriaApprox g w τ
      (alg1CostFactor isMonotone ε / (1 - ε))
      ((1 - ε) / alg1RatioDenom isMonotone)
      ((alg3Streaming hk g w τ B ε isMonotone).run xs) := by
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ le_of_lt (hw x)
  obtain ⟨v₀, hv₀⟩ := exists_optimalCover g w τ hfeas
  have hv₀_ne_bot : v₀ ≠ ⊥ := hv₀.1.ne_bot_of_pos hg0 hτ
  have hv₀_supp : v₀.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv₀_ne_bot
    apply KSet.ext
    intro x
    rw [KSet.bot_apply, ← KSet.not_mem_support_iff, hemp]
    exact Finset.notMem_empty x
  have hv₀_pos : 0 < v₀.weight w := by
    obtain ⟨x₀, hx₀⟩ := hv₀_supp
    exact lt_of_lt_of_le (hw x₀) (KSet.le_weight_of_mem_support hw_nonneg hx₀)
  have hv₀_leB : v₀.weight w ≤ B := hB_ge v₀ hv₀
  have hB_pos : 0 < B := lt_of_lt_of_le hv₀_pos hv₀_leB
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1ε_lt1 : 1 - ε < 1 := by linarith
  have hlog1ε_neg : Real.log (1 - ε) < 0 := Real.log_neg h1ε_pos h1ε_lt1
  -- Pick `q ∈ ℕ` with `(1 - ε) * lamQ < w(v₀) ≤ lamQ`, where `lamQ = (1 - ε)^q * B`.
  have hratio_pos : 0 < v₀.weight w / B := div_pos hv₀_pos hB_pos
  have hratio_le1 : v₀.weight w / B ≤ 1 := (div_le_one hB_pos).mpr hv₀_leB
  have hq_real_nonneg : 0 ≤ Real.log (v₀.weight w / B) / Real.log (1 - ε) :=
    div_nonneg_of_nonpos (Real.log_nonpos (le_of_lt hratio_pos) hratio_le1) (le_of_lt hlog1ε_neg)
  set q : ℕ := Nat.floor (Real.log (v₀.weight w / B) / Real.log (1 - ε))
  set lamQ := alg3Guess B ε q
  have hv₀_le_lamQ : v₀.weight w ≤ lamQ := by
    have h1 : Real.log (v₀.weight w / B) ≤ Real.log (1 - ε) * (q : ℝ) := by
      rw [mul_comm (Real.log (1 - ε))]
      exact (le_div_iff_of_neg hlog1ε_neg).mp (Nat.floor_le hq_real_nonneg)
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hratio_pos, ← Real.rpow_def_of_pos h1ε_pos, Real.rpow_natCast] at h2
    exact (div_le_iff₀ hB_pos).mp h2
  have hlamQ_lt : (1 - ε) * lamQ < v₀.weight w := by
    have h1 : Real.log (1 - ε) * ((q : ℝ) + 1) < Real.log (v₀.weight w / B) := by
      rw [mul_comm (Real.log (1 - ε))]
      exact (div_lt_iff_of_neg hlog1ε_neg).mp (Nat.lt_floor_add_one _)
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log hratio_pos, ← Real.rpow_def_of_pos h1ε_pos,
      show (q : ℝ) + 1 = ((q + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_succ'] at h2
    have h3 := (lt_div_iff₀ hB_pos).mp h2
    simpa only [lamQ, alg3Guess, mul_assoc] using h3
  have hlamQ_pos : 0 < lamQ := lt_of_lt_of_le hv₀_pos hv₀_le_lamQ
  -- Apply state invariants to the full stream `xs`.
  set stEnd := (alg3Streaming hk g w τ B ε isMonotone).state xs
  obtain ⟨hκ0, hU_leB, hact_eq, hκ_ge, _, hw_all, hU_wit, hq_track⟩ :=
    alg3_state_invariants (hk := hk) hw hτ hB_pos hε0 hε1 isMonotone q hstream.1
  -- Show `τ ≤ stEnd.kappa * w(v₀)`, hence `0 < stEnd.kappa` and `ε * τ / stEnd.kappa < lamQ`.
  have hτ_le_κv : τ ≤ stEnd.kappa * v₀.weight w := by
    have hgv := ksubmodular_le_kappa_mul_weight hg hg0 hw_nonneg hκ0 (fun x i ↦
      (div_le_iff₀ (hw x)).mp (hκ_ge x (hstream.2 x) i)) v₀
    exact hv₀.1.trans hgv
  have hκ_pos : 0 < stEnd.kappa := by
    by_contra hle
    push Not at hle
    have h0 : stEnd.kappa = 0 := le_antisymm hle hκ0
    rw [h0, zero_mul] at hτ_le_κv
    linarith
  have hL_lt_lamQ : ε * τ / stEnd.kappa < lamQ := by
    rw [div_lt_iff₀ hκ_pos]
    have h1 : τ ≤ stEnd.kappa * lamQ :=
      hτ_le_κv.trans (mul_le_mul_of_nonneg_left hv₀_le_lamQ (le_of_lt hκ_pos))
    nlinarith
  -- Key step: show `stEnd.upper ≤ lamQ` AND there is a valid witness `jStar ∈ stEnd.active`.
  have hxs_ne : xs ≠ [] := by
    obtain ⟨x₀, _⟩ := hv₀_supp
    intro hemp
    have := hstream.2 x₀
    rw [hemp] at this
    exact nomatch this
  have hU_and_wit : stEnd.upper ≤ lamQ ∧
      ∃ jStar ∈ stEnd.active, alg3Guess B ε jStar = stEnd.upper ∧
        (1 - ε) * τ / alg1RatioDenom isMonotone ≤ g (stEnd.sols jStar) := by
    -- If `stEnd.upper < lamQ`, then `stEnd.upper < B`, so `hU_wit` already yields `jStar`!
    by_cases hlt : stEnd.upper < lamQ
    · refine ⟨le_of_lt hlt, ?_⟩
      rcases hU_wit with hUB | hwit
      · exfalso
        have hlam_leB : lamQ ≤ B := by
          simpa only [lamQ, alg3Guess, one_mul] using
            mul_le_mul_of_nonneg_right (pow_le_one₀ (le_of_lt h1ε_pos) (le_of_lt h1ε_lt1))
              (le_of_lt hB_pos)
        linarith
      · exact hwit
    · -- Otherwise `lamQ ≤ stEnd.upper`, so `hq_track` applies!
      push Not at hlt
      rcases hq_track hlt with ⟨hinact, _, _⟩ | ⟨_, _, xs₁, xs₂, hsp, hsk, hrun⟩
      · exfalso
        rcases hinact with h0 | hlt'
        · linarith
        · linarith
      · -- Show `g (stEnd.sols q) ≥ (1 - ε) * τ / r` via Lemma 2 or generalized Lemma 4.
        have hq_good : (1 - ε) * τ / alg1RatioDenom isMonotone ≤ g (stEnd.sols q) := by
          rw [hrun]
          by_cases hbig : ∃ x ∈ xs₂, IsBig g w τ (alg1CostBound isMonotone lamQ ε) x
          · have hA : 0 ≤ alg1CostBound isMonotone lamQ ε :=
              (le_of_lt hlamQ_pos).trans
                (le_alg1CostBound isMonotone (le_of_lt hlamQ_pos) hε0 (le_of_lt hε1))
            have hθ : 0 ≤ alg1Threshold τ lamQ ε :=
              div_nonneg (mul_nonneg (le_of_lt hε0) (le_of_lt hτ)) (le_of_lt hlamQ_pos)
            have hnd2 : xs₂.Nodup := (List.nodup_append.mp (hsp ▸ hstream.1)).2.1
            have hbig_res := alg1_of_exists_big hk g isMonotone hA hθ hw hnd2 hbig
            have hr := one_le_alg1RatioDenom isMonotone
            have hratio : (1 - ε) * τ / alg1RatioDenom isMonotone ≤ τ := by
              rw [div_le_iff₀ (by linarith)]
              nlinarith
            exact hratio.trans hbig_res.2
          · push Not at hbig
            exact alg1_suffix_utility_ge (hk := hk) hg hg0 hw hτ hε0 (le_of_lt hε1) isMonotone
              hmode hv₀.1 hv₀_le_lamQ (hsp ▸ hstream) hsk hbig
        -- Inspect the last step `xs = pre ++ [xLast]`: `q ∈ cand_last`, so `upper' ≤ lamQ`!
        let pre := xs.dropLast
        let xLast := xs.getLast hxs_ne
        have hxs_eq : xs = pre ++ [xLast] := (List.dropLast_append_getLast hxs_ne).symm
        set stPre := (alg3Streaming hk g w τ B ε isMonotone).state pre
        have hstEnd_eq : stEnd = alg3Step hk g w τ B ε isMonotone stPre xLast := by
          dsimp only [stEnd]
          rw [hxs_eq, Cslib.Streaming.Algorithm.state_append,
            Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil]
          rfl
        have hstep_props := alg3UpdateUpper_le g τ B ε isMonotone stEnd.sols
          (alg3ActiveIndices τ B ε stEnd.kappa stPre.upper) stPre.upper
        have hU_le_pre : stEnd.upper ≤ stPre.upper := by
          rw [hstEnd_eq]
          classical
          unfold alg3Step
          dsimp only
          exact (alg3UpdateUpper_le g τ B ε isMonotone _ _ _).1
        have hq_cand : q ∈ alg3ActiveIndices τ B ε stEnd.kappa stPre.upper :=
          (mem_alg3ActiveIndices_iff hτ hB_pos hε0 hε1 q).mpr
            ⟨hκ_pos, le_of_lt hL_lt_lamQ, hlt.trans hU_le_pre⟩
        have hU_le_lamQ : stEnd.upper ≤ lamQ := by
          have h1 : alg3UpdateUpper g τ B ε isMonotone stEnd.sols
              (alg3ActiveIndices τ B ε stEnd.kappa stPre.upper) stPre.upper ≤ lamQ :=
            hstep_props.2.1 q hq_cand hq_good
          have heq_U : stEnd.upper = alg3UpdateUpper g τ B ε isMonotone stEnd.sols
              (alg3ActiveIndices τ B ε stEnd.kappa stPre.upper) stPre.upper := by
            rw [hstEnd_eq]
            rfl
          rwa [← heq_U] at h1
        have hU_eq_lamQ : stEnd.upper = lamQ := le_antisymm hU_le_lamQ hlt
        have hq_act : q ∈ stEnd.active := by
          rw [hact_eq]
          exact (mem_alg3ActiveIndices_iff hτ hB_pos hε0 hε1 q).mpr
            ⟨hκ_pos, le_of_lt hL_lt_lamQ, le_of_eq hU_eq_lamQ.symm⟩
        exact ⟨hU_le_lamQ, q, hq_act, hU_eq_lamQ.symm, hq_good⟩
  obtain ⟨hU_le_lamQ, jStar, hjStar_act, _, hjStar_good⟩ := hU_and_wit
  have hact_ne : stEnd.active.map stEnd.sols ≠ [] := by
    intro hemp
    have hmem : stEnd.sols jStar ∈ stEnd.active.map stEnd.sols := List.mem_map_of_mem hjStar_act
    rw [hemp] at hmem
    exact nomatch hmem
  set out := (alg3Streaming hk g w τ B ε isMonotone).run xs
  have hout_mem : out ∈ stEnd.active.map stEnd.sols := argmaxUtil_mem g hact_ne
  obtain ⟨jOut, hjOut_act, hjOut_eq⟩ := List.mem_map.mp hout_mem
  have hjOut_le_U : alg3Guess B ε jOut ≤ stEnd.upper :=
    ((mem_alg3ActiveIndices_iff hτ hB_pos hε0 hε1 jOut).mp (hact_eq ▸ hjOut_act)).2.2
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · have hv_eq : v₀.weight w = v.weight w :=
      le_antisymm (hv₀.2 v hv.1) (hv.2 v₀ hv₀.1)
    have hcf_nonneg : 0 ≤ alg1CostFactor isMonotone ε :=
      (zero_le_one).trans (one_le_alg1CostFactor isMonotone hε0 (le_of_lt hε1))
    have hlamQ_le : lamQ ≤ v.weight w / (1 - ε) := by
      rw [le_div_iff₀ h1ε_pos, mul_comm, ← hv_eq]
      exact le_of_lt hlamQ_lt
    calc out.weight w
        = (stEnd.sols jOut).weight w := by rw [hjOut_eq]
      _ ≤ alg1CostFactor isMonotone ε * alg3Guess B ε jOut := hw_all jOut
      _ ≤ alg1CostFactor isMonotone ε * lamQ :=
          mul_le_mul_of_nonneg_left (hjOut_le_U.trans hU_le_lamQ) hcf_nonneg
      _ ≤ alg1CostFactor isMonotone ε * (v.weight w / (1 - ε)) :=
          mul_le_mul_of_nonneg_left hlamQ_le hcf_nonneg
      _ = alg1CostFactor isMonotone ε / (1 - ε) * v.weight w := by ring
  · have hle : g (stEnd.sols jStar) ≤ g out :=
      le_argmaxUtil g (List.mem_map_of_mem hjStar_act)
    have hgood' : (1 - ε) / alg1RatioDenom isMonotone * τ ≤ g (stEnd.sols jStar) := by
      simpa only [div_mul_eq_mul_div] using hjStar_good
    exact hgood'.trans hle

/-- **Theorem 3 (Monotone bicriteria ratio)** (`thm3` in `main.tex`, lines 734–736):
Algorithm 3 is a `((3 - ε) / (2 * ε * (1 - ε)), (1 - ε) / 2)`-bicriteria approximation for
monotone $k$-submodular functions when `w(v) ≤ B`. -/
theorem theorem3_monotone [Fintype α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0) (hmono : Monotone g)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ B ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfeas : ∃ s : KSet α k, IsFeasible g τ s)
    (hB_ge : ∀ v : KSet α k, IsOptimalCover g w τ v → v.weight w ≤ B)
    {xs : List α} (hstream : IsStream xs) :
    IsBicriteriaApprox g w τ ((3 - ε) / (2 * ε * (1 - ε))) ((1 - ε) / 2)
      ((alg3Streaming hk g w τ B ε true).run xs) := by
  have h := alg3_bicriteria (hk := hk) hg hg0 hw hτ hε0 hε1 true (Or.inl ⟨rfl, hmono⟩)
    hfeas hB_ge hstream
  simpa only [alg1CostFactor_true, alg1RatioDenom_true, div_div] using h

/-- **Theorem 3 (Non-monotone bicriteria ratio)** (`thm3` in `main.tex`, lines 734–736):
Algorithm 3 is a `((4 - ε) / (3 * ε * (1 - ε)), (1 - ε) / 3)`-bicriteria approximation for
(possibly non-monotone) $k$-submodular functions with `k ≥ 2` when `w(v) ≤ B`. -/
theorem theorem3_nonmonotone [Fintype α] [DecidableEq α] (hk2 : 2 ≤ k)
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ B ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfeas : ∃ s : KSet α k, IsFeasible g τ s)
    (hB_ge : ∀ v : KSet α k, IsOptimalCover g w τ v → v.weight w ≤ B)
    {xs : List α} (hstream : IsStream xs) :
    IsBicriteriaApprox g w τ ((4 - ε) / (3 * ε * (1 - ε))) ((1 - ε) / 3)
      ((alg3Streaming (by omega : 0 < k) g w τ B ε false).run xs) := by
  have h := alg3_bicriteria (hk := by omega) hg hg0 hw hτ hε0 hε1 false (Or.inr ⟨rfl, hk2⟩)
    hfeas hB_ge hstream
  simpa only [alg1CostFactor_false, alg1RatioDenom_false, div_div] using h

/-- Positivity of `κ = max_{x, i} g((x, i)) / w(x)` and `ε * τ / (B * κ) ≤ 1` whenever a
feasible solution `v` satisfies `w(v) ≤ B`. -/
theorem alg3_kappa_pos_and_ratio_le [Fintype α] [Nonempty α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ B ε : ℝ} (hτ : 0 < τ) (hε1 : ε < 1)
    {v : KSet α k} (hv_feas : IsFeasible g τ v) (hv_leB : v.weight w ≤ B) :
    let κ := alg3MaxDensity hk g w
    0 < κ ∧ 0 < B ∧ ε * τ / (B * κ) ≤ 1 := by
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ le_of_lt (hw x)
  have hv_ne_bot : v ≠ ⊥ := hv_feas.ne_bot_of_pos hg0 hτ
  have hv_pos : 0 < v.weight w := by
    have hsupp : v.support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hv_ne_bot
      apply KSet.ext
      intro x
      rw [KSet.bot_apply, ← KSet.not_mem_support_iff, hemp]
      exact Finset.notMem_empty x
    obtain ⟨x₀, hx₀⟩ := hsupp
    exact lt_of_lt_of_le (hw x₀) (KSet.le_weight_of_mem_support hw_nonneg hx₀)
  have hB_pos : 0 < B := lt_of_lt_of_le hv_pos hv_leB
  set κ := alg3MaxDensity hk g w
  have hκ_nonneg : 0 ≤ κ := by
    by_contra hlt
    push Not at hlt
    have hgv := ksubmodular_le_sum_singletons hg hg0 v
    have hsum_le : ∑ x ∈ v.support, (v x).elim 0 (fun i ↦ g (KSet.single x i)) ≤ 0 := by
      refine Finset.sum_nonpos fun x _ ↦ ?_
      cases hvx : v x with
      | none => exact le_rfl
      | some i =>
        simp only [Option.elim_some]
        have hd := le_alg3MaxDensity hk g w x i
        have hlt0 : g (KSet.single x i) / w x < 0 := lt_of_le_of_lt hd hlt
        have hlt1 : g (KSet.single x i) < 0 * w x := (div_lt_iff₀ (hw x)).mp hlt0
        linarith
    have hτv : τ ≤ g v := hv_feas
    linarith
  have hτ_le_κB : τ ≤ κ * B := by
    have hgv := ksubmodular_le_kappa_mul_weight hg hg0 hw_nonneg hκ_nonneg
      (fun x i ↦ (div_le_iff₀ (hw x)).mp (le_alg3MaxDensity hk g w x i)) v
    have hτv : τ ≤ g v := hv_feas
    exact hτv.trans (hgv.trans (mul_le_mul_of_nonneg_left hv_leB hκ_nonneg))
  have hκ_pos : 0 < κ := by
    by_contra hle
    push Not at hle
    have h0 : κ = 0 := le_antisymm hle hκ_nonneg
    rw [h0, zero_mul] at hτ_le_κB
    linarith
  refine ⟨hκ_pos, hB_pos, ?_⟩
  rw [div_le_one (mul_pos hB_pos hκ_pos)]
  nlinarith

/-- **Theorem 3 (Memory complexity)** (`thm3` in `main.tex`, lines 735, 748, 754): at every
duplicate-free prefix `pre`, Algorithm 3 stores at most `⌊ln(ε τ / (B κ)) / ln(1 - ε)⌋ + 1`
active guesses, using at most `n * (ln(ε τ / (B κ)) / ln(1 - ε) + 1)` memory. -/
theorem theorem3_memory_le [Fintype α] [Nonempty α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ B ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (isMonotone : Bool) {v : KSet α k} (hv_feas : IsFeasible g τ v) (hv_leB : v.weight w ≤ B)
    {pre : List α} (hnd : pre.Nodup) :
    let κ := alg3MaxDensity hk g w
    (alg3StateMemory ((alg3Streaming hk g w τ B ε isMonotone).state pre) : ℝ) ≤
      (Fintype.card α : ℝ) *
        (Real.log (ε * τ / (B * κ)) / Real.log (1 - ε) + 1) := by
  set κ := alg3MaxDensity hk g w
  obtain ⟨hκ_pos, hB_pos, hfrac_le⟩ :=
    alg3_kappa_pos_and_ratio_le (hk := hk) hg hg0 hw hτ hε1 hv_feas hv_leB
  set st := (alg3Streaming hk g w τ B ε isMonotone).state pre
  have hst_κ_le : st.kappa ≤ κ := by
    dsimp only [st]
    induction pre using List.reverseRecOn with
    | nil => exact le_of_lt hκ_pos
    | append_singleton p x ih =>
      have hnd_p : p.Nodup := (List.nodup_append.mp hnd).1
      have hst' : (alg3Streaming hk g w τ B ε isMonotone).state (p ++ [x]) =
          alg3Step hk g w τ B ε isMonotone
            ((alg3Streaming hk g w τ B ε isMonotone).state p) x := by
        rw [Cslib.Streaming.Algorithm.state_append, Cslib.Streaming.Algorithm.stateFrom_cons,
          Cslib.Streaming.Algorithm.stateFrom_nil]
        rfl
      rw [hst']
      classical
      unfold alg3Step
      dsimp only
      exact max_le (ih hnd_p) (le_alg3MaxDensity hk g w x _)
  have hact_len : st.active.length ≤ alg3MaxIdx τ B ε κ + 1 := by
    cases pre using List.reverseRecOn with
    | nil =>
      change ([] : List ℕ).length ≤ _
      simp only [List.length_nil, Nat.zero_le]
    | append_singleton p x =>
      have heq : st.active = alg3ActiveIndices τ B ε st.kappa st.upper := by
        dsimp only [st]
        rw [Cslib.Streaming.Algorithm.state_append, Cslib.Streaming.Algorithm.stateFrom_cons,
          Cslib.Streaming.Algorithm.stateFrom_nil]
        rfl
      rw [heq]
      exact length_alg3ActiveIndices_le hτ hB_pos hε0 hε1 hκ_pos hst_κ_le
  have hmem_nat : alg3StateMemory st ≤ Fintype.card α * (alg3MaxIdx τ B ε κ + 1) := by
    dsimp only [alg3StateMemory]
    have hsum_le : ∀ l : List ℕ, (l.map fun j ↦ (st.sols j).support.card).sum ≤
        Fintype.card α * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
        have hhd := (st.sols hd).card_support_le
        omega
    exact (hsum_le st.active).trans (Nat.mul_le_mul_left _ hact_len)
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1ε_lt1 : 1 - ε < 1 := by linarith
  have hlog1ε_neg : Real.log (1 - ε) < 0 := Real.log_neg h1ε_pos h1ε_lt1
  have hquot_nonneg : 0 ≤ Real.log (ε * τ / (B * κ)) / Real.log (1 - ε) :=
    div_nonneg_of_nonpos
      (Real.log_nonpos (le_of_lt (div_pos (mul_pos hε0 hτ) (mul_pos hB_pos hκ_pos))) hfrac_le)
      (le_of_lt hlog1ε_neg)
  have hidx_le : (alg3MaxIdx τ B ε κ : ℝ) + 1 ≤
      Real.log (ε * τ / (B * κ)) / Real.log (1 - ε) + 1 := by
    dsimp only [alg3MaxIdx]
    linarith [Nat.floor_le hquot_nonneg]
  calc (alg3StateMemory st : ℝ)
      ≤ ((Fintype.card α * (alg3MaxIdx τ B ε κ + 1) : ℕ) : ℝ) := by exact_mod_cast hmem_nat
    _ = (Fintype.card α : ℝ) * ((alg3MaxIdx τ B ε κ : ℝ) + 1) := by push_cast; ring
    _ ≤ (Fintype.card α : ℝ) * (Real.log (ε * τ / (B * κ)) / Real.log (1 - ε) + 1) :=
        mul_le_mul_of_nonneg_left hidx_le (Nat.cast_nonneg _)

/-- Off-by-one witness for Theorem 3 (`main.tex`, lines 735, 748): when `τ = 1`, `B = 1`,
`ε = 1 / 2`, and `κ = 1`, `ln(ε τ / (B κ)) / ln(1 - ε) = 1`, whereas `Λ` contains `2` guesses
(`j = 0` with `λ₀ = 1` and `j = 1` with `λ₁ = 1/2`), illustrating why the exact count has a `+ 1`
(matching the `O(·)` statement in the Conclusion, `main.tex:754`). -/
theorem alg3_guess_count_off_by_one :
    Real.log ((1 / 2 : ℝ) * 1 / (1 * 1)) / Real.log (1 - (1 / 2 : ℝ)) = 1 ∧
      (alg3ActiveIndices 1 1 (1 / 2) 1 1).length = 2 := by
  have hlog : Real.log ((1 / 2 : ℝ) * 1 / (1 * 1)) / Real.log (1 - (1 / 2 : ℝ)) = 1 := by
    have hnum : ((1 / 2 : ℝ) * 1 / (1 * 1)) = 1 - (1 / 2 : ℝ) := by norm_num
    rw [hnum, div_self]
    exact ne_of_lt (Real.log_neg (by norm_num) (by norm_num))
  refine ⟨hlog, ?_⟩
  have hidx : alg3MaxIdx 1 1 (1 / 2) 1 = 1 := by
    dsimp only [alg3MaxIdx]
    rw [hlog]
    exact Nat.floor_one
  classical
  unfold alg3ActiveIndices
  have hnot : ¬((1 : ℝ) ≤ 0 ∨ (1 : ℝ) < 1 / 2 * 1 / 1) := by norm_num
  rw [ite_eq_right hnot, hidx]
  have h0 : decide ((1 / 2 : ℝ) * 1 / 1 ≤ alg3Guess 1 (1 / 2) 0 ∧
      alg3Guess 1 (1 / 2) 0 ≤ 1) = true := by
    rw [decide_eq_true_eq]
    dsimp only [alg3Guess]
    norm_num
  have h1 : decide ((1 / 2 : ℝ) * 1 / 1 ≤ alg3Guess 1 (1 / 2) 1 ∧
      alg3Guess 1 (1 / 2) 1 ≤ 1) = true := by
    rw [decide_eq_true_eq]
    dsimp only [alg3Guess]
    norm_num
  simp only [show (1 + 1 : ℕ) = 2 from rfl, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.filter_cons, List.filter_nil, h0, h1, ite_true, List.length_cons,
    List.length_nil]

end Alg3Analysis

/-! ## `Cslib.FreeM` per-element query complexity for Algorithm 3 -/

section Alg3Query

variable {α : Type} {k : ℕ}

/-- State for the query-monad version of Algorithm 3, caching `vals j = g (sols j)`. -/
structure Alg3QueryState (α : Type) (k : ℕ) extends Alg3State α k where
  /-- Cached oracle values `g (sols j)`. -/
  vals : ℕ → ℝ

/-- Sequential query-monad inner loop of Algorithm 3 across `cand : List ℕ` sharing a single
pre-queried singleton optimum `(i₁, v₁)`. -/
noncomputable def alg3LoopQuery [Fintype α] [DecidableEq α] (hk : 0 < k) (w : α → ℝ)
    (τ B ε : ℝ) (isMonotone : Bool) (x : α) (i₁ : Fin k) (v₁ : ℝ) :
    List ℕ → (ℕ → KSet α k) → (ℕ → ℝ) → ℝ →
      Cslib.FreeM (KValueQuery α k ℝ) ((ℕ → KSet α k) × (ℕ → ℝ) × ℝ)
  | [], sols, vals, u => pure (sols, vals, u)
  | j :: rest, sols, vals, u => do
    let (s', v') ← alg1StepQueryWithSingleton hk w τ (alg3Guess B ε j) ε isMonotone
      (sols j) (vals j) x i₁ v₁
    let sols' := fun idx ↦ if idx = j then s' else sols idx
    let vals' := fun idx ↦ if idx = j then v' else vals idx
    let u' := by
      classical
      exact if (1 - ε) * τ / alg1RatioDenom isMonotone ≤ v' then
        min u (alg3Guess B ε j)
      else u
    alg3LoopQuery hk w τ B ε isMonotone x i₁ v₁ rest sols' vals' u'

/-- Query-monad one-element transition of Algorithm 3 (`AL3`). -/
noncomputable def alg3StepQuery [Fintype α] [DecidableEq α] (hk : 0 < k) (w : α → ℝ)
    (τ B ε : ℝ) (isMonotone : Bool) (st : Alg3QueryState α k) (x : α) :
    Cslib.FreeM (KValueQuery α k ℝ) (Alg3QueryState α k) := do
  let (i₁, v₁) ← argmaxQuery hk (fun i ↦ KSet.single x i)
  let kappa' := max st.kappa (v₁ / w x)
  let cand := alg3ActiveIndices τ B ε kappa' st.upper
  let (sols', vals', upper') ←
    alg3LoopQuery hk w τ B ε isMonotone x i₁ v₁ cand st.sols st.vals st.upper
  let active' := alg3ActiveIndices τ B ε kappa' upper'
  pure ⟨⟨kappa', upper', active', sols'⟩, vals'⟩

private theorem eval_alg3LoopQuery [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ B ε : ℝ) (isMonotone : Bool) (x : α)
    (l : List ℕ) (hnd : l.Nodup) (sols : ℕ → KSet α k) (u : ℝ) :
    let i₁ := argmaxFin hk (fun i ↦ g (KSet.single x i))
    let res := (alg3LoopQuery hk w τ B ε isMonotone x i₁ (g (KSet.single x i₁)) l sols
      (fun j ↦ g (sols j)) u).eval (KValueQuery.oracleOf g)
    let solsFinal : ℕ → KSet α k := fun j ↦
      if j ∈ l then alg1Step hk g w τ (alg3Guess B ε j) ε isMonotone (sols j) x else sols j
    res.1 = solsFinal ∧
      res.2.1 = (fun j ↦ g (solsFinal j)) ∧
      res.2.2 = alg3UpdateUpper g τ B ε isMonotone solsFinal l u := by
  induction l generalizing sols u with
  | nil =>
    refine ⟨?_, ?_, rfl⟩
    · funext j; simp only [alg3LoopQuery, Cslib.FreeM.eval_pure, List.not_mem_nil, ite_false]
    · funext j; simp only [alg3LoopQuery, Cslib.FreeM.eval_pure, List.not_mem_nil, ite_false]
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    dsimp only at ih ⊢
    simp only [alg3LoopQuery, Cslib.FreeM.eval_bind, eval_alg1StepQueryWithSingleton]
    set s' := alg1Step hk g w τ (alg3Guess B ε hd) ε isMonotone (sols hd) x
    set sols1 : ℕ → KSet α k := fun idx ↦ if idx = hd then s' else sols idx
    have hvals1 : (fun idx ↦ if idx = hd then g s' else g (sols idx)) =
        fun idx ↦ g (sols1 idx) := by
      funext idx
      dsimp only [sols1]
      split_ifs <;> rfl
    rw [hvals1]
    set u' := by
      classical
      exact if (1 - ε) * τ / alg1RatioDenom isMonotone ≤ g s' then
        min u (alg3Guess B ε hd) else u
    obtain ⟨h1, h2, h3⟩ := ih hnd.2 sols1 u'
    have hsols_eq :
        (fun j ↦ if j ∈ tl then alg1Step hk g w τ (alg3Guess B ε j) ε isMonotone (sols1 j) x
          else sols1 j) =
        (fun j ↦ if j ∈ hd :: tl then alg1Step hk g w τ (alg3Guess B ε j) ε isMonotone (sols j) x
          else sols j) := by
      funext j
      by_cases hj : j = hd
      · subst hj
        simp only [hnd.1, ite_false, List.mem_cons_self, ite_true, sols1, s']
      · simp only [List.mem_cons, hj, false_or, sols1, ite_false]
    refine ⟨h1.trans hsols_eq, ?_, ?_⟩
    · rw [h2]
      funext j
      exact congrArg g (congrFun hsols_eq j)
    · rw [h3, hsols_eq]
      classical
      simp only [alg3UpdateUpper, List.mem_cons_self, ite_true]
      rfl

/-- `alg3StepQuery` matches `alg3Step` under `KValueQuery.oracleOf g` and maintains cached
values. -/
theorem eval_alg3StepQuery [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ B ε : ℝ) (isMonotone : Bool) (st : Alg3State α k) (x : α) :
    let qst : Alg3QueryState α k := ⟨st, fun j ↦ g (st.sols j)⟩
    let res := (alg3StepQuery hk w τ B ε isMonotone qst x).eval (KValueQuery.oracleOf g)
    res.toAlg3State = alg3Step hk g w τ B ε isMonotone st x ∧
      res.vals = fun j ↦ g (res.sols j) := by
  dsimp only
  simp only [alg3StepQuery, Cslib.FreeM.eval_bind, eval_argmaxQuery, Cslib.FreeM.eval_pure]
  set i₁ := argmaxFin hk (fun i ↦ g (KSet.single x i))
  set kappa' := max st.kappa (g (KSet.single x i₁) / w x)
  set cand := alg3ActiveIndices τ B ε kappa' st.upper
  have hcand_nd : cand.Nodup := by
    classical
    dsimp only [cand, alg3ActiveIndices]
    split_ifs
    · exact List.nodup_nil
    · exact List.Nodup.filter _ List.nodup_range
  obtain ⟨h1, h2, h3⟩ := eval_alg3LoopQuery hk g w τ B ε isMonotone x cand hcand_nd st.sols st.upper
  refine ⟨?_, ?_⟩
  · classical
    unfold alg3Step
    dsimp only
    rw [h1, h3]
  · rw [h2, h1]

private theorem countQueries_alg3LoopQuery_le [Fintype α] [DecidableEq α] (hk : 0 < k)
    (oracle : {ι : Type} → KValueQuery α k ℝ ι → ι) (w : α → ℝ) (τ B ε : ℝ)
    (isMonotone : Bool) (x : α) (i₁ : Fin k) (v₁ : ℝ)
    (l : List ℕ) (sols : ℕ → KSet α k) (vals : ℕ → ℝ) (u : ℝ) :
    (alg3LoopQuery hk w τ B ε isMonotone x i₁ v₁ l sols vals u).countQueries oracle ≤
      k * l.length := by
  induction l generalizing sols vals u with
  | nil =>
    simp only [alg3LoopQuery, Cslib.FreeM.countQueries_pure, List.length_nil, mul_zero, le_refl]
  | cons hd tl ih =>
    simp only [alg3LoopQuery, Cslib.FreeM.countQueries_bind, List.length_cons, Nat.mul_succ]
    set res := (alg1StepQueryWithSingleton hk w τ (alg3Guess B ε hd) ε isMonotone
      (sols hd) (vals hd) x i₁ v₁).eval oracle
    have h1 := countQueries_alg1StepQueryWithSingleton_le hk oracle w τ (alg3Guess B ε hd) ε
      isMonotone (sols hd) (vals hd) x i₁ v₁
    have h2 := ih (fun idx ↦ if idx = hd then res.1 else sols idx)
      (fun idx ↦ if idx = hd then res.2 else vals idx)
      (by classical
          exact if (1 - ε) * τ / alg1RatioDenom isMonotone ≤ res.2 then
            min u (alg3Guess B ε hd) else u)
    omega

/-- **Theorem 3 (Per-element query complexity)** (`thm3` in `main.tex`, lines 735, 748, 754):
processing an arriving element `x` in Algorithm 3 makes at most `k * (|Λ| + 1)` oracle queries,
hence at most `k * (ln(ε τ / (B κ)) / ln(1 - ε) + 2)` queries per element. -/
theorem theorem3_queries_per_elem_le [Fintype α] [Nonempty α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ B ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (isMonotone : Bool) {v : KSet α k} (hv_feas : IsFeasible g τ v) (hv_leB : v.weight w ≤ B)
    (st : Alg3QueryState α k) (hκ_le : st.kappa ≤ alg3MaxDensity hk g w) (x : α) :
    let κ := alg3MaxDensity hk g w
    ((alg3StepQuery hk w τ B ε isMonotone st x).countQueries (KValueQuery.oracleOf g) : ℝ) ≤
      (k : ℝ) * (Real.log (ε * τ / (B * κ)) / Real.log (1 - ε) + 2) := by
  set κ := alg3MaxDensity hk g w
  obtain ⟨hκ_pos, hB_pos, hfrac_le⟩ :=
    alg3_kappa_pos_and_ratio_le (hk := hk) hg hg0 hw hτ hε1 hv_feas hv_leB
  have hkappa'_le : max st.kappa (g (KSet.single x (argmaxFin hk fun i ↦ g (KSet.single x i))) /
      w x) ≤ κ :=
    max_le hκ_le (le_alg3MaxDensity hk g w x _)
  have hcand_len : (alg3ActiveIndices τ B ε
      (max st.kappa (g (KSet.single x (argmaxFin hk fun i ↦ g (KSet.single x i))) / w x))
      st.upper).length ≤ alg3MaxIdx τ B ε κ + 1 :=
    length_alg3ActiveIndices_le hτ hB_pos hε0 hε1 hκ_pos hkappa'_le
  have hnat :
      (alg3StepQuery hk w τ B ε isMonotone st x).countQueries (KValueQuery.oracleOf g) ≤
        k * (alg3MaxIdx τ B ε κ + 2) := by
    simp only [alg3StepQuery, Cslib.FreeM.countQueries_bind, countQueries_argmaxQuery,
      eval_argmaxQuery, Cslib.FreeM.countQueries_pure, add_zero]
    have hloop := countQueries_alg3LoopQuery_le hk (KValueQuery.oracleOf g) w τ B ε isMonotone x
      (argmaxFin hk fun i ↦ g (KSet.single x i))
      (g (KSet.single x (argmaxFin hk fun i ↦ g (KSet.single x i))))
      (alg3ActiveIndices τ B ε
        (max st.kappa (g (KSet.single x (argmaxFin hk fun i ↦ g (KSet.single x i))) / w x))
        st.upper)
      st.sols st.vals st.upper
    have hmul : k * (alg3ActiveIndices τ B ε
        (max st.kappa (g (KSet.single x (argmaxFin hk fun i ↦ g (KSet.single x i))) / w x))
        st.upper).length ≤ k * (alg3MaxIdx τ B ε κ + 1) :=
      Nat.mul_le_mul_left k hcand_len
    have : k + k * (alg3MaxIdx τ B ε κ + 1) = k * (alg3MaxIdx τ B ε κ + 2) := by ring
    omega
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1ε_lt1 : 1 - ε < 1 := by linarith
  have hlog1ε_neg : Real.log (1 - ε) < 0 := Real.log_neg h1ε_pos h1ε_lt1
  have hquot_nonneg : 0 ≤ Real.log (ε * τ / (B * κ)) / Real.log (1 - ε) :=
    div_nonneg_of_nonpos
      (Real.log_nonpos (le_of_lt (div_pos (mul_pos hε0 hτ) (mul_pos hB_pos hκ_pos))) hfrac_le)
      (le_of_lt hlog1ε_neg)
  have hidx_le : (alg3MaxIdx τ B ε κ : ℝ) + 2 ≤
      Real.log (ε * τ / (B * κ)) / Real.log (1 - ε) + 2 := by
    dsimp only [alg3MaxIdx]
    linarith [Nat.floor_le hquot_nonneg]
  calc ((alg3StepQuery hk w τ B ε isMonotone st x).countQueries (KValueQuery.oracleOf g) : ℝ)
      ≤ ((k * (alg3MaxIdx τ B ε κ + 2) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (k : ℝ) * ((alg3MaxIdx τ B ε κ : ℝ) + 2) := by push_cast; ring
    _ ≤ (k : ℝ) * (Real.log (ε * τ / (B * κ)) / Real.log (1 - ε) + 2) :=
        mul_le_mul_of_nonneg_left hidx_le (Nat.cast_nonneg _)

end Alg3Query

end Papers.arxiv_2312_03593
