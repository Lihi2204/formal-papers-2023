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

public import CslibFrontier.Computability.Streaming.MultiPass
public import Papers.arxiv_2312_03593.Algorithm1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: The 2-Pass Streaming Algorithm (Algorithm 2 & Theorem 2)

This module formalizes Section 4 of `arXiv:2312.03593` (`main.tex`,
lines 604–666):

* **Algorithm 2** (`AL2`, lines 615–649) instantiated as a deterministic 2-pass streaming
  algorithm `Cslib.Streaming.MultiPass` (`alg2MultiPass`), executed via `alg2MultiPass.run 2 xs`.
* **Pass-2 query-monad step** (`alg2Pass2StepQuery`) over `Cslib.FreeM (KValueQuery α k ℝ)`,
  matching `alg2MultiPass.update` under `KValueQuery.oracleOf g` and proving the per-element
  oracle query bound `≤ k * (⌊ln(γ/n) / ln(1 - ε)⌋ + 2)`.
* **Theorem 2** (`thm2`, lines 650–666):
  - `theorem2_monotone`: `((3 - ε) / (2 * ε * (1 - ε)), (1 - ε) / 2)`-bicriteria approximation.
  - `theorem2_nonmonotone`: `((4 - ε) / (3 * ε * (1 - ε)), (1 - ε) / 3)`-bicriteria approximation
    for `k ≥ 2`.
  - `theorem2_memory_le`: memory bound `≤ n * (ln(γ/n) / ln(1 - ε) + 1)` across all active guesses.
  - `theorem2_queries_per_elem_le`: per-element query bound
    `≤ k * (ln(γ/n) / ln(1 - ε) + 2)`.
-/

public section

namespace Papers.arxiv_2312_03593

universe u

section Alg2Def

variable {α : Type u} {k : ℕ}

/-- Number of guesses `⌊ln(γ / n) / ln(1 - ε)⌋ + 1` in `Λ = {(1 - ε)^j n w_max | j = 0..l}`
(`main.tex`, lines 640–643), where `γ = wMin / wMax`. -/
noncomputable def alg2NumGuesses (wMin wMax ε : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (Real.log ((wMin / wMax) / (n : ℝ)) / Real.log (1 - ε)) + 1

/-- The `j`-th guess `λ_j = (1 - ε)^j * n * w_max` (`main.tex`, line 645). -/
@[expose] noncomputable def alg2Guess (wMax ε : ℝ) (n j : ℕ) : ℝ :=
  (1 - ε) ^ j * (n : ℝ) * wMax

/-- State of the 2-pass streaming Algorithm 2 (`AL2`). -/
inductive Alg2State (α : Type u) (k : ℕ) where
  /-- Pass 1: running `(w_min, w_max)` (initially `none`) and element count `n`. -/
  | pass1 (bounds : Option (ℝ × ℝ)) (count : ℕ)
  /-- Pass 2: parallel `(guess λ_j, current solution x_j)` instances. -/
  | pass2 (instances : List (ℝ × KSet α k))

/-- Total number of stored ground-set elements across all parallel Algorithm 1 instances in an
`Alg2State`. -/
def alg2StateMemory [Fintype α] : Alg2State α k → ℕ
  | .pass1 _ _ => 0
  | .pass2 insts => (insts.map fun p ↦ p.2.support.card).sum

/-- Helper choosing a minimum-weight $k$-set from a list, returning `best` on empty. -/
private noncomputable def argminWeightAux [Fintype α] (w : α → ℝ) :
    List (KSet α k) → KSet α k → KSet α k
  | [], best => best
  | s :: rest, best => by
    classical
    exact argminWeightAux w rest (if s.weight w < best.weight w then s else best)

private theorem argminWeightAux_mem [Fintype α] (w : α → ℝ) (l : List (KSet α k))
    (best : KSet α k) :
    argminWeightAux w l best = best ∨ argminWeightAux w l best ∈ l := by
  induction l generalizing best with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    classical
    simp only [argminWeightAux]
    split_ifs with hlt
    · rcases ih a with h | h
      · exact Or.inr (by rw [h]; exact List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem a h)
    · rcases ih best with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem a h)

private theorem argminWeightAux_le [Fintype α] (w : α → ℝ) (l : List (KSet α k))
    (best : KSet α k) :
    (argminWeightAux w l best).weight w ≤ best.weight w ∧
      ∀ s ∈ l, (argminWeightAux w l best).weight w ≤ s.weight w := by
  induction l generalizing best with
  | nil => exact ⟨le_rfl, fun _ h ↦ nomatch h⟩
  | cons a rest ih =>
    classical
    simp only [argminWeightAux]
    set next := if a.weight w < best.weight w then a else best
    have hnext_best : next.weight w ≤ best.weight w := by
      dsimp only [next]
      split_ifs with h
      · exact le_of_lt h
      · exact le_rfl
    have hnext_a : next.weight w ≤ a.weight w := by
      dsimp only [next]
      split_ifs with h
      · exact le_rfl
      · exact le_of_not_gt h
    obtain ⟨h1, h2⟩ := ih next
    refine ⟨h1.trans hnext_best, fun s hs ↦ ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact h1.trans hnext_a
    · exact h2 s hs'

/-- Minimum-weight element of a list of $k$-sets, or `⊥` if empty. -/
noncomputable def argminWeight [Fintype α] (w : α → ℝ) : List (KSet α k) → KSet α k
  | [] => ⊥
  | s :: rest => argminWeightAux w rest s

/-- If `l` is nonempty, `argminWeight w l` belongs to `l`. -/
theorem argminWeight_mem [Fintype α] (w : α → ℝ) {l : List (KSet α k)} (hl : l ≠ []) :
    argminWeight w l ∈ l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a rest =>
    simp only [argminWeight]
    rcases argminWeightAux_mem w rest a with h | h
    · rw [h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a h

/-- `argminWeight w l` has weight at most that of every element of `l`. -/
theorem argminWeight_le [Fintype α] (w : α → ℝ) {l : List (KSet α k)} {s : KSet α k}
    (hs : s ∈ l) : (argminWeight w l).weight w ≤ s.weight w := by
  cases l with
  | nil => exact nomatch hs
  | cons a rest =>
    simp only [argminWeight]
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact (argminWeightAux_le w rest s).1
    · exact (argminWeightAux_le w rest a).2 s hs'

private noncomputable def alg2PropBool (P : Prop) : Bool := by
  classical
  exact decide P

/-- **Algorithm 2** (`AL2` in `main.tex`, lines 615–649) as a deterministic 2-pass streaming
algorithm `Cslib.Streaming.MultiPass`. Pass 1 computes `w_min`, `w_max`, and `n`; `endPass`
builds `Λ`; Pass 2 runs Algorithm 1 in parallel for all `λ_j ∈ Λ`; `output` selects the
minimum-weight solution in `H = {x_j | g(x_j) ≥ (1 - ε) τ / r}`. -/
noncomputable def alg2MultiPass [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ ε : ℝ) (isMonotone : Bool) :
    Cslib.Streaming.MultiPass (Alg2State α k) α (KSet α k) where
  init := .pass1 none 0
  update q x :=
    match q with
    | .pass1 none n => .pass1 (some (w x, w x)) (n + 1)
    | .pass1 (some (lo, hi)) n => .pass1 (some (min lo (w x), max hi (w x))) (n + 1)
    | .pass2 insts =>
        .pass2 (insts.map fun p ↦ (p.1, alg1Step hk g w τ p.1 ε isMonotone p.2 x))
  endPass q :=
    match q with
    | .pass1 none _ => .pass2 []
    | .pass1 (some (wMin, wMax)) n =>
        .pass2 ((List.range (alg2NumGuesses wMin wMax ε n)).map fun j ↦
          (alg2Guess wMax ε n j, ⊥))
    | .pass2 insts => .pass2 insts
  output q :=
    match q with
    | .pass1 _ _ => ⊥
    | .pass2 insts =>
        let H := (insts.map Prod.snd).filter fun s ↦
          alg2PropBool ((1 - ε) * τ / alg1RatioDenom isMonotone ≤ g s)
        argminWeight w H

end Alg2Def

/-! ## Pass-1, Pass-2, and memory lemmas for Algorithm 2 -/

section Alg2Analysis

variable {α : Type u} {k : ℕ}

/-- Helper characterizing Pass-1 folding of `(w_min, w_max, count)`. -/
private theorem alg2_pass1_stateFrom [Fintype α] [DecidableEq α] (hk : 0 < k)
    (g : KSet α k → ℝ) (w : α → ℝ) (τ ε : ℝ) (isMonotone : Bool)
    (lo hi : ℝ) (n : ℕ) (l : List α) :
    ∃ lo' hi' : ℝ,
      (alg2MultiPass hk g w τ ε isMonotone).stateFrom (.pass1 (some (lo, hi)) n) l =
        .pass1 (some (lo', hi')) (n + l.length) ∧
      lo' ≤ lo ∧ hi ≤ hi' ∧
      (∀ x ∈ l, lo' ≤ w x ∧ w x ≤ hi') ∧
      (lo' = lo ∨ ∃ x ∈ l, lo' = w x) ∧
      (hi' = hi ∨ ∃ x ∈ l, hi' = w x) := by
  induction l generalizing lo hi n with
  | nil =>
    exact ⟨lo, hi, by simp only [Cslib.Streaming.Algorithm.stateFrom_nil, List.length_nil,
      add_zero], le_rfl, le_rfl, (fun _ h ↦ nomatch h), Or.inl rfl, Or.inl rfl⟩
  | cons a rest ih =>
    simp only [Cslib.Streaming.Algorithm.stateFrom_cons, alg2MultiPass, List.length_cons]
    obtain ⟨lo', hi', hst, hlo_le, hhi_le, hmem, hlo_eq, hhi_eq⟩ :=
      ih (min lo (w a)) (max hi (w a)) (n + 1)
    refine ⟨lo', hi', ?_, hlo_le.trans (min_le_left _ _), (le_max_left _ _).trans hhi_le, ?_,
      ?_, ?_⟩
    · rw [show n + (rest.length + 1) = n + 1 + rest.length by omega]
      exact hst
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hlo_le.trans (min_le_right _ _), (le_max_right _ _).trans hhi_le⟩
      · exact hmem x hx'
    · rcases hlo_eq with hmin | ⟨x, hx, rfl⟩
      · rcases min_choice lo (w a) with h | h
        · exact Or.inl (hmin.trans h)
        · exact Or.inr ⟨a, List.mem_cons_self .., hmin.trans h⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, rfl⟩
    · rcases hhi_eq with hmax | ⟨x, hx, rfl⟩
      · rcases max_choice hi (w a) with h | h
        · exact Or.inl (hmax.trans h)
        · exact Or.inr ⟨a, List.mem_cons_self .., hmax.trans h⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, rfl⟩

/-- After Pass 1 over a nonempty stream `xs`, `passes xs 1` initializes `pass2` with exact
`w_min = min_{x ∈ xs} w(x)`, `w_max = max_{x ∈ xs} w(x)`, and `n = xs.length`. -/
private theorem alg2_passes_one [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ ε : ℝ) (isMonotone : Bool) {xs : List α} (hne : xs ≠ []) :
    ∃ wMin wMax : ℝ,
      (∀ x ∈ xs, wMin ≤ w x ∧ w x ≤ wMax) ∧
      (∃ x ∈ xs, w x = wMin) ∧
      (∃ x ∈ xs, w x = wMax) ∧
      (alg2MultiPass hk g w τ ε isMonotone).passes xs 1 =
        .pass2 ((List.range (alg2NumGuesses wMin wMax ε xs.length)).map fun j ↦
          (alg2Guess wMax ε xs.length j, ⊥)) := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons a rest =>
    obtain ⟨lo', hi', hst, hlo_le, hhi_le, hmem, hlo_eq, hhi_eq⟩ :=
      alg2_pass1_stateFrom hk g w τ ε isMonotone (w a) (w a) 1 rest
    refine ⟨lo', hi', ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hlo_le, hhi_le⟩
      · exact hmem x hx'
    · rcases hlo_eq with rfl | ⟨x, hx, rfl⟩
      · exact ⟨a, List.mem_cons_self .., rfl⟩
      · exact ⟨x, List.mem_cons_of_mem a hx, rfl⟩
    · rcases hhi_eq with rfl | ⟨x, hx, rfl⟩
      · exact ⟨a, List.mem_cons_self .., rfl⟩
      · exact ⟨x, List.mem_cons_of_mem a hx, rfl⟩
    · rw [Cslib.Streaming.MultiPass.passes_succ, Cslib.Streaming.MultiPass.passes_zero,
        Cslib.Streaming.MultiPass.pass]
      change (alg2MultiPass hk g w τ ε isMonotone).endPass
        ((alg2MultiPass hk g w τ ε isMonotone).stateFrom (.pass1 (some (w a, w a)) 1) rest) = _
      rw [hst]
      simp only [alg2MultiPass, List.length_cons, Nat.add_comm 1 rest.length]

/-- Pass 2 runs `alg1Streaming` independently on each `(λ, s)` pair in `insts`. -/
private theorem alg2_pass2_stateFrom [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ ε : ℝ) (isMonotone : Bool) (insts : List (ℝ × KSet α k)) (l : List α) :
    (alg2MultiPass hk g w τ ε isMonotone).stateFrom (.pass2 insts) l =
      .pass2 (insts.map fun p ↦
        (p.1, (alg1Streaming hk g w τ p.1 ε isMonotone).stateFrom p.2 l)) := by
  induction l generalizing insts with
  | nil =>
    simp only [Cslib.Streaming.Algorithm.stateFrom_nil, List.map_id']
  | cons a rest ih =>
    rw [Cslib.Streaming.Algorithm.stateFrom_cons]
    change (alg2MultiPass hk g w τ ε isMonotone).stateFrom
      (.pass2 (insts.map fun p ↦ (p.1, alg1Step hk g w τ p.1 ε isMonotone p.2 a))) rest = _
    rw [ih, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    simp only [Function.comp_apply, Cslib.Streaming.Algorithm.stateFrom_cons, alg1Streaming_update]

/-- Unified Theorem 2 bicriteria guarantee covering both monotone (`isMonotone = true`) and
non-monotone (`isMonotone = false`, `k ≥ 2`) cases. -/
theorem alg2_bicriteria [Fintype α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (isMonotone : Bool)
    (hmode : (isMonotone = true ∧ Monotone g) ∨ (isMonotone = false ∧ 2 ≤ k))
    (hfeas : ∃ s : KSet α k, IsFeasible g τ s)
    {xs : List α} (hstream : IsStream xs) :
    IsBicriteriaApprox g w τ
      (alg1CostFactor isMonotone ε / (1 - ε))
      ((1 - ε) / alg1RatioDenom isMonotone)
      ((alg2MultiPass hk g w τ ε isMonotone).run 2 xs) := by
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
  have hxs_ne : xs ≠ [] := by
    obtain ⟨x₀, _⟩ := hv₀_supp
    intro hemp
    have := hstream.2 x₀
    rw [hemp] at this
    exact nomatch this
  obtain ⟨wMin, wMax, hbounds, ⟨xmin, hxmin_mem, hxmin_eq⟩, ⟨xmax, hxmax_mem, hxmax_eq⟩,
    hpass1⟩ := alg2_passes_one hk g w τ ε isMonotone hxs_ne
  have hwMin_pos : 0 < wMin := by rw [← hxmin_eq]; exact hw xmin
  have hwMax_pos : 0 < wMax := by rw [← hxmax_eq]; exact hw xmax
  have hn_eq : xs.length = Fintype.card α := hstream.length_eq_card
  have hn_pos : (0 : ℝ) < (xs.length : ℝ) := by
    have : 0 < xs.length := List.length_pos_iff.mpr hxs_ne
    exact Nat.cast_pos.mpr this
  have hnwMax_pos : 0 < (xs.length : ℝ) * wMax := mul_pos hn_pos hwMax_pos
  have hwMin_le_v₀ : wMin ≤ v₀.weight w := by
    obtain ⟨x₀, hx₀⟩ := hv₀_supp
    exact (hbounds x₀ (hstream.2 x₀)).1.trans (KSet.le_weight_of_mem_support hw_nonneg hx₀)
  have hv₀_le_nwMax : v₀.weight w ≤ (xs.length : ℝ) * wMax := by
    rw [KSet.weight_eq_sum_support]
    calc ∑ x ∈ v₀.support, w x
        ≤ ∑ _x ∈ v₀.support, wMax :=
          Finset.sum_le_sum fun x _ ↦ (hbounds x (hstream.2 x)).2
      _ = (v₀.support.card : ℝ) * wMax := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (xs.length : ℝ) * wMax := by
          rw [hn_eq]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v₀.card_support_le)
            (le_of_lt hwMax_pos)
  have hv₀_pos : 0 < v₀.weight w := lt_of_lt_of_le hwMin_pos hwMin_le_v₀
  -- Pick the unique `q` with `λ_{q+1} < w(v₀) ≤ λ_q`.
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1ε_lt1 : 1 - ε < 1 := by linarith
  have hlog1ε_neg : Real.log (1 - ε) < 0 := Real.log_neg h1ε_pos h1ε_lt1
  have hratio_pos : 0 < v₀.weight w / ((xs.length : ℝ) * wMax) := div_pos hv₀_pos hnwMax_pos
  have hratio_le1 : v₀.weight w / ((xs.length : ℝ) * wMax) ≤ 1 :=
    (div_le_one hnwMax_pos).mpr hv₀_le_nwMax
  have hlog_nonpos : Real.log (v₀.weight w / ((xs.length : ℝ) * wMax)) ≤ 0 :=
    Real.log_nonpos (le_of_lt hratio_pos) hratio_le1
  have hq_real_nonneg :
      0 ≤ Real.log (v₀.weight w / ((xs.length : ℝ) * wMax)) / Real.log (1 - ε) :=
    div_nonneg_of_nonpos hlog_nonpos (le_of_lt hlog1ε_neg)
  set q : ℕ := Nat.floor (Real.log (v₀.weight w / ((xs.length : ℝ) * wMax)) / Real.log (1 - ε))
  have hq_le_real :
      (q : ℝ) ≤ Real.log (v₀.weight w / ((xs.length : ℝ) * wMax)) / Real.log (1 - ε) :=
    Nat.floor_le hq_real_nonneg
  have hreal_lt_succ :
      Real.log (v₀.weight w / ((xs.length : ℝ) * wMax)) / Real.log (1 - ε) < (q : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hq_lt_num : q < alg2NumGuesses wMin wMax ε xs.length := by
    have hdiv_eq : (wMin / wMax) / (xs.length : ℝ) = wMin / ((xs.length : ℝ) * wMax) := by
      field_simp
    have hle_ratio : (wMin / wMax) / (xs.length : ℝ) ≤
        v₀.weight w / ((xs.length : ℝ) * wMax) := by
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_right hwMin_le_v₀ (le_of_lt hnwMax_pos)
    have hlog_le : Real.log ((wMin / wMax) / (xs.length : ℝ)) ≤
        Real.log (v₀.weight w / ((xs.length : ℝ) * wMax)) :=
      Real.log_le_log (by rw [hdiv_eq]; exact div_pos hwMin_pos hnwMax_pos) hle_ratio
    have hdiv_le : Real.log (v₀.weight w / ((xs.length : ℝ) * wMax)) / Real.log (1 - ε) ≤
        Real.log ((wMin / wMax) / (xs.length : ℝ)) / Real.log (1 - ε) := by
      rw [div_le_iff_of_neg hlog1ε_neg, div_mul_cancel₀ _ (ne_of_lt hlog1ε_neg)]
      exact hlog_le
    have hfl : q ≤ Nat.floor (Real.log ((wMin / wMax) / (xs.length : ℝ)) / Real.log (1 - ε)) :=
      Nat.floor_mono hdiv_le
    dsimp only [alg2NumGuesses]
    omega
  set lamQ := alg2Guess wMax ε xs.length q
  have hv₀_le_lamQ : v₀.weight w ≤ lamQ := by
    have h1 : Real.log (v₀.weight w / ((xs.length : ℝ) * wMax)) ≤ Real.log (1 - ε) * (q : ℝ) := by
      rw [mul_comm (Real.log (1 - ε))]
      exact (le_div_iff_of_neg hlog1ε_neg).mp hq_le_real
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hratio_pos, ← Real.rpow_def_of_pos h1ε_pos, Real.rpow_natCast] at h2
    have h3 := (div_le_iff₀ hnwMax_pos).mp h2
    simpa only [lamQ, alg2Guess, mul_assoc] using h3
  have hlamQ_lt : (1 - ε) * lamQ < v₀.weight w := by
    have h1 : Real.log (1 - ε) * ((q : ℝ) + 1) <
        Real.log (v₀.weight w / ((xs.length : ℝ) * wMax)) := by
      rw [mul_comm]
      exact (div_lt_iff_of_neg hlog1ε_neg).mp hreal_lt_succ
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log hratio_pos, ← Real.rpow_def_of_pos h1ε_pos,
      show (q : ℝ) + 1 = ((q + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_succ'] at h2
    have h3 := (lt_div_iff₀ hnwMax_pos).mp h2
    simpa only [lamQ, alg2Guess, mul_assoc] using h3
  -- Compute the final state of Algorithm 2 after 2 passes.
  set insts₀ := (List.range (alg2NumGuesses wMin wMax ε xs.length)).map fun j ↦
    (alg2Guess wMax ε xs.length j, (⊥ : KSet α k))
  set instsFinal := insts₀.map fun p ↦
    (p.1, (alg1Streaming hk g w τ p.1 ε isMonotone).stateFrom p.2 xs)
  have hpass2 : (alg2MultiPass hk g w τ ε isMonotone).passes xs 2 = .pass2 instsFinal := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Cslib.Streaming.MultiPass.passes_succ, hpass1,
      Cslib.Streaming.MultiPass.pass, alg2_pass2_stateFrom]
    rfl
  set H := (instsFinal.map Prod.snd).filter fun s ↦
    alg2PropBool ((1 - ε) * τ / alg1RatioDenom isMonotone ≤ g s)
  have hrun_eq : (alg2MultiPass hk g w τ ε isMonotone).run 2 xs = argminWeight w H := by
    rw [Cslib.Streaming.MultiPass.run, hpass2]
    rfl
  -- Apply Theorem 1 to guess `lamQ`.
  set xq := (alg1Streaming hk g w τ lamQ ε isMonotone).run xs
  have hthm1 := alg1_guarantee (hk := hk) hg hg0 hw hτ hε0 (le_of_lt hε1) isMonotone hmode
    hv₀.1 hv₀_le_lamQ hstream
  have hxq_mem_H : xq ∈ H := by
    have hmem_snd : xq ∈ instsFinal.map Prod.snd := by
      simp only [instsFinal, insts₀, List.map_map, List.mem_map, List.mem_range]
      refine ⟨q, hq_lt_num, ?_⟩
      simp only [Function.comp_apply, xq, Cslib.Streaming.Algorithm.run,
        Cslib.Streaming.Algorithm.state, alg1Streaming_init, alg1Streaming_output, id_eq]
      rfl
    have hbool : alg2PropBool ((1 - ε) * τ / alg1RatioDenom isMonotone ≤ g xq) = true := by
      classical
      simp only [alg2PropBool, decide_eq_true_eq]
      exact hthm1.2
    exact List.mem_filter.mpr ⟨hmem_snd, hbool⟩
  have hH_ne : H ≠ [] := List.ne_nil_of_mem hxq_mem_H
  have hout_mem_H : (alg2MultiPass hk g w τ ε isMonotone).run 2 xs ∈ H := by
    rw [hrun_eq]
    exact argminWeight_mem w hH_ne
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · have hv_eq : v₀.weight w = v.weight w :=
      le_antisymm (hv₀.2 v hv.1) (hv.2 v₀ hv₀.1)
    have hout_le_xq : ((alg2MultiPass hk g w τ ε isMonotone).run 2 xs).weight w ≤ xq.weight w := by
      rw [hrun_eq]
      exact argminWeight_le w hxq_mem_H
    have hcf_nonneg : 0 ≤ alg1CostFactor isMonotone ε :=
      (zero_le_one).trans (one_le_alg1CostFactor isMonotone hε0 (le_of_lt hε1))
    have hlamQ_le : lamQ ≤ v.weight w / (1 - ε) := by
      rw [le_div_iff₀ h1ε_pos, mul_comm, ← hv_eq]
      exact le_of_lt hlamQ_lt
    calc ((alg2MultiPass hk g w τ ε isMonotone).run 2 xs).weight w
        ≤ xq.weight w := hout_le_xq
      _ ≤ alg1CostFactor isMonotone ε * lamQ := hthm1.1
      _ ≤ alg1CostFactor isMonotone ε * (v.weight w / (1 - ε)) :=
          mul_le_mul_of_nonneg_left hlamQ_le hcf_nonneg
      _ = alg1CostFactor isMonotone ε / (1 - ε) * v.weight w := by ring
  · have hfilt := (List.mem_filter.mp hout_mem_H).2
    classical
    simp only [alg2PropBool, decide_eq_true_eq] at hfilt
    simpa only [div_mul_eq_mul_div] using hfilt

/-- **Theorem 2 (Monotone bicriteria ratio)** (`thm2` in `main.tex`, lines 650–652):
Algorithm 2 is a `((3 - ε) / (2 * ε * (1 - ε)), (1 - ε) / 2)`-bicriteria approximation for
monotone $k$-submodular functions. -/
theorem theorem2_monotone [Fintype α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0) (hmono : Monotone g)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfeas : ∃ s : KSet α k, IsFeasible g τ s)
    {xs : List α} (hstream : IsStream xs) :
    IsBicriteriaApprox g w τ ((3 - ε) / (2 * ε * (1 - ε))) ((1 - ε) / 2)
      ((alg2MultiPass hk g w τ ε true).run 2 xs) := by
  have h := alg2_bicriteria (hk := hk) hg hg0 hw hτ hε0 hε1 true (Or.inl ⟨rfl, hmono⟩)
    hfeas hstream
  simpa only [alg1CostFactor_true, alg1RatioDenom_true, div_div] using h

/-- **Theorem 2 (Non-monotone bicriteria ratio)** (`thm2` in `main.tex`, lines 650–652):
Algorithm 2 is a `((4 - ε) / (3 * ε * (1 - ε)), (1 - ε) / 3)`-bicriteria approximation for
(possibly non-monotone) $k$-submodular functions with `k ≥ 2`. -/
theorem theorem2_nonmonotone [Fintype α] [DecidableEq α] (hk2 : 2 ≤ k)
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfeas : ∃ s : KSet α k, IsFeasible g τ s)
    {xs : List α} (hstream : IsStream xs) :
    IsBicriteriaApprox g w τ ((4 - ε) / (3 * ε * (1 - ε))) ((1 - ε) / 3)
      ((alg2MultiPass (by omega : 0 < k) g w τ ε false).run 2 xs) := by
  have h := alg2_bicriteria (hk := by omega) hg hg0 hw hτ hε0 hε1 false (Or.inr ⟨rfl, hk2⟩)
    hfeas hstream
  simpa only [alg1CostFactor_false, alg1RatioDenom_false, div_div] using h

/-- **Theorem 2 (Memory complexity)** (`thm2` in `main.tex`, lines 651, 665): at every state
reached during Pass 2 (and at termination), Algorithm 2 maintains at most
`⌊ln(γ / n) / ln(1 - ε)⌋ + 1` instances, storing at most `n * (ln(γ / n) / ln(1 - ε) + 1)`
ground-set elements in total. -/
theorem theorem2_memory_le [Fintype α] [DecidableEq α] {hk : 0 < k}
    (g : KSet α k → ℝ) {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (isMonotone : Bool) {xs : List α} (hstream : IsStream xs) (hne : xs ≠ [])
    {wMin wMax : ℝ} (hbounds : ∀ x ∈ xs, wMin ≤ w x ∧ w x ≤ wMax)
    (hmin_att : ∃ x ∈ xs, w x = wMin) (hmax_att : ∃ x ∈ xs, w x = wMax)
    (prefix_xs : List α) :
    let st := (alg2MultiPass hk g w τ ε isMonotone).stateFrom
      ((alg2MultiPass hk g w τ ε isMonotone).passes xs 1) prefix_xs
    (alg2StateMemory st : ℝ) ≤
      (Fintype.card α : ℝ) *
        (Real.log ((wMin / wMax) / (Fintype.card α : ℝ)) / Real.log (1 - ε) + 1) := by
  obtain ⟨wMin', wMax', hbounds', ⟨xm', hxm'_mem, hxm'_eq⟩, ⟨xM', hxM'_mem, hxM'_eq⟩, hpass1⟩ :=
    alg2_passes_one hk g w τ ε isMonotone hne
  obtain ⟨xm, hxm_mem, hxm_eq⟩ := hmin_att
  obtain ⟨xM, hxM_mem, hxM_eq⟩ := hmax_att
  have hwMin_eq : wMin' = wMin :=
    le_antisymm (by rw [← hxm_eq]; exact (hbounds' xm hxm_mem).1)
      (by rw [← hxm'_eq]; exact (hbounds xm' hxm'_mem).1)
  have hwMax_eq : wMax' = wMax :=
    le_antisymm (by rw [← hxM'_eq]; exact (hbounds xM' hxM'_mem).2)
      (by rw [← hxM_eq]; exact (hbounds' xM hxM_mem).2)
  subst hwMin_eq
  subst hwMax_eq
  have hn_eq : xs.length = Fintype.card α := hstream.length_eq_card
  have hmem_nat :
      alg2StateMemory ((alg2MultiPass hk g w τ ε isMonotone).stateFrom
        ((alg2MultiPass hk g w τ ε isMonotone).passes xs 1) prefix_xs) ≤
      Fintype.card α * alg2NumGuesses wMin' wMax' ε (Fintype.card α) := by
    rw [hpass1, alg2_pass2_stateFrom, alg2StateMemory, hn_eq]
    have hbound_list : ∀ l : List (ℝ × KSet α k),
        (l.map fun p ↦ p.2.support.card).sum ≤ Fintype.card α * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
        have hhd := hd.2.card_support_le
        omega
    refine (hbound_list _).trans ?_
    simp only [List.length_map, List.length_range, le_refl]
  have hwMin_pos : 0 < wMin' := by rw [← hxm'_eq]; exact hw xm'
  have hwMax_pos : 0 < wMax' := by rw [← hxM'_eq]; exact hw xM'
  have hwMin_le_max : wMin' ≤ wMax' := by rw [← hxm'_eq]; exact (hbounds' xm' hxm'_mem).2
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
    have : 0 < xs.length := List.length_pos_iff.mpr hne
    rw [hn_eq] at this
    exact_mod_cast this
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1ε_lt1 : 1 - ε < 1 := by linarith
  have hlog1ε_neg : Real.log (1 - ε) < 0 := Real.log_neg h1ε_pos h1ε_lt1
  have hratio_pos : 0 < (wMin' / wMax') / (Fintype.card α : ℝ) :=
    div_pos (div_pos hwMin_pos hwMax_pos) (by linarith)
  have hratio_le1 : (wMin' / wMax') / (Fintype.card α : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact ((div_le_one hwMax_pos).mpr hwMin_le_max).trans hn_ge1
  have hquot_nonneg :
      0 ≤ Real.log ((wMin' / wMax') / (Fintype.card α : ℝ)) / Real.log (1 - ε) :=
    div_nonneg_of_nonpos (Real.log_nonpos (le_of_lt hratio_pos) hratio_le1) (le_of_lt hlog1ε_neg)
  have hnum_le : (alg2NumGuesses wMin' wMax' ε (Fintype.card α) : ℝ) ≤
      Real.log ((wMin' / wMax') / (Fintype.card α : ℝ)) / Real.log (1 - ε) + 1 := by
    dsimp only [alg2NumGuesses]
    push_cast
    linarith [Nat.floor_le hquot_nonneg]
  calc (alg2StateMemory ((alg2MultiPass hk g w τ ε isMonotone).stateFrom
          ((alg2MultiPass hk g w τ ε isMonotone).passes xs 1) prefix_xs) : ℝ)
      ≤ ((Fintype.card α * alg2NumGuesses wMin' wMax' ε (Fintype.card α) : ℕ) : ℝ) := by
        exact_mod_cast hmem_nat
    _ = (Fintype.card α : ℝ) * (alg2NumGuesses wMin' wMax' ε (Fintype.card α) : ℝ) := by
        push_cast; ring
    _ ≤ (Fintype.card α : ℝ) *
          (Real.log ((wMin' / wMax') / (Fintype.card α : ℝ)) / Real.log (1 - ε) + 1) :=
        mul_le_mul_of_nonneg_left hnum_le (Nat.cast_nonneg _)

end Alg2Analysis

/-! ## `Cslib.FreeM` per-element query complexity for Algorithm 2 -/

section Alg2Query

variable {α : Type} {k : ℕ}

/-- Sequential query-monad update across a list of `(λ_j, x_j, g(x_j))` instances sharing a single
pre-queried singleton optimum `(i₁, v₁)`. -/
noncomputable def alg2Pass2LoopQuery [Fintype α] [DecidableEq α] (hk : 0 < k) (w : α → ℝ)
    (τ ε : ℝ) (isMonotone : Bool) (x : α) (i₁ : Fin k) (v₁ : ℝ) :
    List (ℝ × KSet α k × ℝ) → Cslib.FreeM (KValueQuery α k ℝ) (List (ℝ × KSet α k × ℝ))
  | [] => pure []
  | (lam, s, sVal) :: rest => do
    let (s', sVal') ← alg1StepQueryWithSingleton hk w τ lam ε isMonotone s sVal x i₁ v₁
    let rest' ← alg2Pass2LoopQuery hk w τ ε isMonotone x i₁ v₁ rest
    pure ((lam, s', sVal') :: rest')

/-- Query-monad implementation of processing one arriving element `x` during Pass 2 of Algorithm 2
(queries singletons once and updates every guess in `Λ`). -/
noncomputable def alg2Pass2StepQuery [Fintype α] [DecidableEq α] (hk : 0 < k) (w : α → ℝ)
    (τ ε : ℝ) (isMonotone : Bool) (insts : List (ℝ × KSet α k × ℝ)) (x : α) :
    Cslib.FreeM (KValueQuery α k ℝ) (List (ℝ × KSet α k × ℝ)) := do
  let (i₁, v₁) ← argmaxQuery hk (fun i ↦ KSet.single x i)
  alg2Pass2LoopQuery hk w τ ε isMonotone x i₁ v₁ insts

private theorem eval_alg2Pass2LoopQuery [Fintype α] [DecidableEq α] (hk : 0 < k)
    (g : KSet α k → ℝ) (w : α → ℝ) (τ ε : ℝ) (isMonotone : Bool) (x : α)
    (insts : List (ℝ × KSet α k)) :
    let i₁ := argmaxFin hk (fun i ↦ g (KSet.single x i))
    (alg2Pass2LoopQuery hk w τ ε isMonotone x i₁ (g (KSet.single x i₁))
      (insts.map fun p ↦ (p.1, p.2, g p.2))).eval (KValueQuery.oracleOf g) =
      insts.map fun p ↦
        (p.1, alg1Step hk g w τ p.1 ε isMonotone p.2 x,
          g (alg1Step hk g w τ p.1 ε isMonotone p.2 x)) := by
  induction insts with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only at ih ⊢
    simp only [List.map_cons, alg2Pass2LoopQuery, Cslib.FreeM.eval_bind,
      eval_alg1StepQueryWithSingleton, ih, Cslib.FreeM.eval_pure]

/-- `alg2Pass2StepQuery` agrees exactly with Pass 2's `update` in `alg2MultiPass` and preserves
cached oracle values `g(x_j)`. -/
theorem eval_alg2Pass2StepQuery [Fintype α] [DecidableEq α] (hk : 0 < k)
    (g : KSet α k → ℝ) (w : α → ℝ) (τ ε : ℝ) (isMonotone : Bool)
    (insts : List (ℝ × KSet α k)) (x : α) :
    (alg2Pass2StepQuery hk w τ ε isMonotone (insts.map fun p ↦ (p.1, p.2, g p.2)) x).eval
      (KValueQuery.oracleOf g) =
      insts.map fun p ↦
        (p.1, alg1Step hk g w τ p.1 ε isMonotone p.2 x,
          g (alg1Step hk g w τ p.1 ε isMonotone p.2 x)) := by
  simp only [alg2Pass2StepQuery, Cslib.FreeM.eval_bind, eval_argmaxQuery]
  exact eval_alg2Pass2LoopQuery hk g w τ ε isMonotone x insts

private theorem countQueries_alg2Pass2LoopQuery_le [Fintype α] [DecidableEq α] (hk : 0 < k)
    (oracle : {ι : Type} → KValueQuery α k ℝ ι → ι) (w : α → ℝ) (τ ε : ℝ) (isMonotone : Bool)
    (x : α) (i₁ : Fin k) (v₁ : ℝ) (insts : List (ℝ × KSet α k × ℝ)) :
    (alg2Pass2LoopQuery hk w τ ε isMonotone x i₁ v₁ insts).countQueries oracle ≤
      k * insts.length := by
  induction insts with
  | nil =>
    simp only [alg2Pass2LoopQuery, Cslib.FreeM.countQueries_pure, List.length_nil, mul_zero,
      le_refl]
  | cons hd tl ih =>
    rcases hd with ⟨lam, s, sVal⟩
    simp only [alg2Pass2LoopQuery, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
      add_zero, List.length_cons, Nat.mul_succ]
    have h1 := countQueries_alg1StepQueryWithSingleton_le hk oracle w τ lam ε isMonotone s sVal x
      i₁ v₁
    omega

/-- **Theorem 2 (Per-element query complexity)** (`thm2` in `main.tex`, lines 651, 665):
processing each arriving element during Pass 2 makes at most `k * (|Λ| + 1)` oracle queries, i.e.
at most `k * (ln(γ / n) / ln(1 - ε) + 2)` queries per element. -/
theorem theorem2_queries_per_elem_le [Fintype α] [DecidableEq α] {hk : 0 < k}
    (oracle : {ι : Type} → KValueQuery α k ℝ ι → ι) (w : α → ℝ) (τ : ℝ)
    {wMin wMax ε : ℝ} (hwMin : 0 < wMin) (hwMax : 0 < wMax) (hmin_le : wMin ≤ wMax)
    (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ} (hn : 0 < n) (isMonotone : Bool)
    (insts : List (ℝ × KSet α k × ℝ)) (hlen : insts.length = alg2NumGuesses wMin wMax ε n)
    (x : α) :
    ((alg2Pass2StepQuery hk w τ ε isMonotone insts x).countQueries oracle : ℝ) ≤
      (k : ℝ) * (Real.log ((wMin / wMax) / (n : ℝ)) / Real.log (1 - ε) + 2) := by
  have hnat : (alg2Pass2StepQuery hk w τ ε isMonotone insts x).countQueries oracle ≤
      k * (alg2NumGuesses wMin wMax ε n + 1) := by
    simp only [alg2Pass2StepQuery, Cslib.FreeM.countQueries_bind, countQueries_argmaxQuery]
    have hloop := countQueries_alg2Pass2LoopQuery_le hk oracle w τ ε isMonotone x
      ((argmaxQuery hk (fun i ↦ KSet.single x i)).eval oracle).1
      ((argmaxQuery hk (fun i ↦ KSet.single x i)).eval oracle).2 insts
    rw [hlen] at hloop
    rw [Nat.mul_succ]
    omega
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1ε_lt1 : 1 - ε < 1 := by linarith
  have hlog1ε_neg : Real.log (1 - ε) < 0 := Real.log_neg h1ε_pos h1ε_lt1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hratio_pos : 0 < (wMin / wMax) / (n : ℝ) :=
    div_pos (div_pos hwMin hwMax) (by linarith)
  have hratio_le1 : (wMin / wMax) / (n : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact ((div_le_one hwMax).mpr hmin_le).trans hn_ge1
  have hquot_nonneg : 0 ≤ Real.log ((wMin / wMax) / (n : ℝ)) / Real.log (1 - ε) :=
    div_nonneg_of_nonpos (Real.log_nonpos (le_of_lt hratio_pos) hratio_le1) (le_of_lt hlog1ε_neg)
  have hnum : (alg2NumGuesses wMin wMax ε n : ℝ) + 1 ≤
      Real.log ((wMin / wMax) / (n : ℝ)) / Real.log (1 - ε) + 2 := by
    dsimp only [alg2NumGuesses]
    push_cast
    linarith [Nat.floor_le hquot_nonneg]
  calc ((alg2Pass2StepQuery hk w τ ε isMonotone insts x).countQueries oracle : ℝ)
      ≤ ((k * (alg2NumGuesses wMin wMax ε n + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (k : ℝ) * ((alg2NumGuesses wMin wMax ε n : ℝ) + 1) := by push_cast; ring
    _ ≤ (k : ℝ) * (Real.log ((wMin / wMax) / (n : ℝ)) / Real.log (1 - ε) + 2) :=
        mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _)

end Alg2Query

end Papers.arxiv_2312_03593
