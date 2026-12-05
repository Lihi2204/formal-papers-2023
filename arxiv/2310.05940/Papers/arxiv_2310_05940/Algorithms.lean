module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashif Ishaq, Khwaja Ahmad Hassan, Yahya
   Tauqeer Bhatti, "Dynamic S-BOX using Chaotic Map for VPN Data Security", arXiv:2310.05940,
   https://arxiv.org/abs/2310.05940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2310_05940.ChaoticMaps

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S-Box Construction Algorithms and Keyspace Analysis for `arXiv:2310.05940`

Formalizes Sections III.B, III.C, and V.A (Algorithms 1–2 and Table 10) of Ishaq, Hassan, and
Bhatti, *Dynamic S-BOX using Chaotic Map for VPN Data Security* (`arXiv:2310.05940`):

- **Algorithm 1 (`paper.md:186-213`)**: piecewise iteration and modular wrapping into `Fin 256`,
  proof that line 207's `ELSE` branch `A - X` strictly disagrees with Equation (1)'s `X * (A - X)`
  for all `0 < A < 2` and `3 ≤ X`, and an explicit valid-parameter counterexample (`A = 1`,
  `B = 2000000`, `X = 1`) demonstrating that Algorithm 1 without duplicate rejection can fail to
  be bijective.
- **Algorithm 2 (`paper.md:214-248`)**: general swap-based hill-climbing framework (`swapAt`,
  `alg2HillStep`, `alg2HillRun`) with proofs of bijectivity preservation, score monotonicity over
  arbitrary iteration counts (including `2 ^ 16`), and strict improvement whenever an improving
  swap occurs; together with the literal-pseudocode no-op theorem (`alg2_literal_index_eq`,
  `alg2HillRun_eq_self_of_diag`) proving that lines 230–234 (which compute both `I` and `J` from
  `X` and `|MOD(X, 256)|`) always satisfy `I = J` for `X ≥ 0` and hence leave every S-box
  unchanged (explaining why Table 6 and Table 7 are entry-for-entry identical).
- **Table 10 Keyspace (`paper.md:436-458`)**: exact evaluation of the product of the seven listed
  Table 10 keyspace factors (`8 * 10 ^ 81`, not `6 * 10 ^ 81`), tight binary brackets
  `6 * 10 ^ 81 < 2 ^ 272 < 8 * 10 ^ 81 < 2 ^ 273`, and the corrected integer-interval count for
  `10 ^ 6 < B < 10 ^ 9` (`998999999`, giving total keyspace `> 2 ^ 292`).
-/

public section

namespace Papers.arxiv_2310_05940

open Set

/-! ### Rounding and Real Modulo Primitives -/

/-- Round-half-up integer rounding `⌊x + 1/2⌋`, modeling `Round(x, 0)`. -/
noncomputable def roundHalfUp (x : ℝ) : ℤ :=
  ⌊x + 1 / 2⌋

/-- Rounding to `d` decimal places, modeling `Round(x, d)`. -/
noncomputable def roundDigits (x : ℝ) (d : ℕ) : ℝ :=
  (roundHalfUp (x * (10 : ℝ) ^ d) : ℝ) / (10 : ℝ) ^ d

/-- Real remainder modulo `256`, modeling `MOD(x, 256.0)`: `x - 256 * ⌊x / 256⌋`. -/
noncomputable def realMod256 (x : ℝ) : ℝ :=
  x - 256 * (⌊x / 256⌋ : ℝ)

/-- `roundHalfUp` of an integer is that integer. -/
@[simp] theorem roundHalfUp_intCast (k : ℤ) : roundHalfUp (k : ℝ) = k := by
  unfold roundHalfUp
  rw [Int.floor_eq_iff]
  constructor <;> linarith

/-- `roundDigits` of an integer is that integer. -/
theorem roundDigits_intCast (k : ℤ) (d : ℕ) : roundDigits (k : ℝ) d = k := by
  unfold roundDigits
  have hcast : (k : ℝ) * (10 : ℝ) ^ d = ((k * (10 : ℤ) ^ d : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, roundHalfUp_intCast]
  have hne : (10 : ℝ) ^ d ≠ 0 := by positivity
  push_cast
  field_simp [hne]

/-- `roundHalfUp` shifts equivariantly by integer multiples of `256`. -/
theorem roundHalfUp_sub_mul_256 (x : ℝ) (q : ℤ) :
    roundHalfUp (x - 256 * (q : ℝ)) = roundHalfUp x - 256 * q := by
  unfold roundHalfUp
  have h : x - 256 * (q : ℝ) + 1 / 2 = (x + 1 / 2) - ((256 * q : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, Int.floor_sub_intCast]

/-- `realMod256 x ∈ [0, 256)` for every real `x`. -/
theorem realMod256_mem_Ico (x : ℝ) : realMod256 x ∈ Ico (0 : ℝ) 256 := by
  unfold realMod256
  have hle : (⌊x / 256⌋ : ℝ) ≤ x / 256 := Int.floor_le (x / 256)
  have hlt : x / 256 < (⌊x / 256⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / 256)
  constructor <;> linarith

/-- Key identity behind the Algorithm 2 literal-pseudocode no-op:
for every `x ≥ 0`, rounding `x` modulo `256` equals rounding `|MOD(x, 256.0)|` modulo `256`. -/
theorem alg2_literal_index_eq {x : ℝ} (hx : 0 ≤ x) :
    (roundHalfUp x).toNat % 256 = (roundHalfUp |realMod256 x|).toNat % 256 := by
  have hmem := realMod256_mem_Ico x
  rw [abs_of_nonneg hmem.1]
  have hq : 0 ≤ ⌊x / 256⌋ := Int.floor_nonneg.mpr (by linarith)
  have hshift : roundHalfUp (realMod256 x) = roundHalfUp x - 256 * ⌊x / 256⌋ :=
    roundHalfUp_sub_mul_256 x ⌊x / 256⌋
  have hnn1 : 0 ≤ roundHalfUp x := Int.floor_nonneg.mpr (by linarith)
  have hnn2 : 0 ≤ roundHalfUp (realMod256 x) := Int.floor_nonneg.mpr (by linarith [hmem.1])
  have hnat : (roundHalfUp x).toNat =
      (roundHalfUp (realMod256 x)).toNat + 256 * (⌊x / 256⌋).toNat := by
    omega
  rw [hnat, Nat.add_mul_mod_self_left]

/-! ### Section III.B: Algorithm 1 (Initial S-Box Construction) -/

/-- The literal `IF / ELSE IF / ELSE` branch map of Algorithm 1 (`paper.md:202-208`),
which writes `A - X` instead of Equation (1)'s `X * (A - X)` on the third branch `X ≥ 3`. -/
noncomputable def alg1BranchMap (A x : ℝ) : ℝ :=
  if x < 3 / 2 then (2 + A) * x
  else if x < 3 then A + x ^ (9 / 10 : ℝ)
  else A - x

/-- Discrepancy between Equation (1) (`paper.md:138`) and Algorithm 1 line 207:
for every `A < 2` and `3 ≤ x`, `ahybMap A x < alg1BranchMap A x < 0` (so the two formulas never
agree on the third branch). -/
theorem ahybMap_lt_alg1BranchMap_of_three_le {A x : ℝ} (hA : A < 2) (hx : 3 ≤ x) :
    ahybMap A x < alg1BranchMap A x ∧ alg1BranchMap A x < 0 := by
  rw [ahybMap_of_three_le hx]
  have h1 : ¬ x < 3 / 2 := by linarith
  have h2 : ¬ x < 3 := not_lt.mpr hx
  simp only [alg1BranchMap, h1, h2, ↓reduceIte]
  constructor
  · nlinarith
  · linarith

/-- One state-update step of Algorithm 1 (`paper.md:202-209`): branch evaluation, 15-digit rounding,
absolute value, fractional part, and scaling by `4`. -/
noncomputable def alg1StepX (A x : ℝ) : ℝ :=
  4 * Int.fract |roundDigits (alg1BranchMap A x) 15|

/-- Every update `alg1StepX A x` lies in `[0, 4)`. -/
theorem alg1StepX_mem_Ico (A x : ℝ) : alg1StepX A x ∈ Ico (0 : ℝ) 4 := by
  unfold alg1StepX
  constructor
  · linarith [Int.fract_nonneg |roundDigits (alg1BranchMap A x) 15|]
  · linarith [Int.fract_lt_one |roundDigits (alg1BranchMap A x) 15|]

/-- The 256-entry initial S-box array `S : Fin 256 → Fin 256` produced by Algorithm 1
(`paper.md:201-213`) for input parameters `(A, B, X)`. -/
noncomputable def alg1SBox (A B X : ℝ) : Fin 256 → Fin 256 :=
  fun loc ↦
    ⟨(roundHalfUp ((alg1StepX A)^[loc.val + 1] X * B)).toNat % 256,
      Nat.mod_lt _ (by norm_num)⟩

/-- `0` is an absorbing fixed point of `alg1StepX A` for every `A`. -/
theorem alg1StepX_zero (A : ℝ) : alg1StepX A 0 = 0 := by
  unfold alg1StepX alg1BranchMap
  have hlt : (0 : ℝ) < 3 / 2 := by norm_num
  simp only [hlt, ↓reduceIte, mul_zero]
  have h0 : (0 : ℝ) = ((0 : ℤ) : ℝ) := by norm_num
  rw [h0, roundDigits_intCast]
  simp

/-- At valid parameters `A = 1` (`0 < A < 2`) and `X = 1` (`0 < X < 4`), one step of Algorithm 1
hits `(2 + 1) * 1 = 3`, whose fractional part is `0`, collapsing the subsequent orbit to `0`. -/
theorem alg1StepX_one_one : alg1StepX 1 1 = 0 := by
  unfold alg1StepX alg1BranchMap
  have hlt : (1 : ℝ) < 3 / 2 := by norm_num
  simp only [hlt, ↓reduceIte]
  have h3 : (2 + 1 : ℝ) * 1 = ((3 : ℤ) : ℝ) := by norm_num
  rw [h3, roundDigits_intCast, abs_of_nonneg (by norm_num), Int.fract_intCast, mul_zero]

/-- Explicit valid-parameter non-bijectivity counterexample for Algorithm 1 without duplicate
rejection: at `A = 1 ∈ (0, 2)`, `B = 2000000 ∈ (10^6, 10^9)`, `X = 1 ∈ (0, 4)`, every entry of
`alg1SBox 1 2000000 1` is `0`, so the output is not a bijection. -/
theorem not_bijective_alg1SBox_witness :
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2) ∧
    ((10 ^ 6 : ℝ) < 2000000 ∧ (2000000 : ℝ) < 10 ^ 9) ∧
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 4) ∧
    ¬ Function.Bijective (alg1SBox 1 2000000 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro hbij
  have hzero : ∀ loc : Fin 256, alg1SBox 1 2000000 1 loc = 0 := by
    intro loc
    apply Fin.ext
    change (roundHalfUp ((alg1StepX 1)^[loc.val + 1] 1 * 2000000)).toNat % 256 = 0
    have horb : (alg1StepX 1)^[loc.val + 1] 1 = 0 := by
      rw [Function.iterate_succ_apply, alg1StepX_one_one, Function.iterate_fixed (alg1StepX_zero 1)]
    rw [horb, zero_mul]
    have h0 : (0 : ℝ) = ((0 : ℤ) : ℝ) := by norm_num
    rw [h0, roundHalfUp_intCast]
    rfl
  have h01 : alg1SBox 1 2000000 1 0 = alg1SBox 1 2000000 1 1 := by
    rw [hzero 0, hzero 1]
  have heq := hbij.1 h01
  exact absurd heq (by decide)

/-! ### Section III.C: Algorithm 2 (Heuristic Swap Hill-Climbing) -/

/-- Swap entries `i` and `j` of a table `sb : α → α`, modeling `SB[I] ↔ SB[J]` (`paper.md:236`). -/
def swapAt {α : Type*} [DecidableEq α] (i j : α) (sb : α → α) : α → α :=
  sb ∘ Equiv.swap i j

/-- Swapping `i` and `j` twice restores the original table. -/
theorem swapAt_involutive {α : Type*} [DecidableEq α] (i j : α) (sb : α → α) :
    swapAt i j (swapAt i j sb) = sb := by
  funext x
  simp [swapAt]

/-- Swapping an index with itself leaves the table unchanged. -/
@[simp] theorem swapAt_self {α : Type*} [DecidableEq α] (i : α) (sb : α → α) :
    swapAt i i sb = sb := by
  funext x
  simp [swapAt]

/-- Swapping two entries preserves bijectivity. -/
theorem swapAt_bijective {α : Type*} [DecidableEq α] {i j : α} {sb : α → α}
    (hb : Function.Bijective sb) :
    Function.Bijective (swapAt i j sb) :=
  hb.comp (Equiv.swap i j).bijective

/-- One iteration of Algorithm 2's hill-climbing loop (`paper.md:236-243`): swap `(i, j)`, evaluate
`score`, and swap back if the score did not strictly increase. -/
def alg2HillStep {α : Type*} [DecidableEq α] (score : (α → α) → ℕ)
    (i j : α) (sb : α → α) : α → α :=
  let cand := swapAt i j sb
  if score cand ≤ score sb then swapAt i j cand else cand

/-- Evaluating `alg2HillStep` yields `sb` when the swap does not strictly improve `score`, and
`swapAt i j sb` otherwise. -/
theorem alg2HillStep_eq {α : Type*} [DecidableEq α] (score : (α → α) → ℕ)
    (i j : α) (sb : α → α) :
    alg2HillStep score i j sb =
      if score (swapAt i j sb) ≤ score sb then sb else swapAt i j sb := by
  dsimp only [alg2HillStep]
  split_ifs
  · exact swapAt_involutive i j sb
  · rfl

/-- Diagonal swap (`i = j`) in `alg2HillStep` is the identity map. -/
@[simp] theorem alg2HillStep_self {α : Type*} [DecidableEq α] (score : (α → α) → ℕ)
    (i : α) (sb : α → α) :
    alg2HillStep score i i sb = sb := by
  rw [alg2HillStep_eq, swapAt_self]
  simp

/-- A single step of Algorithm 2 preserves bijectivity. -/
theorem alg2HillStep_bijective {α : Type*} [DecidableEq α] (score : (α → α) → ℕ)
    {i j : α} {sb : α → α} (hb : Function.Bijective sb) :
    Function.Bijective (alg2HillStep score i j sb) := by
  rw [alg2HillStep_eq]
  split_ifs
  · exact hb
  · exact swapAt_bijective hb

/-- A single step of Algorithm 2 never decreases `score`. -/
theorem score_le_alg2HillStep {α : Type*} [DecidableEq α] (score : (α → α) → ℕ)
    (i j : α) (sb : α → α) :
    score sb ≤ score (alg2HillStep score i j sb) := by
  rw [alg2HillStep_eq]
  split_ifs with h
  · exact le_rfl
  · omega

/-- Executing `k` iterations of Algorithm 2 with index schedule `sched : ℕ → α × α` (in the paper,
`k = 2 ^ 16` iterations `Z = 0 .. 2^16 - 1`). -/
def alg2HillRun {α : Type*} [DecidableEq α] (score : (α → α) → ℕ)
    (sched : ℕ → α × α) : ℕ → (α → α) → (α → α)
  | 0, sb => sb
  | k + 1, sb =>
    let cur := alg2HillRun score sched k sb
    alg2HillStep score (sched k).1 (sched k).2 cur

/-- `alg2HillRun` preserves bijectivity across any number of iterations (including `2 ^ 16`). -/
theorem alg2HillRun_bijective {α : Type*} [DecidableEq α] (score : (α → α) → ℕ)
    (sched : ℕ → α × α) (k : ℕ) {sb : α → α} (hb : Function.Bijective sb) :
    Function.Bijective (alg2HillRun score sched k sb) := by
  induction k with
  | zero => exact hb
  | succ m ih => exact alg2HillStep_bijective score ih

/-- Monotonicity of Algorithm 2: for any iteration count `k` (including `k = 2 ^ 16`), the final
S-box has `score` at least that of the initial S-box. -/
theorem score_le_alg2HillRun {α : Type*} [DecidableEq α] (score : (α → α) → ℕ)
    (sched : ℕ → α × α) (k : ℕ) (sb : α → α) :
    score sb ≤ score (alg2HillRun score sched k sb) := by
  induction k with
  | zero => exact le_rfl
  | succ m ih =>
    exact le_trans ih (score_le_alg2HillStep score (sched m).1 (sched m).2 _)

/-- Monotonicity between intermediate steps `t ≤ k` of Algorithm 2. -/
theorem score_alg2HillRun_mono {α : Type*} [DecidableEq α] (score : (α → α) → ℕ)
    (sched : ℕ → α × α) {t k : ℕ} (htk : t ≤ k) (sb : α → α) :
    score (alg2HillRun score sched t sb) ≤ score (alg2HillRun score sched k sb) := by
  induction htk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (score_le_alg2HillStep score _ _ _)

/-- Strict improvement theorem: if at some step `t < k` the candidate swap strictly improves the
current score, then the final output after `k` steps has strictly higher score than `sb`. -/
theorem score_lt_alg2HillRun_of_exists {α : Type*} [DecidableEq α] (score : (α → α) → ℕ)
    (sched : ℕ → α × α) {k : ℕ} {sb : α → α}
    (himp : ∃ t < k,
      score (alg2HillRun score sched t sb) <
        score (swapAt (sched t).1 (sched t).2 (alg2HillRun score sched t sb))) :
    score sb < score (alg2HillRun score sched k sb) := by
  obtain ⟨t, htk, hlt⟩ := himp
  have hle1 : score sb ≤ score (alg2HillRun score sched t sb) :=
    score_le_alg2HillRun score sched t sb
  have hstep : score (alg2HillRun score sched t sb) <
      score (alg2HillRun score sched (t + 1) sb) := by
    simp only [alg2HillRun, alg2HillStep_eq]
    have hnot : ¬ score (swapAt (sched t).1 (sched t).2 (alg2HillRun score sched t sb)) ≤
        score (alg2HillRun score sched t sb) := not_le.mpr hlt
    simpa [hnot] using hlt
  have hle2 : score (alg2HillRun score sched (t + 1) sb) ≤ score (alg2HillRun score sched k sb) :=
    score_alg2HillRun_mono score sched htk sb
  omega

/-- Literal-pseudocode no-op theorem: if a schedule always picks equal swap indices (`I = J`, as
forced by `alg2_literal_index_eq` on lines 230–234 of `paper.md`), then `alg2HillRun` leaves every
S-box unchanged. -/
theorem alg2HillRun_eq_self_of_diag {α : Type*} [DecidableEq α] (score : (α → α) → ℕ)
    (sched : ℕ → α × α) (k : ℕ) (sb : α → α)
    (hdiag : ∀ t < k, (sched t).1 = (sched t).2) :
    alg2HillRun score sched k sb = sb := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [alg2HillRun]
    rw [ih fun t ht ↦ hdiag t (Nat.lt_succ_of_lt ht), hdiag m (Nat.lt_succ_self m),
      alg2HillStep_self]

/-- End-to-end literal Algorithm 2 no-op theorem for any sequence of nonnegative iterates
`xSeq : ℕ → ℝ` (`0 ≤ xSeq t`): computing `I = MOD(Round(X, 0), 256)` and
`J = MOD(Round(|MOD(X, 256.0)|, 0), 256)` as written in `paper.md:230-234` returns `sb` unchanged
after all `2 ^ 16` iterations. -/
theorem alg2_literal_noop (score : (Fin 256 → Fin 256) → ℕ)
    (xSeq : ℕ → ℝ) (hx : ∀ t, 0 ≤ xSeq t) (sb : Fin 256 → Fin 256) :
    alg2HillRun score
      (fun t ↦
        (⟨(roundHalfUp (xSeq t)).toNat % 256, Nat.mod_lt _ (by norm_num)⟩,
         ⟨(roundHalfUp |realMod256 (xSeq t)|).toNat % 256, Nat.mod_lt _ (by norm_num)⟩))
      (2 ^ 16) sb = sb := by
  refine alg2HillRun_eq_self_of_diag score _ (2 ^ 16) sb fun t _ ↦ ?_
  exact Fin.ext (alg2_literal_index_eq (hx t))

/-! ### Section V.A and Table 10: Keyspace Analysis -/

/-- Exact product of the seven keyspace factors listed in Table 10 (`paper.md:446-458`):
`(4 * 10^15) * (2 * 10^15) * 10^3 * 10^9 * 10^9 * 10^15 * 10^15`. -/
def table10KeySpaceProduct : ℕ :=
  (4 * 10 ^ 15) * (2 * 10 ^ 15) * 10 ^ 3 * 10 ^ 9 * 10 ^ 9 * 10 ^ 15 * 10 ^ 15

/-- The product of the seven Table 10 keyspace factors equals `8 * 10 ^ 81` (not `6 * 10 ^ 81` as
written in `paper.md:440`). -/
theorem table10KeySpaceProduct_eq : table10KeySpaceProduct = 8 * 10 ^ 81 := by
  unfold table10KeySpaceProduct
  ring

/-- Disproof of the literal `6 * 10 ^ 81` product stated in Section V.A (`paper.md:440`). -/
theorem table10KeySpaceProduct_ne_claimed : table10KeySpaceProduct ≠ 6 * 10 ^ 81 := by
  rw [table10KeySpaceProduct_eq]
  omega

/-- Exact binary brackets comparing `6 * 10 ^ 81`, `2 ^ 272`, `8 * 10 ^ 81`, and `2 ^ 273`. -/
theorem keyspace_binary_brackets :
    6 * 10 ^ 81 < 2 ^ 272 ∧ 2 ^ 272 < table10KeySpaceProduct ∧
      table10KeySpaceProduct < 2 ^ 273 := by
  rw [table10KeySpaceProduct_eq]
  have h272 : (2 : ℕ) ^ 272 = 2 ^ 136 * 2 ^ 136 := by rw [← pow_add]
  have h273 : (2 : ℕ) ^ 273 = 2 * (2 ^ 136 * 2 ^ 136) := by rw [← pow_add, ← pow_succ']
  rw [h272, h273]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Exact count of integers strictly between `10 ^ 6` and `10 ^ 9` (row `B` of Table 10,
`paper.md:451`, where Table 10 lists `10 ^ 3`). -/
theorem table10_paramB_integer_count :
    (Finset.Ioo (10 ^ 6 : ℕ) (10 ^ 9)).card = 998999999 := by
  rw [Nat.card_Ioo]
  norm_num

/-- Replacing Table 10's `10 ^ 3` factor for `B` by the actual integer count `998999999` yields a
keyspace strictly exceeding `2 ^ 292`. -/
theorem corrected_keyspace_gt_two_pow_292 :
    2 ^ 292 <
      (4 * 10 ^ 15) * (2 * 10 ^ 15) * (Finset.Ioo (10 ^ 6 : ℕ) (10 ^ 9)).card *
        10 ^ 9 * 10 ^ 9 * 10 ^ 15 * 10 ^ 15 := by
  rw [table10_paramB_integer_count]
  have h292 : (2 : ℕ) ^ 292 = 2 ^ 146 * 2 ^ 146 := by rw [← pow_add]
  rw [h292]
  norm_num

end Papers.arxiv_2310_05940
