module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kin Cheong Sou, Henrik Sandberg, "Resilient
   Scheduling of Control Software Updates in Radial Power Distribution Systems",
   arXiv:2307.12277 (v1), https://arxiv.org/abs/2307.12277v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2307_12277.RolloutFormulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Customized Best-Fit-Decreasing Greedy Scheduling Algorithm

Formalizes Algorithm 2 of Kin Cheong Sou and Henrik Sandberg, *Resilient
Scheduling of Control Software Updates in Radial Power Distribution Systems* (`arXiv:2307.12277v1`),
including update size sorting, opened-slot residual capacity tracking, bubble-swap slot ordering,
full vector bin packing and continuous-time rollout correctness, and exact equivalence with the
literal un-guarded loop whenever every column has a positive entry, under standard Lean axioms.

## Source correspondence

- `\label{sec:solution}`, `\label{alg:BFD}` (`main.tex` L594–639): `bfdUpdateSize`,
  `bfdSortedOrder`, `BFDState`, `bfdInitState`, `bfdBubbleSwap`, `bfdStep`, `bfdRun`,
  `bfdRun_sumCap_eq`, `bfdRun_slotOrder_monotone`, `bfdBins`, `bfdRun_isVectorBinPackingFeasible`,
  `bfdRun_slottedSchedule_isContinuousRolloutFeasible`, `bfdRawStep`, `bfdRawRun`,
  `bfdRawRun_eq_bfdRun_of_exists_pos`, and `bfdRawRun_zero_defect`.

## Formalization Notes

1. **Unopened-slot guard in Algorithm 2 (`\ref{alg:BFD}`, `main.tex` L616–622)**:
   Line 12 checks `C(:, s_j) ≥ H(:, u_i)` before line 15 (`j > N_y`) with `C` initialized to `0`.
   When every column of `H` has a positive entry, `bfdRawRun = bfdRun`
   (`bfdRawRun_eq_bfdRun_of_exists_pos`); at `H = 0` (`N > 0`, `b ≥ 0`), `bfdRawRun` assigns all
   updates to slot `0` while leaving `N_y = 0` and `y = 0` (`bfdRawRun_zero_defect`).
-/

public section

namespace Papers.arxiv_2307_12277

open Matrix

/-- Column-sum scalar update size `∑ k, H k i` used to sort updates in decreasing order. -/
def bfdUpdateSize {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (i : Fin N) : ℝ := ∑ k : Fin K, H k i

/-- Unapplied definitional unfolding of `bfdUpdateSize`. -/
theorem bfdUpdateSize_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) :
    bfdUpdateSize H = fun i ↦ ∑ k : Fin K, H k i := by rfl

/-- Coordinate evaluation of `bfdUpdateSize`. -/
@[simp] theorem bfdUpdateSize_apply {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (i : Fin N) :
    bfdUpdateSize H i = ∑ k : Fin K, H k i := by rfl

/-- Representation of `bfdUpdateSize H` as the row-vector product `1 ᵥ* H`. -/
theorem bfdUpdateSize_eq_one_vecMul {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) :
    bfdUpdateSize H = (1 : Fin K → ℝ) ᵥ* H := by ext i; simp [Matrix.vecMul, dotProduct]

/-- Stable permutation ordering update indices `Fin N` by non-increasing `bfdUpdateSize H`. -/
noncomputable def bfdSortedOrder {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) : Equiv.Perm (Fin N) :=
  Tuple.sortDesc (bfdUpdateSize H)

/-- Definitional unfolding of `bfdSortedOrder`. -/
theorem bfdSortedOrder_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) :
    bfdSortedOrder H = Tuple.sortDesc (bfdUpdateSize H) := by rfl

/-- Composing `bfdUpdateSize H` with `bfdSortedOrder H` produces an antitone sequence. -/
theorem antitone_bfdSortedOrder {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) :
    Antitone (bfdUpdateSize H ∘ bfdSortedOrder H) := Tuple.antitone_sortDesc (bfdUpdateSize H)

/-- Mutable imperative state maintained by the best-fit-decreasing scheduling algorithm. -/
@[ext] structure BFDState (K N : ℕ) where
  /-- Assignment matrix `x i s`, equal to `1` when update `i` is placed in slot `s`. -/
  x : Matrix (Fin N) (Fin N) ℝ
  /-- Slot activation indicator `y s`, equal to `1` when slot `s` has been opened. -/
  y : Fin N → ℝ
  /-- Number of opened time slots. -/
  numUsed : ℕ
  /-- Residual capacity matrix `cap k s` across constraints `k` and slots `s`. -/
  cap : Matrix (Fin K) (Fin N) ℝ
  /-- Scalar sum-up residual capacity `sumCap s` for each slot `s`. -/
  sumCap : Fin N → ℝ
  /-- Current ordering of slot indices sorted by non-decreasing `sumCap` on opened slots. -/
  slotOrder : Fin N → Fin N

/-- Initial state of the best-fit-decreasing algorithm prior to scanning updates. -/
def bfdInitState (K N : ℕ) (b : Fin K → ℝ) : BFDState K N :=
  ⟨0, 0, 0, 0, fun _ ↦ ∑ k : Fin K, b k, id⟩

/-- Initial assignment matrix of `bfdInitState`. -/
@[simp] theorem bfdInitState_x (K N : ℕ) (b : Fin K → ℝ) : (bfdInitState K N b).x = 0 := by rfl
/-- Initial slot indicator vector of `bfdInitState`. -/
@[simp] theorem bfdInitState_y (K N : ℕ) (b : Fin K → ℝ) : (bfdInitState K N b).y = 0 := by rfl
/-- Initial opened slot count of `bfdInitState`. -/
@[simp] theorem bfdInitState_numUsed (K N : ℕ) (b : Fin K → ℝ) :
    (bfdInitState K N b).numUsed = 0 := by rfl
/-- Initial residual capacity matrix of `bfdInitState`. -/
@[simp] theorem bfdInitState_cap (K N : ℕ) (b : Fin K → ℝ) : (bfdInitState K N b).cap = 0 := by rfl
/-- Initial sum-up residual capacity vector of `bfdInitState`. -/
@[simp] theorem bfdInitState_sumCap (K N : ℕ) (b : Fin K → ℝ) :
    (bfdInitState K N b).sumCap = fun _ ↦ ∑ k : Fin K, b k := by rfl
/-- Initial slot ordering of `bfdInitState`. -/
@[simp] theorem bfdInitState_slotOrder (K N : ℕ) (b : Fin K → ℝ) :
    (bfdInitState K N b).slotOrder = id := by rfl

/-- Bubble-swap pass updating `slotOrder` from position `m` down to `0` by comparing adjacent
`sumCap` values. -/
noncomputable def bfdBubbleSwap {N : ℕ} (sumCap : Fin N → ℝ) (slotOrder : Fin N → Fin N) :
    (m : ℕ) → m < N → (Fin N → Fin N)
  | 0, _ => slotOrder
  | m + 1, hm =>
    let cur : Fin N := ⟨m + 1, hm⟩
    let prev : Fin N := ⟨m, Nat.lt_of_succ_lt hm⟩
    let slotOrder' := if sumCap (slotOrder cur) < sumCap (slotOrder prev) then
      slotOrder ∘ Equiv.swap cur prev else slotOrder
    bfdBubbleSwap sumCap slotOrder' m (Nat.lt_of_succ_lt hm)

private noncomputable def bfdOpenSlot {K N : ℕ} (b : Fin K → ℝ) (st : BFDState K N)
    (nyIdx : Fin N) : BFDState K N :=
  { st with numUsed := st.numUsed + 1, cap := fun k s ↦ if s = nyIdx then b k else st.cap k s,
            y := Function.update st.y nyIdx 1 }

@[simp] private theorem bfdOpenSlot_x {K N : ℕ} (b : Fin K → ℝ) (st : BFDState K N)
    (s₀ : Fin N) : (bfdOpenSlot b st s₀).x = st.x := rfl
@[simp] private theorem bfdOpenSlot_y {K N : ℕ} (b : Fin K → ℝ) (st : BFDState K N)
    (s₀ : Fin N) : (bfdOpenSlot b st s₀).y = Function.update st.y s₀ 1 := rfl
@[simp] private theorem bfdOpenSlot_numUsed {K N : ℕ} (b : Fin K → ℝ) (st : BFDState K N)
    (s₀ : Fin N) : (bfdOpenSlot b st s₀).numUsed = st.numUsed + 1 := rfl
@[simp] private theorem bfdOpenSlot_cap {K N : ℕ} (b : Fin K → ℝ) (st : BFDState K N)
    (s₀ : Fin N) (k : Fin K) (s : Fin N) :
    (bfdOpenSlot b st s₀).cap k s = if s = s₀ then b k else st.cap k s := rfl
@[simp] private theorem bfdOpenSlot_sumCap {K N : ℕ} (b : Fin K → ℝ) (st : BFDState K N)
    (s₀ : Fin N) : (bfdOpenSlot b st s₀).sumCap = st.sumCap := rfl
@[simp] private theorem bfdOpenSlot_slotOrder {K N : ℕ} (b : Fin K → ℝ) (st : BFDState K N)
    (s₀ : Fin N) : (bfdOpenSlot b st s₀).slotOrder = st.slotOrder := rfl

private noncomputable def bfdApplyChoice {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ)
    (u : Fin N) (st' : BFDState K N) (sStar jExit : Fin N) : BFDState K N :=
  let sumCap' := Function.update st'.sumCap sStar (st'.sumCap sStar - bfdUpdateSize H u)
  { st' with x := fun i s ↦ if i = u ∧ s = sStar then 1 else st'.x i s,
             cap := fun k s ↦ if s = sStar then st'.cap k s - H k u else st'.cap k s,
             sumCap := sumCap',
             slotOrder := bfdBubbleSwap sumCap' st'.slotOrder (jExit : ℕ) jExit.isLt }

@[simp] private theorem bfdApplyChoice_x {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (u : Fin N)
    (st' : BFDState K N) (sStar jExit : Fin N) (i s : Fin N) :
    (bfdApplyChoice H u st' sStar jExit).x i s = if i = u ∧ s = sStar then 1 else st'.x i s := rfl
@[simp] private theorem bfdApplyChoice_y {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (u : Fin N)
    (st' : BFDState K N) (sStar jExit : Fin N) :
    (bfdApplyChoice H u st' sStar jExit).y = st'.y := rfl
@[simp] private theorem bfdApplyChoice_numUsed {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ)
    (u : Fin N) (st' : BFDState K N) (sStar jExit : Fin N) :
    (bfdApplyChoice H u st' sStar jExit).numUsed = st'.numUsed := rfl
@[simp] private theorem bfdApplyChoice_cap {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (u : Fin N)
    (st' : BFDState K N) (sStar jExit : Fin N) (k : Fin K) (s : Fin N) :
    (bfdApplyChoice H u st' sStar jExit).cap k s =
      if s = sStar then st'.cap k s - H k u else st'.cap k s := rfl
@[simp] private theorem bfdApplyChoice_sumCap {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (u : Fin N)
    (st' : BFDState K N) (sStar jExit : Fin N) : (bfdApplyChoice H u st' sStar jExit).sumCap =
      Function.update st'.sumCap sStar (st'.sumCap sStar - bfdUpdateSize H u) := rfl
@[simp] private theorem bfdApplyChoice_slotOrder {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ)
    (u : Fin N) (st' : BFDState K N) (sStar jExit : Fin N) :
    (bfdApplyChoice H u st' sStar jExit).slotOrder =
      bfdBubbleSwap (Function.update st'.sumCap sStar (st'.sumCap sStar - bfdUpdateSize H u))
        st'.slotOrder (jExit : ℕ) jExit.isLt := rfl

private noncomputable def bfdFindSlot {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (b : Fin K → ℝ)
    (u : Fin N) (st : BFDState K N) : ℕ → Option (BFDState K N × Fin N × Fin N)
  | m =>
    if hm : m < N then
      let j : Fin N := ⟨m, hm⟩
      if m < st.numUsed ∧ ∀ k : Fin K, H k u ≤ st.cap k (st.slotOrder j) then
        some (st, st.slotOrder j, j)
      else if h_open : st.numUsed ≤ m then
        some (bfdOpenSlot b st ⟨st.numUsed, Nat.lt_of_le_of_lt h_open hm⟩, j, j)
      else bfdFindSlot H b u st (m + 1)
    else none
termination_by m => N - m

/-- Single outer-loop iteration of the guarded best-fit-decreasing algorithm for sorted step
`step : Fin N`. -/
noncomputable def bfdStep {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (b : Fin K → ℝ)
    (st : BFDState K N) (step : Fin N) : BFDState K N :=
  let u := bfdSortedOrder H step
  match bfdFindSlot H b u st 0 with
  | none => st
  | some (st', sStar, jExit) => bfdApplyChoice H u st' sStar jExit

private noncomputable def bfdRunSteps {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (b : Fin K → ℝ) :
    (p : ℕ) → p ≤ N → BFDState K N
  | 0, _ => bfdInitState K N b
  | p + 1, hp => bfdStep H b (bfdRunSteps H b p (Nat.le_of_succ_le hp)) ⟨p, hp⟩

/-- Complete execution of the guarded best-fit-decreasing scheduling algorithm over all `N`
updates. -/
noncomputable def bfdRun {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (b : Fin K → ℝ) :
    BFDState K N := bfdRunSteps H b N le_rfl

private noncomputable def bfdRawFindSlot {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (b : Fin K → ℝ)
    (u : Fin N) (st : BFDState K N) : ℕ → Option (BFDState K N × Fin N × Fin N)
  | m =>
    if hm : m < N then
      let j : Fin N := ⟨m, hm⟩
      if ∀ k : Fin K, H k u ≤ st.cap k (st.slotOrder j) then some (st, st.slotOrder j, j)
      else if h_open : st.numUsed ≤ m then
        some (bfdOpenSlot b st ⟨st.numUsed, Nat.lt_of_le_of_lt h_open hm⟩, j, j)
      else bfdRawFindSlot H b u st (m + 1)
    else none
termination_by m => N - m

/-- Single outer-loop iteration of the literal un-guarded best-fit-decreasing algorithm for
sorted step `step : Fin N`. -/
noncomputable def bfdRawStep {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (b : Fin K → ℝ)
    (st : BFDState K N) (step : Fin N) : BFDState K N :=
  let u := bfdSortedOrder H step
  match bfdRawFindSlot H b u st 0 with
  | none => st
  | some (st', sStar, jExit) => bfdApplyChoice H u st' sStar jExit

private noncomputable def bfdRawRunSteps {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ)
    (b : Fin K → ℝ) : (p : ℕ) → p ≤ N → BFDState K N
  | 0, _ => bfdInitState K N b
  | p + 1, hp => bfdRawStep H b (bfdRawRunSteps H b p (Nat.le_of_succ_le hp)) ⟨p, hp⟩

/-- Complete execution of the literal un-guarded best-fit-decreasing algorithm over all `N`
updates. -/
noncomputable def bfdRawRun {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (b : Fin K → ℝ) :
    BFDState K N := bfdRawRunSteps H b N le_rfl

/-! ### Correctness and equivalence analysis of the best-fit-decreasing algorithm -/

private theorem bfdBubbleSwap_bijective {N : ℕ} (sumCap : Fin N → ℝ) :
    ∀ (m : ℕ) (hm : m < N) {slotOrder : Fin N → Fin N}, Function.Bijective slotOrder →
      Function.Bijective (bfdBubbleSwap sumCap slotOrder m hm)
  | 0, _, _, hbij => hbij
  | m + 1, hm, _, hbij => by
    simp only [bfdBubbleSwap]; apply bfdBubbleSwap_bijective sumCap m (Nat.lt_of_succ_lt hm)
    split_ifs <;> [exact hbij.comp (Equiv.bijective _); exact hbij]

private theorem bfdBubbleSwap_eq_of_gt {N : ℕ} (sumCap : Fin N → ℝ) :
    ∀ (m : ℕ) (hm : m < N) (slotOrder : Fin N → Fin N) (k : Fin N),
      m < (k : ℕ) → bfdBubbleSwap sumCap slotOrder m hm k = slotOrder k
  | 0, _, _, _, _ => rfl
  | m + 1, hm, slotOrder, k, hk => by
    simp only [bfdBubbleSwap]
    rw [bfdBubbleSwap_eq_of_gt sumCap m (Nat.lt_of_succ_lt hm) _ k (Nat.lt_of_succ_lt hk)]
    split_ifs
    · have h₁ : k ≠ ⟨m + 1, hm⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      have h₂ : k ≠ ⟨m, Nat.lt_of_succ_lt hm⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · rfl

private theorem bfdBubbleSwap_sorted {N M : ℕ} (sumCap : Fin N → ℝ) :
    ∀ (m : ℕ) (hm : m < N), m < M → ∀ (slotOrder : Fin N → Fin N),
      (∀ x y : Fin N, (x : ℕ) < (y : ℕ) → (y : ℕ) < M → (y : ℕ) ≠ m →
        sumCap (slotOrder x) ≤ sumCap (slotOrder y)) →
      ∀ x y : Fin N, (x : ℕ) ≤ (y : ℕ) → (y : ℕ) < M →
        sumCap (bfdBubbleSwap sumCap slotOrder m hm x) ≤
          sumCap (bfdBubbleSwap sumCap slotOrder m hm y)
  | 0, _, _, slotOrder, h, x, y, hxy, hyM => by
    rcases Nat.eq_or_lt_of_le hxy with heq | hlt
    · rw [Fin.ext heq]
    · exact h x y hlt hyM (by omega)
  | m + 1, hm, hmM, slotOrder, h, x, y, hxy, hyM => by
    simp only [bfdBubbleSwap]
    apply bfdBubbleSwap_sorted sumCap m (Nat.lt_of_succ_lt hm) (Nat.lt_of_succ_lt hmM) _
      (fun a b hab hbM hbm ↦ ?_) x y hxy hyM
    set cur : Fin N := ⟨m + 1, hm⟩
    set prev : Fin N := ⟨m, Nat.lt_of_succ_lt hm⟩
    split_ifs with hlt
    · by_cases hbc : b = cur
      · subst b
        have hswap_c : Equiv.swap cur prev cur = prev := Equiv.swap_apply_left cur prev
        simp only [Function.comp_apply]; rw [hswap_c]
        by_cases hap : a = prev
        · subst a; simp [Equiv.swap_apply_right, hlt.le]
        · have ha_lt : (a : ℕ) < m := by
            have : (a : ℕ) ≠ m := fun heq ↦ hap (Fin.ext heq)
            change (a : ℕ) < m + 1 at hab; omega
          have hac : a ≠ cur := fun heq ↦ by subst a; simp [cur] at ha_lt
          rw [Equiv.swap_apply_of_ne_of_ne hac hap]
          exact h a prev ha_lt (Nat.lt_of_succ_lt hmM) (by simp [prev])
      · have hbp : b ≠ prev := fun heq ↦ hbm (by subst b; rfl)
        have hbn : (b : ℕ) ≠ m + 1 := fun heq ↦ hbc (Fin.ext heq)
        simp only [Function.comp_apply]; rw [Equiv.swap_apply_of_ne_of_ne hbc hbp]
        refine h (Equiv.swap cur prev a) b ?_ hbM hbn
        by_cases hac : a = cur
        · subst a; rw [Equiv.swap_apply_left]; exact Nat.lt_trans (Nat.lt_succ_self m) hab
        · by_cases hap : a = prev
          · subst a; rw [Equiv.swap_apply_right]; change m < (b : ℕ) at hab; change m + 1 < (b : ℕ)
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hac hap]; exact hab
    · push Not at hlt
      by_cases hbc : b = cur
      · subst b
        by_cases hap : a = prev
        · subst a; exact hlt
        · have ha_lt : (a : ℕ) < m := by
            have : (a : ℕ) ≠ m := fun heq ↦ hap (Fin.ext heq)
            change (a : ℕ) < m + 1 at hab; omega
          exact (h a prev ha_lt (Nat.lt_of_succ_lt hmM) (by simp [prev])).trans hlt
      · exact h a b hab hbM (fun heq ↦ hbc (Fin.ext heq))

private theorem slotOrder_lt_of_bijective {N : ℕ} {slotOrder : Fin N → Fin N} {M : ℕ}
    (hbij : Function.Bijective slotOrder) (hid : ∀ s : Fin N, M ≤ (s : ℕ) → slotOrder s = s)
    {j : Fin N} (hj : (j : ℕ) < M) : (slotOrder j : ℕ) < M := by
  by_contra hge; have heq := hbij.1 (hid (slotOrder j) (Nat.le_of_not_lt hge)); omega

private theorem bfdFindSlot_spec {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (b : Fin K → ℝ)
    (u : Fin N) (st : BFDState K N) (hne : st.numUsed < N) :
    ∀ m ≤ st.numUsed,
      (∃ j : Fin N, m ≤ (j : ℕ) ∧ (j : ℕ) < st.numUsed ∧
        (∀ k : Fin K, H k u ≤ st.cap k (st.slotOrder j)) ∧
        bfdFindSlot H b u st m = some (st, st.slotOrder j, j)) ∨
      bfdFindSlot H b u st m =
        some (bfdOpenSlot b st ⟨st.numUsed, hne⟩, ⟨st.numUsed, hne⟩, ⟨st.numUsed, hne⟩) := by
  intro m hm
  induction hdiff : st.numUsed - m generalizing m with
  | zero =>
    have hm_eq : m = st.numUsed := by omega
    subst hm_eq; right; rw [bfdFindSlot]; simp [hne]
  | succ _ ih =>
    have hm_lt : m < st.numUsed := by omega
    have hm_N : m < N := Nat.lt_trans hm_lt hne
    by_cases hfit : ∀ k : Fin K, H k u ≤ st.cap k (st.slotOrder ⟨m, hm_N⟩)
    · exact Or.inl ⟨⟨m, hm_N⟩, le_rfl, hm_lt, hfit, by rw [bfdFindSlot]; simp [hm_N, hm_lt, hfit]⟩
    · have hstep : bfdFindSlot H b u st m = bfdFindSlot H b u st (m + 1) := by
        rw [bfdFindSlot]; simp [hm_N, hm_lt, hfit, Nat.not_le_of_gt hm_lt]
      rw [hstep]
      rcases ih (m + 1) (by omega) (by omega) with ⟨j, hmj, hj_lt, hj_fit, hj_eq⟩ | hnew
      exacts [Or.inl ⟨j, by omega, hj_lt, hj_fit, hj_eq⟩, Or.inr hnew]

private structure BFDUnopenedInv {K N : ℕ} (b : Fin K → ℝ) (p : ℕ) (st : BFDState K N) :
    Prop where
  numUsed_le : st.numUsed ≤ p
  slotOrder_bij : Function.Bijective st.slotOrder
  slotOrder_unopened : ∀ s : Fin N, st.numUsed ≤ (s : ℕ) → st.slotOrder s = s
  cap_unopened : ∀ s : Fin N, st.numUsed ≤ (s : ℕ) → ∀ k : Fin K, st.cap k s = 0
  sumCap_eq : ∀ s : Fin N,
    st.sumCap s = if (s : ℕ) < st.numUsed then ∑ k : Fin K, st.cap k s else ∑ k : Fin K, b k

private theorem bfdApplyChoice_unopened {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ}
    {p : ℕ} {u : Fin N} {st' : BFDState K N} {sStar jExit : Fin N}
    (hinv : BFDUnopenedInv b (p + 1) st') (hsStar_lt : (sStar : ℕ) < st'.numUsed)
    (hjExit_lt : (jExit : ℕ) < st'.numUsed) :
    BFDUnopenedInv b (p + 1) (bfdApplyChoice H u st' sStar jExit) where
  numUsed_le := by simpa using hinv.numUsed_le
  slotOrder_bij := by
    rw [bfdApplyChoice_slotOrder]
    exact bfdBubbleSwap_bijective _ (jExit : ℕ) jExit.isLt hinv.slotOrder_bij
  slotOrder_unopened s hs := by
    rw [bfdApplyChoice_numUsed] at hs
    rw [bfdApplyChoice_slotOrder,
      bfdBubbleSwap_eq_of_gt _ (jExit : ℕ) jExit.isLt st'.slotOrder s (by omega)]
    exact hinv.slotOrder_unopened s hs
  cap_unopened s hs k := by
    rw [bfdApplyChoice_numUsed] at hs
    have hne : s ≠ sStar := fun h ↦ by subst s; omega
    rw [bfdApplyChoice_cap, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    exact hinv.cap_unopened s hs k
  sumCap_eq s := by
    rw [bfdApplyChoice_sumCap, bfdApplyChoice_numUsed]
    by_cases hss : s = sStar
    · subst s; simp [hsStar_lt, hinv.sumCap_eq sStar, bfdUpdateSize_apply, Finset.sum_sub_distrib]
    · simp [Function.update, hss, hinv.sumCap_eq s]

private theorem bfdOpenSlot_unopened {K N : ℕ} {b : Fin K → ℝ} {p : ℕ} {st : BFDState K N}
    (hinv : BFDUnopenedInv b p st) (hlt_N : st.numUsed < N) :
    BFDUnopenedInv b (p + 1) (bfdOpenSlot b st ⟨st.numUsed, hlt_N⟩) where
  numUsed_le := Nat.succ_le_succ hinv.numUsed_le
  slotOrder_bij := hinv.slotOrder_bij
  slotOrder_unopened s hs := hinv.slotOrder_unopened s (by simpa using Nat.le_of_succ_le hs)
  cap_unopened s hs k := by
    rw [bfdOpenSlot_numUsed] at hs
    have hne : s ≠ ⟨st.numUsed, hlt_N⟩ := fun h ↦ by subst s; exact Nat.lt_irrefl _ hs
    rw [bfdOpenSlot_cap, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    exact hinv.cap_unopened s (by omega) k
  sumCap_eq s := by
    rw [bfdOpenSlot_sumCap, bfdOpenSlot_numUsed]
    by_cases hss : s = ⟨st.numUsed, hlt_N⟩
    · subst s; simp [hinv.sumCap_eq]
    · have hlt_iff : (s : ℕ) < st.numUsed + 1 ↔ (s : ℕ) < st.numUsed := by
        have : (s : ℕ) ≠ st.numUsed := fun h ↦ hss (Fin.ext h); omega
      simp [hss, hlt_iff, hinv.sumCap_eq s]

private theorem bfdRunSteps_unopened_inv {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ)
    (b : Fin K → ℝ) : ∀ (p : ℕ) (hp : p ≤ N), BFDUnopenedInv b p (bfdRunSteps H b p hp)
  | 0, _ => ⟨le_rfl, Function.bijective_id, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩
  | p + 1, hp => by
    set st := bfdRunSteps H b p (Nat.le_of_succ_le hp)
    have ih := bfdRunSteps_unopened_inv H b p (Nat.le_of_succ_le hp)
    have hlt_N : st.numUsed < N := Nat.lt_of_le_of_lt ih.numUsed_le hp
    set u := bfdSortedOrder H ⟨p, hp⟩ with hu
    change BFDUnopenedInv b (p + 1) (bfdStep H b st ⟨p, hp⟩); rw [bfdStep, ← hu]
    rcases bfdFindSlot_spec H b u st hlt_N 0 (Nat.zero_le _) with ⟨jExit, _, hj_lt, _, hf⟩ | hf
    · rw [hf]
      exact bfdApplyChoice_unopened
        ⟨Nat.le_succ_of_le ih.numUsed_le, ih.slotOrder_bij, ih.slotOrder_unopened,
          ih.cap_unopened, ih.sumCap_eq⟩
        (slotOrder_lt_of_bijective ih.slotOrder_bij ih.slotOrder_unopened hj_lt) hj_lt
    · rw [hf]; exact bfdApplyChoice_unopened (bfdOpenSlot_unopened ih hlt_N) (by simp) (by simp)

/-- The number of opened slots in `bfdRun H b` never exceeds the total number of updates `N`. -/
theorem bfdRun_numUsed_le {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (b : Fin K → ℝ) :
    (bfdRun H b).numUsed ≤ N := (bfdRunSteps_unopened_inv H b N le_rfl).numUsed_le

/-- Exact characterization of `(bfdRun H b).sumCap s` as the column sum of residual capacity on
opened slots and `∑ k, b k` on unopened slots. -/
theorem bfdRun_sumCap_eq {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (b : Fin K → ℝ) (s : Fin N) :
    (bfdRun H b).sumCap s =
      if (s : ℕ) < (bfdRun H b).numUsed then ∑ k : Fin K, (bfdRun H b).cap k s
      else ∑ k : Fin K, b k := (bfdRunSteps_unopened_inv H b N le_rfl).sumCap_eq s

private theorem bfdRunSteps_slotOrder_sorted {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ}
    (b : Fin K → ℝ) (hsz : ∀ i : Fin N, 0 ≤ bfdUpdateSize H i) :
    ∀ (p : ℕ) (hp : p ≤ N), let st := bfdRunSteps H b p hp
      (∀ s : Fin N, st.sumCap s ≤ ∑ k : Fin K, b k) ∧
      ∀ j₁ j₂ : Fin N, (j₁ : ℕ) ≤ (j₂ : ℕ) → (j₂ : ℕ) < st.numUsed →
        st.sumCap (st.slotOrder j₁) ≤ st.sumCap (st.slotOrder j₂)
  | 0, _ => ⟨fun _ ↦ le_rfl, fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | p + 1, hp => by
    set st := bfdRunSteps H b p (Nat.le_of_succ_le hp) with hst
    have uinv := bfdRunSteps_unopened_inv H b p (Nat.le_of_succ_le hp)
    obtain ⟨hcap_le, hmono⟩ := bfdRunSteps_slotOrder_sorted b hsz p (Nat.le_of_succ_le hp)
    rw [← hst] at uinv hcap_le hmono
    have hlt_N : st.numUsed < N := Nat.lt_of_le_of_lt uinv.numUsed_le hp
    set u := bfdSortedOrder H ⟨p, hp⟩ with hu
    have hstep_choice : ∀ (st' : BFDState K N) (sStar jExit : Fin N),
        sStar = st'.slotOrder jExit →
        (hj_lt : (jExit : ℕ) < st'.numUsed) → Function.Bijective st'.slotOrder →
        (∀ s : Fin N, st'.sumCap s ≤ ∑ k : Fin K, b k) →
        (∀ j₁ j₂ : Fin N, (j₁ : ℕ) ≤ (j₂ : ℕ) → (j₂ : ℕ) < st'.numUsed →
          st'.sumCap (st'.slotOrder j₁) ≤ st'.sumCap (st'.slotOrder j₂)) →
        let res := bfdApplyChoice H u st' sStar jExit
        (∀ s : Fin N, res.sumCap s ≤ ∑ k : Fin K, b k) ∧
          ∀ j₁ j₂ : Fin N, (j₁ : ℕ) ≤ (j₂ : ℕ) → (j₂ : ℕ) < res.numUsed →
            res.sumCap (res.slotOrder j₁) ≤ res.sumCap (res.slotOrder j₂) := by
      intro st' sStar jExit hs_eq hj_lt hbij hle' hmono'
      subst hs_eq
      refine ⟨fun s ↦ ?_, fun j₁ j₂ hj12 hj2 ↦ ?_⟩
      · dsimp only [bfdApplyChoice_sumCap]
        by_cases hs : s = st'.slotOrder jExit
        · subst s; simp only [Function.update_self]; linarith [hle' (st'.slotOrder jExit), hsz u]
        · simp [Function.update, hs, hle' s]
      · rw [bfdApplyChoice_numUsed] at hj2
        rw [bfdApplyChoice_sumCap, bfdApplyChoice_slotOrder]
        refine bfdBubbleSwap_sorted _ (jExit : ℕ) jExit.isLt hj_lt st'.slotOrder
          (fun x y hxy hyM hy_ne ↦ ?_) j₁ j₂ hj12 hj2
        have hy_slot_ne : st'.slotOrder y ≠ st'.slotOrder jExit :=
          fun heq ↦ hy_ne (congrArg Fin.val (hbij.1 heq))
        have hx_le : Function.update st'.sumCap (st'.slotOrder jExit)
            (st'.sumCap (st'.slotOrder jExit) - bfdUpdateSize H u) (st'.slotOrder x) ≤
            st'.sumCap (st'.slotOrder x) := by
          by_cases hx_eq : st'.slotOrder x = st'.slotOrder jExit
          · rw [hx_eq, Function.update_self]; linarith [hsz u]
          · simp [Function.update, hx_eq]
        rw [Function.update_of_ne hy_slot_ne]
        exact hx_le.trans (hmono' x y hxy.le hyM)
    dsimp only [bfdRunSteps]; rw [← hst, bfdStep, ← hu]
    rcases bfdFindSlot_spec H b u st hlt_N 0 (Nat.zero_le _) with ⟨jExit, _, hj_lt, _, hf⟩ | hf
    · rw [hf]; dsimp only
      exact hstep_choice st (st.slotOrder jExit) jExit rfl hj_lt uinv.slotOrder_bij hcap_le hmono
    · rw [hf]; dsimp only
      set jNew : Fin N := ⟨st.numUsed, hlt_N⟩
      refine hstep_choice (bfdOpenSlot b st jNew) jNew jNew
        (uinv.slotOrder_unopened jNew le_rfl).symm (by simp [jNew]) uinv.slotOrder_bij
        hcap_le (fun j₁ j₂ hj12 hj2 ↦ ?_)
      rw [bfdOpenSlot_numUsed] at hj2; rw [bfdOpenSlot_sumCap, bfdOpenSlot_slotOrder]
      by_cases hj2_eq : (j₂ : ℕ) = st.numUsed
      · have hj2_fin : j₂ = jNew := Fin.ext hj2_eq
        rw [hj2_fin, uinv.slotOrder_unopened jNew le_rfl, uinv.sumCap_eq jNew]
        simp [jNew, hcap_le (st.slotOrder j₁)]
      · exact hmono j₁ j₂ hj12 (by omega)

/-- When every update has nonnegative total size `0 ≤ bfdUpdateSize H i`, `(bfdRun H b).slotOrder`
orders all opened time slots by non-decreasing sum-up residual capacity `sumCap`. -/
theorem bfdRun_slotOrder_monotone {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ} (b : Fin K → ℝ)
    (hsz : ∀ i : Fin N, 0 ≤ bfdUpdateSize H i) {j₁ j₂ : Fin N}
    (hj12 : (j₁ : ℕ) ≤ (j₂ : ℕ)) (hj2 : (j₂ : ℕ) < (bfdRun H b).numUsed) :
    (bfdRun H b).sumCap ((bfdRun H b).slotOrder j₁) ≤
      (bfdRun H b).sumCap ((bfdRun H b).slotOrder j₂) :=
  (bfdRunSteps_slotOrder_sorted b hsz N le_rfl).2 j₁ j₂ hj12 hj2

private structure BFDInvariant {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (b : Fin K → ℝ)
    (p : ℕ) (st : BFDState K N) : Prop extends BFDUnopenedInv b p st where
  numUsed_pos : 0 < p → 0 < st.numUsed
  y_eq : ∀ s : Fin N, st.y s = if (s : ℕ) < st.numUsed then 1 else 0
  x_spec : ∃ slotOf : Fin N → Fin N,
    (∀ i : Fin N, ((bfdSortedOrder H).symm i : ℕ) < p → (slotOf i : ℕ) < st.numUsed) ∧
    ∀ i s : Fin N, st.x i s = if ((bfdSortedOrder H).symm i : ℕ) < p ∧ s = slotOf i then 1 else 0
  cap_opened_eq : ∀ s : Fin N, (s : ℕ) < st.numUsed → ∀ k : Fin K,
    st.cap k s = b k - ∑ i ∈ Finset.univ.filter (fun i ↦ st.x i s = 1), H k i
  cap_opened_nonneg : ∀ s : Fin N, (s : ℕ) < st.numUsed → ∀ k : Fin K, 0 ≤ st.cap k s

private theorem bfdApplyChoice_invariant {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ}
    {p : ℕ} (hp : p + 1 ≤ N) {st' : BFDState K N} {sStar jExit : Fin N}
    (huinv : BFDUnopenedInv b (p + 1) st') (hsStar_lt : (sStar : ℕ) < st'.numUsed)
    (hjExit_lt : (jExit : ℕ) < st'.numUsed)
    (hy : ∀ s : Fin N, st'.y s = if (s : ℕ) < st'.numUsed then 1 else 0)
    (slotOf : Fin N → Fin N)
    (hslot_lt : ∀ i : Fin N, ((bfdSortedOrder H).symm i : ℕ) < p → (slotOf i : ℕ) < st'.numUsed)
    (hx_eq : ∀ i s : Fin N,
      st'.x i s = if ((bfdSortedOrder H).symm i : ℕ) < p ∧ s = slotOf i then 1 else 0)
    (hcap_eq : ∀ s : Fin N, (s : ℕ) < st'.numUsed → ∀ k : Fin K,
      st'.cap k s = b k - ∑ i ∈ Finset.univ.filter (fun i ↦ st'.x i s = 1), H k i)
    (hcap_nn : ∀ s : Fin N, (s : ℕ) < st'.numUsed → s ≠ sStar → ∀ k : Fin K, 0 ≤ st'.cap k s)
    (hfit : ∀ k : Fin K, H k (bfdSortedOrder H ⟨p, hp⟩) ≤ st'.cap k sStar) :
    BFDInvariant H b (p + 1) (bfdApplyChoice H (bfdSortedOrder H ⟨p, hp⟩) st' sStar jExit) := by
  set u := bfdSortedOrder H ⟨p, hp⟩ with hu_def
  have hu_symm : (bfdSortedOrder H).symm u = ⟨p, hp⟩ := (bfdSortedOrder H).symm_apply_apply _
  have hu_zero : ∀ s : Fin N, st'.x u s = 0 := fun s ↦ by simp [hx_eq u s, hu_symm]
  refine
    { toBFDUnopenedInv := bfdApplyChoice_unopened huinv hsStar_lt hjExit_lt
      numUsed_pos := fun _ ↦ by rw [bfdApplyChoice_numUsed]; omega
      y_eq := fun s ↦ by rw [bfdApplyChoice_y, bfdApplyChoice_numUsed]; exact hy s
      x_spec := ⟨Function.update slotOf u sStar, fun i hi ↦ ?_, fun i s ↦ ?_⟩
      cap_opened_eq := fun s hs k ↦ ?_
      cap_opened_nonneg := fun s hs k ↦ ?_ }
  · rw [bfdApplyChoice_numUsed]
    by_cases hiu : i = u
    · subst i; simpa using hsStar_lt
    · have hne : ((bfdSortedOrder H).symm i : ℕ) ≠ p := fun heq ↦ hiu <| by
        simpa [hu_def] using congrArg (bfdSortedOrder H) (Fin.ext heq : _ = ⟨p, hp⟩)
      simpa [Function.update, hiu] using hslot_lt i (by omega)
  · rw [bfdApplyChoice_x]
    by_cases hiu : i = u
    · subst i; simp [hu_symm, hu_zero s]
    · have hne : ((bfdSortedOrder H).symm i : ℕ) ≠ p := fun heq ↦ hiu <| by
        simpa [hu_def] using congrArg (bfdSortedOrder H) (Fin.ext heq : _ = ⟨p, hp⟩)
      have hiff : ((bfdSortedOrder H).symm i : ℕ) < p + 1 ↔
          ((bfdSortedOrder H).symm i : ℕ) < p := by omega
      simp [Function.update, hiu, hx_eq i s, hiff]
  · rw [bfdApplyChoice_numUsed] at hs; rw [bfdApplyChoice_cap]
    by_cases hss : s = sStar
    · subst s
      have hfilt :
          Finset.univ.filter (fun i ↦ (bfdApplyChoice H u st' sStar jExit).x i sStar = 1) =
            insert u (Finset.univ.filter fun i ↦ st'.x i sStar = 1) := by
        ext i; simp only [bfdApplyChoice_x, and_true, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert]; by_cases hiu : i = u <;> simp [hiu]
      have hu_not_mem : u ∉ Finset.univ.filter (fun i : Fin N ↦ st'.x i sStar = 1) := by
        simp [hu_zero sStar]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hfilt, Finset.sum_insert hu_not_mem,
        hcap_eq sStar hsStar_lt k]; ring
    · have hfilt :
          Finset.univ.filter (fun i ↦ (bfdApplyChoice H u st' sStar jExit).x i s = 1) =
            Finset.univ.filter (fun i ↦ st'.x i s = 1) := by ext i; simp [bfdApplyChoice_x, hss]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hss), hfilt, hcap_eq s hs k]
  · rw [bfdApplyChoice_numUsed] at hs; rw [bfdApplyChoice_cap]
    by_cases hss : s = sStar
    · subst s; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; linarith [hfit k]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hss)]; exact hcap_nn s hs hss k

private theorem bfdRunSteps_invariant {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ}
    (hfeas : IsSingletonFeasible H b) :
    ∀ (p : ℕ) (hp : p ≤ N), BFDInvariant H b p (bfdRunSteps H b p hp)
  | 0, _ =>
    { toBFDUnopenedInv := bfdRunSteps_unopened_inv H b 0 (Nat.zero_le _)
      numUsed_pos := fun h ↦ absurd h (Nat.not_lt_zero 0), y_eq := fun _ ↦ rfl
      x_spec := ⟨id, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ ↦ by simp [bfdRunSteps]⟩
      cap_opened_eq := fun _ h ↦ absurd h (Nat.not_lt_zero _)
      cap_opened_nonneg := fun _ h ↦ absurd h (Nat.not_lt_zero _) }
  | p + 1, hp => by
    set st := bfdRunSteps H b p (Nat.le_of_succ_le hp)
    have ih : BFDInvariant H b p st := bfdRunSteps_invariant hfeas p (Nat.le_of_succ_le hp)
    rcases ih.x_spec with ⟨slotOf, hslot_lt, hx_eq⟩
    have hlt_N : st.numUsed < N := Nat.lt_of_le_of_lt ih.numUsed_le hp
    set u := bfdSortedOrder H ⟨p, hp⟩ with hu_def
    change BFDInvariant H b (p + 1) (bfdStep H b st ⟨p, hp⟩); rw [bfdStep, ← hu_def]
    rcases bfdFindSlot_spec H b u st hlt_N 0 (Nat.zero_le _) with
      ⟨jExit, _, hj_lt, hj_fit, hfind⟩ | hfind
    · rw [hfind]
      exact bfdApplyChoice_invariant hp
        ⟨Nat.le_succ_of_le ih.numUsed_le, ih.slotOrder_bij, ih.slotOrder_unopened,
          ih.cap_unopened, ih.sumCap_eq⟩
        (slotOrder_lt_of_bijective ih.slotOrder_bij ih.slotOrder_unopened hj_lt) hj_lt
        ih.y_eq slotOf hslot_lt hx_eq ih.cap_opened_eq
        (fun s hs _ k ↦ ih.cap_opened_nonneg s hs k) hj_fit
    · rw [hfind]
      set jNew : Fin N := ⟨st.numUsed, hlt_N⟩
      refine bfdApplyChoice_invariant hp (bfdOpenSlot_unopened ih.toBFDUnopenedInv hlt_N)
        (by simp [jNew]) (by simp [jNew]) (fun s ↦ ?_) slotOf
        (fun i hi ↦ by simp [Nat.lt_succ_of_lt (hslot_lt i hi)]) (by simpa using hx_eq)
        (fun s hs k ↦ ?_) (fun s hs hne k ↦ ?_) (fun k ↦ ?_)
      · rw [bfdOpenSlot_y, bfdOpenSlot_numUsed]
        by_cases hss : s = jNew
        · subst s; simp [jNew]
        · have hlt_iff : (s : ℕ) < st.numUsed + 1 ↔ (s : ℕ) < st.numUsed := by
            have : (s : ℕ) ≠ st.numUsed := fun h ↦ hss (Fin.ext h); omega
          simp [Function.update, hss, ih.y_eq s, hlt_iff]
      · rw [bfdOpenSlot_numUsed] at hs; rw [bfdOpenSlot_cap, bfdOpenSlot_x]
        by_cases hss : s = jNew
        · subst s
          have hempty : (Finset.univ.filter fun i : Fin N ↦ st.x i jNew = 1) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, hx_eq i jNew]; split_ifs with hcond
            · have hlt_slot := hslot_lt i hcond.1; rw [← hcond.2] at hlt_slot
              exact False.elim (Nat.lt_irrefl _ hlt_slot)
            · norm_num
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hempty, Finset.sum_empty, sub_zero]
        · have hs_lt : (s : ℕ) < st.numUsed := by
            have : (s : ℕ) ≠ st.numUsed := fun h ↦ hss (Fin.ext h); omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hss)]; exact ih.cap_opened_eq s hs_lt k
      · rw [bfdOpenSlot_numUsed] at hs
        have hs_lt : (s : ℕ) < st.numUsed := by
          have : (s : ℕ) ≠ st.numUsed := fun h ↦ hne (Fin.ext h); omega
        rw [bfdOpenSlot_cap, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        exact ih.cap_opened_nonneg s hs_lt k
      · rw [bfdOpenSlot_cap, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hfeas u k

/-- For a singleton-feasible instance with `0 < N`, `bfdRun H b` opens at least one time slot. -/
theorem bfdRun_numUsed_pos {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ}
    (hfeas : IsSingletonFeasible H b) (hN : 0 < N) : 0 < (bfdRun H b).numUsed :=
  (bfdRunSteps_invariant hfeas N le_rfl).numUsed_pos hN

/-- Every entry of `(bfdRun H b).x` is binary (`0` or `1`) under `IsSingletonFeasible H b`. -/
theorem bfdRun_x_binary {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ}
    (hfeas : IsSingletonFeasible H b) (i s : Fin N) :
    (bfdRun H b).x i s = 0 ∨ (bfdRun H b).x i s = 1 := by
  rcases (bfdRunSteps_invariant hfeas N le_rfl).x_spec with ⟨_, _, hxeq⟩
  rw [bfdRun, hxeq i s]; split_ifs <;> simp

/-- Every entry of `(bfdRun H b).y` is binary (`0` or `1`), with `y s = 1 ↔ (s : ℕ) < numUsed`. -/
theorem bfdRun_y_spec {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ}
    (hfeas : IsSingletonFeasible H b) (s : Fin N) :
    ((bfdRun H b).y s = 0 ∨ (bfdRun H b).y s = 1) ∧
      ((bfdRun H b).y s = 1 ↔ (s : ℕ) < (bfdRun H b).numUsed) := by
  rw [bfdRun, (bfdRunSteps_invariant hfeas N le_rfl).y_eq s]; split_ifs with hs
  exacts [⟨Or.inr rfl, by simp [hs]⟩, ⟨Or.inl rfl, by simp [hs]⟩]

/-- Under `IsSingletonFeasible H b`, every update `i : Fin N` is assigned to a unique slot `s`
satisfying `(s : ℕ) < (bfdRun H b).numUsed`, and every opened slot respects capacity `b`. -/
theorem bfdRun_assignment_and_capacity {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ}
    (hfeas : IsSingletonFeasible H b) :
    (∀ i : Fin N, (∃! s : Fin N, (bfdRun H b).x i s = 1) ∧
      ∀ s : Fin N, (bfdRun H b).x i s = 1 → (s : ℕ) < (bfdRun H b).numUsed) ∧
    (∀ s : Fin N, (s : ℕ) < (bfdRun H b).numUsed →
      H *ᵥ indicatorVec (Finset.univ.filter fun i ↦ (bfdRun H b).x i s = 1) ≤ b) := by
  have inv := bfdRunSteps_invariant hfeas N le_rfl
  rcases inv.x_spec with ⟨slotOf, hslot_lt, hxeq⟩
  refine ⟨fun i ↦ ?_, fun s hs k ↦ ?_⟩
  · have hi := ((bfdSortedOrder H).symm i).isLt
    have hx_i : ∀ s : Fin N, (bfdRun H b).x i s = if s = slotOf i then 1 else 0 := fun s ↦ by
      simp [bfdRun, hxeq i s, hi]
    refine ⟨⟨slotOf i, by simp [hx_i], fun s hs ↦ ?_⟩, fun s hs ↦ ?_⟩
    · by_contra hne; simp [hx_i, hne] at hs
    · by_cases hss : s = slotOf i
      · subst s; exact hslot_lt i hi
      · simp [hx_i, hss] at hs
  · rw [mulVec_indicatorVec, bfdRun]
    have hs' : (s : ℕ) < (bfdRunSteps H b N le_rfl).numUsed := hs
    linarith [inv.cap_opened_eq s hs' k, inv.cap_opened_nonneg s hs' k]

/-- Discrete time-slot partition extracted from `bfdRun H b` over `Fin (bfdRun H b).numUsed`. -/
noncomputable def bfdBins {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (b : Fin K → ℝ)
    (j : Fin (bfdRun H b).numUsed) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦
    (bfdRun H b).x i ⟨j, Nat.lt_of_lt_of_le j.isLt (bfdRun_numUsed_le H b)⟩ = 1

/-- Membership characterization for `bfdBins`. -/
@[simp] theorem mem_bfdBins_iff {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ}
    {j : Fin (bfdRun H b).numUsed} {i : Fin N} : i ∈ bfdBins H b j ↔
      (bfdRun H b).x i ⟨j, Nat.lt_of_lt_of_le j.isLt (bfdRun_numUsed_le H b)⟩ = 1 := by
  simp [bfdBins]

/-- **Main Correctness of Best-Fit-Decreasing**: whenever `(H, b)` is singleton-feasible,
`bfdBins H b` is a valid feasible vector bin packing using `(bfdRun H b).numUsed ≤ N` slots. -/
theorem bfdRun_isVectorBinPackingFeasible {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ}
    (hfeas : IsSingletonFeasible H b) : IsVectorBinPackingFeasible H b (bfdBins H b) := by
  obtain ⟨hassgn, hcap⟩ := bfdRun_assignment_and_capacity hfeas
  refine ⟨⟨fun j₁ j₂ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_, fun i ↦ ?_⟩,
    fun j ↦ hcap ⟨j, Nat.lt_of_lt_of_le j.isLt (bfdRun_numUsed_le H b)⟩ j.isLt⟩
  · rw [mem_bfdBins_iff] at hi₁ hi₂
    rcases (hassgn i).1 with ⟨s, _, hs_uniq⟩
    have hval := congrArg Fin.val ((hs_uniq _ hi₁).trans (hs_uniq _ hi₂).symm)
    exact hne (Fin.ext (by simpa using hval))
  · rcases (hassgn i).1 with ⟨s, hs1, _⟩
    exact ⟨⟨s, (hassgn i).2 s hs1⟩, mem_bfdBins_iff.mpr hs1⟩

/-- Continuous-time rollout feasibility of the `slottedSchedule` generated from `bfdBins H b`. -/
theorem bfdRun_slottedSchedule_isContinuousRolloutFeasible {K N : ℕ}
    {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ} {Δτ : ℝ}
    (hΔ : 0 < Δτ) (hb : 0 ≤ b) (hfeas : IsSingletonFeasible H b) :
    IsContinuousRolloutFeasible H b Δτ
      (slottedSchedule Δτ (bfdRun_isVectorBinPackingFeasible hfeas).1) ∧
    rolloutMakespan (slottedSchedule Δτ (bfdRun_isVectorBinPackingFeasible hfeas).1) ≤
      (((bfdRun H b).numUsed - 1 : ℕ) : ℝ) * Δτ := by
  have hslot :=
    slottedSchedule_isContinuousRolloutFeasible hΔ hb (bfdRun_isVectorBinPackingFeasible hfeas)
  exact ⟨hslot.2.1, hslot.2.2⟩

/-! ### Comparison with the literal un-guarded loop (`bfdRawRun`) -/

private theorem bfdRawFindSlot_eq_bfdFindSlot {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ}
    {b : Fin K → ℝ} {u : Fin N} {st : BFDState K N} (hne : st.numUsed < N)
    (hslot_id : ∀ s : Fin N, st.numUsed ≤ (s : ℕ) → st.slotOrder s = s)
    (hcap_zero : ∀ s : Fin N, st.numUsed ≤ (s : ℕ) → ∀ k : Fin K, st.cap k s = 0)
    (hpos : ∃ k : Fin K, 0 < H k u) :
    ∀ m ≤ st.numUsed, bfdRawFindSlot H b u st m = bfdFindSlot H b u st m := by
  intro m hm
  induction hdiff : st.numUsed - m generalizing m with
  | zero =>
    have hm_eq : m = st.numUsed := by omega
    subst hm_eq; rcases hpos with ⟨k₀, hk₀⟩
    have hnot_fit : ¬ ∀ k : Fin K, H k u ≤ st.cap k (st.slotOrder ⟨st.numUsed, hne⟩) := by
      intro hfit; have hle := hfit k₀
      rw [hslot_id ⟨st.numUsed, hne⟩ le_rfl, hcap_zero ⟨st.numUsed, hne⟩ le_rfl k₀] at hle
      linarith
    rw [bfdRawFindSlot, bfdFindSlot]; simp [hne, hnot_fit]
  | succ _ ih =>
    have hm_lt : m < st.numUsed := by omega
    have hm_N : m < N := Nat.lt_trans hm_lt hne
    rw [bfdRawFindSlot, bfdFindSlot]
    by_cases hfit : ∀ k : Fin K, H k u ≤ st.cap k (st.slotOrder ⟨m, hm_N⟩)
    · simp [hm_N, hm_lt, hfit]
    · simp only [hm_N, ↓reduceDIte, hm_lt, true_and, hfit, ↓reduceIte, Nat.not_le_of_gt hm_lt]
      exact ih (m + 1) (by omega) (by omega)

private theorem bfdRawRunSteps_eq_bfdRunSteps_of_exists_pos {K N : ℕ}
    {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ} (hpos : ∀ i : Fin N, ∃ k : Fin K, 0 < H k i) :
    ∀ (p : ℕ) (hp : p ≤ N), bfdRawRunSteps H b p hp = bfdRunSteps H b p hp
  | 0, _ => rfl
  | p + 1, hp => by
    simp only [bfdRawRunSteps, bfdRunSteps]
    rw [bfdRawRunSteps_eq_bfdRunSteps_of_exists_pos hpos p (Nat.le_of_succ_le hp)]
    have inv := bfdRunSteps_unopened_inv H b p (Nat.le_of_succ_le hp)
    simp only [bfdRawStep, bfdStep]
    rw [bfdRawFindSlot_eq_bfdFindSlot (Nat.lt_of_le_of_lt inv.numUsed_le hp)
      inv.slotOrder_unopened inv.cap_unopened (hpos _) 0 (Nat.zero_le _)]

/-- When every update column of `H` contains at least one strictly positive entry, the literal
un-guarded procedure `bfdRawRun H b` coincides identically with `bfdRun H b`. -/
theorem bfdRawRun_eq_bfdRun_of_exists_pos {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ}
    {b : Fin K → ℝ} (hpos : ∀ i : Fin N, ∃ k : Fin K, 0 < H k i) :
    bfdRawRun H b = bfdRun H b := bfdRawRunSteps_eq_bfdRunSteps_of_exists_pos hpos N le_rfl

private theorem bfdRawRunSteps_zero {K N : ℕ} (b : Fin K → ℝ) (hN : 0 < N) :
    ∀ (p : ℕ) (hp : p ≤ N),
      let st := bfdRawRunSteps (0 : Matrix (Fin K) (Fin N) ℝ) b p hp
      st.numUsed = 0 ∧ st.y = 0 ∧ st.cap = 0 ∧ st.slotOrder = id ∧ ∀ i : Fin N,
        st.x i ⟨0, hN⟩ =
          if ((bfdSortedOrder (0 : Matrix (Fin K) (Fin N) ℝ)).symm i : ℕ) < p then 1 else 0
  | 0, _ => ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩
  | p + 1, hp => by
    set st := bfdRawRunSteps (0 : Matrix (Fin K) (Fin N) ℝ) b p (Nat.le_of_succ_le hp) with hst
    obtain ⟨hnu, hy, hcap, hso, hx⟩ := bfdRawRunSteps_zero b hN p (Nat.le_of_succ_le hp)
    rw [← hst] at hnu hy hcap hso hx
    set u := bfdSortedOrder (0 : Matrix (Fin K) (Fin N) ℝ) ⟨p, hp⟩ with hu_def
    have hfind : bfdRawFindSlot (0 : Matrix (Fin K) (Fin N) ℝ) b u st 0 =
        some (st, ⟨0, hN⟩, ⟨0, hN⟩) := by rw [bfdRawFindSlot]; simp [hN, hcap, hso]
    dsimp only [bfdRawRunSteps]; rw [← hst, bfdRawStep, ← hu_def, hfind]; dsimp only
    refine ⟨by simpa using hnu, by simpa using hy, by ext k s; simp [hcap], ?_, fun i ↦ ?_⟩
    · rw [bfdApplyChoice_slotOrder]; simp [bfdBubbleSwap, hso]
    · rw [bfdApplyChoice_x]
      by_cases hiu : i = u
      · subst i; simp [hu_def]
      · have hne_idx : ((bfdSortedOrder (0 : Matrix (Fin K) (Fin N) ℝ)).symm i : ℕ) ≠ p :=
          fun heq ↦ hiu <| by
            simpa [hu_def] using congrArg (bfdSortedOrder (0 : Matrix (Fin K) (Fin N) ℝ))
              (Fin.ext heq : _ = ⟨p, hp⟩)
        have hiff : ((bfdSortedOrder (0 : Matrix (Fin K) (Fin N) ℝ)).symm i : ℕ) < p + 1 ↔
            ((bfdSortedOrder (0 : Matrix (Fin K) (Fin N) ℝ)).symm i : ℕ) < p := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (fun h' ↦ hiu h'.1)), hx i]; simp only [hiff]

/-- **Unopened-Slot Defect of `bfdRawRun` at `H = 0`**: when `0 < N`, `H = 0`, and `0 ≤ b`
(a singleton-feasible instance), the literal un-guarded algorithm assigns every update `i` to
slot `⟨0, hN⟩` while leaving `numUsed = 0` and `y = 0`. -/
theorem bfdRawRun_zero_defect {K N : ℕ} {b : Fin K → ℝ} (hN : 0 < N) (hb : 0 ≤ b) :
    IsSingletonFeasible (0 : Matrix (Fin K) (Fin N) ℝ) b ∧
    (bfdRawRun (0 : Matrix (Fin K) (Fin N) ℝ) b).numUsed = 0 ∧
    (bfdRawRun (0 : Matrix (Fin K) (Fin N) ℝ) b).y = 0 ∧
    ∀ i : Fin N, (bfdRawRun (0 : Matrix (Fin K) (Fin N) ℝ) b).x i ⟨0, hN⟩ = 1 := by
  obtain ⟨hnu, hy, _, _, hx⟩ := bfdRawRunSteps_zero b hN N le_rfl
  refine ⟨fun _ k ↦ hb k, hnu, hy, fun i ↦ ?_⟩
  simpa [bfdRawRun, ((bfdSortedOrder (0 : Matrix (Fin K) (Fin N) ℝ)).symm i).isLt] using hx i

end Papers.arxiv_2307_12277

