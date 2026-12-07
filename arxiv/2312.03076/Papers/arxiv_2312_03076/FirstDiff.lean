module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
import Papers.arxiv_2312_03076.SendFin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Difference Subroutine (`lem:first-diff`, `defs.tex:171-173`)

Formalizes Lemma `lem:first-diff` (Braverman–Braverman–Chen–Rao Lemma 4.14) directly on standard
Lean axioms via a randomized binary-tree walk with confidence chains.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Lemma `lem:first-diff` (`defs.tex:171-173`) -/

section FirstDiff

/-- The first index `i : Fin C` at which two `C`-bit strings `mA, mB` differ, or `none` if they
are equal. -/
def firstDiff {C : ℕ} (mA mB : Fin C → Bool) : Option (Fin C) :=
  let S := Finset.univ.filter fun i : Fin C => mA i ≠ mB i
  if h : S.Nonempty then some (S.min' h) else none

theorem firstDiff_eq_none_iff {C : ℕ} (mA mB : Fin C → Bool) :
    firstDiff mA mB = none ↔ mA = mB := by
  unfold firstDiff; dsimp only
  split_ifs with h
  · simp only [false_iff]
    intro heq; obtain ⟨i, hi⟩ := h
    exact (Finset.mem_filter.mp hi).2 (congrFun heq i)
  · simp only [true_iff]
    funext i; by_contra hne
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩

theorem firstDiff_eq_some_iff {C : ℕ} (mA mB : Fin C → Bool) (j : Fin C) :
    firstDiff mA mB = some j ↔ mA j ≠ mB j ∧ ∀ i : Fin C, i.val < j.val → mA i = mB i := by
  let S := Finset.univ.filter fun i : Fin C => mA i ≠ mB i
  change (if h : S.Nonempty then some (S.min' h) else none) = some j ↔ _
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S h)).2, fun i hi => ?_⟩
      by_contra hne
      have hle : S.min' h ≤ i :=
        Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have : (S.min' h).val ≤ i.val := hle
      omega
    · rintro ⟨hj, hlt⟩
      refine le_antisymm (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)) ?_
      have hmem := (Finset.mem_filter.mp (Finset.min'_mem S h)).2
      exact not_lt.mp fun hlt' => hmem (hlt _ hlt')
  · simp only [false_iff, not_and]
    intro hj; exfalso; exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩

/-- Extended bit string on `Fin (2^d)` agreeing with `mA` on `< C` and equal to `false`
elsewhere. -/
private def padA {C : ℕ} (d : ℕ) (mA : Fin C → Bool) (j : Fin (2 ^ d)) : Bool :=
  if h : j.val < C then mA ⟨j.val, h⟩ else false

/-- Extended bit string on `Fin (2^d)` agreeing with `mB` on `< C` and equal to `true` at `C`
(so `padA` and `padB` always have a unique first differing index `≤ C`). -/
private def padB {C : ℕ} (d : ℕ) (mB : Fin C → Bool) (j : Fin (2 ^ d)) : Bool :=
  if h : j.val < C then mB ⟨j.val, h⟩ else decide (j.val = C)

/-- The unique first differing index in `Fin (2^d)` between `padA d mA` and `padB d mB`. -/
private def targetIdx {C : ℕ} (d : ℕ) (hC : C < 2 ^ d) (mA mB : Fin C → Bool) : Fin (2 ^ d) :=
  match firstDiff mA mB with
  | some i => ⟨i.val, lt_trans i.isLt hC⟩
  | none => ⟨C, hC⟩

private theorem padA_eq_padB_lt {C d : ℕ} (hC : C < 2 ^ d) (mA mB : Fin C → Bool)
    (j : Fin (2 ^ d)) (hj : j.val < (targetIdx d hC mA mB).val) :
    padA d mA j = padB d mB j := by
  unfold targetIdx firstDiff at hj
  split at hj
  · rename_i i hfd
    have hne' : (Finset.univ.filter fun i : Fin C => mA i ≠ mB i).Nonempty := by
      by_contra hc; simp [hc] at hfd
    have hi_eq : (Finset.univ.filter fun i : Fin C => mA i ≠ mB i).min' hne' = i := by
      simp only [hne', ↓reduceDIte, Option.some.injEq] at hfd; exact hfd
    have hjC : j.val < C := lt_trans hj i.isLt
    simp only [padA, padB, hjC, ↓reduceDIte]
    by_contra hneq
    have hmem : (⟨j.val, hjC⟩ : Fin C) ∈ Finset.univ.filter fun i : Fin C => mA i ≠ mB i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩
    have hle : i ≤ ⟨j.val, hjC⟩ := hi_eq ▸ Finset.min'_le _ _ hmem
    have : i.val ≤ j.val := hle
    dsimp only at hj
    omega
  · rename_i hfd
    have hempty : ¬(Finset.univ.filter fun i : Fin C => mA i ≠ mB i).Nonempty := by
      by_contra hc; simp [hc] at hfd
    simp only [padA, padB, hj, ↓reduceDIte]
    by_contra hneq
    exact hempty ⟨⟨j.val, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩⟩

private theorem padA_ne_padB_target {C d : ℕ} (hC : C < 2 ^ d) (mA mB : Fin C → Bool) :
    padA d mA (targetIdx d hC mA mB) ≠ padB d mB (targetIdx d hC mA mB) := by
  unfold targetIdx firstDiff
  split
  · rename_i i hfd
    have hne' : (Finset.univ.filter fun i : Fin C => mA i ≠ mB i).Nonempty := by
      by_contra hc; simp [hc] at hfd
    have hi_eq : (Finset.univ.filter fun i : Fin C => mA i ≠ mB i).min' hne' = i := by
      simp only [hne', ↓reduceDIte, Option.some.injEq] at hfd; exact hfd
    have hmem : i ∈ Finset.univ.filter fun i : Fin C => mA i ≠ mB i :=
      hi_eq ▸ Finset.min'_mem _ hne'
    simp only [padA, padB, i.isLt, ↓reduceDIte]
    exact (Finset.mem_filter.mp hmem).2
  · simp [padA, padB]

/-- Walk state on the binary tree of depth `d` with confidence chains of length `T` below every
leaf. `depth ≤ d` represents tree node `(depth, idx)` with interval `[idx*2^(d-depth), ...)`;
`d < depth ≤ d + T` represents confidence depth `depth - d` below leaf `idx`. -/
private structure WalkState where
  depth : ℕ
  idx : ℕ
  deriving DecidableEq

/-- Transition actions sent by Bob (2 bits = `Fin 4`):
`0`: move up to parent; `1`: move to left child; `2`: move to right child; `3`: confirm/advance
along the confidence chain. -/
private def stepWalk (d T : ℕ) (s : WalkState) (act : Fin 4) : WalkState :=
  if act.val = 0 then
    if s.depth = 0 then ⟨0, 0⟩
    else if s.depth ≤ d then ⟨s.depth - 1, s.idx / 2⟩
    else ⟨s.depth - 1, s.idx⟩
  else if act.val = 1 then
    if s.depth < d then ⟨s.depth + 1, 2 * s.idx⟩ else s
  else if act.val = 2 then
    if s.depth < d then ⟨s.depth + 1, 2 * s.idx + 1⟩ else s
  else
    if d ≤ s.depth then ⟨min (s.depth + 1) (d + T), s.idx⟩ else s

/-- Prefix of `m : Fin (2^d) → Bool` of length `k` (padded with `false` for `j ≥ k`). -/
private def prefKey (d : ℕ) (m : Fin (2 ^ d) → Bool) (k : ℕ) : Fin (2 ^ d) → Bool :=
  fun j => if j.val < k then m j else false

private theorem prefKey_eq_iff {d : ℕ} (mA mB : Fin (2 ^ d) → Bool) (k : ℕ) :
    prefKey d mA k = prefKey d mB k ↔ ∀ j : Fin (2 ^ d), j.val < k → mA j = mB j := by
  constructor
  · intro h j hj
    have := congrFun h j
    simpa [prefKey, hj] using this
  · intro h
    funext j
    simp only [prefKey]
    split_ifs with hj
    · exact h j hj
    · rfl

/-- Three hash indices `(l, mid, r)` tested at walk state `s`. -/
private def stateEndpoints (d : ℕ) (s : WalkState) : ℕ × ℕ × ℕ :=
  if s.depth < d then
    let len := 2 ^ (d - s.depth)
    let l := s.idx * len
    let mid := l + 2 ^ (d - s.depth - 1)
    let r := l + len
    (l, mid, r)
  else
    (s.idx, s.idx, s.idx + 1)

/-- Lowest common ancestor depth of valid state `s` and target leaf `iStar` in the binary tree of
depth `d`. -/
private def walkLCA (d iStar : ℕ) (s : WalkState) : ℕ :=
  let k := min s.depth d
  ((Finset.range (k + 1)).filter fun m =>
    s.idx / 2 ^ (k - m) = iStar / 2 ^ (d - m)).sup id

/-- Validity invariant for walk states: `depth ≤ d + T` and `idx < 2 ^ (min depth d)`. -/
private def WalkState.Valid (d T : ℕ) (s : WalkState) : Prop :=
  s.depth ≤ d + T ∧ s.idx < 2 ^ (min s.depth d)

private theorem WalkState.valid_root (d T : ℕ) : WalkState.Valid d T ⟨0, 0⟩ := by
  simp [WalkState.Valid]

private theorem WalkState.valid_stepWalk {d T : ℕ} {s : WalkState} (hs : s.Valid d T)
    (act : Fin 4) : (stepWalk d T s act).Valid d T := by
  unfold WalkState.Valid at hs ⊢
  unfold stepWalk
  rcases hs with ⟨hdep, hidx⟩
  rcases act with ⟨v, hv⟩
  match v, hv with
  | 0, _ =>
    simp only [↓reduceIte]
    split_ifs with h0 hd
    · simp
    · dsimp only; refine ⟨by omega, ?_⟩
      have hmin1 : min s.depth d = s.depth := Nat.min_eq_left hd
      have hmin2 : min (s.depth - 1) d = s.depth - 1 := Nat.min_eq_left (by omega)
      rw [hmin1] at hidx; rw [hmin2]
      have hpow : 2 ^ s.depth = 2 ^ (s.depth - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ s.depth by omega), pow_succ]
      rw [hpow] at hidx
      exact Nat.div_lt_of_lt_mul (by linarith)
    · dsimp only; refine ⟨by omega, ?_⟩
      have hmin1 : min s.depth d = d := Nat.min_eq_right (by omega)
      have hmin2 : min (s.depth - 1) d = d := Nat.min_eq_right (by omega)
      rw [hmin1] at hidx; rw [hmin2]
      exact hidx
  | 1, _ =>
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    split_ifs with hlt
    · dsimp only; refine ⟨by omega, ?_⟩
      have hmin1 : min s.depth d = s.depth := Nat.min_eq_left (by omega)
      have hmin2 : min (s.depth + 1) d = s.depth + 1 := Nat.min_eq_left (by omega)
      rw [hmin1] at hidx; rw [hmin2, pow_succ]
      omega
    · exact ⟨hdep, hidx⟩
  | 2, _ =>
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    split_ifs with hlt
    · dsimp only; refine ⟨by omega, ?_⟩
      have hmin1 : min s.depth d = s.depth := Nat.min_eq_left (by omega)
      have hmin2 : min (s.depth + 1) d = s.depth + 1 := Nat.min_eq_left (by omega)
      rw [hmin1] at hidx; rw [hmin2, pow_succ]
      omega
    · exact ⟨hdep, hidx⟩
  | n + 3, _ =>
    simp only [show n + 3 ≠ 0 by omega, show n + 3 ≠ 1 by omega, show n + 3 ≠
      2 by omega, ↓reduceIte]
    split_ifs with hge
    · dsimp only; refine ⟨min_le_right _ _, ?_⟩
      have hmin1 : min s.depth d = d := Nat.min_eq_right hge
      have hmin2 : min (min (s.depth + 1) (d + T)) d = d := Nat.min_eq_right (by omega)
      rw [hmin1] at hidx; rw [hmin2]
      exact hidx
    · exact ⟨hdep, hidx⟩

private theorem walkLCA_le_min (d iStar : ℕ) (s : WalkState) :
    walkLCA d iStar s ≤ min s.depth d := by
  unfold walkLCA
  apply Finset.sup_le
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_range] at hm
  exact Nat.lt_succ_iff.mp hm.1

private theorem walkLCA_mem_of_valid {d T iStar : ℕ} {s : WalkState} (hs : s.Valid d T)
    (hi : iStar < 2 ^ d) :
    s.idx / 2 ^ (min s.depth d - walkLCA d iStar s) = iStar / 2 ^ (d - walkLCA d iStar s) := by
  let k := min s.depth d
  let F := (Finset.range (k + 1)).filter fun m => s.idx / 2 ^ (k - m) = iStar / 2 ^ (d - m)
  have h0 : 0 ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩
    simp only [Nat.sub_zero, k, Nat.div_eq_of_lt hs.2, Nat.div_eq_of_lt hi]
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup F ⟨0, h0⟩ id
  have hEq : walkLCA d iStar s = m := hsup
  rw [hEq]
  exact (Finset.mem_filter.mp hm).2

private theorem le_walkLCA_iff {d T iStar : ℕ} {s : WalkState} (hs : s.Valid d T)
    (hi : iStar < 2 ^ d) {m : ℕ} (hm : m ≤ min s.depth d) :
    m ≤ walkLCA d iStar s ↔ s.idx / 2 ^ (min s.depth d - m) = iStar / 2 ^ (d - m) := by
  let k := min s.depth d
  constructor
  · intro hle
    have hlca := walkLCA_mem_of_valid hs hi
    have hdiv : ∀ a b p₁ p₂ q : ℕ, a / 2 ^ p₁ = b / 2 ^ p₂ →
        a / 2 ^ (p₁ + q) = b / 2 ^ (p₂ + q) := by
      intro a b p₁ p₂ q h
      rw [pow_add, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]
    have h1 : k - m = (k - walkLCA d iStar s) + (walkLCA d iStar s - m) := by
      have := walkLCA_le_min d iStar s; omega
    have h2 : d - m = (d - walkLCA d iStar s) + (walkLCA d iStar s - m) := by
      have := walkLCA_le_min d iStar s; omega
    rw [h1, h2]
    exact hdiv _ _ _ _ _ hlca
  · intro heq
    unfold walkLCA
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)

private theorem walkLCA_eq_min_iff {d T iStar : ℕ} {s : WalkState} (hs : s.Valid d T)
    (hi : iStar < 2 ^ d) :
    walkLCA d iStar s = min s.depth d ↔ s.idx = iStar / 2 ^ (d - min s.depth d) := by
  have hle := walkLCA_le_min d iStar s
  rw [Nat.le_antisymm_iff]
  simp only [hle, true_and, le_walkLCA_iff hs hi le_rfl, Nat.sub_self, pow_zero, Nat.div_one]

/-- Exact tree distance from a valid state `s` to the bottom `(d + T, iStar)` of target leaf
`iStar`'s confidence chain. -/
private def walkDist (d T iStar : ℕ) (s : WalkState) : ℕ :=
  let l := walkLCA d iStar s
  if l = min s.depth d then d + T - s.depth
  else (s.depth - l) + (d + T - l)

private theorem walkDist_root (d T iStar : ℕ) :
    walkDist d T iStar ⟨0, 0⟩ = d + T := by
  unfold walkDist walkLCA
  simp

private theorem idx_eq_of_walkDist_lt {d T iStar : ℕ} {s : WalkState} (hs : s.Valid d T)
    (hi : iStar < 2 ^ d) (hlt : walkDist d T iStar s < T) :
    s.idx = iStar := by
  unfold walkDist at hlt
  dsimp only at hlt
  split_ifs at hlt with heq
  · have hge : d < s.depth := by omega
    have hmin : min s.depth d = d := Nat.min_eq_right (le_of_lt hge)
    have h1 := (walkLCA_eq_min_iff hs hi).mp heq
    rw [hmin, Nat.sub_self, pow_zero, Nat.div_one] at h1
    exact h1
  · have := walkLCA_le_min d iStar s
    omega

/-- Helper: `s.idx / 2^(k - m)` when replacing `(s.depth, s.idx)` by its parent. -/
private theorem walkLCA_parent_eq {d T iStar : ℕ} {s : WalkState} (hs : s.Valid d T)
    (hi : iStar < 2 ^ d) (hgt : 0 < s.depth) (hoff : walkLCA d iStar s < min s.depth d) :
    walkLCA d iStar (stepWalk d T s ⟨0, by omega⟩) = walkLCA d iStar s := by
  have hvalid' := WalkState.valid_stepWalk hs ⟨0, by omega⟩
  have hlca_le : walkLCA d iStar s ≤ min (stepWalk d T s ⟨0, by omega⟩).depth d := by
    unfold stepWalk; simp only [↓reduceIte]; split_ifs <;> dsimp only <;> omega
  have hdiv_parent : ∀ m ≤ min (stepWalk d T s ⟨0, by omega⟩).depth d,
      (stepWalk d T s ⟨0, by omega⟩).idx / 2 ^ (min (stepWalk d T s ⟨0, by omega⟩).depth d - m) =
        s.idx / 2 ^ (min s.depth d - m) := by
    intro m hm
    unfold stepWalk at hm ⊢; simp only [↓reduceIte] at hm ⊢
    split_ifs at hm ⊢ with h0 hd
    · omega
    · dsimp only at hm ⊢
      have hmin1 : min s.depth d = s.depth := Nat.min_eq_left hd
      have hmin2 : min (s.depth - 1) d = s.depth - 1 := Nat.min_eq_left (by omega)
      rw [hmin1, hmin2, Nat.div_div_eq_div_mul, ← pow_succ']
      congr 2; omega
    · dsimp only at hm ⊢
      have hmin1 : min s.depth d = d := Nat.min_eq_right (by omega)
      have hmin2 : min (s.depth - 1) d = d := Nat.min_eq_right (by omega)
      rw [hmin1, hmin2]
  apply le_antisymm
  · have hle' := walkLCA_le_min d iStar (stepWalk d T s ⟨0, by omega⟩)
    rw [le_walkLCA_iff hs hi (le_trans hle'
      (by unfold stepWalk; simp only [↓reduceIte]; split_ifs <;> dsimp only <;> omega))]
    rw [← hdiv_parent _ hle']
    exact walkLCA_mem_of_valid hvalid' hi
  · rw [le_walkLCA_iff hvalid' hi hlca_le, hdiv_parent _ hlca_le]
    exact walkLCA_mem_of_valid hs hi

private theorem walkLCA_child_ge {d T iStar : ℕ} {s : WalkState} (hs : s.Valid d T)
    (hi : iStar < 2 ^ d) (hlt : s.depth < d) (b : ℕ) (hb : b < 2) :
    let s' : WalkState := ⟨s.depth + 1, 2 * s.idx + b⟩
    s'.Valid d T → walkLCA d iStar s' ≥ walkLCA d iStar s := by
  intro s' hs'
  have hlca_le : walkLCA d iStar s ≤ min s'.depth d := by
    have := walkLCA_le_min d iStar s
    dsimp only [s']; omega
  rw [ge_iff_le, le_walkLCA_iff hs' hi hlca_le]
  have hmin1 : min s.depth d = s.depth := Nat.min_eq_left (by omega)
  have hmin2 : min s'.depth d = s.depth + 1 := Nat.min_eq_left (by dsimp only [s']; omega)
  have hlca_le_d : walkLCA d iStar s ≤ s.depth := by
    have := walkLCA_le_min d iStar s; omega
  have hdiv : (2 * s.idx + b) / 2 ^ (s.depth + 1 - walkLCA d iStar s) =
      s.idx / 2 ^ (s.depth - walkLCA d iStar s) := by
    have hexp : s.depth + 1 - walkLCA d iStar s = 1 + (s.depth - walkLCA d iStar s) := by omega
    rw [hexp, pow_add, pow_one, ← Nat.div_div_eq_div_mul]
    have h1 : (2 * s.idx + b) / 2 = s.idx := by omega
    rw [h1]
  simp only [s', hmin2]
  rw [hdiv, ← hmin1]
  exact walkLCA_mem_of_valid hs hi

private theorem walkLCA_child_eq_of_off {d T iStar : ℕ} {s : WalkState} (hs : s.Valid d T)
    (hi : iStar < 2 ^ d) (hlt : s.depth < d) (hoff : walkLCA d iStar s < min s.depth d)
    (b : ℕ) (hb : b < 2) :
    let s' : WalkState := ⟨s.depth + 1, 2 * s.idx + b⟩
    walkLCA d iStar s' = walkLCA d iStar s := by
  intro s'
  have hs' : s'.Valid d T := by
    dsimp only [s', WalkState.Valid]
    refine ⟨by have := hs.1; omega, ?_⟩
    have hmin1 : min s.depth d = s.depth := Nat.min_eq_left (by omega)
    have hmin2 : min (s.depth + 1) d = s.depth + 1 := Nat.min_eq_left (by omega)
    have := hs.2; rw [hmin1] at this; rw [hmin2, pow_succ]; omega
  apply le_antisymm _ (walkLCA_child_ge hs hi hlt b hb hs')
  by_contra hgt
  push Not at hgt
  have hle_k : walkLCA d iStar s + 1 ≤ min s.depth d := by omega
  have hle_k' : walkLCA d iStar s + 1 ≤ min s'.depth d := by
    dsimp only [s']; omega
  have hmem := (le_walkLCA_iff hs' hi hle_k').mp (Nat.succ_le_of_lt hgt)
  have hmin1 : min s.depth d = s.depth := Nat.min_eq_left (by omega)
  have hmin2 : min s'.depth d = s.depth + 1 := Nat.min_eq_left (by dsimp only [s']; omega)
  have hdiv : (2 * s.idx + b) / 2 ^ (s.depth + 1 - (walkLCA d iStar s + 1)) =
      s.idx / 2 ^ (s.depth - (walkLCA d iStar s + 1)) := by
    have : s.depth + 1 - (walkLCA d iStar s + 1) = s.depth - walkLCA d iStar s := by omega
    have hge1 : walkLCA d iStar s + 1 ≤ s.depth := by omega
    have hexp : s.depth - walkLCA d iStar s = 1 + (s.depth - (walkLCA d iStar s + 1)) := by omega
    rw [this, hexp, pow_add, pow_one, ← Nat.div_div_eq_div_mul]
    have h1 : (2 * s.idx + b) / 2 = s.idx := by omega
    rw [h1]
  simp only [s', hmin2] at hmem
  rw [hdiv, ← hmin1] at hmem
  have hcontrad := (le_walkLCA_iff hs hi hle_k).mpr hmem
  omega

/-- Every step of `stepWalk` increases `walkDist` by at most `1`. -/
private theorem walkDist_stepWalk_le_add_one {d T iStar : ℕ} {s : WalkState} (hs : s.Valid d T)
    (hi : iStar < 2 ^ d) (act : Fin 4) :
    walkDist d T iStar (stepWalk d T s act) ≤ walkDist d T iStar s + 1 := by
  have hs' := WalkState.valid_stepWalk hs act
  match act with
  | ⟨0, _⟩ =>
    by_cases h0 : s.depth = 0
    · have : stepWalk d T s ⟨0, by omega⟩ = ⟨0, 0⟩ := by simp [stepWalk, h0]
      have hidx0 : s.idx = 0 := by
        have h := hs.2; rw [h0, Nat.zero_min, pow_zero] at h; omega
      have hs0 : s = ⟨0, 0⟩ := by cases s; simp_all
      rw [this, hs0]; omega
    · by_cases hoff : walkLCA d iStar s < min s.depth d
      · have hlca := walkLCA_parent_eq hs hi (by omega) hoff
        unfold walkDist
        rw [hlca]
        have hdep' : (stepWalk d T s ⟨0, by omega⟩).depth = s.depth - 1 := by
          unfold stepWalk; simp only [↓reduceIte]; split_ifs <;> dsimp only
        rw [hdep']
        have hlt_min : ¬(walkLCA d iStar s = min s.depth d) := by omega
        simp only [hlt_min, ↓reduceIte]
        split_ifs with h1
        · have hle_d : s.depth - 1 ≤ d := by
            by_contra hc
            have : min (s.depth - 1) d = d := Nat.min_eq_right (by omega)
            rw [this] at h1
            have : min s.depth d = d := Nat.min_eq_right (by omega)
            omega
          have : walkLCA d iStar s = s.depth - 1 := by omega
          omega
        · omega
      · have heq : walkLCA d iStar s = min s.depth d := by
          have := walkLCA_le_min d iStar s; omega
        have hdep' : (stepWalk d T s ⟨0, by omega⟩).depth = s.depth - 1 := by
          unfold stepWalk; simp only [↓reduceIte]; split_ifs <;> dsimp only
        have hlca_parent : walkLCA d iStar (stepWalk d T s ⟨0, by omega⟩) =
            min (stepWalk d T s ⟨0, by omega⟩).depth d := by
          rw [walkLCA_eq_min_iff hs' hi]
          have h1 := (walkLCA_eq_min_iff hs hi).mp heq
          have hstep : stepWalk d T s ⟨0, by omega⟩ =
              if s.depth ≤ d then ⟨s.depth - 1, s.idx / 2⟩ else ⟨s.depth - 1, s.idx⟩ := by
            simp [stepWalk, h0]
          rw [hstep]
          split_ifs with hd'
          · dsimp only
            have hmin1 : min s.depth d = s.depth := Nat.min_eq_left hd'
            have hmin2 : min (s.depth - 1) d = s.depth - 1 := Nat.min_eq_left (by omega)
            rw [hmin1] at h1; rw [hmin2, h1, Nat.div_div_eq_div_mul, ← pow_succ]
            congr 2; omega
          · dsimp only
            have hmin1 : min s.depth d = d := Nat.min_eq_right (by omega)
            have hmin2 : min (s.depth - 1) d = d := Nat.min_eq_right (by omega)
            rw [hmin1] at h1; rw [hmin2, h1]
        unfold walkDist
        rw [heq, hlca_parent, hdep']
        simp only [↓reduceIte]
        have := hs.1; omega
  | ⟨1, _⟩ =>
    by_cases hlt : s.depth < d
    · have hstep : stepWalk d T s ⟨1, by omega⟩ = ⟨s.depth + 1, 2 * s.idx + 0⟩ := by
        simp [stepWalk, hlt]
      rw [hstep]
      by_cases hoff : walkLCA d iStar s < min s.depth d
      · have hlca := walkLCA_child_eq_of_off hs hi hlt hoff 0 (by norm_num)
        unfold walkDist
        rw [hlca]
        have h1 : ¬(walkLCA d iStar s = min s.depth d) := by omega
        have h2 : ¬(walkLCA d iStar s = min (s.depth + 1) d) := by omega
        simp only [h1, h2, ↓reduceIte]
        omega
      · have heq : walkLCA d iStar s = min s.depth d := by
          have := walkLCA_le_min d iStar s; omega
        have hge := walkLCA_child_ge hs hi hlt 0 (by norm_num) (by rw [hstep] at hs'; exact hs')
        have hle' := walkLCA_le_min d iStar ⟨s.depth + 1, 2 * s.idx + 0⟩
        unfold walkDist
        simp only [heq, ↓reduceIte]
        split_ifs with h1
        · omega
        · dsimp only at hle' h1
          have : walkLCA d iStar ⟨s.depth + 1, 2 * s.idx + 0⟩ = s.depth := by omega
          rw [this]; omega
    · have hstep : stepWalk d T s ⟨1, by omega⟩ = s := by simp [stepWalk, hlt]
      rw [hstep]; omega
  | ⟨2, _⟩ =>
    by_cases hlt : s.depth < d
    · have hstep : stepWalk d T s ⟨2, by omega⟩ = ⟨s.depth + 1, 2 * s.idx + 1⟩ := by
        simp [stepWalk, hlt]
      rw [hstep]
      by_cases hoff : walkLCA d iStar s < min s.depth d
      · have hlca := walkLCA_child_eq_of_off hs hi hlt hoff 1 (by norm_num)
        unfold walkDist
        rw [hlca]
        have h1 : ¬(walkLCA d iStar s = min s.depth d) := by omega
        have h2 : ¬(walkLCA d iStar s = min (s.depth + 1) d) := by omega
        simp only [h1, h2, ↓reduceIte]
        omega
      · have heq : walkLCA d iStar s = min s.depth d := by
          have := walkLCA_le_min d iStar s; omega
        have hge := walkLCA_child_ge hs hi hlt 1 (by norm_num) (by rw [hstep] at hs'; exact hs')
        have hle' := walkLCA_le_min d iStar ⟨s.depth + 1, 2 * s.idx + 1⟩
        unfold walkDist
        simp only [heq, ↓reduceIte]
        split_ifs with h1
        · omega
        · dsimp only at hle' h1
          have : walkLCA d iStar ⟨s.depth + 1, 2 * s.idx + 1⟩ = s.depth := by omega
          rw [this]; omega
    · have hstep : stepWalk d T s ⟨2, by omega⟩ = s := by simp [stepWalk, hlt]
      rw [hstep]; omega
  | ⟨3, _⟩ =>
    by_cases hge : d ≤ s.depth
    · have hstep : stepWalk d T s ⟨3, by omega⟩ = ⟨min (s.depth + 1) (d + T), s.idx⟩ := by
        simp [stepWalk, hge]
      rw [hstep]
      have hmin1 : min s.depth d = d := Nat.min_eq_right hge
      have hmin2 : min (min (s.depth + 1) (d + T)) d = d := Nat.min_eq_right (by omega)
      have hlca : walkLCA d iStar ⟨min (s.depth + 1) (d + T), s.idx⟩ = walkLCA d iStar s := by
        unfold walkLCA; rw [hmin1, hmin2]
      unfold walkDist
      rw [hlca, hmin1, hmin2]
      dsimp only
      split_ifs <;> omega
    · have hstep : stepWalk d T s ⟨3, by omega⟩ = s := by simp [stepWalk, hge]
      rw [hstep]; omega

/-- Bob's deterministic transition action given the three 10-bit hashes from Alice and his own
three 10-bit hashes. -/
private def bobAct (d : ℕ) (s : WalkState) (a0 a1 a2 b0 b1 b2 : Fin 1024) : Fin 4 :=
  if s.depth < d then
    if a0 = b0 ∧ a2 ≠ b2 then
      if a1 = b1 then ⟨2, by norm_num⟩ else ⟨1, by norm_num⟩
    else ⟨0, by norm_num⟩
  else
    if a0 = b0 ∧ a2 ≠ b2 then ⟨3, by norm_num⟩ else ⟨0, by norm_num⟩

/-- Exact (collision-free) step decreases `walkDist` by `1` whenever `walkDist > 0`, and keeps it
at `0` when `walkDist = 0`. -/
private theorem walkDist_good_step {C d T : ℕ} (hC : C < 2 ^ d) (mA mB : Fin C → Bool)
    {s : WalkState} (hs : s.Valid d T) (sr : Fin 3 → (Fin (2 ^ d) → Bool) → Fin 1024)
    (hgood :
      let (l, mid, r) := stateEndpoints d s
      (prefKey d (padA d mA) l ≠ prefKey d (padB d mB) l →
        sr 0 (prefKey d (padA d mA) l) ≠ sr 0 (prefKey d (padB d mB) l)) ∧
      (prefKey d (padA d mA) mid ≠ prefKey d (padB d mB) mid →
        sr 1 (prefKey d (padA d mA) mid) ≠ sr 1 (prefKey d (padB d mB) mid)) ∧
      (prefKey d (padA d mA) r ≠ prefKey d (padB d mB) r →
        sr 2 (prefKey d (padA d mA) r) ≠ sr 2 (prefKey d (padB d mB) r))) :
    let (l, mid, r) := stateEndpoints d s
    let act := bobAct d s
      (sr 0 (prefKey d (padA d mA) l)) (sr 1 (prefKey d (padA d mA) mid))
      (sr 2 (prefKey d (padA d mA) r))
      (sr 0 (prefKey d (padB d mB) l)) (sr 1 (prefKey d (padB d mB) mid))
      (sr 2 (prefKey d (padB d mB) r))
    walkDist d T (targetIdx d hC mA mB).val (stepWalk d T s act) =
      walkDist d T (targetIdx d hC mA mB).val s - 1 := by
  set iStar := (targetIdx d hC mA mB).val
  have hi : iStar < 2 ^ d := (targetIdx d hC mA mB).isLt
  have hpref_eq : ∀ k : ℕ, prefKey d (padA d mA) k = prefKey d (padB d mB) k ↔ k ≤ iStar := by
    intro k
    rw [prefKey_eq_iff]
    constructor
    · intro hall
      by_contra hgt
      push Not at hgt
      exact padA_ne_padB_target hC mA mB (hall (targetIdx d hC mA mB) hgt)
    · intro hle j hj
      exact padA_eq_padB_lt hC mA mB j (lt_of_lt_of_le hj hle)
  have hhash_iff : ∀ (idx : Fin 3) (k : ℕ),
      (prefKey d (padA d mA) k ≠ prefKey d (padB d mB) k →
        sr idx (prefKey d (padA d mA) k) ≠ sr idx (prefKey d (padB d mB) k)) →
      (sr idx (prefKey d (padA d mA) k) = sr idx (prefKey d (padB d mB) k) ↔ k ≤ iStar) := by
    intro idx k hk
    constructor
    · intro heq
      by_contra hnot
      exact hk (fun hp => hnot ((hpref_eq k).mp hp)) heq
    · intro hle
      rw [(hpref_eq k).mpr hle]
  dsimp only at hgood ⊢
  rcases hgood with ⟨hg0, hg1, hg2⟩
  by_cases hlt : s.depth < d
  · -- Internal node: `stateEndpoints = (l, mid, r)`.
    have hep : stateEndpoints d s =
        (s.idx * 2 ^ (d - s.depth),
         s.idx * 2 ^ (d - s.depth) + 2 ^ (d - s.depth - 1),
         s.idx * 2 ^ (d - s.depth) + 2 ^ (d - s.depth)) := by
      simp [stateEndpoints, hlt]
    rw [hep] at hg0 hg1 hg2 ⊢
    set l := s.idx * 2 ^ (d - s.depth)
    set mid := l + 2 ^ (d - s.depth - 1)
    set r := l + 2 ^ (d - s.depth)
    have h0_iff := hhash_iff 0 l hg0
    have h1_iff := hhash_iff 1 mid hg1
    have h2_iff := hhash_iff 2 r hg2
    have hmin_s : min s.depth d = s.depth := Nat.min_eq_left (by omega)
    have hlen_pos : 0 < 2 ^ (d - s.depth) := by positivity
    have hdiv_iff : s.idx = iStar / 2 ^ (d - s.depth) ↔ l ≤ iStar ∧ iStar < r := by
      constructor
      · intro h
        dsimp only [l, r]; rw [h]
        exact ⟨Nat.div_mul_le_self iStar _, by
          have := Nat.lt_div_mul_add (a := iStar) hlen_pos; omega⟩
      · rintro ⟨h1, h2⟩
        have hlt_r : iStar < (s.idx + 1) * 2 ^ (d - s.depth) := by
          have : (s.idx + 1) * 2 ^ (d - s.depth) = r := by dsimp [r, l]; ring
          omega
        exact (Nat.div_eq_of_lt_le h1 hlt_r).symm
    have hact_eq : (sr 0 (prefKey d (padA d mA) l) = sr 0 (prefKey d (padB d mB) l) ∧
        sr 2 (prefKey d (padA d mA) r) ≠ sr 2 (prefKey d (padB d mB) r)) ↔
        walkLCA d iStar s = min s.depth d := by
      rw [walkLCA_eq_min_iff hs hi, hmin_s, hdiv_iff, h0_iff, ne_eq, h2_iff, not_le]
    by_cases hon : walkLCA d iStar s = min s.depth d
    · -- On-branch internal node: moves to the child containing `iStar`.
      have hcond : sr 0 (prefKey d (padA d mA) l) = sr 0 (prefKey d (padB d mB) l) ∧
          sr 2 (prefKey d (padA d mA) r) ≠ sr 2 (prefKey d (padB d mB) r) :=
        hact_eq.mpr hon
      have hlr : l ≤ iStar ∧ iStar < r := by
        have h1 := (walkLCA_eq_min_iff hs hi).mp hon; rw [hmin_s] at h1; exact hdiv_iff.mp h1
      have hhalf_eq : 2 ^ (d - s.depth) = 2 * 2 ^ (d - s.depth - 1) := by
        have hsub : d - s.depth = (d - s.depth - 1) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ']
      have hmid_div : ∀ b : ℕ, b < 2 →
          (2 * s.idx + b = iStar / 2 ^ (d - (s.depth + 1)) ↔
            if b = 0 then iStar < mid else mid ≤ iStar) := by
        intro b hb
        have hexp : d - (s.depth + 1) = d - s.depth - 1 := by omega
        rw [hexp]
        have hpos_h : 0 < 2 ^ (d - s.depth - 1) := by positivity
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
        · simp only [add_zero, ↓reduceIte]
          constructor
          · intro h
            have hlt1 := Nat.lt_div_mul_add (a := iStar) hpos_h
            rw [← h] at hlt1
            have hmid_eq : 2 * s.idx * 2 ^ (d - s.depth - 1) + 2 ^ (d - s.depth - 1) = mid := by
              dsimp [mid, l]; rw [hhalf_eq]; ring
            omega
          · intro hlt_m
            have hmul_eq : (2 * s.idx) * 2 ^ (d - s.depth - 1) = l := by
              dsimp [l]; rw [hhalf_eq]; ring
            have hmul_eq' : (2 * s.idx + 1) * 2 ^ (d - s.depth - 1) = mid := by
              dsimp [mid, l]; rw [hhalf_eq]; ring
            exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
        · simp only [one_ne_zero, ↓reduceIte]
          constructor
          · intro h
            have hle1 := Nat.div_mul_le_self iStar (2 ^ (d - s.depth - 1))
            rw [← h] at hle1
            have hmid_eq : (2 * s.idx + 1) * 2 ^ (d - s.depth - 1) = mid := by
              dsimp [mid, l]; rw [hhalf_eq]; ring
            omega
          · intro hge_m
            have hmul_eq : (2 * s.idx + 1) * 2 ^ (d - s.depth - 1) = mid := by
              dsimp [mid, l]; rw [hhalf_eq]; ring
            have hmul_eq' : (2 * s.idx + 1 + 1) * 2 ^ (d - s.depth - 1) = r := by
              dsimp [r, l]; rw [hhalf_eq]; ring
            exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
      by_cases hmid : sr 1 (prefKey d (padA d mA) mid) = sr 1 (prefKey d (padB d mB) mid)
      · have hge_m : mid ≤ iStar := h1_iff.mp hmid
        have hact : bobAct d s (sr 0 (prefKey d (padA d mA) l))
            (sr 1 (prefKey d (padA d mA) mid)) (sr 2 (prefKey d (padA d mA) r))
            (sr 0 (prefKey d (padB d mB) l)) (sr 1 (prefKey d (padB d mB) mid))
            (sr 2 (prefKey d (padB d mB) r)) = ⟨2, by norm_num⟩ := by
          simp [bobAct, hlt, hcond, hmid]
        rw [hact]
        have hstep : stepWalk d T s ⟨2, by norm_num⟩ = ⟨s.depth + 1, 2 * s.idx + 1⟩ := by
          simp [stepWalk, hlt]
        have hs' := WalkState.valid_stepWalk hs ⟨2, by norm_num⟩
        rw [hstep] at hs' ⊢
        have hon' : walkLCA d iStar ⟨s.depth + 1, 2 * s.idx + 1⟩ = min (s.depth + 1) d := by
          rw [walkLCA_eq_min_iff hs' hi]; dsimp only; rw [Nat.min_eq_left (by omega)]
          exact (hmid_div 1 (by norm_num)).mpr (by simpa using hge_m)
        unfold walkDist
        rw [hon, hon']
        simp only [↓reduceIte]
        have := hs.1; omega
      · have hlt_m : iStar < mid := not_le.mp (fun h => hmid (h1_iff.mpr h))
        have hact : bobAct d s (sr 0 (prefKey d (padA d mA) l))
            (sr 1 (prefKey d (padA d mA) mid)) (sr 2 (prefKey d (padA d mA) r))
            (sr 0 (prefKey d (padB d mB) l)) (sr 1 (prefKey d (padB d mB) mid))
            (sr 2 (prefKey d (padB d mB) r)) = ⟨1, by norm_num⟩ := by
          simp [bobAct, hlt, hcond, hmid]
        rw [hact]
        have hstep : stepWalk d T s ⟨1, by norm_num⟩ = ⟨s.depth + 1, 2 * s.idx⟩ := by
          simp [stepWalk, hlt]
        have hs' := WalkState.valid_stepWalk hs ⟨1, by norm_num⟩
        rw [hstep] at hs' ⊢
        have hon' : walkLCA d iStar ⟨s.depth + 1, 2 * s.idx⟩ = min (s.depth + 1) d := by
          rw [walkLCA_eq_min_iff hs' hi]; dsimp only; rw [Nat.min_eq_left (by omega)]
          exact (hmid_div 0 (by norm_num)).mpr (by simpa using hlt_m)
        unfold walkDist
        rw [hon, hon']
        simp only [↓reduceIte]
        have := hs.1; omega
    · -- Off-branch internal node: moves UP to parent!
      have hcond : ¬(sr 0 (prefKey d (padA d mA) l) = sr 0 (prefKey d (padB d mB) l) ∧
          sr 2 (prefKey d (padA d mA) r) ≠ sr 2 (prefKey d (padB d mB) r)) :=
        fun h => hon (hact_eq.mp h)
      have hact : bobAct d s (sr 0 (prefKey d (padA d mA) l))
          (sr 1 (prefKey d (padA d mA) mid)) (sr 2 (prefKey d (padA d mA) r))
          (sr 0 (prefKey d (padB d mB) l)) (sr 1 (prefKey d (padB d mB) mid))
          (sr 2 (prefKey d (padB d mB) r)) = ⟨0, by norm_num⟩ := by
        simp [bobAct, hlt, hcond]
      rw [hact]
      have hpos : 0 < s.depth := by
        by_contra h0
        have hz : s.depth = 0 := by omega
        have hidx0 : s.idx = 0 := by
          have h := hs.2; rw [hz, Nat.zero_min, pow_zero] at h; omega
        have hs0 : s = ⟨0, 0⟩ := by cases s; simp_all
        rw [hs0] at hon
        apply hon; unfold walkLCA; simp
      have hoff : walkLCA d iStar s < min s.depth d := by
        have := walkLCA_le_min d iStar s; omega
      have hlca := walkLCA_parent_eq hs hi hpos hoff
      have hdep' : (stepWalk d T s ⟨0, by norm_num⟩).depth = s.depth - 1 := by
        unfold stepWalk; simp only [↓reduceIte]; split_ifs <;> dsimp only; omega
      unfold walkDist
      rw [hlca, hdep']
      simp only [hon, ↓reduceIte]
      split_ifs with h1
      · have : walkLCA d iStar s = s.depth - 1 := by
          have : min (s.depth - 1) d = s.depth - 1 := Nat.min_eq_left (by omega)
          omega
        omega
      · omega
  · -- Leaf or confidence chain node (`d ≤ s.depth`): `stateEndpoints = (s.idx, s.idx, s.idx + 1)`.
    have hep : stateEndpoints d s = (s.idx, s.idx, s.idx + 1) := by
      simp [stateEndpoints, hlt]
    rw [hep] at hg0 hg1 hg2 ⊢
    have h0_iff := hhash_iff 0 s.idx hg0
    have h2_iff := hhash_iff 2 (s.idx + 1) hg2
    have hmin_s : min s.depth d = d := Nat.min_eq_right (by omega)
    have hact_eq : (sr 0 (prefKey d (padA d mA) s.idx) = sr 0 (prefKey d (padB d mB) s.idx) ∧
        sr 2 (prefKey d (padA d mA) (s.idx + 1)) ≠ sr 2 (prefKey d (padB d mB) (s.idx + 1))) ↔
        walkLCA d iStar s = min s.depth d := by
      rw [walkLCA_eq_min_iff hs hi, hmin_s, Nat.sub_self, pow_zero, Nat.div_one,
        h0_iff, ne_eq, h2_iff, not_le]
      omega
    by_cases hon : walkLCA d iStar s = min s.depth d
    · -- On target confidence chain: confirms (`act = 3`).
      have hcond := hact_eq.mpr hon
      have hact : bobAct d s (sr 0 (prefKey d (padA d mA) s.idx))
          (sr 1 (prefKey d (padA d mA) s.idx)) (sr 2 (prefKey d (padA d mA) (s.idx + 1)))
          (sr 0 (prefKey d (padB d mB) s.idx)) (sr 1 (prefKey d (padB d mB) s.idx))
          (sr 2 (prefKey d (padB d mB) (s.idx + 1))) = ⟨3, by norm_num⟩ := by
        simp [bobAct, hlt, hcond]
      rw [hact]
      have hstep : stepWalk d T s ⟨3, by norm_num⟩ = ⟨min (s.depth + 1) (d + T), s.idx⟩ := by
        simp [stepWalk, show d ≤ s.depth by omega]
      rw [hstep]
      have hmin2 : min (min (s.depth + 1) (d + T)) d = d := Nat.min_eq_right (by omega)
      have hlca' : walkLCA d iStar ⟨min (s.depth + 1) (d + T), s.idx⟩ =
        min (min (s.depth + 1) (d + T)) d := by
        have : walkLCA d iStar ⟨min (s.depth + 1) (d + T), s.idx⟩ = walkLCA d iStar s := by
          unfold walkLCA; rw [hmin_s, hmin2]
        rw [this, hon, hmin_s, hmin2]
      unfold walkDist
      rw [hon, hlca']
      simp only [↓reduceIte]
      have := hs.1; omega
    · -- Off-branch leaf/chain: moves UP (`act = 0`).
      have hcond : ¬(sr 0 (prefKey d (padA d mA) s.idx) = sr 0 (prefKey d (padB d mB) s.idx) ∧
          sr 2 (prefKey d (padA d mA) (s.idx + 1)) ≠ sr 2 (prefKey d (padB d mB) (s.idx + 1))) :=
        fun h => hon (hact_eq.mp h)
      have hact : bobAct d s (sr 0 (prefKey d (padA d mA) s.idx))
          (sr 1 (prefKey d (padA d mA) s.idx)) (sr 2 (prefKey d (padA d mA) (s.idx + 1)))
          (sr 0 (prefKey d (padB d mB) s.idx)) (sr 1 (prefKey d (padB d mB) s.idx))
          (sr 2 (prefKey d (padB d mB) (s.idx + 1))) = ⟨0, by norm_num⟩ := by
        simp [bobAct, hlt, hcond]
      rw [hact]
      have hpos : 0 < s.depth := by
        by_contra h0
        have hz : s.depth = 0 := by omega
        have hd0 : d = 0 := by omega
        have hidx0 : s.idx = 0 := by
          have h := hs.2; rw [hz, Nat.zero_min, pow_zero] at h; omega
        have hs0 : s = ⟨0, 0⟩ := by cases s; simp_all
        have hi0 : iStar = 0 := by rw [hd0, pow_zero] at hi; omega
        rw [hs0] at hon
        apply hon; rw [hd0, hi0]; unfold walkLCA; simp
      have hoff : walkLCA d iStar s < min s.depth d := by
        have := walkLCA_le_min d iStar s; omega
      have hlca := walkLCA_parent_eq hs hi hpos hoff
      have hdep' : (stepWalk d T s ⟨0, by norm_num⟩).depth = s.depth - 1 := by
        unfold stepWalk; simp only [↓reduceIte]; split_ifs <;> dsimp only; omega
      unfold walkDist
      rw [hlca, hdep']
      simp only [hon, ↓reduceIte]
      split_ifs with h1
      · have hle_d : s.depth - 1 ≤ d := by
          by_contra hc
          have : min (s.depth - 1) d = d := Nat.min_eq_right (by omega)
          omega
        have : walkLCA d iStar s = s.depth - 1 := by
          have : min (s.depth - 1) d = s.depth - 1 := Nat.min_eq_left hle_d
          omega
        omega
      · omega

/-- Deterministic walk protocol for `t` remaining steps from state `s`, given fixed step hashes
`r : Fin t → Fin 3 → (Fin (2^d) → Bool) → Fin 1024`. -/
private def walkProto {C : ℕ} (d T : ℕ) :
    (t : ℕ) → (Fin t → Fin 3 → (Fin (2 ^ d) → Bool) → Fin 1024) → WalkState →
      Protocol (Fin C → Bool) (Fin C → Bool) (Option (Fin C))
  | 0, _, s => Protocol.output (if h : s.idx < C then some ⟨s.idx, h⟩ else none)
  | t + 1, r, s =>
    let (l, mid, rEnd) := stateEndpoints d s
    let sr := r 0
    aliceSendFin (by norm_num : 0 < 1024) (fun mA => sr 0 (prefKey d (padA d mA) l)) fun a0 =>
    aliceSendFin (by norm_num : 0 < 1024) (fun mA => sr 1 (prefKey d (padA d mA) mid)) fun a1 =>
    aliceSendFin (by norm_num : 0 < 1024) (fun mA => sr 2 (prefKey d (padA d mA) rEnd)) fun a2 =>
    bobSendFin (by norm_num : 0 < 4)
      (fun mB => bobAct d s a0 a1 a2
        (sr 0 (prefKey d (padB d mB) l))
        (sr 1 (prefKey d (padB d mB) mid))
        (sr 2 (prefKey d (padB d mB) rEnd))) fun act =>
    walkProto d T t (Fin.tail r) (stepWalk d T s act)

private theorem depth_walkProto_le {C : ℕ} (d T t : ℕ)
    (r : Fin t → Fin 3 → (Fin (2 ^ d) → Bool) → Fin 1024) (s : WalkState) :
    (walkProto (C := C) d T t r s).depth ≤ 32 * t := by
  induction t generalizing s with
  | zero => simp [walkProto]
  | succ t ih =>
    have hclog1024 : Nat.clog 2 1024 = 10 := by decide
    have hclog4 : Nat.clog 2 4 = 2 := by decide
    have h1 : (walkProto (C := C) d T (t + 1) r s).depth ≤
        Nat.clog 2 1024 + (Nat.clog 2 1024 + (Nat.clog 2 1024 + (Nat.clog 2 4 + 32 * t))) := by
      unfold walkProto
      exact depth_aliceSendFin_le (by norm_num : 0 < 1024) _ _ fun a0 =>
        depth_aliceSendFin_le (by norm_num : 0 < 1024) _ _ fun a1 =>
        depth_aliceSendFin_le (by norm_num : 0 < 1024) _ _ fun a2 =>
        depth_bobSendFin_le (by norm_num : 0 < 4) _ _ fun act =>
        ih (Fin.tail r) (stepWalk d T s act)
    rw [hclog1024, hclog4] at h1
    omega

/-- Execute the walk state trajectory for `t` steps without building the protocol tree. -/
private def runWalk {C : ℕ} (d T : ℕ) (mA mB : Fin C → Bool) :
    (t : ℕ) → (Fin t → Fin 3 → (Fin (2 ^ d) → Bool) → Fin 1024) → WalkState → WalkState
  | 0, _, s => s
  | t + 1, r, s =>
    let (l, mid, rEnd) := stateEndpoints d s
    let sr := r 0
    let act := bobAct d s
      (sr 0 (prefKey d (padA d mA) l)) (sr 1 (prefKey d (padA d mA) mid))
      (sr 2 (prefKey d (padA d mA) rEnd))
      (sr 0 (prefKey d (padB d mB) l)) (sr 1 (prefKey d (padB d mB) mid))
      (sr 2 (prefKey d (padB d mB) rEnd))
    runWalk d T mA mB t (Fin.tail r) (stepWalk d T s act)

private theorem run_walkProto {C : ℕ} (d T t : ℕ)
    (r : Fin t → Fin 3 → (Fin (2 ^ d) → Bool) → Fin 1024) (s : WalkState)
    (mA mB : Fin C → Bool) :
    (walkProto d T t r s).run mA mB =
      (let sf := runWalk d T mA mB t r s
       if h : sf.idx < C then some ⟨sf.idx, h⟩ else none) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    simp only [walkProto, run_aliceSendFin, run_bobSendFin, runWalk]
    exact ih (Fin.tail r) _

/-- Count of bad (hash-collision) steps along the `t`-step walk. -/
private def badStepCount {C : ℕ} (d T : ℕ) (mA mB : Fin C → Bool) :
    (t : ℕ) → (Fin t → Fin 3 → (Fin (2 ^ d) → Bool) → Fin 1024) → WalkState → ℕ
  | 0, _, _ => 0
  | t + 1, r, s =>
    let (l, mid, rEnd) := stateEndpoints d s
    let sr := r 0
    let isBad : Bool :=
      (prefKey d (padA d mA) l ≠ prefKey d (padB d mB) l ∧
        sr 0 (prefKey d (padA d mA) l) = sr 0 (prefKey d (padB d mB) l)) ∨
      (prefKey d (padA d mA) mid ≠ prefKey d (padB d mB) mid ∧
        sr 1 (prefKey d (padA d mA) mid) = sr 1 (prefKey d (padB d mB) mid)) ∨
      (prefKey d (padA d mA) rEnd ≠ prefKey d (padB d mB) rEnd ∧
        sr 2 (prefKey d (padA d mA) rEnd) = sr 2 (prefKey d (padB d mB) rEnd))
    let act := bobAct d s
      (sr 0 (prefKey d (padA d mA) l)) (sr 1 (prefKey d (padA d mA) mid))
      (sr 2 (prefKey d (padA d mA) rEnd))
      (sr 0 (prefKey d (padB d mB) l)) (sr 1 (prefKey d (padB d mB) mid))
      (sr 2 (prefKey d (padB d mB) rEnd))
    (if isBad then 1 else 0) + badStepCount d T mA mB t (Fin.tail r) (stepWalk d T s act)

private def walkStepAct {C : ℕ} (d : ℕ) (s : WalkState) (mA mB : Fin C → Bool)
    (sr : Fin 3 → (Fin (2 ^ d) → Bool) → Fin 1024) : Fin 4 :=
  let ep := stateEndpoints d s
  bobAct d s
    (sr 0 (prefKey d (padA d mA) ep.1)) (sr 1 (prefKey d (padA d mA) ep.2.1))
    (sr 2 (prefKey d (padA d mA) ep.2.2))
    (sr 0 (prefKey d (padB d mB) ep.1)) (sr 1 (prefKey d (padB d mB) ep.2.1))
    (sr 2 (prefKey d (padB d mB) ep.2.2))

/-- Deterministic distance invariant: after `t` steps from valid state `s`,
if `walkDist s_final ≥ T`, then either `walkDist s + 2 * B ≥ t + T` (when `s_final` never hit `0`)
or `B ≥ T` (after hitting `0`). In particular, starting from `s = ⟨0, 0⟩` with `walkDist = d + T`
and `t = d + 2 * T`: `walkDist s_final ≥ T → badStepCount ≥ T`. -/
private theorem walkDist_runWalk_le_add_bad {C d T : ℕ} (hC : C < 2 ^ d)
    (mA mB : Fin C → Bool) (t : ℕ)
    (r : Fin t → Fin 3 → (Fin (2 ^ d) → Bool) → Fin 1024) (s : WalkState) (hs : s.Valid d T) :
    walkDist d T (targetIdx d hC mA mB).val (runWalk d T mA mB t r s) ≤
      walkDist d T (targetIdx d hC mA mB).val s + badStepCount d T mA mB t r s := by
  induction t generalizing s with
  | zero => simp [runWalk, badStepCount]
  | succ t ih =>
    set iStar := (targetIdx d hC mA mB).val
    have hi : iStar < 2 ^ d := (targetIdx d hC mA mB).isLt
    let ep := stateEndpoints d s
    let sr := r 0
    let act := walkStepAct d s mA mB sr
    let s1 := stepWalk d T s act
    have hih := ih (Fin.tail r) s1 (WalkState.valid_stepWalk hs act)
    have hD1 : walkDist d T iStar s1 ≤ walkDist d T iStar s + 1 :=
      walkDist_stepWalk_le_add_one hs hi act
    change walkDist d T iStar (runWalk d T mA mB t (Fin.tail r) s1) ≤
      walkDist d T iStar s + badStepCount d T mA mB (t + 1) r s
    by_cases hbad :
      (prefKey d (padA d mA) ep.1 ≠ prefKey d (padB d mB) ep.1 ∧
        sr 0 (prefKey d (padA d mA) ep.1) = sr 0 (prefKey d (padB d mB) ep.1)) ∨
      (prefKey d (padA d mA) ep.2.1 ≠ prefKey d (padB d mB) ep.2.1 ∧
        sr 1 (prefKey d (padA d mA) ep.2.1) = sr 1 (prefKey d (padB d mB) ep.2.1)) ∨
      (prefKey d (padA d mA) ep.2.2 ≠ prefKey d (padB d mB) ep.2.2 ∧
        sr 2 (prefKey d (padA d mA) ep.2.2) = sr 2 (prefKey d (padB d mB) ep.2.2))
    · have hB : badStepCount d T mA mB (t + 1) r s =
          1 + badStepCount d T mA mB t (Fin.tail r) s1 := by
        simp [badStepCount, walkStepAct, hbad, ep, sr, act, s1]
      rw [hB]; omega
    · have hB : badStepCount d T mA mB (t + 1) r s =
          badStepCount d T mA mB t (Fin.tail r) s1 := by
        simp [badStepCount, walkStepAct, hbad, ep, sr, act, s1]
      have hgood :
          (prefKey d (padA d mA) ep.1 ≠ prefKey d (padB d mB) ep.1 →
            sr 0 (prefKey d (padA d mA) ep.1) ≠ sr 0 (prefKey d (padB d mB) ep.1)) ∧
          (prefKey d (padA d mA) ep.2.1 ≠ prefKey d (padB d mB) ep.2.1 →
            sr 1 (prefKey d (padA d mA) ep.2.1) ≠ sr 1 (prefKey d (padB d mB) ep.2.1)) ∧
          (prefKey d (padA d mA) ep.2.2 ≠ prefKey d (padB d mB) ep.2.2 →
            sr 2 (prefKey d (padA d mA) ep.2.2) ≠ sr 2 (prefKey d (padB d mB) ep.2.2)) := by
        push Not at hbad; exact ⟨hbad.1, hbad.2.1, hbad.2.2⟩
      have hD1' : walkDist d T iStar s1 = walkDist d T iStar s - 1 :=
        walkDist_good_step hC mA mB hs sr hgood
      rw [hB]; omega

private theorem badStepCount_ge_of_walkDist_ge {C d T : ℕ} (hC : C < 2 ^ d)
    (mA mB : Fin C → Bool) (t : ℕ)
    (r : Fin t → Fin 3 → (Fin (2 ^ d) → Bool) → Fin 1024) (s : WalkState) (hs : s.Valid d T) :
    walkDist d T (targetIdx d hC mA mB).val (runWalk d T mA mB t r s) ≤
      max (badStepCount d T mA mB t r s)
        (walkDist d T (targetIdx d hC mA mB).val s + 2 * badStepCount d T mA mB t r s - t) := by
  induction t generalizing s with
  | zero =>
    simp [runWalk, badStepCount]
  | succ t ih =>
    set iStar := (targetIdx d hC mA mB).val
    have hi : iStar < 2 ^ d := (targetIdx d hC mA mB).isLt
    let ep := stateEndpoints d s
    let sr := r 0
    let act := walkStepAct d s mA mB sr
    let s1 := stepWalk d T s act
    have hs1 : s1.Valid d T := WalkState.valid_stepWalk hs act
    have hih := ih (Fin.tail r) s1 hs1
    set Btail := badStepCount d T mA mB t (Fin.tail r) s1
    set D0 := walkDist d T iStar s
    set D1 := walkDist d T iStar s1
    set Df := walkDist d T iStar (runWalk d T mA mB t (Fin.tail r) s1)
    change Df ≤ max (badStepCount d T mA mB (t + 1) r s)
      (D0 + 2 * badStepCount d T mA mB (t + 1) r s - (t + 1))
    by_cases hbad :
      (prefKey d (padA d mA) ep.1 ≠ prefKey d (padB d mB) ep.1 ∧
        sr 0 (prefKey d (padA d mA) ep.1) = sr 0 (prefKey d (padB d mB) ep.1)) ∨
      (prefKey d (padA d mA) ep.2.1 ≠ prefKey d (padB d mB) ep.2.1 ∧
        sr 1 (prefKey d (padA d mA) ep.2.1) = sr 1 (prefKey d (padB d mB) ep.2.1)) ∨
      (prefKey d (padA d mA) ep.2.2 ≠ prefKey d (padB d mB) ep.2.2 ∧
        sr 2 (prefKey d (padA d mA) ep.2.2) = sr 2 (prefKey d (padB d mB) ep.2.2))
    · -- Bad step: `B = Btail + 1`, `D1 ≤ D0 + 1`.
      have hB : badStepCount d T mA mB (t + 1) r s = 1 + Btail := by
        simp [badStepCount, walkStepAct, hbad, ep, sr, act, s1, Btail]
      have hD1 : D1 ≤ D0 + 1 := walkDist_stepWalk_le_add_one hs hi act
      rw [hB]
      omega
    · -- Good step: `B = Btail`, `D1 = D0 - 1`.
      have hB : badStepCount d T mA mB (t + 1) r s = Btail := by
        simp [badStepCount, walkStepAct, hbad, ep, sr, act, s1, Btail]
      have hgood :
          (prefKey d (padA d mA) ep.1 ≠ prefKey d (padB d mB) ep.1 →
            sr 0 (prefKey d (padA d mA) ep.1) ≠ sr 0 (prefKey d (padB d mB) ep.1)) ∧
          (prefKey d (padA d mA) ep.2.1 ≠ prefKey d (padB d mB) ep.2.1 →
            sr 1 (prefKey d (padA d mA) ep.2.1) ≠ sr 1 (prefKey d (padB d mB) ep.2.1)) ∧
          (prefKey d (padA d mA) ep.2.2 ≠ prefKey d (padB d mB) ep.2.2 →
            sr 2 (prefKey d (padA d mA) ep.2.2) ≠ sr 2 (prefKey d (padB d mB) ep.2.2)) := by
        push Not at hbad
        exact ⟨hbad.1, hbad.2.1, hbad.2.2⟩
      have hD1 : D1 = D0 - 1 := walkDist_good_step hC mA mB hs sr hgood
      have hle_add : Df ≤ D1 + Btail := walkDist_runWalk_le_add_bad hC mA mB t (Fin.tail r) s1 hs1
      rw [hB]
      omega

private theorem pmf_toOuterMeasure_univ_toReal {α : Type*} [Finite α] (μ : PMF α) :
    (μ.toOuterMeasure Set.univ).toReal = 1 := by
  have := Fintype.ofFinite α
  rw [PMF.toOuterMeasure_apply_toReal]; simp [PMF.sum_toReal]

/-- Finite-`PMF` version of `first_diff_protocol` exposing the underlying finite public-coin space
`(Ω, ρ, proto)` directly for finite-product protocol compositions. -/
theorem first_diff_protocol_fintype (C : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (Ω : Type) (_ : Fintype Ω) (ρ : PMF Ω)
      (proto : Ω → Protocol (Fin C → Bool) (Fin C → Bool) (Option (Fin C))),
      (∀ ω, ((proto ω).depth : ℝ) ≤ 128 * (Real.logb 2 ((C : ℝ) + 2) + Real.logb 2 (1 / ε) + 4)) ∧
      ∀ mA mB : Fin C → Bool,
        (ρ.toOuterMeasure { ω | (proto ω).run mA mB ≠ firstDiff mA mB }).toReal ≤ ε := by
  classical
  let d : ℕ := Nat.clog 2 (C + 1)
  have hC_lt : C < 2 ^ d := by
    have h : C + 1 ≤ 2 ^ d := Nat.le_pow_clog (by norm_num : 1 < 2) (C + 1)
    omega
  let cEps : ℕ := Nat.clog 2 (Nat.ceil (1 / ε))
  let T : ℕ := d + cEps + 4
  let S : ℕ := d + 2 * T
  let StepRand := Fin 3 → (Fin (2 ^ d) → Bool) → Fin 1024
  let stepPMF : PMF StepRand :=
    PMF.pi fun _ : Fin 3 => PMF.pi fun _ : Fin (2 ^ d) → Bool => PMF.uniformOfFintype (Fin 1024)
  let ρ : PMF (Fin S → StepRand) := PMF.pi fun _ : Fin S => stepPMF
  let π : PublicCoin (Fin C → Bool) (Fin C → Bool) (Option (Fin C)) :=
    ρ.map (fun r => walkProto d T S r ⟨0, 0⟩)
  -- Single-step collision bound: `Pr_{sr ~ stepPMF}[step is bad] ≤ 3 / 1024`.
  have hstep_coll : ∀ (idx : Fin 3) (k₁ k₂ : Fin (2 ^ d) → Bool), k₁ ≠ k₂ →
      (stepPMF.toOuterMeasure { sr : StepRand | sr idx k₁ = sr idx k₂ }).toReal = 1 / 1024 := by
    intro idx k₁ k₂ hne
    let hPMF : PMF ((Fin (2 ^ d) → Bool) → Fin 1024) :=
      PMF.pi fun _ => PMF.uniformOfFintype (Fin 1024)
    have hset : { sr : StepRand | sr idx k₁ = sr idx k₂ } =
        { sr | ∀ i : Fin 3, sr i ∈ if i = idx then { h | h k₁ = h k₂ } else Set.univ } := by
      ext sr; simp only [Set.mem_ofPred_eq]
      constructor
      · intro h i; split_ifs with hi
        · subst hi; exact h
        · trivial
      · intro hall; simpa using hall idx
    rw [hset, pi_toOuterMeasure_pi]
    rw [Finset.prod_eq_single idx]
    · simp only [↓reduceIte]
      -- Compute `Pr_{h ~ hPMF}[h k₁ = h k₂] = 1 / 1024`.
      rw [PMF.toOuterMeasure_apply_toReal]
      have hsplit : (∑ h : (Fin (2 ^ d) → Bool) → Fin 1024,
          if h ∈ ({ h | h k₁ = h k₂ } : Set _) then (hPMF h).toReal else 0) =
          ∑ c : Fin 1024, (hPMF.toOuterMeasure { h | h k₁ = c ∧ h k₂ = c }).toReal := by
        simp_rw [PMF.toOuterMeasure_apply_toReal]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases heq : h k₁ = h k₂
        · rw [Finset.sum_eq_single (h k₁)]
          · simp [heq]
          · intro c _ hc; simp [hc.symm]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · simp only [Set.mem_ofPred_eq, heq, ↓reduceIte]
          exact (Finset.sum_eq_zero fun c _ => by
            have : ¬(h k₁ = c ∧ h k₂ = c) := fun ⟨h1, h2⟩ => heq (h1.trans h2.symm)
            simp [this]).symm
      trans ∑ h : (Fin (2 ^ d) → Bool) → Fin 1024,
          if h ∈ ({ h | h k₁ = h k₂ } : Set _) then (hPMF h).toReal else 0
      · refine Finset.sum_congr rfl fun h _ => ?_
        by_cases heq : h k₁ = h k₂ <;> simp [heq, hPMF]
      rw [hsplit]
      have hpair : ∀ c : Fin 1024,
          (hPMF.toOuterMeasure { h | h k₁ = c ∧ h k₂ = c }).toReal = (1 / 1024 : ℝ) ^ 2 := by
        intro c
        have hset' : { h : (Fin (2 ^ d) → Bool) → Fin 1024 | h k₁ = c ∧ h k₂ = c } =
            { h | ∀ k, h k ∈ if k = k₁ ∨ k = k₂ then ({c} : Set (Fin 1024)) else Set.univ } := by
          ext h; simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h1, h2⟩ k; split_ifs with hk
            · rcases hk with rfl | rfl <;> simp [h1, h2]
            · trivial
          · intro hall; exact ⟨by simpa using hall k₁, by simpa using hall k₂⟩
        rw [hset', pi_toOuterMeasure_pi]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => k = k₁ ∨ k = k₂)]
        have hf1 : (Finset.univ.filter fun k => k = k₁ ∨ k = k₂) = {k₁, k₂} := by ext k; simp
        have hrest : (∏ k ∈ Finset.univ.filter (fun k => ¬(k = k₁ ∨ k = k₂)),
            ((PMF.uniformOfFintype (Fin 1024)).toOuterMeasure
              (if k = k₁ ∨ k = k₂ then ({c} : Set (Fin 1024)) else Set.univ)).toReal) = 1 :=
          Finset.prod_eq_one fun k hk => by
            have hnot := (Finset.mem_filter.mp hk).2
            simp [hnot]
        rw [hrest, mul_one, hf1, Finset.prod_pair hne]
        simp [sq]
      simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    · intro i _ hi; simp [hi]
    · intro h'; exact absurd (Finset.mem_univ idx) h'
  -- Exponential moment bound: `E[128 ^ badStepCount] ≤ (11 / 8) ^ t`.
  have hmoment : ∀ (mA mB : Fin C → Bool) (t : ℕ) (s : WalkState),
      ∑ r : Fin t → StepRand,
        ((PMF.pi (fun _ : Fin t => stepPMF) r).toReal *
          (128 : ℝ) ^ (badStepCount d T mA mB t r s)) ≤ (11 / 8 : ℝ) ^ t := by
    intro mA mB t
    induction t with
    | zero =>
      intro s
      have h1 : (∑ r : Fin 0 → StepRand,
          ((PMF.pi (fun _ : Fin 0 => stepPMF) r).toReal * (128 : ℝ) ^ 0)) = 1 := by
        simp
      simp [badStepCount]
    | succ t ih =>
      intro s
      -- Split `Fin (t + 1) → StepRand` into `(r 0, Fin.tail r)` via `Fin.consEquiv`.
      let e : StepRand × (Fin t → StepRand) ≃ (Fin (t + 1) → StepRand) :=
        (Fin.consEquiv (fun _ : Fin (t + 1) => StepRand))
      rw [← Equiv.sum_comp e]
      rw [Fintype.sum_prod_type]
      let ep := stateEndpoints d s
      let isBadFn : StepRand → Bool := fun sr =>
        decide ((prefKey d (padA d mA) ep.1 ≠ prefKey d (padB d mB) ep.1 ∧
            sr 0 (prefKey d (padA d mA) ep.1) = sr 0 (prefKey d (padB d mB) ep.1)) ∨
          (prefKey d (padA d mA) ep.2.1 ≠ prefKey d (padB d mB) ep.2.1 ∧
            sr 1 (prefKey d (padA d mA) ep.2.1) = sr 1 (prefKey d (padB d mB) ep.2.1)) ∨
          (prefKey d (padA d mA) ep.2.2 ≠ prefKey d (padB d mB) ep.2.2 ∧
            sr 2 (prefKey d (padA d mA) ep.2.2) = sr 2 (prefKey d (padB d mB) ep.2.2)))
      have hfactor : ∀ (sr : StepRand) (rt : Fin t → StepRand),
          (PMF.pi (fun _ : Fin (t + 1) => stepPMF) (e (sr, rt))).toReal =
            (stepPMF sr).toReal * (PMF.pi (fun _ : Fin t => stepPMF) rt).toReal := by
        intro sr rt
        simp only [PMF.pi_apply, Fin.prod_univ_succ, ENNReal.toReal_mul, ENNReal.toReal_prod,
          e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      have hstep_sum : ∀ sr : StepRand,
          ∑ rt : Fin t → StepRand,
            (PMF.pi (fun _ : Fin (t + 1) => stepPMF) (e (sr, rt))).toReal *
              (128 : ℝ) ^ (badStepCount d T mA mB (t + 1) (e (sr, rt)) s) ≤
            (stepPMF sr).toReal * (if isBadFn sr then (128 : ℝ) else 1) * (11 / 8 : ℝ) ^ t := by
        intro sr
        let act := walkStepAct d s mA mB sr
        have hrew : ∀ rt : Fin t → StepRand,
            (PMF.pi (fun _ : Fin (t + 1) => stepPMF) (e (sr, rt))).toReal *
              (128 : ℝ) ^ (badStepCount d T mA mB (t + 1) (e (sr, rt)) s) =
            (stepPMF sr).toReal * (if isBadFn sr then (128 : ℝ) else 1) *
              ((PMF.pi (fun _ : Fin t => stepPMF) rt).toReal *
                (128 : ℝ) ^ (badStepCount d T mA mB t rt (stepWalk d T s act))) := by
          intro rt
          rw [hfactor sr rt]
          have hbad_eq : badStepCount d T mA mB (t + 1) (e (sr, rt)) s =
              (if isBadFn sr then 1 else 0) + badStepCount d T mA mB t rt (stepWalk d T s act) := by
            simp only [badStepCount, walkStepAct, e, Fin.consEquiv_apply, Fin.cons_zero,
              Fin.tail_cons, isBadFn, ep, act, decide_eq_true_eq]
          rw [hbad_eq, pow_add]
          cases isBadFn sr <;> simp <;> ring
        simp_rw [hrew, ← Finset.mul_sum]
        have hnn : 0 ≤ (stepPMF sr).toReal * (if isBadFn sr then (128 : ℝ) else 1) := by
          split_ifs <;> positivity
        exact mul_le_mul_of_nonneg_left (ih (stepWalk d T s act)) hnn
      calc
        (∑ sr : StepRand, ∑ rt : Fin t → StepRand,
            (PMF.pi (fun _ : Fin (t + 1) => stepPMF) (e (sr, rt))).toReal *
              (128 : ℝ) ^ (badStepCount d T mA mB (t + 1) (e (sr, rt)) s)) ≤
            ∑ sr : StepRand,
              (stepPMF sr).toReal * (if isBadFn sr then (128 : ℝ) else 1) * (11 / 8 : ℝ) ^ t :=
          Finset.sum_le_sum fun sr _ => hstep_sum sr
        _ = (∑ sr : StepRand, (stepPMF sr).toReal * (if isBadFn sr then (128 : ℝ) else 1)) *
            (11 / 8 : ℝ) ^ t := by rw [Finset.sum_mul]
        _ ≤ (11 / 8 : ℝ) * (11 / 8 : ℝ) ^ t := by
          have h1step : ∑ sr : StepRand, (stepPMF sr).toReal *
              (if isBadFn sr then (128 : ℝ) else 1) ≤ 11 / 8 := by
            have hdecomp : (∑ sr : StepRand, (stepPMF sr).toReal *
                (if isBadFn sr then (128 : ℝ) else 1)) =
                1 + 127 * (stepPMF.toOuterMeasure { sr | isBadFn sr = true }).toReal := by
              have hsum1 : (1 : ℝ) = ∑ sr : StepRand, (stepPMF sr).toReal :=
                (PMF.sum_toReal stepPMF).symm
              rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
              conv_rhs => rw [hsum1, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun sr _ => ?_
              cases h : isBadFn sr
              · simp [h]
              · simp [h]; ring
            rw [hdecomp]
            have hprob : (stepPMF.toOuterMeasure { sr | isBadFn sr = true }).toReal ≤ 3 / 1024 := by
              let B0 : Set StepRand :=
                { sr | prefKey d (padA d mA) ep.1 ≠ prefKey d (padB d mB) ep.1 ∧
                sr 0 (prefKey d (padA d mA) ep.1) = sr 0 (prefKey d (padB d mB) ep.1) }
              let B1 : Set StepRand :=
                { sr | prefKey d (padA d mA) ep.2.1 ≠ prefKey d (padB d mB) ep.2.1 ∧
                sr 1 (prefKey d (padA d mA) ep.2.1) = sr 1 (prefKey d (padB d mB) ep.2.1) }
              let B2 : Set StepRand :=
                { sr | prefKey d (padA d mA) ep.2.2 ≠ prefKey d (padB d mB) ep.2.2 ∧
                sr 2 (prefKey d (padA d mA) ep.2.2) = sr 2 (prefKey d (padB d mB) ep.2.2) }
              have hsub : { sr : StepRand | isBadFn sr = true } ⊆ B0 ∪ B1 ∪ B2 := by
                intro sr hsr
                simp only [isBadFn, Set.mem_ofPred_eq, decide_eq_true_eq] at hsr
                rcases hsr with h0 | h1 | h2
                · exact Or.inl (Or.inl h0)
                · exact Or.inl (Or.inr h1)
                · exact Or.inr h2
              have hle_sum : (stepPMF.toOuterMeasure { sr | isBadFn sr = true }).toReal ≤
                  (stepPMF.toOuterMeasure B0).toReal + (stepPMF.toOuterMeasure B1).toReal +
                    (stepPMF.toOuterMeasure B2).toReal := by
                have hm := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
                  (stepPMF.toOuterMeasure.mono hsub)
                refine hm.trans ?_
                rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
                  PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
                  ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun sr _ => ?_
                by_cases h0 : sr ∈ B0 <;> by_cases h1 : sr ∈ B1 <;> by_cases h2 : sr ∈ B2 <;>
                  simp [h0, h1, h2, Set.mem_union]
              have hb_le : ∀ (idx : Fin 3) (k : ℕ),
                  (stepPMF.toOuterMeasure { sr : StepRand |
                    prefKey d (padA d mA) k ≠ prefKey d (padB d mB) k ∧
                    sr idx (prefKey d (padA d mA) k) = sr idx (prefKey d (padB d mB) k) }).toReal ≤
                    1 / 1024 := by
                intro idx k
                by_cases hne : prefKey d (padA d mA) k ≠ prefKey d (padB d mB) k
                · have heq : { sr : StepRand | prefKey d (padA d mA) k ≠ prefKey d (padB d mB) k ∧
                      sr idx (prefKey d (padA d mA) k) = sr idx (prefKey d (padB d mB) k) } =
                      { sr : StepRand | sr idx (prefKey d (padA d mA) k) =
                        sr idx (prefKey d (padB d mB) k) } := by
                    ext sr; simp [hne]
                  rw [heq, hstep_coll idx _ _ hne]
                · have hempty : { sr : StepRand | prefKey d (padA d mA) k ≠
                  prefKey d (padB d mB) k ∧
                      sr idx (prefKey d (padA d mA) k) = sr idx (prefKey d (padB d mB) k) } =
                        ∅ := by
                    ext sr; simp [hne]
                  rw [hempty]
                  simp only [PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero,
                    ENNReal.toReal_zero]
                  norm_num
              linarith [hb_le 0 ep.1, hb_le 1 ep.2.1, hb_le 2 ep.2.2]
            linarith
          exact mul_le_mul_of_nonneg_right h1step (by positivity)
        _ = (11 / 8 : ℝ) ^ (t + 1) := by rw [pow_succ']
  -- Now prove the cost bound and error bound for `walkProto`.
  refine ⟨Fin S → StepRand, inferInstance, ρ, fun r => walkProto d T S r ⟨0, 0⟩, ?_, ?_⟩
  · -- Cost bound: `depth ≤ 32 * S ≤ 128 * (log₂(C + 2) + log₂(1/ε) + 4)`.
    intro r
    have hd_le : ((walkProto (C := C) d T S r ⟨0, 0⟩).depth : ℝ) ≤ (32 * S : ℕ) := by
      exact_mod_cast depth_walkProto_le (C := C) d T S r ⟨0, 0⟩
    have hd_log : (d : ℝ) ≤ Real.logb 2 ((C : ℝ) + 2) + 1 := by
      by_cases hC0 : C = 0
      · subst hC0
        have : d = 0 := by simp [d]
        rw [this, Nat.cast_zero, zero_add]
        have : (0 : ℝ) ≤ Real.logb 2 2 := by rw [Real.logb_self_eq_one (by norm_num)]; norm_num
        linarith
      · have hgt : 0 < d := Nat.clog_pos (by norm_num) (by omega)
        have hlt : 2 ^ (d - 1) < C + 1 := by
          by_contra hle; push Not at hle
          have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
          change d ≤ d - 1 at this; omega
        have hlt' : (2 : ℝ) ^ ((d - 1 : ℕ) : ℝ) < (C : ℝ) + 2 := by
          have : (2 ^ (d - 1) : ℕ) < C + 2 := by omega
          exact_mod_cast this
        have hlog : ((d - 1 : ℕ) : ℝ) < Real.logb 2 ((C : ℝ) + 2) := by
          rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
          exact hlt'
        have hcast : (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel hgt).symm
        linarith
    have hc_log : (cEps : ℝ) ≤ Real.logb 2 (1 / ε) + 2 := by
      have hceil_ge1 : 1 ≤ Nat.ceil (1 / ε) := by
        have : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
        exact Nat.one_le_iff_ne_zero.mpr (by intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
      by_cases hc0 : cEps = 0
      · rw [hc0, Nat.cast_zero]
        have : (0 : ℝ) ≤ Real.logb 2 (1 / ε) :=
          Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
        linarith
      · have hgt : 0 < cEps := Nat.pos_of_ne_zero hc0
        have hlt : 2 ^ (cEps - 1) < Nat.ceil (1 / ε) := by
          by_contra hle; push Not at hle
          have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
          change cEps ≤ cEps - 1 at this; omega
        have hceil_lt : (Nat.ceil (1 / ε) : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
        have hlt_real : (2 : ℝ) ^ ((cEps - 1 : ℕ) : ℝ) < 2 / ε := by
          have h1 : ((2 ^ (cEps - 1) : ℕ) : ℝ) < (Nat.ceil (1 / ε) : ℝ) := by exact_mod_cast hlt
          have h2 : 1 / ε + 1 ≤ 2 / ε := by
            have : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
            have h2eq : (2 : ℝ) / ε = 1 / ε + 1 / ε := by ring
            linarith
          have hcast : ((2 ^ (cEps - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((cEps - 1 : ℕ) : ℝ) := by
            norm_cast
          linarith
        have hlog : ((cEps - 1 : ℕ) : ℝ) < Real.logb 2 (2 / ε) := by
          rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
          exact hlt_real
        have hlog2 : Real.logb 2 (2 / ε) = 1 + Real.logb 2 (1 / ε) := by
          have : (2 / ε : ℝ) = 2 * (1 / ε) := by ring
          rw [this, Real.logb_mul (by norm_num) (by positivity),
            Real.logb_self_eq_one (by norm_num)]
        have hcast : (cEps : ℝ) = ((cEps - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel hgt).symm
        linarith
    have hS_cast : ((32 * S : ℕ) : ℝ) = (32 : ℝ) * (3 * (d : ℝ) + 2 * (cEps : ℝ) + 8) := by
      push_cast [S, T]; ring
    have hlogC_nn : 0 ≤ Real.logb 2 ((C : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) C])
    have hlogE_nn : 0 ≤ Real.logb 2 (1 / ε) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
    linarith
  · -- Error bound: `Pr[walkProto.run ≠ firstDiff] ≤ ε`.
    intro mA mB
    -- Show `out ≠ firstDiff` implies `badStepCount ≥ T`.
    have hsub : { r : Fin S → StepRand | (walkProto d T S r ⟨0, 0⟩).run mA mB ≠ firstDiff mA mB } ⊆
        { r | T ≤ badStepCount d T mA mB S r ⟨0, 0⟩ } := by
      intro r hr
      simp only [Set.mem_ofPred_eq] at hr ⊢
      rw [run_walkProto] at hr
      have hge := badStepCount_ge_of_walkDist_ge hC_lt mA mB S r ⟨0, 0⟩ (WalkState.valid_root d T)
      have hsf_valid : (runWalk d T mA mB S r ⟨0, 0⟩).Valid d T := by
        have hgen : ∀ (t : ℕ) (rt : Fin t → StepRand) (s : WalkState),
            s.Valid d T → (runWalk d T mA mB t rt s).Valid d T := by
          intro t; induction t with
          | zero => intro _ _ hs; exact hs
          | succ t ih => intro rt s hs; exact ih _ _ (WalkState.valid_stepWalk hs _)
        exact hgen S r ⟨0, 0⟩ (WalkState.valid_root d T)
      have hdist_ge : T ≤
        walkDist d T (targetIdx d hC_lt mA mB).val (runWalk d T mA mB S r ⟨0, 0⟩) := by
        by_contra hlt
        push Not at hlt
        have hidx := idx_eq_of_walkDist_lt hsf_valid (targetIdx d hC_lt mA mB).isLt hlt
        apply hr
        dsimp only
        rw [hidx]
        unfold targetIdx
        cases hfd : firstDiff mA mB with
        | some i => simp [i.isLt]
        | none => simp
      rw [walkDist_root] at hge
      have hS_eq : S = d + 2 * T := rfl
      omega
    have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (ρ.toOuterMeasure.mono hsub)
    -- Markov inequality with `128 ^ T`.
    have hmarkov : (ρ.toOuterMeasure { r | T ≤ badStepCount d T mA mB S r ⟨0, 0⟩ }).toReal *
        (128 : ℝ) ^ T ≤ (11 / 8 : ℝ) ^ S := by
      rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
      refine (Finset.sum_le_sum fun r _ => ?_).trans (hmoment mA mB S ⟨0, 0⟩)
      by_cases hr : T ≤ badStepCount d T mA mB S r ⟨0, 0⟩
      · simp only [Set.mem_ofPred_eq, hr, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hr) ENNReal.toReal_nonneg
      · simp only [Set.mem_ofPred_eq, hr, ↓reduceIte, zero_mul]
        positivity
    have hdiv_le : (ρ.toOuterMeasure { r | T ≤ badStepCount d T mA mB S r ⟨0, 0⟩ }).toReal ≤
        (11 / 8 : ℝ) ^ S / (128 : ℝ) ^ T := by
      rw [le_div_iff₀ (by positivity)]
      exact hmarkov
    refine (hmono.trans hdiv_le).trans ?_
    -- Show `(11 / 8) ^ (d + 2 * T) / 128 ^ T ≤ ε`.
    have h11 : ((11 / 8 : ℝ) ^ 2) ≤ 2 := by norm_num
    have hpow_le : (11 / 8 : ℝ) ^ S ≤ (2 : ℝ) ^ (d + T) := by
      have h1 : (11 / 8 : ℝ) ^ S ≤ (2 : ℝ) ^ (d + T) := by
        have hS_le : S ≤ 2 * (d + T) := by dsimp [S]; omega
        calc
          (11 / 8 : ℝ) ^ S ≤ (11 / 8 : ℝ) ^ (2 * (d + T)) :=
            pow_le_pow_right₀ (by norm_num) hS_le
          _ = ((11 / 8 : ℝ) ^ 2) ^ (d + T) := by rw [pow_mul]
          _ ≤ (2 : ℝ) ^ (d + T) := pow_le_pow_left₀ (by positivity) h11 _
      exact h1
    have h128 : (128 : ℝ) ^ T = (2 : ℝ) ^ (7 * T) := by
      have : (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
      rw [this, ← pow_mul]
    rw [h128]
    calc
      (11 / 8 : ℝ) ^ S / (2 : ℝ) ^ (7 * T) ≤ (2 : ℝ) ^ (d + T) / (2 : ℝ) ^ (7 * T) :=
        div_le_div_of_nonneg_right hpow_le (by positivity)
      _ ≤ 1 / (2 : ℝ) ^ cEps := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have : d + T + cEps ≤ 7 * T := by dsimp [T]; omega
        calc
          (2 : ℝ) ^ (d + T) * (2 : ℝ) ^ cEps = (2 : ℝ) ^ (d + T + cEps) := by rw [← pow_add]
          _ ≤ (2 : ℝ) ^ (7 * T) := pow_le_pow_right₀ (by norm_num) this
      _ ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (1 / ε : ℝ) ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (1 / ε) : ℝ) ≤ ((2 ^ cEps : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (1 / ε))
        have h3 : (1 / ε : ℝ) ≤ (2 : ℝ) ^ cEps := by exact_mod_cast (h1.trans h2)
        have h4 := (div_le_iff₀ hε0).mp h3
        linarith

/-- **Lemma (`lem:first-diff`, `defs.tex:171-173`)**:
There exists a public-coin communication protocol of depth at most
`128 * (log₂(C + 2) + log₂(1/ε) + 4)` bits that on input two `C`-bit strings `mA, mB : Fin C → Bool`
outputs `firstDiff mA mB` with error probability at most `ε`. -/
theorem first_diff_protocol (C : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ π : PublicCoin (Fin C → Bool) (Fin C → Bool) (Option (Fin C)),
      PublicCoinHasCost π (128 * (Real.logb 2 ((C : ℝ) + 2) + Real.logb 2 (1 / ε) + 4)) ∧
      ∀ mA mB : Fin C → Bool,
        π.errorProb (fun a b z => z = firstDiff a b) mA mB ≤ ε := by
  obtain ⟨Ω, _, ρ, proto, hcost, herr⟩ := first_diff_protocol_fintype C hε0 hε1
  refine ⟨ρ.map proto, ?_, ?_⟩
  · intro p hp; rw [PMF.mem_support_map_iff] at hp; obtain ⟨ω, _, rfl⟩ := hp; exact hcost ω
  · intro mA mB
    unfold PublicCoin.errorProb PMF.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    refine le_trans (le_of_eq ?_) (herr mA mB)
    congr 2

end FirstDiff

end Papers.arxiv_2312_03076
