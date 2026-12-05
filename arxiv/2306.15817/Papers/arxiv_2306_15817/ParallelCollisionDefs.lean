module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, Wei Zhan, "Randomized vs.
   Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions",
   arXiv:2306.15817, https://arxiv.org/abs/2306.15817. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15817.ListCollision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallelized Divide-and-Conquer Collision Finding (Algorithm 3)

This module formalizes Algorithm 3 (`\label{alg3}`, `main.tex:374-400`, `main.tex:422`) of Yu and
Zhan (`arXiv:2306.15817`) as an explicit finite-state `AdaptiveQueryMachine` reducing
`k`-ListCollision (and `SetCollision`) to **oblivious** deterministic decision branching programs
for `ListDistinctness` (and `ElementDistinctness`), running in space `Õ(S)` and output-sensitive
time `max(m, n) · Õ(√(n / S))`.
-/

public section

namespace Papers.arxiv_2306_15817

open PaperLib

/-! ### Finite state space and helper combinators for Algorithm 3 -/

/-- Local execution phase of Algorithm 3 (`Unit` unused):
* `inl r`: leaf step 1 (`h = 0`, `ℓ = 1`) — query `A[s_r]`;
* `inr (inl (r, val))`: leaf step 2 — query `B[s'_r]`, emit `(s_r, s'_r, val)` on match;
* `inr (inr (τ, idx))`: parallel oblivious `LD` step `τ` sweeping local block offset `idx`. -/
abbrev Alg3Phase (E : Type*) (Bcap Tmax N : ℕ) :=
  Fin Bcap ⊕ (Fin Bcap × E) ⊕ (Fin (Tmax + 1) × Fin N)

/-- Complete finite state space of Algorithm 3:
`(halted, grp, curH, qLen, qPos, qBuf, bLen, bBuf, parSt, count, phase)`. -/
abbrev Alg3State (nG2 h₀ Bcap N W k Tmax : ℕ) (E : Type*) :=
  Bool ×
  Fin nG2 ×
  Fin (h₀ + 1) ×
  (Fin (h₀ + 1) → Fin (4 * Bcap + 1)) ×
  (Fin (h₀ + 1) → Fin (4 * Bcap + 1)) ×
  (Fin (h₀ + 1) → Fin (4 * Bcap) → Fin N × Fin N) ×
  Fin (Bcap + 1) ×
  (Fin Bcap → Fin N × Fin N) ×
  (Fin Bcap → Fin W) ×
  Fin (k + 1) ×
  Alg3Phase E Bcap Tmax N

/-- Build a fixed-size batch buffer `Fin Bcap → Fin N × Fin N` by slicing `sz` entries starting
at `pos` from a queue buffer `Fin (4 * Bcap) → Fin N × Fin N` (padding unused slots with `0`). -/
def sliceQueue {Bcap N : ℕ} (hN : 0 < N)
    (buf : Fin (4 * Bcap) → Fin N × Fin N) (pos sz : ℕ) (r : Fin Bcap) : Fin N × Fin N :=
  if h : r.val < sz ∧ pos + r.val < 4 * Bcap then
    buf ⟨pos + r.val, h.2⟩
  else
    (⟨0, hN⟩, ⟨0, hN⟩)

/-- Build a fixed-size queue buffer `Fin (4 * Bcap) → Fin N × Fin N` from a list of length at most
`4 * Bcap` (padding unused slots with `0`). -/
def listToQueue {Bcap N : ℕ} (hN : 0 < N)
    (l : List (Fin N × Fin N)) (i : Fin (4 * Bcap)) : Fin N × Fin N :=
  if hi : i.val < l.length then l[i.val] else (⟨0, hN⟩, ⟨0, hN⟩)

theorem sliceQueue_listToQueue_of_lt {Bcap N : ℕ} (hN : 0 < N)
    (l : List (Fin N × Fin N)) {pos sz : ℕ} {r : Fin Bcap}
    (hr : r.val < sz) (h4 : pos + r.val < 4 * Bcap) (hidx : pos + r.val < l.length) :
    sliceQueue hN (listToQueue hN l) pos sz r = l[pos + r.val] := by
  simp [sliceQueue, listToQueue, hr, h4, hidx]

theorem disj_biUnion_left {α β : Type*} [DecidableEq β]
    {s : Finset α} {f : α → Finset β} {t : Finset β}
    (h : ∀ a ∈ s, Disjoint (f a) t) : Disjoint (s.biUnion f) t :=
  Finset.disjoint_left.mpr fun _ hx ht ↦
    let ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hx
    Finset.disjoint_left.mp (h a ha) hfa ht

theorem disj_biUnion_right {α β : Type*} [DecidableEq β]
    {t : Finset β} {s : Finset α} {f : α → Finset β}
    (h : ∀ a ∈ s, Disjoint t (f a)) : Disjoint t (s.biUnion f) :=
  (disj_biUnion_left fun a ha ↦ (h a ha).symm).symm

/-- Canonical top-level initial batch for group pair `(G₁, G₂)` of side `g` inside `M₀ × M₀`. -/
def groupInitList {N : ℕ} (_hN : 0 < N) (M₀ g G₁ G₂ : ℕ) (hgN : g ≤ N) :
    List (Fin N × Fin N) :=
  ((List.finRange g).filter fun a ↦ G₁ * g + a.val < M₀).flatMap fun a ↦
    ((List.finRange g).filter fun b ↦ G₂ * g + b.val < M₀).map fun b ↦
      (⟨a.val, a.isLt.trans_le hgN⟩, ⟨b.val, b.isLt.trans_le hgN⟩)

/-- Pad a list of coordinate pairs into a fixed-capacity batch `Fin Bcap → Fin N × Fin N`. -/
def listToBatch {Bcap N : ℕ} (hN : 0 < N)
    (l : List (Fin N × Fin N)) (r : Fin Bcap) : Fin N × Fin N :=
  if hr : r.val < l.length then l[r.val] else (⟨0, hN⟩, ⟨0, hN⟩)

theorem listToBatch_of_lt {Bcap N : ℕ} (hN : 0 < N)
    (l : List (Fin N × Fin N)) {r : Fin Bcap} (hr : r.val < l.length) :
    listToBatch hN l r = l[r.val] :=
  dite_eq_left hr

theorem length_groupInitList_le {N : ℕ} (hN : 0 < N) (M₀ g G₁ G₂ : ℕ) (hgN : g ≤ N) :
    (groupInitList hN M₀ g G₁ G₂ hgN).length ≤ g * g := by
  dsimp only [groupInitList]
  set la := (List.finRange g).filter fun a : Fin g ↦ G₁ * g + a.val < M₀
  set lb := (List.finRange g).filter fun b : Fin g ↦ G₂ * g + b.val < M₀
  have hla : la.length ≤ g := (List.length_filter_le _ _).trans_eq List.length_finRange
  have hlb : lb.length ≤ g := (List.length_filter_le _ _).trans_eq List.length_finRange
  have haux : ∀ xs : List (Fin g),
      (xs.flatMap fun a : Fin g ↦ lb.map fun b : Fin g ↦
        ((⟨a.val, a.isLt.trans_le hgN⟩, ⟨b.val, b.isLt.trans_le hgN⟩) : Fin N × Fin N)).length =
        xs.length * lb.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons _ rest ih => simp [List.flatMap_cons, ih, Nat.succ_mul, add_comm]
  rw [haux]
  exact Nat.mul_le_mul hla hlb

theorem mem_groupInitList_iff {N : ℕ} (hN : 0 < N) (M₀ g G₁ G₂ : ℕ) (hgN : g ≤ N)
    (p : Fin N × Fin N) :
    p ∈ groupInitList hN M₀ g G₁ G₂ hgN ↔
      p.1.val < g ∧ p.2.val < g ∧ G₁ * g + p.1.val < M₀ ∧ G₂ * g + p.2.val < M₀ := by
  rcases p with ⟨x, y⟩
  simp only [groupInitList, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, List.mem_map, Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro ⟨a, haM, b, hbM, hax, hby⟩
    exact ⟨hax ▸ a.isLt, hby ▸ b.isLt, hax ▸ haM, hby ▸ hbM⟩
  · rintro ⟨hxg, hyg, hxM, hyM⟩
    exact ⟨⟨x.val, hxg⟩, hxM, ⟨y.val, hyg⟩, hyM, rfl, rfl⟩

theorem nodup_groupInitList {N : ℕ} (hN : 0 < N) (M₀ g G₁ G₂ : ℕ) (hgN : g ≤ N) :
    (groupInitList hN M₀ g G₁ G₂ hgN).Nodup := by
  dsimp only [groupInitList]
  have hnd_a : ((List.finRange g).filter fun a : Fin g ↦ G₁ * g + a.val < M₀).Nodup :=
    (List.nodup_finRange g).filter _
  have hnd_b : ((List.finRange g).filter fun b : Fin g ↦ G₂ * g + b.val < M₀).Nodup :=
    (List.nodup_finRange g).filter _
  rw [List.nodup_flatMap]
  refine ⟨fun a _ ↦ hnd_b.map fun b₁ b₂ h ↦ Fin.ext (congrArg (Fin.val ∘ Prod.snd) h), ?_⟩
  refine hnd_a.pairwise_of_forall_ne fun a₁ _ a₂ _ hne ↦ List.disjoint_left.mpr fun p h1 h2 ↦ ?_
  rw [List.mem_map] at h1 h2
  rcases h1 with ⟨_, _, rfl⟩
  rcases h2 with ⟨_, _, heq⟩
  exact hne (Fin.ext (congrArg (Fin.val ∘ Prod.fst) heq).symm)

theorem length_groupInitList_pos {N : ℕ} (hN : 0 < N) {M₀ g G₁ G₂ : ℕ}
    (hg : 1 ≤ g) (hgN : g ≤ N) (hG₁ : G₁ * g < M₀) (hG₂ : G₂ * g < M₀) :
    1 ≤ (groupInitList hN M₀ g G₁ G₂ hgN).length := by
  refine List.length_pos_of_mem (a := (⟨0, hN⟩, ⟨0, hN⟩)) ?_
  rw [mem_groupInitList_iff]
  exact ⟨hg, hg, by simpa using hG₁, by simpa using hG₂⟩

/-- Enter an active batch `(bLen, bBuf)` at height `curH` in Algorithm 3. -/
def alg3Enter {nG2 h₀ Bcap N W k Tmax : ℕ} {E : Type*}
    (hB : 0 < Bcap) (hN : 0 < N) (hW : 0 < W)
    (startOf : (h : ℕ) → 1 ≤ h → h ≤ h₀ → Fin W)
    (grp : Fin nG2) (curH : Fin (h₀ + 1))
    (qLen qPos : Fin (h₀ + 1) → Fin (4 * Bcap + 1))
    (qBuf : Fin (h₀ + 1) → Fin (4 * Bcap) → Fin N × Fin N)
    (bLen : Fin (Bcap + 1)) (bBuf : Fin Bcap → Fin N × Fin N)
    (c : Fin (k + 1)) : Alg3State nG2 h₀ Bcap N W k Tmax E :=
  if hh0 : curH.val = 0 then
    (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, (fun _ ↦ ⟨0, hW⟩), c,
      Sum.inl ⟨0, hB⟩)
  else
    let s0 := startOf curH.val (Nat.pos_of_ne_zero hh0) (Nat.le_of_lt_succ curH.isLt)
    (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, (fun _ ↦ s0), c,
      Sum.inr (Sum.inr (0, ⟨0, hN⟩)))

theorem alg3Enter_zero {nG2 h₀ Bcap N W k Tmax : ℕ} {E : Type*}
    (hB : 0 < Bcap) (hN : 0 < N) (hW : 0 < W)
    (startOf : (h : ℕ) → 1 ≤ h → h ≤ h₀ → Fin W)
    (grp : Fin nG2)
    (qLen qPos : Fin (h₀ + 1) → Fin (4 * Bcap + 1))
    (qBuf : Fin (h₀ + 1) → Fin (4 * Bcap) → Fin N × Fin N)
    (bLen : Fin (Bcap + 1)) (bBuf : Fin Bcap → Fin N × Fin N)
    (c : Fin (k + 1)) :
    alg3Enter (Tmax := Tmax) (E := E) hB hN hW startOf grp ⟨0, Nat.zero_lt_succ h₀⟩
      qLen qPos qBuf bLen bBuf c =
    (false, grp, ⟨0, Nat.zero_lt_succ h₀⟩, qLen, qPos, qBuf, bLen, bBuf,
      (fun _ ↦ ⟨0, hW⟩), c, Sum.inl ⟨0, hB⟩) :=
  dite_eq_left rfl

/-- Canonical halted state of Algorithm 3 with final emitted count `c`. -/
def alg3Halt {nG2 h₀ Bcap N W k Tmax : ℕ} {E : Type*}
    (hnG2 : 0 < nG2) (hB : 0 < Bcap) (hN : 0 < N) (hW : 0 < W) (c : Fin (k + 1)) :
    Alg3State nG2 h₀ Bcap N W k Tmax E :=
  (true, ⟨0, hnG2⟩, 0, (fun _ ↦ 0), (fun _ ↦ 0), (fun _ _ ↦ (⟨0, hN⟩, ⟨0, hN⟩)),
    0, (fun _ ↦ (⟨0, hN⟩, ⟨0, hN⟩)), (fun _ ↦ ⟨0, hW⟩), c, Sum.inl ⟨0, hB⟩)

/-- Canonical entry state at top-level group pair `grp : Fin (nG * nG)` with count `c`. -/
@[expose] def alg3EnterGroup {nG h₀ Bcap N W k Tmax : ℕ} {E : Type*}
    (hB : 0 < Bcap) (hN : 0 < N) (hW : 0 < W) (M₀ g : ℕ) (hgN : g ≤ N) (hgB : g * g ≤ Bcap)
    (startOf : (h : ℕ) → 1 ≤ h → h ≤ h₀ → Fin W)
    (grp : Fin (nG * nG)) (c : Fin (k + 1)) : Alg3State (nG * nG) h₀ Bcap N W k Tmax E :=
  let initL := groupInitList hN M₀ g (grp.val / nG) (grp.val % nG) hgN
  have hlen : initL.length < Bcap + 1 :=
    Nat.lt_succ_of_le ((length_groupInitList_le hN M₀ g _ _ hgN).trans hgB)
  alg3Enter hB hN hW startOf grp ⟨h₀, Nat.lt_succ_self h₀⟩
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ (⟨0, hN⟩, ⟨0, hN⟩))
    ⟨initL.length, hlen⟩ (listToBatch hN initL) c

/-- Unwind ancestor queues starting above finished height `h = h₀ - rem`: pop the next chunk from
frame `h + 1` if nonempty, otherwise zero frame `h + 1` and climb toward `h₀`, then advance to
`grp + 1` or halt. -/
def alg3Unwind {nG h₀ Bcap N W k Tmax : ℕ} {E : Type*}
    (hnG2 : 0 < nG * nG) (hB : 0 < Bcap) (hN : 0 < N) (hW : 0 < W)
    (M₀ g : ℕ) (hgN : g ≤ N) (hgB : g * g ≤ Bcap)
    (startOf : (h : ℕ) → 1 ≤ h → h ≤ h₀ → Fin W)
    (grp : Fin (nG * nG)) (c : Fin (k + 1)) :
    (rem : ℕ) → rem ≤ h₀ →
    (Fin (h₀ + 1) → Fin (4 * Bcap + 1)) →
    (Fin (h₀ + 1) → Fin (4 * Bcap + 1)) →
    (Fin (h₀ + 1) → Fin (4 * Bcap) → Fin N × Fin N) →
    Alg3State (nG * nG) h₀ Bcap N W k Tmax E
  | 0, _, _, _, _ =>
    if hnext : grp.val + 1 < nG * nG then
      alg3EnterGroup hB hN hW M₀ g hgN hgB startOf ⟨grp.val + 1, hnext⟩ c
    else
      alg3Halt hnG2 hB hN hW c
  | rem + 1, hrem, qLen, qPos, qBuf =>
    let h : ℕ := h₀ - (rem + 1)
    let hUp : Fin (h₀ + 1) := ⟨h + 1, by omega⟩
    let pos := (qPos hUp).val
    let len := (qLen hUp).val
    if pos < len then
      let sz := min Bcap (len - pos)
      have hsz : sz < Bcap + 1 := Nat.lt_succ_of_le (min_le_left _ _)
      have hpos' : pos + sz < 4 * Bcap + 1 := by
        have := (qLen hUp).isLt; dsimp [sz]; omega
      let qPos' := Function.update qPos hUp ⟨pos + sz, hpos'⟩
      let bBuf' := sliceQueue hN (qBuf hUp) pos sz
      alg3Enter hB hN hW startOf grp ⟨h, by omega⟩ qLen qPos' qBuf ⟨sz, hsz⟩ bBuf' c
    else
      let qLen' := Function.update qLen hUp 0
      let qPos' := Function.update qPos hUp 0
      let qBuf' := Function.update qBuf hUp (fun _ ↦ (⟨0, hN⟩, ⟨0, hN⟩))
      alg3Unwind hnG2 hB hN hW M₀ g hgN hgB startOf grp c rem (Nat.le_of_succ_le hrem)
        qLen' qPos' qBuf'

/-- Canonical exit state upon completing an active batch at height `curH` with count `c`. -/
def alg3Exit {nG h₀ Bcap N W k Tmax : ℕ} {E : Type*}
    (hnG2 : 0 < nG * nG) (hB : 0 < Bcap) (hN : 0 < N) (hW : 0 < W)
    (M₀ g : ℕ) (hgN : g ≤ N) (hgB : g * g ≤ Bcap)
    (startOf : (h : ℕ) → 1 ≤ h → h ≤ h₀ → Fin W)
    (grp : Fin (nG * nG)) (curH : Fin (h₀ + 1))
    (qLen qPos : Fin (h₀ + 1) → Fin (4 * Bcap + 1))
    (qBuf : Fin (h₀ + 1) → Fin (4 * Bcap) → Fin N × Fin N)
    (c : Fin (k + 1)) : Alg3State (nG * nG) h₀ Bcap N W k Tmax E :=
  if c.val = k then
    alg3Halt hnG2 hB hN hW c
  else
    alg3Unwind hnG2 hB hN hW M₀ g hgN hgB startOf grp c (h₀ - curH.val) (Nat.sub_le _ _)
      qLen qPos qBuf

theorem alg3Exit_of_eq {nG h₀ Bcap N W k Tmax : ℕ} {E : Type*}
    (hnG2 : 0 < nG * nG) (hB : 0 < Bcap) (hN : 0 < N) (hW : 0 < W)
    (M₀ g : ℕ) (hgN : g ≤ N) (hgB : g * g ≤ Bcap)
    (startOf : (h : ℕ) → 1 ≤ h → h ≤ h₀ → Fin W)
    (grp : Fin (nG * nG)) (curH : Fin (h₀ + 1))
    (qLen qPos : Fin (h₀ + 1) → Fin (4 * Bcap + 1))
    (qBuf : Fin (h₀ + 1) → Fin (4 * Bcap) → Fin N × Fin N)
    {c : Fin (k + 1)} (hc : c.val = k) :
    alg3Exit (Tmax := Tmax) (E := E) hnG2 hB hN hW M₀ g hgN hgB startOf grp curH
      qLen qPos qBuf c =
    alg3Halt hnG2 hB hN hW ⟨k, Nat.lt_succ_self k⟩ := by
  dsimp only [alg3Exit]
  rw [ite_eq_left hc, show c = ⟨k, Nat.lt_succ_self k⟩ from Fin.ext hc]

theorem alg3Exit_top_of_ne {nG h₀ Bcap N W k Tmax : ℕ} {E : Type*}
    (hnG2 : 0 < nG * nG) (hB : 0 < Bcap) (hN : 0 < N) (hW : 0 < W)
    (M₀ g : ℕ) (hgN : g ≤ N) (hgB : g * g ≤ Bcap)
    (startOf : (h : ℕ) → 1 ≤ h → h ≤ h₀ → Fin W)
    (grp : Fin (nG * nG))
    (qLen qPos : Fin (h₀ + 1) → Fin (4 * Bcap + 1))
    (qBuf : Fin (h₀ + 1) → Fin (4 * Bcap) → Fin N × Fin N)
    {c : Fin (k + 1)} (hc : c.val ≠ k) :
    alg3Exit (Tmax := Tmax) (E := E) hnG2 hB hN hW M₀ g hgN hgB startOf grp
      ⟨h₀, Nat.lt_succ_self h₀⟩ qLen qPos qBuf c =
    if hnext : grp.val + 1 < nG * nG then
      alg3EnterGroup hB hN hW M₀ g hgN hgB startOf ⟨grp.val + 1, hnext⟩ c
    else alg3Halt hnG2 hB hN hW c := by
  dsimp only [alg3Exit]
  rw [ite_eq_right hc]
  simp only [Nat.sub_self h₀, alg3Unwind]

theorem alg3Exit_pop_chunk {nG h₀ Bcap N W k Tmax h : ℕ} {E : Type*}
    (hnG2 : 0 < nG * nG) (hB : 0 < Bcap) (hN : 0 < N) (hW : 0 < W)
    (M₀ g : ℕ) (hgN : g ≤ N) (hgB : g * g ≤ Bcap)
    (startOf : (h : ℕ) → 1 ≤ h → h ≤ h₀ → Fin W)
    (grp : Fin (nG * nG)) (hh2 : h + 1 ≤ h₀)
    (qLen qPos : Fin (h₀ + 1) → Fin (4 * Bcap + 1))
    (qBuf : Fin (h₀ + 1) → Fin (4 * Bcap) → Fin N × Fin N)
    (qBufH : Fin (4 * Bcap) → Fin N × Fin N)
    {len pos pos2 : ℕ} (hlen : len < 4 * Bcap + 1) (hpos_lt : pos < len)
    (hpos2_eq : pos + min Bcap (len - pos) = pos2) (hpos2 : pos2 < 4 * Bcap + 1)
    {c : Fin (k + 1)} (hc : c.val ≠ k) :
    let curH : Fin (h₀ + 1) := ⟨h + 1, Nat.lt_succ_of_le hh2⟩
    let qLen' := Function.update qLen curH ⟨len, hlen⟩
    let qBuf' := Function.update qBuf curH qBufH
    let sz := min Bcap (len - pos)
    alg3Exit (Tmax := Tmax) (E := E) hnG2 hB hN hW M₀ g hgN hgB startOf grp
      ⟨h, Nat.lt_succ_of_le (Nat.le_of_succ_le hh2)⟩ qLen'
      (Function.update qPos curH ⟨pos, lt_trans hpos_lt hlen⟩) qBuf' c =
    alg3Enter hB hN hW startOf grp ⟨h, Nat.lt_succ_of_le (Nat.le_of_succ_le hh2)⟩ qLen'
      (Function.update qPos curH ⟨pos2, hpos2⟩) qBuf'
      ⟨sz, Nat.lt_succ_of_le (min_le_left _ _)⟩ (sliceQueue hN qBufH pos sz) c := by
  intro curH qLen' qBuf' sz
  dsimp only [alg3Exit]
  rw [ite_eq_right hc]
  have hrem : h₀ - h = (h₀ - (h + 1)) + 1 := by omega
  have hsub : h₀ - ((h₀ - (h + 1)) + 1) = h := by omega
  have hUp_eq : (⟨h + 1, by omega⟩ : Fin (h₀ + 1)) = curH := rfl
  have hUnw : ∀ (r : ℕ) (hr : r ≤ h₀), r = (h₀ - (h + 1)) + 1 →
      alg3Unwind (Tmax := Tmax) (E := E) hnG2 hB hN hW M₀ g hgN hgB startOf grp c r hr
        qLen' (Function.update qPos curH ⟨pos, lt_trans hpos_lt hlen⟩) qBuf' =
      alg3Unwind hnG2 hB hN hW M₀ g hgN hgB startOf grp c ((h₀ - (h + 1)) + 1) (by omega)
        qLen' (Function.update qPos curH ⟨pos, lt_trans hpos_lt hlen⟩) qBuf' := by
    rintro _ _ rfl; rfl
  rw [hUnw (h₀ - h) _ hrem]
  dsimp only [alg3Unwind]
  simp only [hsub, hUp_eq, qLen', qBuf', Function.update_self, hpos_lt, ↓reduceIte,
    Function.update_idem]
  have hpos_upd :
      (⟨pos + sz, Nat.lt_succ_of_le (by have := lt_trans hpos_lt hlen; dsimp [sz]; omega)⟩ :
        Fin (4 * Bcap + 1)) = ⟨pos2, hpos2⟩ :=
    Fin.ext hpos2_eq
  rw [hpos_upd]

theorem alg3Exit_finish_chunks {nG h₀ Bcap N W k Tmax h : ℕ} {E : Type*}
    (hnG2 : 0 < nG * nG) (hB : 0 < Bcap) (hN : 0 < N) (hW : 0 < W)
    (M₀ g : ℕ) (hgN : g ≤ N) (hgB : g * g ≤ Bcap)
    (startOf : (h : ℕ) → 1 ≤ h → h ≤ h₀ → Fin W)
    (grp : Fin (nG * nG)) (hh2 : h + 1 ≤ h₀)
    (qLen qPos : Fin (h₀ + 1) → Fin (4 * Bcap + 1))
    (qBuf : Fin (h₀ + 1) → Fin (4 * Bcap) → Fin N × Fin N)
    (qBufH : Fin (4 * Bcap) → Fin N × Fin N)
    {len : ℕ} (hlen : len < 4 * Bcap + 1)
    (hqL0 : qLen ⟨h + 1, Nat.lt_succ_of_le hh2⟩ = 0)
    (hqP0 : qPos ⟨h + 1, Nat.lt_succ_of_le hh2⟩ = 0)
    (hqB0 : qBuf ⟨h + 1, Nat.lt_succ_of_le hh2⟩ = fun _ ↦ (⟨0, hN⟩, ⟨0, hN⟩))
    (c : Fin (k + 1)) :
    let curH : Fin (h₀ + 1) := ⟨h + 1, Nat.lt_succ_of_le hh2⟩
    alg3Exit (Tmax := Tmax) (E := E) hnG2 hB hN hW M₀ g hgN hgB startOf grp
      ⟨h, Nat.lt_succ_of_le (Nat.le_of_succ_le hh2)⟩
      (Function.update qLen curH ⟨len, hlen⟩)
      (Function.update qPos curH ⟨len, hlen⟩)
      (Function.update qBuf curH qBufH) c =
    alg3Exit hnG2 hB hN hW M₀ g hgN hgB startOf grp curH qLen qPos qBuf c := by
  intro curH
  by_cases hc : c.val = k
  · simp [alg3Exit, hc]
  · dsimp only [alg3Exit]
    rw [ite_eq_right hc, ite_eq_right hc]
    have hrem : h₀ - h = (h₀ - (h + 1)) + 1 := by omega
    have hsub : h₀ - ((h₀ - (h + 1)) + 1) = h := by omega
    have hUp_eq : (⟨h + 1, by omega⟩ : Fin (h₀ + 1)) = curH := rfl
    have hUnw : ∀ (r : ℕ) (hr : r ≤ h₀), r = (h₀ - (h + 1)) + 1 →
        alg3Unwind (Tmax := Tmax) (E := E) hnG2 hB hN hW M₀ g hgN hgB startOf grp c r hr
          (Function.update qLen curH ⟨len, hlen⟩)
          (Function.update qPos curH ⟨len, hlen⟩)
          (Function.update qBuf curH qBufH) =
        alg3Unwind hnG2 hB hN hW M₀ g hgN hgB startOf grp c ((h₀ - (h + 1)) + 1) (by omega)
          (Function.update qLen curH ⟨len, hlen⟩)
          (Function.update qPos curH ⟨len, hlen⟩)
          (Function.update qBuf curH qBufH) := by
      rintro _ _ rfl; rfl
    rw [hUnw (h₀ - h) _ hrem]
    dsimp only [alg3Unwind]
    simp only [hsub, hUp_eq, Function.update_self, Nat.lt_irrefl, ↓reduceIte,
      Function.update_idem]
    have eL : Function.update qLen curH 0 = qLen := Function.update_eq_self_iff.mpr hqL0.symm
    have eP : Function.update qPos curH 0 = qPos := Function.update_eq_self_iff.mpr hqP0.symm
    have eB : Function.update qBuf curH (fun _ ↦ (⟨0, hN⟩, ⟨0, hN⟩)) = qBuf :=
      Function.update_eq_self_iff.mpr hqB0.symm
    rw [eL, eP, eB]
/-! ### Algorithm 3 parameters, machine definition, and parallel oblivious sweep -/

section Alg3Machine

theorem alg3_params {K p : ℕ} (hK : 2 ≤ K) (hp : 1 ≤ p) (hBp : 4 * p ≤ 2 ^ K) :
    let N := 2 ^ K
    let h₀ := K / 2
    let M₀ := 2 ^ (K - h₀)
    let Bcap := 4 * p
    let g := 2 * Nat.sqrt p
    let nG := (M₀ + g - 1) / g
    0 < N ∧ 0 < Bcap ∧ 1 ≤ h₀ ∧ h₀ ≤ K ∧ 2 ≤ g ∧ g * g ≤ Bcap ∧ g ≤ M₀ ∧ g ≤ N ∧
      M₀ ≤ nG * g ∧ 1 ≤ nG ∧ 0 < nG * nG ∧ (∀ G < nG, G * g < M₀) := by
  intro N h₀ M₀ Bcap g nG
  have hN : 0 < N := Nat.two_pow_pos K
  have hB : 0 < Bcap := by dsimp [Bcap]; omega
  have hh₀_pos : 1 ≤ h₀ := by dsimp [h₀]; omega
  have hh₀_le : h₀ ≤ K := Nat.div_le_self K 2
  have hsqrt_pos : 1 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by simpa using hp)
  have hg_pos : 2 ≤ g := by dsimp [g]; omega
  have hgB : g * g ≤ Bcap := by
    have hsq : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
    dsimp [g, Bcap]; nlinarith
  have hgM₀ : g ≤ M₀ := by
    have hM2 : N ≤ M₀ * M₀ := by
      dsimp [N, M₀]; rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by dsimp [h₀]; omega)
    have hg2 : g * g ≤ M₀ * M₀ := (hgB.trans hBp).trans hM2
    nlinarith
  have hgN : g ≤ N := hgM₀.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le K h₀))
  have hM₀_pos : 1 ≤ M₀ := Nat.one_le_two_pow
  have hnG_cover : M₀ ≤ nG * g := by
    have hdm : g * nG + (M₀ + g - 1) % g = M₀ + g - 1 := Nat.div_add_mod (M₀ + g - 1) g
    have hmod : (M₀ + g - 1) % g < g := Nat.mod_lt _ (by omega)
    rw [mul_comm g nG] at hdm; omega
  have hnG_pos : 1 ≤ nG :=
    Nat.pos_of_ne_zero fun hz ↦ by
      rw [hz, zero_mul] at hnG_cover
      exact Nat.not_succ_le_zero 0 (hM₀_pos.trans hnG_cover)
  have hnG2 : 0 < nG * nG := Nat.mul_pos hnG_pos hnG_pos
  have hG_lt_M₀ : ∀ G < nG, G * g < M₀ := by
    intro G hG
    have hdm : nG * g ≤ M₀ + g - 1 := Nat.div_mul_le_self (M₀ + g - 1) g
    have h1 : (G + 1) * g ≤ nG * g := Nat.mul_le_mul_right g hG
    rw [add_mul, one_mul] at h1; omega
  exact ⟨hN, hB, hh₀_pos, hh₀_le, hg_pos, hgB, hgM₀, hgN, hnG_cover, hnG_pos, hnG2, hG_lt_M₀⟩

/-- Child-list constructor forming the `4 * |hits| ≤ 4 * Bcap` quadrant children of all colliding
squares in an active batch at height `1 ≤ h ≤ h₀`. -/
def alg3MkChildren {K Bcap W : ℕ} {E : Type}
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (h : ℕ) (bLen : Fin (Bcap + 1))
    (bBuf : Fin Bcap → Fin (2 ^ K) × Fin (2 ^ K)) (parSt : Fin Bcap → Fin W) :
    List (Fin (2 ^ K) × Fin (2 ^ K)) :=
  let N := 2 ^ K
  have hN : 0 < N := Nat.two_pow_pos K
  let hits := (List.finRange Bcap).filter fun r ↦
    r.val < bLen.val ∧ (P h).outputUniform W false (parSt r) = true
  hits.flatMap fun r ↦
    (List.finRange 4).map fun q ↦
      let a' := 2 * (bBuf r).1.val + quadRow q
      let b' := 2 * (bBuf r).2.val + quadCol q
      (if ha : a' < N then ⟨a', ha⟩ else ⟨0, hN⟩,
       if hb : b' < N then ⟨b', hb⟩ else ⟨0, hN⟩)

theorem length_alg3MkChildren_le {K Bcap W : ℕ} {E : Type}
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (h : ℕ) (bLen : Fin (Bcap + 1))
    (bBuf : Fin Bcap → Fin (2 ^ K) × Fin (2 ^ K)) (parSt : Fin Bcap → Fin W) :
    (alg3MkChildren P h bLen bBuf parSt).length ≤ 4 * Bcap := by
  dsimp only [alg3MkChildren]
  have haux : ∀ xs : List (Fin Bcap),
      (xs.flatMap fun r : Fin Bcap ↦ (List.finRange 4).map fun q : Fin 4 ↦
        ((if ha : 2 * (bBuf r).1.val + quadRow q < 2 ^ K then ⟨_, ha⟩
            else ⟨0, Nat.two_pow_pos K⟩,
          if hb : 2 * (bBuf r).2.val + quadCol q < 2 ^ K then ⟨_, hb⟩
            else ⟨0, Nat.two_pow_pos K⟩) :
          Fin (2 ^ K) × Fin (2 ^ K))).length = 4 * xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons _ _ _ => simp [List.flatMap_cons]; omega
  rw [haux]
  exact Nat.mul_le_mul_left 4 ((List.length_filter_le _ _).trans_eq List.length_finRange)

theorem length_alg3MkChildren {K Bcap W : ℕ} {E : Type}
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (h : ℕ) (bLen : Fin (Bcap + 1))
    (bBuf : Fin Bcap → Fin (2 ^ K) × Fin (2 ^ K)) (parSt : Fin Bcap → Fin W) :
    (alg3MkChildren P h bLen bBuf parSt).length =
      4 * ((List.finRange Bcap).filter fun r ↦
        r.val < bLen.val ∧ (P h).outputUniform W false (parSt r) = true).length := by
  dsimp only [alg3MkChildren]
  generalize ((List.finRange Bcap).filter _) = xs
  induction xs with
  | nil => simp
  | cons _ _ _ => simp [List.flatMap_cons]; omega

theorem getElem_alg3MkChildren {K Bcap W : ℕ} {E : Type}
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (h : ℕ) (bLen : Fin (Bcap + 1))
    (bBuf : Fin Bcap → Fin (2 ^ K) × Fin (2 ^ K)) (parSt : Fin Bcap → Fin W)
    {idx : ℕ} (hidx : idx < (alg3MkChildren P h bLen bBuf parSt).length) :
    let hits := (List.finRange Bcap).filter fun r ↦
      r.val < bLen.val ∧ (P h).outputUniform W false (parSt r) = true
    have hdiv : idx / 4 < hits.length := by
      have hl : (alg3MkChildren P h bLen bBuf parSt).length = 4 * hits.length :=
        length_alg3MkChildren P h bLen bBuf parSt
      omega
    let r := hits[idx / 4]
    let q : Fin 4 := ⟨idx % 4, Nat.mod_lt idx (by norm_num)⟩
    let a' := 2 * (bBuf r).1.val + quadRow q
    let b' := 2 * (bBuf r).2.val + quadCol q
    (alg3MkChildren P h bLen bBuf parSt)[idx] =
      (if ha : a' < 2 ^ K then ⟨a', ha⟩ else ⟨0, Nat.two_pow_pos K⟩,
       if hb : b' < 2 ^ K then ⟨b', hb⟩ else ⟨0, Nat.two_pow_pos K⟩) := by
  intro hits hdiv r q a' b'
  let childPair : Fin Bcap → Fin 4 → Fin (2 ^ K) × Fin (2 ^ K) := fun r q ↦
    let a' := 2 * (bBuf r).1.val + quadRow q
    let b' := 2 * (bBuf r).2.val + quadCol q
    (if ha : a' < 2 ^ K then ⟨a', ha⟩ else ⟨0, Nat.two_pow_pos K⟩,
     if hb : b' < 2 ^ K then ⟨b', hb⟩ else ⟨0, Nat.two_pow_pos K⟩)
  have haux : ∀ (xs : List (Fin Bcap)) (i : ℕ) (hi : i < 4 * xs.length),
      (xs.flatMap fun r ↦ (List.finRange 4).map (childPair r))[i]'(by
        have hl : (xs.flatMap fun r ↦ (List.finRange 4).map (childPair r)).length =
            4 * xs.length := by
          induction xs with
          | nil => simp
          | cons _ _ _ => simp [List.flatMap_cons]; omega
        omega) =
      childPair (xs[i / 4]'(by omega)) ⟨i % 4, Nat.mod_lt i (by norm_num)⟩ := by
    intro xs; induction xs with
    | nil => intro i hi; simp at hi
    | cons r rest ihr =>
      intro i hi
      simp only [List.flatMap_cons]
      by_cases h4 : i < 4
      · rw [List.getElem_append_left (by simp [h4])]
        simp [Nat.div_eq_of_lt h4, Nat.mod_eq_of_lt h4]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange]
        rw [ihr (i - 4) (by simp at hi; omega)]
        simp [show i / 4 = (i - 4) / 4 + 1 by omega, show (i - 4) % 4 = i % 4 by omega]
  exact haux hits idx (by rw [← length_alg3MkChildren P h bLen bBuf parSt]; exact hidx)

theorem alg3Span_le_blocks {K p h : ℕ} (hK : 2 ≤ K) (hp : 1 ≤ p) (hBp : 4 * p ≤ 2 ^ K)
    (hh : h ≤ K / 2) :
    2 * Nat.sqrt p * 2 ^ (K / 2 - h) ≤ 2 ^ (K - h) := by
  have hgM₀ := (alg3_params hK hp hBp).2.2.2.2.2.2.1
  calc 2 * Nat.sqrt p * 2 ^ (K / 2 - h)
      ≤ 2 ^ (K - K / 2) * 2 ^ (K / 2 - h) := Nat.mul_le_mul_right _ hgM₀
    _ = 2 ^ (K - h) := by rw [← pow_add, show K - K / 2 + (K / 2 - h) = K - h by omega]

theorem alg3Span_le_N {K p h : ℕ} (hK : 2 ≤ K) (hp : 1 ≤ p) (hBp : 4 * p ≤ 2 ^ K)
    (hh : h ≤ K / 2) :
    2 * Nat.sqrt p * 2 ^ (K / 2 - h) ≤ 2 ^ K :=
  (alg3Span_le_blocks hK hp hBp hh).trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le K h))

private theorem alg3Blocks_mul {K h : ℕ} (hh : h ≤ K / 2) :
    2 ^ (K - h) * 2 ^ h = 2 ^ K := by
  rw [← pow_add, Nat.sub_add_cancel (hh.trans (Nat.div_le_self K 2))]

/-- Explicit finite-state `AdaptiveQueryMachine` implementing Algorithm 3 (`\label{alg3}`,
`main.tex:374-400`) on padded dyadic lists of length `N = 2 ^ K`. -/
def alg3Machine {K k p S₀ Tmax : ℕ} {E : Type}
    [DecidableEq E] [Nonempty E]
    (hK : 2 ≤ K) (hp : 1 ≤ p) (hBp : 4 * p ≤ 2 ^ K)
    (Tlev : ℕ → ℕ) (hTlev : ∀ h, 1 ≤ h → h ≤ K / 2 → Tlev h ≤ Tmax)
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (hPTS : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).HasTimeSpace S₀ (Tlev h))
    (hPobl : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).IsOblivious) :
    let N := 2 ^ K
    let h₀ := K / 2
    let M₀ := 2 ^ (K - h₀)
    let Bcap := 4 * p
    let g := 2 * Nat.sqrt p
    let nG := (M₀ + g - 1) / g
    AdaptiveQueryMachine (Alg3State (nG * nG) h₀ Bcap N (2 ^ S₀) k Tmax E)
      (Fin N ⊕ Fin N) E (Fin N × Fin N × E) :=
  let prm := alg3_params hK hp hBp
  let N := 2 ^ K
  let h₀ := K / 2
  let M₀ := 2 ^ (K - h₀)
  let Bcap := 4 * p
  let g := 2 * Nat.sqrt p
  let nG := (M₀ + g - 1) / g
  let W := 2 ^ S₀
  let hN : 0 < N := prm.1
  let hB : 0 < Bcap := prm.2.1
  let hW : 0 < W := Nat.two_pow_pos S₀
  let hgB : g * g ≤ Bcap := prm.2.2.2.2.2.1
  let hgN : g ≤ N := prm.2.2.2.2.2.2.2.1
  let hnG2 : 0 < nG * nG := prm.2.2.2.2.2.2.2.2.2.2.1
  let span : ℕ → ℕ := fun h ↦ g * 2 ^ (h₀ - h)
  let hPW : ∀ h, 1 ≤ h → h ≤ h₀ → ∀ τ, (P h).width τ ≤ W :=
    fun h h1 h2 τ ↦ ((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).2 τ
  let hPT : ∀ h, 1 ≤ h → h ≤ h₀ → (P h).time ≤ Tlev h :=
    fun h h1 h2 ↦ ((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).1
  let startOf : (h : ℕ) → 1 ≤ h → h ≤ h₀ → Fin W := fun h h1 h2 ↦
    ((P h).start).castLE (hPW h h1 h2 0)
  let dummyIdx : Fin N ⊕ Fin N := Sum.inl ⟨0, hN⟩
  { init := alg3EnterGroup hB hN hW M₀ g hgN hgB startOf ⟨0, hnG2⟩ 0
    halted := fun st ↦ st.1
    nextQuery := fun ⟨_, grp, curH, _, _, _, _, bBuf, _, _, ph⟩ ↦
      let G₁ := grp.val / nG
      let G₂ := grp.val % nG
      let h := curH.val
      match ph with
      | Sum.inl r =>
        let s := G₁ * span 0 + (bBuf r).1.val
        if hs : s < N then Sum.inl ⟨s, hs⟩ else dummyIdx
      | Sum.inr (Sum.inl (r, _)) =>
        let s' := G₂ * span 0 + (bBuf r).2.val
        if hs' : s' < N then Sum.inr ⟨s', hs'⟩ else dummyIdx
      | Sum.inr (Sum.inr (τ, idx)) =>
        if hh1 : 1 ≤ h then
          have hh2 : h ≤ h₀ := Nat.le_of_lt_succ curH.isLt
          if hτ : τ.val < (P h).time then
            match (P h).obliviousQuery (hPobl h hh1 hh2) ⟨τ.val, hτ⟩ with
            | Sum.inl qi =>
              let blk := G₁ * span h + idx.val
              if hblk : blk < 2 ^ (K - h) then
                have hltN : blk * 2 ^ h + qi.val < N := by
                  have h1 : (blk + 1) * 2 ^ h ≤ 2 ^ (K - h) * 2 ^ h :=
                    Nat.mul_le_mul_right _ hblk
                  rw [alg3Blocks_mul hh2, add_mul, one_mul] at h1
                  have := qi.isLt; omega
                Sum.inl ⟨blk * 2 ^ h + qi.val, hltN⟩
              else dummyIdx
            | Sum.inr qj =>
              let blk := G₂ * span h + idx.val
              if hblk : blk < 2 ^ (K - h) then
                have hltN : blk * 2 ^ h + qj.val < N := by
                  have h1 : (blk + 1) * 2 ^ h ≤ 2 ^ (K - h) * 2 ^ h :=
                    Nat.mul_le_mul_right _ hblk
                  rw [alg3Blocks_mul hh2, add_mul, one_mul] at h1
                  have := qj.isLt; omega
                Sum.inr ⟨blk * 2 ^ h + qj.val, hltN⟩
              else dummyIdx
          else dummyIdx
        else dummyIdx
    transition := fun ⟨_, grp, curH, qLen, qPos, qBuf, bLen, bBuf, parSt, c, ph⟩ sym ↦
      let h := curH.val
      match ph with
      | Sum.inl r =>
        (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, parSt, c,
          Sum.inr (Sum.inl (r, sym)))
      | Sum.inr (Sum.inl (r, val)) =>
        let c' : Fin (k + 1) :=
          if val = sym then (if hc : c.val < k then ⟨c.val + 1, by omega⟩ else c) else c
        if c'.val = k then
          alg3Halt hnG2 hB hN hW c'
        else if hr : r.val + 1 < bLen.val then
          (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, parSt, c',
            Sum.inl ⟨r.val + 1, lt_of_lt_of_le hr (Nat.le_of_lt_succ bLen.isLt)⟩)
        else
          alg3Exit hnG2 hB hN hW M₀ g hgN hgB startOf grp curH qLen qPos qBuf c'
      | Sum.inr (Sum.inr (τ, idx)) =>
        if hh1 : 1 ≤ h then
          have hh2 : h ≤ h₀ := Nat.le_of_lt_succ curH.isLt
          if hτ : τ.val < (P h).time then
            let parSt' : Fin Bcap → Fin W := fun r ↦
              let hit : Bool :=
                match (P h).obliviousQuery (hPobl h hh1 hh2) ⟨τ.val, hτ⟩ with
                | Sum.inl _ => decide (r.val < bLen.val ∧ (bBuf r).1.val = idx.val)
                | Sum.inr _ => decide (r.val < bLen.val ∧ (bBuf r).2.val = idx.val)
              if hit then (P h).stepUniform W (hPW h hh1 hh2) ⟨τ.val, hτ⟩ (parSt r) sym
              else parSt r
            if hidx : idx.val + 1 < span h then
              have hidxN : idx.val + 1 < N :=
                lt_of_lt_of_le hidx (alg3Span_le_N hK hp hBp hh2)
              (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, parSt', c,
                Sum.inr (Sum.inr (τ, ⟨idx.val + 1, hidxN⟩)))
            else
              have hτmax : τ.val + 1 < Tmax + 1 := by
                have := (hPT h hh1 hh2).trans (hTlev h hh1 hh2); omega
              (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, parSt', c,
                Sum.inr (Sum.inr (⟨τ.val + 1, hτmax⟩, ⟨0, hN⟩)))
          else
            let ch := alg3MkChildren P h bLen bBuf parSt
            have hclen : ch.length < 4 * Bcap + 1 :=
              Nat.lt_succ_of_le (length_alg3MkChildren_le P h bLen bBuf parSt)
            if hpos : 0 < ch.length then
              let sz0 := min Bcap ch.length
              have hsz0 : sz0 < Bcap + 1 := Nat.lt_succ_of_le (min_le_left _ _)
              have hsz0_q : sz0 < 4 * Bcap + 1 :=
                Nat.lt_succ_of_le ((min_le_left _ _).trans (by omega))
              let qBufH := listToQueue (Bcap := Bcap) hN ch
              let qLen' := Function.update qLen curH ⟨ch.length, hclen⟩
              let qPos' := Function.update qPos curH ⟨sz0, hsz0_q⟩
              let qBuf' := Function.update qBuf curH qBufH
              let bBuf0 := sliceQueue hN qBufH 0 sz0
              alg3Enter hB hN hW startOf grp ⟨h - 1, by omega⟩ qLen' qPos' qBuf'
                ⟨sz0, hsz0⟩ bBuf0 c
            else
              alg3Exit hnG2 hB hN hW M₀ g hgN hgB startOf grp curH qLen qPos qBuf c
        else alg3Exit hnG2 hB hN hW M₀ g hgN hgB startOf grp curH qLen qPos qBuf c
    emitOn := fun ⟨_, grp, curH, _, _, _, _, bBuf, _, _, ph⟩ sym ↦
      match ph with
      | Sum.inr (Sum.inl (r, val)) =>
        if curH.val = 0 ∧ val = sym then
          let s := (grp.val / nG) * span 0 + (bBuf r).1.val
          let s' := (grp.val % nG) * span 0 + (bBuf r).2.val
          if hs : s < N ∧ s' < N then [(⟨s, hs.1⟩, ⟨s', hs.2⟩, val)] else []
        else []
      | _ => [] }

theorem card_alg3State (nG2 h₀ Bcap N W k Tmax : ℕ) (E : Type*) [Fintype E] :
    Fintype.card (Alg3State nG2 h₀ Bcap N W k Tmax E) =
      2 * nG2 * (h₀ + 1) * (4 * Bcap + 1) ^ (2 * (h₀ + 1)) *
        N ^ (8 * Bcap * (h₀ + 1)) * (Bcap + 1) * N ^ (2 * Bcap) *
        W ^ Bcap * (k + 1) * (Bcap + Bcap * Fintype.card E + (Tmax + 1) * N) := by
  dsimp only [Alg3State, Alg3Phase]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_sum]
  have hq2 : ((N * N) ^ (4 * Bcap)) ^ (h₀ + 1) = N ^ (8 * Bcap * (h₀ + 1)) := by
    rw [← sq, ← pow_mul, ← pow_mul]; congr 1; ring
  have hb2 : (N * N) ^ Bcap = N ^ (2 * Bcap) := by rw [← sq, ← pow_mul]
  rw [hq2, hb2, two_mul (h₀ + 1), pow_add (4 * Bcap + 1)]
  ring

/-- Local square validity predicate at group `grp` and height `h` in Algorithm 3. -/
@[expose] def alg3ValidPt (K p nG : ℕ) (grp : Fin (nG * nG)) (h : ℕ)
    (pt : Fin (2 ^ K) × Fin (2 ^ K)) : Prop :=
  let span := 2 * Nat.sqrt p * 2 ^ (K / 2 - h)
  pt.1.val < span ∧ pt.2.val < span ∧
  (grp.val / nG) * span + pt.1.val < 2 ^ (K - h) ∧
  (grp.val % nG) * span + pt.2.val < 2 ^ (K - h)

/-- Collisions inside local square `pt` of group `grp` at height `h`. -/
@[expose] def alg3PtColl {K : ℕ} {E : Type*} [DecidableEq E]
    (p nG : ℕ) (A B : Fin (2 ^ K) → E) (grp : Fin (nG * nG)) (h : ℕ)
    (pt : Fin (2 ^ K) × Fin (2 ^ K)) : Finset (Fin (2 ^ K) × Fin (2 ^ K) × E) :=
  let span := 2 * Nat.sqrt p * 2 ^ (K / 2 - h)
  squareCollisions A B (2 ^ h)
    (((grp.val / nG) * span + pt.1.val) * 2 ^ h)
    (((grp.val % nG) * span + pt.2.val) * 2 ^ h)

theorem alg3Pt_bounds {K p nG h : ℕ} {grp : Fin (nG * nG)} {pt : Fin (2 ^ K) × Fin (2 ^ K)}
    (hh : h ≤ K / 2) (hv : alg3ValidPt K p nG grp h pt) :
    let span := 2 * Nat.sqrt p * 2 ^ (K / 2 - h)
    ((grp.val / nG) * span + pt.1.val) * 2 ^ h + 2 ^ h ≤ 2 ^ K ∧
    ((grp.val % nG) * span + pt.2.val) * 2 ^ h + 2 ^ h ≤ 2 ^ K := by
  rcases hv with ⟨_, _, h1, h2⟩
  have b1 := Nat.mul_le_mul_right (2 ^ h) h1
  have b2 := Nat.mul_le_mul_right (2 ^ h) h2
  rw [alg3Blocks_mul hh, Nat.succ_mul] at b1 b2
  exact ⟨b1, b2⟩

theorem alg3Pt_disj {K : ℕ} {E : Type*} [DecidableEq E]
    (p nG : ℕ) (A B : Fin (2 ^ K) → E) (grp : Fin (nG * nG)) (h : ℕ)
    {p₁ p₂ : Fin (2 ^ K) × Fin (2 ^ K)} (hne : p₁ ≠ p₂) :
    Disjoint (alg3PtColl p nG A B grp h p₁) (alg3PtColl p nG A B grp h p₂) := by
  refine Finset.disjoint_left.mpr fun t h1 h2 ↦ hne ?_
  rcases (Finset.mem_filter.mp h1).2 with ⟨a1, a2, a3, a4⟩
  rcases (Finset.mem_filter.mp h2).2 with ⟨b1, b2, b3, b4⟩
  let sp := 2 * Nat.sqrt p * 2 ^ (K / 2 - h)
  set r₁ := (grp.val / nG) * sp + p₁.1.val
  set r₂ := (grp.val / nG) * sp + p₂.1.val
  set c₁ := (grp.val % nG) * sp + p₁.2.val
  set c₂ := (grp.val % nG) * sp + p₂.2.val
  have hr : r₁ = r₂ := by
    by_contra hrn
    change r₁ * 2 ^ h ≤ t.1.val at a1; change t.1.val < r₁ * 2 ^ h + 2 ^ h at a2
    change r₂ * 2 ^ h ≤ t.1.val at b1; change t.1.val < r₂ * 2 ^ h + 2 ^ h at b2
    rcases lt_or_gt_of_ne hrn with hlt | hlt
    · have hle := Nat.mul_le_mul_right (2 ^ h) hlt; rw [Nat.succ_mul] at hle; omega
    · have hle := Nat.mul_le_mul_right (2 ^ h) hlt; rw [Nat.succ_mul] at hle; omega
  have hc : c₁ = c₂ := by
    by_contra hcn
    change c₁ * 2 ^ h ≤ t.2.1.val at a3; change t.2.1.val < c₁ * 2 ^ h + 2 ^ h at a4
    change c₂ * 2 ^ h ≤ t.2.1.val at b3; change t.2.1.val < c₂ * 2 ^ h + 2 ^ h at b4
    rcases lt_or_gt_of_ne hcn with hlt | hlt
    · have hle := Nat.mul_le_mul_right (2 ^ h) hlt; rw [Nat.succ_mul] at hle; omega
    · have hle := Nat.mul_le_mul_right (2 ^ h) hlt; rw [Nat.succ_mul] at hle; omega
  exact Prod.ext (Fin.ext (by dsimp [r₁, r₂] at hr; omega))
    (Fin.ext (by dsimp [c₁, c₂] at hc; omega))

theorem alg3Child_pt {K : ℕ} {E : Type*} [DecidableEq E]
    {p nG h : ℕ} (hK : 2 ≤ K) (hp : 1 ≤ p) (hBp : 4 * p ≤ 2 ^ K)
    (A B : Fin (2 ^ K) → E) (grp : Fin (nG * nG)) (hh : h + 1 ≤ K / 2)
    {pt : Fin (2 ^ K) × Fin (2 ^ K)} (hv : alg3ValidPt K p nG grp (h + 1) pt) (q : Fin 4) :
    let a' := 2 * pt.1.val + quadRow q
    let b' := 2 * pt.2.val + quadCol q
    let sp1 := 2 * Nat.sqrt p * 2 ^ (K / 2 - (h + 1))
    ∃ (ha : a' < 2 ^ K) (hb : b' < 2 ^ K),
      alg3ValidPt K p nG grp h (⟨a', ha⟩, ⟨b', hb⟩) ∧
      alg3PtColl p nG A B grp h (⟨a', ha⟩, ⟨b', hb⟩) =
        squareCollisions A B (2 ^ h)
          (((grp.val / nG) * sp1 + pt.1.val) * 2 ^ (h + 1) + quadRow q * 2 ^ h)
          (((grp.val % nG) * sp1 + pt.2.val) * 2 ^ (h + 1) + quadCol q * 2 ^ h) := by
  rcases hv with ⟨h1, h2, h3, h4⟩
  intro a' b' sp1
  have hqr : quadRow q < 2 := Nat.div_lt_of_lt_mul q.isLt
  have hqc : quadCol q < 2 := Nat.mod_lt q.val (by norm_num)
  let sp0 := 2 * Nat.sqrt p * 2 ^ (K / 2 - h)
  have hsp : sp0 = 2 * sp1 := by
    dsimp [sp0, sp1]; rw [show K / 2 - h = (K / 2 - (h + 1)) + 1 by omega, pow_succ']; ring
  have hbl : 2 ^ (K - h) = 2 * 2 ^ (K - (h + 1)) := by
    rw [show K - h = (K - (h + 1)) + 1 by omega, pow_succ']
  have ha_sp : a' < sp0 := by dsimp [a']; omega
  have hb_sp : b' < sp0 := by dsimp [b']; omega
  have ha : a' < 2 ^ K := lt_of_lt_of_le ha_sp (alg3Span_le_N hK hp hBp (Nat.le_of_succ_le hh))
  have hb : b' < 2 ^ K := lt_of_lt_of_le hb_sp (alg3Span_le_N hK hp hBp (Nat.le_of_succ_le hh))
  have hrow : (grp.val / nG) * sp0 + a' = 2 * ((grp.val / nG) * sp1 + pt.1.val) + quadRow q := by
    dsimp [a']; rw [hsp]; ring
  have hcol : (grp.val % nG) * sp0 + b' = 2 * ((grp.val % nG) * sp1 + pt.2.val) + quadCol q := by
    dsimp [b']; rw [hsp]; ring
  change (grp.val / nG) * sp1 + pt.1.val < 2 ^ (K - (h + 1)) at h3
  change (grp.val % nG) * sp1 + pt.2.val < 2 ^ (K - (h + 1)) at h4
  refine ⟨ha, hb, ⟨ha_sp, hb_sp, by rw [hrow, hbl]; omega, by rw [hcol, hbl]; omega⟩, ?_⟩
  dsimp only [alg3PtColl]
  congr 1 <;> [change ((grp.val / nG) * sp0 + a') * 2 ^ h = _;
    change ((grp.val % nG) * sp0 + b') * 2 ^ h = _] <;>
    [rw [hrow, pow_succ']; rw [hcol, pow_succ']] <;> ring

/-- **Simultaneous Oblivious `LD` Batch Sweep (`main.tex:391-394`).**
Running `alg3Machine` from `alg3Enter` at height `1 ≤ curH ≤ K / 2` for
`(P curH).time * (2 * √p * 2^(K/2 - curH))` steps emits `[]` and advances all `bLen` active
branching-program states in parallel so `outputUniform` equals `decide (alg3PtColl ...).Nonempty`
on every slot `r < bLen`. -/
theorem alg3_run_parLD {K k p S₀ Tmax : ℕ} {E : Type}
    [DecidableEq E] [Nonempty E]
    (hK : 2 ≤ K) (hp : 1 ≤ p) (hBp : 4 * p ≤ 2 ^ K)
    (Tlev : ℕ → ℕ) (hTlev : ∀ h, 1 ≤ h → h ≤ K / 2 → Tlev h ≤ Tmax)
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (hPTS : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).HasTimeSpace S₀ (Tlev h))
    (hPobl : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).IsOblivious)
    (A B : Fin (2 ^ K) → E)
    (hP_ok : ∀ (h s s' : ℕ) (hs : s + 2 ^ h ≤ 2 ^ K) (hs' : s' + 2 ^ h ≤ 2 ^ K),
      1 ≤ h → h ≤ K / 2 →
      (P h).eval (subSliceInput (Sum.elim A B) (2 ^ h) s s' hs hs') =
        listDistinctness (subSliceInput (Sum.elim A B) (2 ^ h) s s' hs hs')) :
    let N := 2 ^ K
    let h₀ := K / 2
    let M₀ := 2 ^ (K - h₀)
    let Bcap := 4 * p
    let g := 2 * Nat.sqrt p
    let nG := (M₀ + g - 1) / g
    let W := 2 ^ S₀
    let hN : 0 < N := Nat.two_pow_pos K
    let hB : 0 < Bcap := (alg3_params hK hp hBp).2.1
    let hW : 0 < W := Nat.two_pow_pos S₀
    let span : ℕ → ℕ := fun h ↦ g * 2 ^ (h₀ - h)
    let hPW : ∀ h, 1 ≤ h → h ≤ h₀ → ∀ τ, (P h).width τ ≤ W :=
      fun h h1 h2 τ ↦ ((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).2 τ
    let hPT : ∀ h, 1 ≤ h → h ≤ h₀ → (P h).time ≤ Tlev h :=
      fun h h1 h2 ↦ ((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).1
    let startOf : (h : ℕ) → 1 ≤ h → h ≤ h₀ → Fin W := fun h h1 h2 ↦
      ((P h).start).castLE (hPW h h1 h2 0)
    let M := alg3Machine (k := k) hK hp hBp Tlev hTlev P hPTS hPobl
    ∀ (grp : Fin (nG * nG)) (curH : Fin (h₀ + 1)) (hh1 : 1 ≤ curH.val)
      (qLen qPos : Fin (h₀ + 1) → Fin (4 * Bcap + 1))
      (qBuf : Fin (h₀ + 1) → Fin (4 * Bcap) → Fin N × Fin N)
      (bLen : Fin (Bcap + 1)) (bBuf : Fin Bcap → Fin N × Fin N) (c : Fin (k + 1))
      (_hvalid : ∀ r : Fin Bcap, r.val < bLen.val → alg3ValidPt K p nG grp curH.val (bBuf r)),
      let h := curH.val
      have hh2 : h ≤ h₀ := Nat.le_of_lt_succ curH.isLt
      have hPmax : (P h).time ≤ Tmax := (hPT h hh1 hh2).trans (hTlev h hh1 hh2)
      ∃ parEnd : Fin Bcap → Fin W,
        M.runSteps (Sum.elim A B) ((P h).time * span h)
          (alg3Enter hB hN hW startOf grp curH qLen qPos qBuf bLen bBuf c) =
        ((false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, parEnd, c,
          Sum.inr (Sum.inr (⟨(P h).time, Nat.lt_succ_of_le hPmax⟩, ⟨0, hN⟩))), []) ∧
        ∀ r : Fin Bcap, r.val < bLen.val →
          (P h).outputUniform W false (parEnd r) =
            decide (alg3PtColl p nG A B grp h (bBuf r)).Nonempty := by
  intro N h₀ M₀ Bcap g nG W hN hB hW span hPW hPT startOf M
  let x := Sum.elim A B
  have hg_pos : 2 ≤ g := (alg3_params hK hp hBp).2.2.2.2.1
  have hspan_pos : ∀ h, 1 ≤ span h := fun h ↦ Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hspan_le_N : ∀ h ≤ h₀, span h ≤ N := fun h hh ↦ alg3Span_le_N hK hp hBp hh
  let validPt := alg3ValidPt K p nG
  let ptColl := alg3PtColl p nG A B
  have hpt_bounds : ∀ grp {h} (hh : h ≤ h₀) {pt}, validPt grp h pt →
      ((grp.val / nG) * span h + pt.1.val) * 2 ^ h + 2 ^ h ≤ N ∧
      ((grp.val % nG) * span h + pt.2.val) * 2 ^ h + 2 ^ h ≤ N :=
    fun _ _ hh _ hv ↦ alg3Pt_bounds hh hv
  let σ := Alg3State (nG * nG) h₀ Bcap N W k Tmax E
  intro grp curH hh1 qLen qPos qBuf bLen bBuf c hvalid h hh2 hPmax
  let subOf : (r : Fin Bcap) → r.val < bLen.val → Fin (2 ^ h) ⊕ Fin (2 ^ h) → E :=
    fun r hr ↦
      let hb := hpt_bounds grp hh2 (hvalid r hr)
      subSliceInput x (2 ^ h) _ _ hb.1 hb.2
  -- One oblivious time step `τ : Fin (P h).time` sweeps `idx = 0, ..., span h - 1`!
  have hone_step : ∀ (τ : Fin (P h).time) (parSt : Fin Bcap → Fin W),
      (∀ (r : Fin Bcap) (hr : r.val < bLen.val),
        parSt r = ((P h).stateAt (subOf r hr) τ.castSucc).castLE (hPW h hh1 hh2 _)) →
      ∃ parSt' : Fin Bcap → Fin W,
        M.runSteps x (span h)
          (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, parSt, c,
            Sum.inr (Sum.inr (⟨τ.val, by omega⟩, ⟨0, hN⟩))) =
        ((false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, parSt', c,
          Sum.inr (Sum.inr (⟨τ.val + 1, by omega⟩, ⟨0, hN⟩))), []) ∧
        ∀ (r : Fin Bcap) (hr : r.val < bLen.val),
          parSt' r = ((P h).stateAt (subOf r hr) τ.succ).castLE (hPW h hh1 hh2 _) := by
    intro τ parSt hpar
    have hsweep : ∀ (rem : ℕ) (hrem : rem < span h) (ps : Fin Bcap → Fin W),
        let idx0 := span h - 1 - rem
        (∀ (r : Fin Bcap) (hr : r.val < bLen.val),
          let coord_r := match (P h).obliviousQuery (hPobl h hh1 hh2) τ with
            | Sum.inl _ => (bBuf r).1.val
            | Sum.inr _ => (bBuf r).2.val
          ps r = if coord_r < idx0 then
              ((P h).stateAt (subOf r hr) τ.succ).castLE (hPW h hh1 hh2 _)
            else ((P h).stateAt (subOf r hr) τ.castSucc).castLE (hPW h hh1 hh2 _)) →
        ∃ ps' : Fin Bcap → Fin W,
          M.runSteps x (rem + 1)
            (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, ps, c,
              Sum.inr (Sum.inr (⟨τ.val, by omega⟩,
                ⟨idx0, lt_of_lt_of_le (by omega) (hspan_le_N h hh2)⟩))) =
          ((false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, ps', c,
            Sum.inr (Sum.inr (⟨τ.val + 1, by omega⟩, ⟨0, hN⟩))), []) ∧
          ∀ (r : Fin Bcap) (hr : r.val < bLen.val),
            ps' r = ((P h).stateAt (subOf r hr) τ.succ).castLE (hPW h hh1 hh2 _) := by
      intro rem
      induction rem with
      | zero =>
        intro hrem ps idx0 hps
        have hτlt : τ.val < (P h).time := τ.isLt
        have hnidx : ¬(idx0 + 1 < span h) := by dsimp [idx0]; omega
        rw [zero_add, AdaptiveQueryMachine.runSteps_succ, AdaptiveQueryMachine.runSteps_zero]
        set st0 : σ := (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, ps, c,
          Sum.inr (Sum.inr (⟨τ.val, by omega⟩,
            ⟨idx0, lt_of_lt_of_le (by omega) (hspan_le_N h hh2)⟩)))
        have hem : M.stepEmit x st0 = [] := rfl
        let sym := x (M.nextQuery st0)
        let ps' : Fin Bcap → Fin W := fun r ↦
          let hit : Bool :=
            match (P h).obliviousQuery (hPobl h hh1 hh2) τ with
            | Sum.inl _ => decide (r.val < bLen.val ∧ (bBuf r).1.val = idx0)
            | Sum.inr _ => decide (r.val < bLen.val ∧ (bBuf r).2.val = idx0)
          if hit then (P h).stepUniform W (hPW h hh1 hh2) τ (ps r) sym else ps r
        refine ⟨ps', ?_, fun r hr ↦ ?_⟩
        · rw [hem, List.nil_append]
          change (M.transition st0 sym, []) = _
          dsimp only [M, alg3Machine, st0]
          dsimp only [h, span, g, h₀] at hτlt hnidx
          simp only [hh1, ↓reduceDIte, hτlt, hnidx]
          rfl
        · have hv := hvalid r hr
          have hpsr := hps r hr
          have hidx0_def : idx0 = span h - 1 := Nat.sub_zero _
          dsimp only [ps']
          cases hq : (P h).obliviousQuery (hPobl h hh1 hh2) τ with
          | inl qi =>
            simp only [hq] at hpsr ⊢
            by_cases heq : (bBuf r).1.val = idx0
            · have hnl : ¬((bBuf r).1.val < idx0) := by omega
              rw [ite_eq_right hnl] at hpsr
              have hblk : (grp.val / nG) * span curH.val + idx0 < 2 ^ (K - curH.val) :=
                heq ▸ hv.2.2.1
              have hsym : sym = subOf r hr ((P h).obliviousQuery (hPobl h hh1 hh2) τ) := by
                rw [hq]
                have hnq : M.nextQuery st0 =
                    Sum.inl ⟨((grp.val / nG) * span curH.val + (bBuf r).1.val) * 2 ^ curH.val +
                      qi.val,
                      lt_of_lt_of_le (Nat.add_lt_add_left qi.isLt _)
                        (hpt_bounds grp hh2 hv).1⟩ := by
                  dsimp only [M, alg3Machine, st0]
                  have hτ' : τ.val < (P curH.val).time := hτlt
                  rw [dite_eq_left hh1, dite_eq_left hτ']
                  have hq' : (P curH.val).obliviousQuery (hPobl curH.val hh1 hh2)
                      ⟨τ.val, hτ'⟩ = Sum.inl qi := hq
                  dsimp only [span, g, h₀] at hblk
                  rw [hq']; dsimp only; rw [dite_eq_left hblk]
                  congr 1; exact Fin.ext (by simp [span, g, h₀, nG, M₀, heq])
                change x (M.nextQuery st0) = subOf r hr (Sum.inl qi)
                rw [hnq]; rfl
              simp only [hr, heq, and_self, decide_true, ↓reduceIte, hpsr, hsym,
                TerminalBranchingProgram.stepUniform_obliviousQuery]
            · have hlt : (bBuf r).1.val < idx0 :=
                lt_of_le_of_ne (Nat.le_pred_of_lt hv.1) (hidx0_def ▸ heq)
              simp [hr, heq, hpsr, hlt]
          | inr qj =>
            simp only [hq] at hpsr ⊢
            by_cases heq : (bBuf r).2.val = idx0
            · have hnl : ¬((bBuf r).2.val < idx0) := by omega
              rw [ite_eq_right hnl] at hpsr
              have hblk : (grp.val % nG) * span curH.val + idx0 < 2 ^ (K - curH.val) :=
                heq ▸ hv.2.2.2
              have hsym : sym = subOf r hr ((P h).obliviousQuery (hPobl h hh1 hh2) τ) := by
                rw [hq]
                have hnq : M.nextQuery st0 =
                    Sum.inr ⟨((grp.val % nG) * span curH.val + (bBuf r).2.val) * 2 ^ curH.val +
                      qj.val,
                      lt_of_lt_of_le (Nat.add_lt_add_left qj.isLt _)
                        (hpt_bounds grp hh2 hv).2⟩ := by
                  dsimp only [M, alg3Machine, st0]
                  have hτ' : τ.val < (P curH.val).time := hτlt
                  rw [dite_eq_left hh1, dite_eq_left hτ']
                  have hq' : (P curH.val).obliviousQuery (hPobl curH.val hh1 hh2)
                      ⟨τ.val, hτ'⟩ = Sum.inr qj := hq
                  dsimp only [span, g, h₀] at hblk
                  rw [hq']; dsimp only; rw [dite_eq_left hblk]
                  congr 1; exact Fin.ext (by simp [span, g, h₀, nG, M₀, heq])
                change x (M.nextQuery st0) = subOf r hr (Sum.inr qj)
                rw [hnq]; rfl
              simp only [hr, heq, and_self, decide_true, ↓reduceIte, hpsr, hsym,
                TerminalBranchingProgram.stepUniform_obliviousQuery]
            · have hlt : (bBuf r).2.val < idx0 :=
                lt_of_le_of_ne (Nat.le_pred_of_lt hv.2.1) (hidx0_def ▸ heq)
              simp [hr, heq, hpsr, hlt]
      | succ rem ih =>
        intro hrem ps idx0 hps
        have hidx_lt : idx0 + 1 < span h := by dsimp [idx0]; omega
        have hidx_eq : idx0 + 1 = span h - 1 - rem := by dsimp [idx0]; omega
        have hτlt : τ.val < (P h).time := τ.isLt
        set st0 : σ := (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, ps, c,
          Sum.inr (Sum.inr (⟨τ.val, by omega⟩,
            ⟨idx0, lt_of_lt_of_le (by omega) (hspan_le_N h hh2)⟩)))
        let sym := x (M.nextQuery st0)
        let ps1 : Fin Bcap → Fin W := fun r ↦
          let hit : Bool :=
            match (P h).obliviousQuery (hPobl h hh1 hh2) τ with
            | Sum.inl _ => decide (r.val < bLen.val ∧ (bBuf r).1.val = idx0)
            | Sum.inr _ => decide (r.val < bLen.val ∧ (bBuf r).2.val = idx0)
          if hit then (P h).stepUniform W (hPW h hh1 hh2) τ (ps r) sym else ps r
        have hps1 : ∀ (r : Fin Bcap) (hr : r.val < bLen.val),
            let coord_r := match (P h).obliviousQuery (hPobl h hh1 hh2) τ with
              | Sum.inl _ => (bBuf r).1.val
              | Sum.inr _ => (bBuf r).2.val
            ps1 r = if coord_r < span h - 1 - rem then
                ((P h).stateAt (subOf r hr) τ.succ).castLE (hPW h hh1 hh2 _)
              else ((P h).stateAt (subOf r hr) τ.castSucc).castLE (hPW h hh1 hh2 _) := by
          intro r hr
          rw [← hidx_eq]
          have hv := hvalid r hr
          have hpsr := hps r hr
          dsimp only [ps1]
          cases hq : (P h).obliviousQuery (hPobl h hh1 hh2) τ with
          | inl qi =>
            simp only [hq] at hpsr ⊢
            by_cases heq : (bBuf r).1.val = idx0
            · have hnl : ¬((bBuf r).1.val < idx0) := by omega
              rw [ite_eq_right hnl] at hpsr
              have hblk : (grp.val / nG) * span curH.val + idx0 < 2 ^ (K - curH.val) :=
                heq ▸ hv.2.2.1
              have hsym : sym = subOf r hr ((P h).obliviousQuery (hPobl h hh1 hh2) τ) := by
                rw [hq]
                have hnq : M.nextQuery st0 =
                    Sum.inl ⟨((grp.val / nG) * span curH.val + (bBuf r).1.val) * 2 ^ curH.val +
                      qi.val,
                      lt_of_lt_of_le (Nat.add_lt_add_left qi.isLt _)
                        (hpt_bounds grp hh2 hv).1⟩ := by
                  dsimp only [M, alg3Machine, st0]
                  have hτ' : τ.val < (P curH.val).time := hτlt
                  rw [dite_eq_left hh1, dite_eq_left hτ']
                  have hq' : (P curH.val).obliviousQuery (hPobl curH.val hh1 hh2)
                      ⟨τ.val, hτ'⟩ = Sum.inl qi := hq
                  dsimp only [span, g, h₀] at hblk
                  rw [hq']; dsimp only; rw [dite_eq_left hblk]
                  congr 1; exact Fin.ext (by simp [span, g, h₀, nG, M₀, heq])
                change x (M.nextQuery st0) = subOf r hr (Sum.inl qi)
                rw [hnq]; rfl
              simp only [hr, heq, and_self, decide_true, ↓reduceIte, hpsr, hsym,
                TerminalBranchingProgram.stepUniform_obliviousQuery,
                show idx0 < idx0 + 1 by omega]
            · have hiff : (bBuf r).1.val < idx0 + 1 ↔ (bBuf r).1.val < idx0 := by omega
              simp [hr, heq, hpsr, hiff]
          | inr qj =>
            simp only [hq] at hpsr ⊢
            by_cases heq : (bBuf r).2.val = idx0
            · have hnl : ¬((bBuf r).2.val < idx0) := by omega
              rw [ite_eq_right hnl] at hpsr
              have hblk : (grp.val % nG) * span curH.val + idx0 < 2 ^ (K - curH.val) :=
                heq ▸ hv.2.2.2
              have hsym : sym = subOf r hr ((P h).obliviousQuery (hPobl h hh1 hh2) τ) := by
                rw [hq]
                have hnq : M.nextQuery st0 =
                    Sum.inr ⟨((grp.val % nG) * span curH.val + (bBuf r).2.val) * 2 ^ curH.val +
                      qj.val,
                      lt_of_lt_of_le (Nat.add_lt_add_left qj.isLt _)
                        (hpt_bounds grp hh2 hv).2⟩ := by
                  dsimp only [M, alg3Machine, st0]
                  have hτ' : τ.val < (P curH.val).time := hτlt
                  rw [dite_eq_left hh1, dite_eq_left hτ']
                  have hq' : (P curH.val).obliviousQuery (hPobl curH.val hh1 hh2)
                      ⟨τ.val, hτ'⟩ = Sum.inr qj := hq
                  dsimp only [span, g, h₀] at hblk
                  rw [hq']; dsimp only; rw [dite_eq_left hblk]
                  congr 1; exact Fin.ext (by simp [span, g, h₀, nG, M₀, heq])
                change x (M.nextQuery st0) = subOf r hr (Sum.inr qj)
                rw [hnq]; rfl
              simp only [hr, heq, and_self, decide_true, ↓reduceIte, hpsr, hsym,
                TerminalBranchingProgram.stepUniform_obliviousQuery,
                show idx0 < idx0 + 1 by omega]
            · have hiff : (bBuf r).2.val < idx0 + 1 ↔ (bBuf r).2.val < idx0 := by omega
              simp [hr, heq, hpsr, hiff]
        obtain ⟨ps', hrun', hps'⟩ := ih (Nat.lt_of_succ_lt hrem) ps1 hps1
        refine ⟨ps', ?_, hps'⟩
        have hem : M.stepEmit x st0 = [] := rfl
        have hst : M.stepState x st0 =
            (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, ps1, c,
              Sum.inr (Sum.inr (⟨τ.val, by omega⟩,
                ⟨span h - 1 - rem, lt_of_lt_of_le (by omega) (hspan_le_N h hh2)⟩))) := by
          change M.transition st0 sym = _
          dsimp only [M, alg3Machine, st0]
          have hτ' : τ.val < (P curH.val).time := hτlt
          have hidx' : idx0 + 1 < span curH.val := hidx_lt
          rw [dite_eq_left hh1, dite_eq_left hτ', dite_eq_left hidx']
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
            (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
              (congrArg (fun z ↦ Sum.inr (Sum.inr z))
                (Prod.ext rfl (Fin.ext hidx_eq))))))))))))
        change M.runSteps x ((rem + 1) + 1) st0 = _
        rw [AdaptiveQueryMachine.runSteps_succ, hem, List.nil_append, hst, hrun']
    have hsp1 : span h - 1 < span h := by have := hspan_pos h; omega
    obtain ⟨ps', hrun', hps'⟩ := hsweep (span h - 1) hsp1 parSt fun r hr ↦ by
      simp [hpar r hr]
    refine ⟨ps', ?_, hps'⟩
    have hlen : span h - 1 + 1 = span h := by have := hspan_pos h; omega
    have h0 : span h - 1 - (span h - 1) = 0 := Nat.sub_self _
    simpa [hlen, h0] using hrun'
  -- Chain `hone_step` across `τ = 0, ..., (P h).time - 1`!
  have hall_steps : ∀ (t : ℕ) (ht : t ≤ (P h).time),
      ∃ ps : Fin Bcap → Fin W,
        M.runSteps x (t * span h)
          (alg3Enter hB hN hW startOf grp curH qLen qPos qBuf bLen bBuf c) =
        ((false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, ps, c,
          Sum.inr (Sum.inr (⟨t, by omega⟩, ⟨0, hN⟩))), []) ∧
        ∀ (r : Fin Bcap) (hr : r.val < bLen.val),
          ps r = ((P h).stateAt (subOf r hr) ⟨t, Nat.lt_succ_of_le ht⟩).castLE
            (hPW h hh1 hh2 _) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hne0 : curH.val ≠ 0 := by omega
      refine ⟨fun _ ↦ startOf h hh1 hh2, ?_, fun r hr ↦ ?_⟩
      · simp [alg3Enter, hne0]; rfl
      · change startOf h hh1 hh2 = ((P h).stateAt (subOf r hr) 0).castLE (hPW h hh1 hh2 0)
        rw [TerminalBranchingProgram.stateAt_zero]
    | succ t ih =>
      intro ht
      obtain ⟨ps, hrun, hps⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨ps', hrun', hps'⟩ := hone_step ⟨t, ht⟩ ps hps
      refine ⟨ps', ?_, hps'⟩
      rw [add_one_mul t (span h), AdaptiveQueryMachine.runSteps_add, hrun]
      dsimp only [List.nil_append]
      exact hrun'
  obtain ⟨parEnd, hrunE, hparE⟩ := hall_steps (P h).time le_rfl
  refine ⟨parEnd, hrunE, fun r hr ↦ ?_⟩
  rw [hparE r hr]
  change (P h).outputUniform W false
    (((P h).stateAt (subOf r hr) (Fin.last (P h).time)).castLE (hPW h hh1 hh2 _)) = _
  rw [(P h).outputUniform_stateAt W (hPW h hh1 hh2) false (subOf r hr),
    hP_ok h _ _ _ _ hh1 hh2]
  by_cases hne : (ptColl grp h (bBuf r)).Nonempty
  · rw [decide_eq_true hne]
    exact (listDistinctness_subSlice_eq_true_iff A B _ _).mpr hne
  · rw [decide_eq_false hne]
    exact Bool.eq_false_iff.mpr fun ht ↦
      hne ((listDistinctness_subSlice_eq_true_iff A B _ _).mp ht)

theorem alg3Machine_init {K k p S₀ Tmax : ℕ} {E : Type} [DecidableEq E] [Nonempty E]
    (hK : 2 ≤ K) (hp : 1 ≤ p) (hBp : 4 * p ≤ 2 ^ K)
    (Tlev : ℕ → ℕ) (hTlev : ∀ h, 1 ≤ h → h ≤ K / 2 → Tlev h ≤ Tmax)
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (hPTS : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).HasTimeSpace S₀ (Tlev h))
    (hPobl : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).IsOblivious) :
    let prm := alg3_params hK hp hBp
    let startOf : (h : ℕ) → 1 ≤ h → h ≤ K / 2 → Fin (2 ^ S₀) := fun h h1 h2 ↦
      ((P h).start).castLE (((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).2 0)
    (alg3Machine (k := k) hK hp hBp Tlev hTlev P hPTS hPobl).init =
      alg3EnterGroup prm.2.1 prm.1 (Nat.two_pow_pos S₀) (2 ^ (K - K / 2)) (2 * Nat.sqrt p)
        prm.2.2.2.2.2.2.2.1 prm.2.2.2.2.2.1 startOf ⟨0, prm.2.2.2.2.2.2.2.2.2.2.1⟩ 0 := by
  rfl

theorem alg3Machine_halted_halt {K k p S₀ Tmax : ℕ} {E : Type} [DecidableEq E] [Nonempty E]
    (hK : 2 ≤ K) (hp : 1 ≤ p) (hBp : 4 * p ≤ 2 ^ K)
    (Tlev : ℕ → ℕ) (hTlev : ∀ h, 1 ≤ h → h ≤ K / 2 → Tlev h ≤ Tmax)
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (hPTS : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).HasTimeSpace S₀ (Tlev h))
    (hPobl : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).IsOblivious) (c : Fin (k + 1)) :
    let prm := alg3_params hK hp hBp
    (alg3Machine (k := k) hK hp hBp Tlev hTlev P hPTS hPobl).halted
      (alg3Halt prm.2.2.2.2.2.2.2.2.2.2.1 prm.2.1 prm.1 (Nat.two_pow_pos S₀) c) = true := by
  rfl

theorem alg3Machine_leaf_step2_eq {K k p S₀ Tmax : ℕ} {E : Type} [DecidableEq E] [Nonempty E]
    (hK : 2 ≤ K) (hp : 1 ≤ p) (hBp : 4 * p ≤ 2 ^ K)
    (Tlev : ℕ → ℕ) (hTlev : ∀ h, 1 ≤ h → h ≤ K / 2 → Tlev h ≤ Tmax)
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (hPTS : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).HasTimeSpace S₀ (Tlev h))
    (hPobl : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).IsOblivious)
    (A B : Fin (2 ^ K) → E) :
    let prm := alg3_params hK hp hBp
    let nG := (2 ^ (K - K / 2) + 2 * Nat.sqrt p - 1) / (2 * Nat.sqrt p)
    let startOf : (h : ℕ) → 1 ≤ h → h ≤ K / 2 → Fin (2 ^ S₀) := fun h h1 h2 ↦
      ((P h).start).castLE (((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).2 0)
    let M := alg3Machine (k := k) hK hp hBp Tlev hTlev P hPTS hPobl
    let curH : Fin (K / 2 + 1) := ⟨0, Nat.zero_lt_succ (K / 2)⟩
    ∀ (grp : Fin (nG * nG)) (qLen qPos : Fin (K / 2 + 1) → Fin (4 * (4 * p) + 1))
      (qBuf : Fin (K / 2 + 1) → Fin (4 * (4 * p)) → Fin (2 ^ K) × Fin (2 ^ K))
      (bLen : Fin (4 * p + 1)) (bBuf : Fin (4 * p) → Fin (2 ^ K) × Fin (2 ^ K))
      {u cval : ℕ} (huB : u < 4 * p) (hck : cval < k)
      (hs : (grp.val / nG) * (2 * Nat.sqrt p * 2 ^ (K / 2 - 0)) + (bBuf ⟨u, huB⟩).1.val < 2 ^ K)
      (hs' : (grp.val % nG) * (2 * Nat.sqrt p * 2 ^ (K / 2 - 0)) + (bBuf ⟨u, huB⟩).2.val < 2 ^ K),
      A ⟨_, hs⟩ = B ⟨_, hs'⟩ →
      M.runSteps (Sum.elim A B) 2
        (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, (fun _ ↦ ⟨0, Nat.two_pow_pos S₀⟩),
          ⟨cval, lt_trans hck (Nat.lt_succ_self k)⟩, Sum.inl ⟨u, huB⟩) =
      ((if cval + 1 = k then
          alg3Halt prm.2.2.2.2.2.2.2.2.2.2.1 prm.2.1 prm.1 (Nat.two_pow_pos S₀)
            ⟨k, Nat.lt_succ_self k⟩
        else if hu1 : u + 1 < bLen.val then
          (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, (fun _ ↦ ⟨0, Nat.two_pow_pos S₀⟩),
            ⟨cval + 1, Nat.lt_succ_of_le hck⟩,
            Sum.inl ⟨u + 1, lt_of_lt_of_le hu1 (Nat.le_of_lt_succ bLen.isLt)⟩)
        else
          alg3Exit prm.2.2.2.2.2.2.2.2.2.2.1 prm.2.1 prm.1 (Nat.two_pow_pos S₀) (2 ^ (K - K / 2))
            (2 * Nat.sqrt p) prm.2.2.2.2.2.2.2.1 prm.2.2.2.2.2.1 startOf grp curH qLen qPos qBuf
            ⟨cval + 1, Nat.lt_succ_of_le hck⟩),
       [(⟨_, hs⟩, ⟨_, hs'⟩, A ⟨_, hs⟩)]) := by
  intro prm nG startOf M curH grp qLen qPos qBuf bLen bBuf u cval huB hck hs hs' heq
  rw [AdaptiveQueryMachine.runSteps_succ, AdaptiveQueryMachine.runSteps_succ,
    AdaptiveQueryMachine.runSteps_zero]
  set st_u : Alg3State (nG * nG) (K / 2) (4 * p) (2 ^ K) (2 ^ S₀) k Tmax E :=
    (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, (fun _ ↦ ⟨0, Nat.two_pow_pos S₀⟩),
      ⟨cval, lt_trans hck (Nat.lt_succ_self k)⟩, Sum.inl ⟨u, huB⟩)
  let x := Sum.elim A B
  change (let s1 := M.transition st_u (x (M.nextQuery st_u))
    (M.transition s1 (x (M.nextQuery s1)),
     M.emitOn st_u (x (M.nextQuery st_u)) ++ (M.emitOn s1 (x (M.nextQuery s1)) ++ []))) = _
  dsimp only [M, alg3Machine, st_u, curH, x, nG] at hs hs' heq ⊢
  simp only [hs, ↓reduceDIte, Sum.elim_inl, hs', Sum.elim_inr, heq, ↓reduceIte, hck,
    List.nil_append, List.append_nil, Prod.mk.injEq, and_true]
  by_cases hk1 : cval + 1 = k
  · rw [ite_eq_left hk1, ite_eq_left hk1,
      show (⟨cval + 1, Nat.lt_succ_of_le hck⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ from
        Fin.ext hk1]
  · rw [ite_eq_right hk1, ite_eq_right hk1]

theorem alg3Machine_leaf_step2_ne {K k p S₀ Tmax : ℕ} {E : Type} [DecidableEq E] [Nonempty E]
    (hK : 2 ≤ K) (hp : 1 ≤ p) (hBp : 4 * p ≤ 2 ^ K)
    (Tlev : ℕ → ℕ) (hTlev : ∀ h, 1 ≤ h → h ≤ K / 2 → Tlev h ≤ Tmax)
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (hPTS : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).HasTimeSpace S₀ (Tlev h))
    (hPobl : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).IsOblivious)
    (A B : Fin (2 ^ K) → E) :
    let prm := alg3_params hK hp hBp
    let nG := (2 ^ (K - K / 2) + 2 * Nat.sqrt p - 1) / (2 * Nat.sqrt p)
    let startOf : (h : ℕ) → 1 ≤ h → h ≤ K / 2 → Fin (2 ^ S₀) := fun h h1 h2 ↦
      ((P h).start).castLE (((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).2 0)
    let M := alg3Machine (k := k) hK hp hBp Tlev hTlev P hPTS hPobl
    let curH : Fin (K / 2 + 1) := ⟨0, Nat.zero_lt_succ (K / 2)⟩
    ∀ (grp : Fin (nG * nG)) (qLen qPos : Fin (K / 2 + 1) → Fin (4 * (4 * p) + 1))
      (qBuf : Fin (K / 2 + 1) → Fin (4 * (4 * p)) → Fin (2 ^ K) × Fin (2 ^ K))
      (bLen : Fin (4 * p + 1)) (bBuf : Fin (4 * p) → Fin (2 ^ K) × Fin (2 ^ K))
      {u cval : ℕ} (huB : u < 4 * p) (hck : cval < k)
      (hs : (grp.val / nG) * (2 * Nat.sqrt p * 2 ^ (K / 2 - 0)) + (bBuf ⟨u, huB⟩).1.val < 2 ^ K)
      (hs' : (grp.val % nG) * (2 * Nat.sqrt p * 2 ^ (K / 2 - 0)) + (bBuf ⟨u, huB⟩).2.val < 2 ^ K),
      A ⟨_, hs⟩ ≠ B ⟨_, hs'⟩ →
      M.runSteps (Sum.elim A B) 2
        (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, (fun _ ↦ ⟨0, Nat.two_pow_pos S₀⟩),
          ⟨cval, lt_trans hck (Nat.lt_succ_self k)⟩, Sum.inl ⟨u, huB⟩) =
      ((if hu1 : u + 1 < bLen.val then
          (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, (fun _ ↦ ⟨0, Nat.two_pow_pos S₀⟩),
            ⟨cval, lt_trans hck (Nat.lt_succ_self k)⟩,
            Sum.inl ⟨u + 1, lt_of_lt_of_le hu1 (Nat.le_of_lt_succ bLen.isLt)⟩)
        else
          alg3Exit prm.2.2.2.2.2.2.2.2.2.2.1 prm.2.1 prm.1 (Nat.two_pow_pos S₀) (2 ^ (K - K / 2))
            (2 * Nat.sqrt p) prm.2.2.2.2.2.2.2.1 prm.2.2.2.2.2.1 startOf grp curH qLen qPos qBuf
            ⟨cval, lt_trans hck (Nat.lt_succ_self k)⟩),
       []) := by
  intro prm nG startOf M curH grp qLen qPos qBuf bLen bBuf u cval huB hck hs hs' hne
  rw [AdaptiveQueryMachine.runSteps_succ, AdaptiveQueryMachine.runSteps_succ,
    AdaptiveQueryMachine.runSteps_zero]
  set st_u : Alg3State (nG * nG) (K / 2) (4 * p) (2 ^ K) (2 ^ S₀) k Tmax E :=
    (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, (fun _ ↦ ⟨0, Nat.two_pow_pos S₀⟩),
      ⟨cval, lt_trans hck (Nat.lt_succ_self k)⟩, Sum.inl ⟨u, huB⟩)
  let x := Sum.elim A B
  change (let s1 := M.transition st_u (x (M.nextQuery st_u))
    (M.transition s1 (x (M.nextQuery s1)),
     M.emitOn st_u (x (M.nextQuery st_u)) ++ (M.emitOn s1 (x (M.nextQuery s1)) ++ []))) = _
  dsimp only [M, alg3Machine, st_u, curH, x, nG] at hs hs' hne ⊢
  simp only [hs, ↓reduceDIte, Sum.elim_inl, hs', Sum.elim_inr, hne, ↓reduceIte,
    Nat.ne_of_lt hck, and_false, List.append_nil, Prod.mk.injEq, and_true]
  rfl

theorem alg3Machine_dispatch {K k p S₀ Tmax h : ℕ} {E : Type} [DecidableEq E] [Nonempty E]
    (hK : 2 ≤ K) (hp : 1 ≤ p) (hBp : 4 * p ≤ 2 ^ K)
    (Tlev : ℕ → ℕ) (hTlev : ∀ h, 1 ≤ h → h ≤ K / 2 → Tlev h ≤ Tmax)
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (hPTS : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).HasTimeSpace S₀ (Tlev h))
    (hPobl : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).IsOblivious)
    (A B : Fin (2 ^ K) → E) (hh2 : h + 1 ≤ K / 2) :
    let prm := alg3_params hK hp hBp
    let Bcap := 4 * p
    let nG := (2 ^ (K - K / 2) + 2 * Nat.sqrt p - 1) / (2 * Nat.sqrt p)
    let startOf : (h : ℕ) → 1 ≤ h → h ≤ K / 2 → Fin (2 ^ S₀) := fun h h1 h2 ↦
      ((P h).start).castLE (((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).2 0)
    let M := alg3Machine (k := k) hK hp hBp Tlev hTlev P hPTS hPobl
    let curH : Fin (K / 2 + 1) := ⟨h + 1, Nat.lt_succ_of_le hh2⟩
    have hPmax : (P (h + 1)).time ≤ Tmax :=
      (((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS (h + 1) (by omega) hh2)).1).trans
        (hTlev (h + 1) (by omega) hh2)
    ∀ (grp : Fin (nG * nG)) (qLen qPos : Fin (K / 2 + 1) → Fin (4 * Bcap + 1))
      (qBuf : Fin (K / 2 + 1) → Fin (4 * Bcap) → Fin (2 ^ K) × Fin (2 ^ K))
      (bLen : Fin (Bcap + 1)) (bBuf : Fin Bcap → Fin (2 ^ K) × Fin (2 ^ K))
      (parEnd : Fin Bcap → Fin (2 ^ S₀)) (c : Fin (k + 1)),
      let ch := alg3MkChildren P (h + 1) bLen bBuf parEnd
      have hclen : ch.length < 4 * Bcap + 1 :=
        Nat.lt_succ_of_le (length_alg3MkChildren_le P (h + 1) bLen bBuf parEnd)
      M.runSteps (Sum.elim A B) 1
        (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, parEnd, c,
          Sum.inr (Sum.inr (⟨(P (h + 1)).time, Nat.lt_succ_of_le hPmax⟩, ⟨0, prm.1⟩))) =
      ((if 0 < ch.length then
          let sz0 := min Bcap ch.length
          let qBufH := listToQueue (Bcap := Bcap) prm.1 ch
          alg3Enter prm.2.1 prm.1 (Nat.two_pow_pos S₀) startOf grp
            ⟨h, Nat.lt_succ_of_le (Nat.le_of_succ_le hh2)⟩
            (Function.update qLen curH ⟨ch.length, hclen⟩)
            (Function.update qPos curH
              ⟨sz0, Nat.lt_succ_of_le ((min_le_left _ _).trans (by omega))⟩)
            (Function.update qBuf curH qBufH)
            ⟨sz0, Nat.lt_succ_of_le (min_le_left _ _)⟩
            (sliceQueue prm.1 qBufH 0 sz0) c
        else
          alg3Exit prm.2.2.2.2.2.2.2.2.2.2.1 prm.2.1 prm.1 (Nat.two_pow_pos S₀) (2 ^ (K - K / 2))
            (2 * Nat.sqrt p) prm.2.2.2.2.2.2.2.1 prm.2.2.2.2.2.1 startOf grp curH qLen qPos qBuf c),
       []) := by
  intro prm Bcap nG startOf M curH hPmax grp qLen qPos qBuf bLen bBuf parEnd c ch hclen
  rw [AdaptiveQueryMachine.runSteps_succ, AdaptiveQueryMachine.runSteps_zero]
  set stPost : Alg3State (nG * nG) (K / 2) Bcap (2 ^ K) (2 ^ S₀) k Tmax E :=
    (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, parEnd, c,
      Sum.inr (Sum.inr (⟨(P (h + 1)).time, Nat.lt_succ_of_le hPmax⟩, ⟨0, prm.1⟩)))
  let x := Sum.elim A B
  change (M.transition stPost (x (M.nextQuery stPost)),
    M.emitOn stPost (x (M.nextQuery stPost)) ++ []) = _
  dsimp only [M, alg3Machine, stPost, curH]
  have hh1 : 1 ≤ h + 1 := Nat.succ_le_succ (Nat.zero_le h)
  have hnτ : ¬((P (h + 1)).time < (P (h + 1)).time) := Nat.lt_irrefl _
  simp only [hh1, ↓reduceDIte, hnτ, show alg3MkChildren P (h + 1) bLen bBuf parEnd = ch from rfl,
    Nat.add_sub_cancel, List.append_nil, Prod.mk.injEq, and_true]
  by_cases hpos : 0 < ch.length <;> simp [hpos] <;> rfl

end Alg3Machine

end Papers.arxiv_2306_15817
