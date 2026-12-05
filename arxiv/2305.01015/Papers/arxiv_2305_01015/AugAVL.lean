module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.LineDir
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Ring

/-!
# Augmented Height-Balanced Search Tree for 2D Zonotope Queries

This module implements the angularly sorted, subtree-sum-augmented balanced binary search tree
`T(v, w)` used in Section 3.1 (`\label{lem:tree}`, `main.tex:222-267`) of `arXiv:2305.01015`.

Each node is keyed by a canonical primitive half-circle direction `k : LineDir`, stores
nonnegative multiplicities `posMult` (along `+k`) and `negMult` (along `-k`), and caches its
subtree height, size, and positive/negative vector sums. Every update (`addKey`, `subKey`),
order-statistic lookup (`kthKey`), and half-space vector-sum split (`splitAt`) runs in
`O(t.height) = O(log (t.size + 1))` counted unit steps.

## Main definitions

- `Papers.arxiv_2305_01015.AugAVL`: height-, size-, and vector-sum-augmented AVL tree.
- `Papers.arxiv_2305_01015.AugAVL.addKey`, `AugAVL.subKey`: `O(log |t|)` update and deletion.
- `Papers.arxiv_2305_01015.AugAVL.kthKey`: `O(log |t|)` order-statistic key lookup.
- `Papers.arxiv_2305_01015.AugAVL.splitAt`: `O(log |t|)` single-descent prefix/suffix sum query.

## Main results

- `Papers.arxiv_2305_01015.AugAVL.Valid.height_le_two_mul_log`: logarithmic height bound.
- `Papers.arxiv_2305_01015.AugAVL.addKey_spec`, `AugAVL.subKey_spec`: invariant preservation
  and `O(log |t|)` step bounds.
- `Papers.arxiv_2305_01015.AugAVL.kthKey_spec`, `AugAVL.splitAt_spec`: exactness and
  `O(log |t|)` step bounds.
-/

public section

namespace Papers.arxiv_2305_01015

/-- Height-, size-, and vector-sum-augmented AVL tree keyed by `LineDir`. -/
inductive AugAVL where
  /-- Empty tree. -/
  | nil : AugAVL
  /-- Internal node with cached height, subtree size, and positive/negative vector sums. -/
  | node (key : LineDir) (posMult negMult : ℕ) (height size : ℕ)
      (posSum negSum : GridPos) (left right : AugAVL) : AugAVL
  deriving DecidableEq

namespace AugAVL

/-- Cached subtree height (`O(1)`). -/
@[expose] def height : AugAVL → ℕ
  | .nil => 0
  | .node _ _ _ h _ _ _ _ _ => h

/-- Cached subtree node count (`O(1)`). -/
@[expose] def size : AugAVL → ℕ
  | .nil => 0
  | .node _ _ _ _ s _ _ _ _ => s

/-- Cached sum of all positive-half vectors in the subtree (`O(1)`). -/
@[expose] def posSum : AugAVL → GridPos
  | .nil => (0, 0)
  | .node _ _ _ _ _ ps _ _ _ => ps

/-- Cached sum of all negative-half vectors in the subtree (`O(1)`). -/
@[expose] def negSum : AugAVL → GridPos
  | .nil => (0, 0)
  | .node _ _ _ _ _ _ ns _ _ => ns

@[simp] theorem height_nil : height .nil = 0 := rfl
@[simp] theorem height_node (k : LineDir) (pm nm h s : ℕ) (ps ns : GridPos) (l r : AugAVL) :
    height (.node k pm nm h s ps ns l r) = h := rfl
@[simp] theorem size_nil : size .nil = 0 := rfl
@[simp] theorem size_node (k : LineDir) (pm nm h s : ℕ) (ps ns : GridPos) (l r : AugAVL) :
    size (.node k pm nm h s ps ns l r) = s := rfl
@[simp] theorem posSum_nil : posSum .nil = (0, 0) := rfl
@[simp] theorem posSum_node (k : LineDir) (pm nm h s : ℕ) (ps ns : GridPos) (l r : AugAVL) :
    posSum (.node k pm nm h s ps ns l r) = ps := rfl
@[simp] theorem negSum_nil : negSum .nil = (0, 0) := rfl
@[simp] theorem negSum_node (k : LineDir) (pm nm h s : ℕ) (ps ns : GridPos) (l r : AugAVL) :
    negSum (.node k pm nm h s ps ns l r) = ns := rfl

/-- Positive vector contributed by a single node. -/
@[expose] def nodePosVec (k : LineDir) (pm : ℕ) : GridPos :=
  vecSMul (pm : ℤ) k.toVec

/-- Vector formula for `nodePosVec`. -/
theorem nodePosVec_eq (k : LineDir) (pm : ℕ) : nodePosVec k pm = vecSMul (pm : ℤ) k.toVec := rfl

/-- Negative vector contributed by a single node. -/
@[expose] def nodeNegVec (k : LineDir) (nm : ℕ) : GridPos :=
  vecSMul (-(nm : ℤ)) k.toVec

/-- Vector formula for `nodeNegVec`. -/
theorem nodeNegVec_eq (k : LineDir) (nm : ℕ) : nodeNegVec k nm = vecSMul (-(nm : ℤ)) k.toVec := rfl

/-- Smart constructor maintaining all cached metadata in `O(1)`. -/
@[expose] def mkNode (k : LineDir) (pm nm : ℕ) (l r : AugAVL) : AugAVL :=
  .node k pm nm
    (max l.height r.height + 1)
    (l.size + r.size + 1)
    (vecAdd (vecAdd l.posSum (nodePosVec k pm)) r.posSum)
    (vecAdd (vecAdd l.negSum (nodeNegVec k nm)) r.negSum)
    l r

@[simp] theorem height_mkNode (k : LineDir) (pm nm : ℕ) (l r : AugAVL) :
    (mkNode k pm nm l r).height = max l.height r.height + 1 := rfl

@[simp] theorem size_mkNode (k : LineDir) (pm nm : ℕ) (l r : AugAVL) :
    (mkNode k pm nm l r).size = l.size + r.size + 1 := rfl

/-- In-order list of `(key, posMult, negMult)` entries. -/
@[expose] def toList : AugAVL → List (LineDir × ℕ × ℕ)
  | .nil => []
  | .node k pm nm _ _ _ _ l r => l.toList ++ (k, pm, nm) :: r.toList

@[simp] theorem toList_nil : toList .nil = [] := rfl
@[simp] theorem toList_node (k : LineDir) (pm nm h s : ℕ) (ps ns : GridPos) (l r : AugAVL) :
    toList (.node k pm nm h s ps ns l r) = l.toList ++ (k, pm, nm) :: r.toList := rfl

/-- Strict BST ordering invariant. -/
@[expose] def Ordered : AugAVL → Prop
  | .nil => True
  | .node k _ _ _ _ _ _ l r =>
    l.Ordered ∧ r.Ordered ∧
      (∀ e ∈ l.toList, e.1 < k) ∧ (∀ e ∈ r.toList, k < e.1)

/-- Cached metadata (`height`, `size`, `posSum`, `negSum`) consistency. -/
@[expose] def MetaOk : AugAVL → Prop
  | .nil => True
  | .node k pm nm h s ps ns l r =>
    l.MetaOk ∧ r.MetaOk ∧
      h = max l.height r.height + 1 ∧
      s = l.size + r.size + 1 ∧
      ps = vecAdd (vecAdd l.posSum (nodePosVec k pm)) r.posSum ∧
      ns = vecAdd (vecAdd l.negSum (nodeNegVec k nm)) r.negSum

/-- AVL `±1` height balance invariant. -/
@[expose] def Balanced : AugAVL → Prop
  | .nil => True
  | .node _ _ _ _ _ _ _ l r =>
    l.Balanced ∧ r.Balanced ∧ l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1

/-- Combined AVL validity invariant. -/
@[expose] def Valid (t : AugAVL) : Prop :=
  t.Ordered ∧ t.MetaOk ∧ t.Balanced

/-- `toList` length equals `size` under `MetaOk`. -/
theorem length_toList_eq_size {t : AugAVL} (h : t.MetaOk) : t.toList.length = t.size := by
  induction t with
  | nil => rfl
  | node k pm nm ht sz ps ns l r ihl ihr =>
    rcases h with ⟨hl, hr, _, hsz, _, _⟩
    simp only [toList_node, List.length_append, List.length_cons, ihl hl, ihr hr, size_node, hsz]
    omega

private theorem fib_height_le_size_add_one {t : AugAVL} (hm : t.MetaOk) (hb : t.Balanced) :
    Nat.fib (t.height + 2) ≤ t.size + 1 := by
  induction t with
  | nil => simp [Nat.fib_two]
  | node k pm nm ht sz ps ns l r ihl ihr =>
    rcases hm with ⟨hml, hmr, hht, hsz, _, _⟩
    rcases hb with ⟨hbl, hbr, hlr, hrl⟩
    have hl := ihl hml hbl
    have hr := ihr hmr hbr
    rw [height_node, size_node, hht, hsz]
    by_cases hcmp : l.height ≤ r.height
    · rw [max_eq_right hcmp]
      by_cases hr0 : r.height = 0
      · rw [hr0]; simp [Nat.fib]
      · have hfib_l : Nat.fib (r.height + 1) ≤ l.size + 1 :=
          (Nat.fib_mono (by omega : r.height + 1 ≤ l.height + 2)).trans hl
        have hfib_step : Nat.fib (r.height + 1 + 2) =
            Nat.fib (r.height + 1) + Nat.fib (r.height + 2) := by
          rw [show r.height + 1 + 2 = (r.height + 1) + 2 from rfl, Nat.fib_add_two]
        omega
    · rw [max_eq_left (by omega)]
      have hfib_r : Nat.fib (l.height + 1) ≤ r.size + 1 :=
        (Nat.fib_mono (by omega : l.height + 1 ≤ r.height + 2)).trans hr
      have hfib_step : Nat.fib (l.height + 1 + 2) =
          Nat.fib (l.height + 1) + Nat.fib (l.height + 2) := by
        rw [show l.height + 1 + 2 = (l.height + 1) + 2 from rfl, Nat.fib_add_two]
      omega

private theorem two_pow_le_fib (k : ℕ) : 2 ^ k ≤ Nat.fib (2 * k + 2) := by
  induction k with
  | zero => simp [Nat.fib_two]
  | succ k ih =>
    have h1 : Nat.fib (2 * (k + 1) + 2) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, Nat.fib_add_two]
    have h2 : Nat.fib (2 * k + 2) ≤ Nat.fib (2 * k + 3) := Nat.fib_mono (by omega)
    rw [h1, Nat.pow_succ]
    omega

/-- Logarithmic height bound for valid AVL trees: `t.height ≤ 2 * Nat.log 2 (t.size + 1) + 1`. -/
theorem Valid.height_le_two_mul_log {t : AugAVL} (hv : t.Valid) :
    t.height ≤ 2 * Nat.log 2 (t.size + 1) + 1 := by
  have hfib := fib_height_le_size_add_one hv.2.1 hv.2.2
  have hpow : 2 ^ (t.height / 2) ≤ t.size + 1 := by
    calc 2 ^ (t.height / 2)
        ≤ Nat.fib (2 * (t.height / 2) + 2) := two_pow_le_fib (t.height / 2)
      _ ≤ Nat.fib (t.height + 2) := Nat.fib_mono (by omega)
      _ ≤ t.size + 1 := hfib
  have hlog : t.height / 2 ≤ Nat.log 2 (t.size + 1) :=
    Nat.le_log_of_pow_le (by norm_num) hpow
  omega

/-- Single right rotation preserving `toList` and `MetaOk`. -/
@[expose] def rotateRight : AugAVL → AugAVL
  | .node k pm nm _ _ _ _ (.node lk lpm lnm _ _ _ _ ll lr) r =>
    mkNode lk lpm lnm ll (mkNode k pm nm lr r)
  | t => t

/-- Single left rotation preserving `toList` and `MetaOk`. -/
@[expose] def rotateLeft : AugAVL → AugAVL
  | .node k pm nm _ _ _ _ l (.node rk rpm rnm _ _ _ _ rl rr) =>
    mkNode rk rpm rnm (mkNode k pm nm l rl) rr
  | t => t

/-- AVL rebalance for children whose heights differ by at most `2`. -/
@[expose] def balance (k : LineDir) (pm nm : ℕ) (l r : AugAVL) : AugAVL :=
  if l.height > r.height + 1 then
    match l with
    | .node _ _ _ _ _ _ _ ll lr =>
      if lr.height > ll.height then
        rotateRight (mkNode k pm nm (rotateLeft l) r)
      else
        rotateRight (mkNode k pm nm l r)
    | .nil => mkNode k pm nm l r
  else if r.height > l.height + 1 then
    match r with
    | .node _ _ _ _ _ _ _ rl rr =>
      if rl.height > rr.height then
        rotateLeft (mkNode k pm nm l (rotateRight r))
      else
        rotateLeft (mkNode k pm nm l r)
    | .nil => mkNode k pm nm l r
  else
    mkNode k pm nm l r

private theorem vecAdd_assoc (a b c : GridPos) :
    vecAdd (vecAdd a b) c = vecAdd a (vecAdd b c) := by
  ext <;> simp <;> ring

/-- `toList` is preserved by `mkNode`. -/
@[simp] theorem toList_mkNode (k : LineDir) (pm nm : ℕ) (l r : AugAVL) :
    (mkNode k pm nm l r).toList = l.toList ++ (k, pm, nm) :: r.toList := rfl

/-- `MetaOk` holds for `mkNode` whenever it holds for both children. -/
theorem metaOk_mkNode {k : LineDir} {pm nm : ℕ} {l r : AugAVL}
    (hl : l.MetaOk) (hr : r.MetaOk) : (mkNode k pm nm l r).MetaOk :=
  ⟨hl, hr, rfl, rfl, rfl, rfl⟩

/-- `Ordered` holds for `mkNode` under the standard BST bounds. -/
theorem ordered_mkNode {k : LineDir} {pm nm : ℕ} {l r : AugAVL}
    (hl : l.Ordered) (hr : r.Ordered)
    (hkl : ∀ e ∈ l.toList, e.1 < k) (hkr : ∀ e ∈ r.toList, k < e.1) :
    (mkNode k pm nm l r).Ordered :=
  ⟨hl, hr, hkl, hkr⟩

/-- `rotateRight` preserves `toList`. -/
theorem toList_rotateRight (t : AugAVL) : (rotateRight t).toList = t.toList := by
  cases t with
  | nil => rfl
  | node k pm nm h s ps ns l r =>
    cases l with
    | nil => rfl
    | node lk lpm lnm lh ls lps lns ll lr =>
      simp [rotateRight, List.append_assoc]

/-- `rotateLeft` preserves `toList`. -/
theorem toList_rotateLeft (t : AugAVL) : (rotateLeft t).toList = t.toList := by
  cases t with
  | nil => rfl
  | node k pm nm h s ps ns l r =>
    cases r with
    | nil => rfl
    | node rk rpm rnm rh rs rps rns rl rr =>
      simp [rotateLeft, List.append_assoc]

/-- `balance` preserves `toList`. -/
theorem toList_balance (k : LineDir) (pm nm : ℕ) (l r : AugAVL) :
    (balance k pm nm l r).toList = l.toList ++ (k, pm, nm) :: r.toList := by
  unfold balance
  split_ifs with h1 h2
  · cases l with
    | nil => rfl
    | node lk lpm lnm lh ls lps lns ll lr =>
      dsimp only
      split_ifs
      · rw [toList_rotateRight, toList_mkNode, toList_rotateLeft]
      · rw [toList_rotateRight, toList_mkNode]
  · cases r with
    | nil => rfl
    | node rk rpm rnm rh rs rps rns rl rr =>
      dsimp only
      split_ifs
      · rw [toList_rotateLeft, toList_mkNode, toList_rotateRight]
      · rw [toList_rotateLeft, toList_mkNode]
  · rfl

/-- `rotateRight` preserves `MetaOk`. -/
theorem metaOk_rotateRight {t : AugAVL} (h : t.MetaOk) : (rotateRight t).MetaOk := by
  cases t with
  | nil => trivial
  | node k pm nm ht sz ps ns l r =>
    cases l with
    | nil => exact h
    | node lk lpm lnm lh ls lps lns ll lr =>
      exact metaOk_mkNode h.1.1 (metaOk_mkNode h.1.2.1 h.2.1)

/-- `rotateLeft` preserves `MetaOk`. -/
theorem metaOk_rotateLeft {t : AugAVL} (h : t.MetaOk) : (rotateLeft t).MetaOk := by
  cases t with
  | nil => trivial
  | node k pm nm ht sz ps ns l r =>
    cases r with
    | nil => exact h
    | node rk rpm rnm rh rs rps rns rl rr =>
      exact metaOk_mkNode (metaOk_mkNode h.1 h.2.1.1) h.2.1.2.1

/-- `rotateRight` preserves `Ordered`. -/
theorem ordered_rotateRight {t : AugAVL} (h : t.Ordered) : (rotateRight t).Ordered := by
  cases t with
  | nil => trivial
  | node k pm nm ht sz ps ns l r =>
    cases l with
    | nil => exact h
    | node lk lpm lnm lh ls lps lns ll lr =>
      rcases h with ⟨⟨hll, hlr, hllk, hlrk⟩, hr, hlk, hrk⟩
      have hlkk : lk < k := hlk (lk, lpm, lnm) (by simp)
      refine ordered_mkNode hll (ordered_mkNode hlr hr ?_ hrk) hllk ?_
      · intro e he; exact hlk e (by simp [he])
      · intro e he
        simp only [toList_mkNode, List.mem_append, List.mem_cons] at he
        rcases he with he | rfl | he
        · exact hlrk e he
        · exact hlkk
        · exact lt_trans hlkk (hrk e he)

/-- `rotateLeft` preserves `Ordered`. -/
theorem ordered_rotateLeft {t : AugAVL} (h : t.Ordered) : (rotateLeft t).Ordered := by
  cases t with
  | nil => trivial
  | node k pm nm ht sz ps ns l r =>
    cases r with
    | nil => exact h
    | node rk rpm rnm rh rs rps rns rl rr =>
      rcases h with ⟨hl, ⟨hrl, hrr, hrlk, hrrk⟩, hlk, hrk⟩
      have hkrk : k < rk := hrk (rk, rpm, rnm) (by simp)
      refine ordered_mkNode (ordered_mkNode hl hrl hlk ?_) hrr ?_ hrrk
      · intro e he; exact hrk e (by simp [he])
      · intro e he
        simp only [toList_mkNode, List.mem_append, List.mem_cons] at he
        rcases he with he | rfl | he
        · exact lt_trans (hlk e he) hkrk
        · exact hkrk
        · exact hrlk e he

/-- `balance` preserves `MetaOk`, `Ordered`, `Balanced`, and gives tight height bounds whenever
the child heights differ by at most `2`. -/
theorem valid_and_height_balance (k : LineDir) (pm nm : ℕ) {l r : AugAVL}
    (hl : l.Valid) (hr : r.Valid)
    (hkl : ∀ e ∈ l.toList, e.1 < k) (hkr : ∀ e ∈ r.toList, k < e.1)
    (hlr : l.height ≤ r.height + 2) (hrl : r.height ≤ l.height + 2) :
    (balance k pm nm l r).Valid ∧
      max l.height r.height ≤ (balance k pm nm l r).height ∧
      (balance k pm nm l r).height ≤ max l.height r.height + 1 ∧
      (l.height ≤ r.height + 1 → r.height ≤ l.height + 1 →
        (balance k pm nm l r).height = max l.height r.height + 1) := by
  have hmkOrd : (mkNode k pm nm l r).Ordered := ordered_mkNode hl.1 hr.1 hkl hkr
  have hmkMeta : (mkNode k pm nm l r).MetaOk := metaOk_mkNode hl.2.1 hr.2.1
  unfold balance
  split_ifs with h1 h2
  · cases l with
    | nil => simp at h1
    | node lk lpm lnm lh ls lps lns ll lr =>
      dsimp only
      have hlo := hl.1
      have hlm := hl.2.1
      have hlb := hl.2.2
      rcases hlm with ⟨hmll, hmlr, hlh, _, _, _⟩
      rcases hlb with ⟨hbll, hblr, hll_lr, hlr_ll⟩
      simp only [height_node] at h1 hlr hrl
      split_ifs with h3
      · cases lr with
        | nil => simp at h3
        | node rk rpm rnm rh rs rps rns rl rr =>
          rcases hmlr with ⟨hmrl, hmrr, hrh, _, _, _⟩
          rcases hblr with ⟨hbrl, hbrr, hrl_rr, hrr_rl⟩
          simp only [height_node] at h3 hll_lr hlr_ll hlh
          have hord : (rotateRight (mkNode k pm nm
              (rotateLeft (.node lk lpm lnm lh ls lps lns ll
                (.node rk rpm rnm rh rs rps rns rl rr))) r)).Ordered := by
            apply ordered_rotateRight
            refine ordered_mkNode (ordered_rotateLeft hlo) hr.1 ?_ hkr
            intro e he; rw [toList_rotateLeft] at he; exact hkl e he
          have hmeta : (rotateRight (mkNode k pm nm
              (rotateLeft (.node lk lpm lnm lh ls lps lns ll
                (.node rk rpm rnm rh rs rps rns rl rr))) r)).MetaOk :=
            metaOk_rotateRight (metaOk_mkNode (metaOk_rotateLeft hl.2.1) hr.2.1)
          have hbal : (rotateRight (mkNode k pm nm
              (rotateLeft (.node lk lpm lnm lh ls lps lns ll
                (.node rk rpm rnm rh rs rps rns rl rr))) r)).Balanced := by
            simp only [rotateLeft, mkNode, rotateRight, Balanced, height_node]
            refine ⟨⟨hbll, hbrl, by omega, by omega⟩, ⟨hbrr, hr.2.2, by omega, by omega⟩,
              by omega, by omega⟩
          refine ⟨⟨hord, hmeta, hbal⟩, ?_, ?_,
            fun hA _ => by simp only [height_node] at hA; omega⟩ <;>
            simp only [rotateLeft, mkNode, rotateRight, height_node] <;> omega
      · have hord : (rotateRight (mkNode k pm nm
            (.node lk lpm lnm lh ls lps lns ll lr) r)).Ordered := ordered_rotateRight hmkOrd
        have hmeta : (rotateRight (mkNode k pm nm
            (.node lk lpm lnm lh ls lps lns ll lr) r)).MetaOk := metaOk_rotateRight hmkMeta
        have hbal : (rotateRight (mkNode k pm nm
            (.node lk lpm lnm lh ls lps lns ll lr) r)).Balanced := by
          simp only [mkNode, rotateRight, Balanced, height_node]
          refine ⟨hbll, ⟨hblr, hr.2.2, by omega, by omega⟩, by omega, by omega⟩
        refine ⟨⟨hord, hmeta, hbal⟩, ?_, ?_,
          fun hA _ => by simp only [height_node] at hA; omega⟩ <;>
          simp only [mkNode, rotateRight, height_node] <;> omega
  · cases r with
    | nil => simp at h2
    | node rk rpm rnm rh rs rps rns rl rr =>
      dsimp only
      have hro := hr.1
      have hrm := hr.2.1
      have hrb := hr.2.2
      rcases hrm with ⟨hmrl, hmrr, hrh, _, _, _⟩
      rcases hrb with ⟨hbrl, hbrr, hrl_rr, hrr_rl⟩
      simp only [height_node] at h2 hlr hrl
      split_ifs with h3
      · cases rl with
        | nil => simp at h3
        | node lk lpm lnm lh ls lps lns ll lr =>
          rcases hmrl with ⟨hmll, hmlr, hlh, _, _, _⟩
          rcases hbrl with ⟨hbll, hblr, hll_lr, hlr_ll⟩
          simp only [height_node] at h3 hrl_rr hrr_rl hrh
          have hord : (rotateLeft (mkNode k pm nm l
              (rotateRight (.node rk rpm rnm rh rs rps rns
                (.node lk lpm lnm lh ls lps lns ll lr) rr)))).Ordered := by
            apply ordered_rotateLeft
            refine ordered_mkNode hl.1 (ordered_rotateRight hro) hkl ?_
            intro e he; rw [toList_rotateRight] at he; exact hkr e he
          have hmeta : (rotateLeft (mkNode k pm nm l
              (rotateRight (.node rk rpm rnm rh rs rps rns
                (.node lk lpm lnm lh ls lps lns ll lr) rr)))).MetaOk :=
            metaOk_rotateLeft (metaOk_mkNode hl.2.1 (metaOk_rotateRight hr.2.1))
          have hbal : (rotateLeft (mkNode k pm nm l
              (rotateRight (.node rk rpm rnm rh rs rps rns
                (.node lk lpm lnm lh ls lps lns ll lr) rr)))).Balanced := by
            simp only [rotateRight, mkNode, rotateLeft, Balanced, height_node]
            refine ⟨⟨hl.2.2, hbll, by omega, by omega⟩, ⟨hblr, hbrr, by omega, by omega⟩,
              by omega, by omega⟩
          refine ⟨⟨hord, hmeta, hbal⟩, ?_, ?_,
            fun _ hB => by simp only [height_node] at hB; omega⟩ <;>
            simp only [rotateRight, mkNode, rotateLeft, height_node] <;> omega
      · have hord : (rotateLeft (mkNode k pm nm l
            (.node rk rpm rnm rh rs rps rns rl rr))).Ordered := ordered_rotateLeft hmkOrd
        have hmeta : (rotateLeft (mkNode k pm nm l
            (.node rk rpm rnm rh rs rps rns rl rr))).MetaOk := metaOk_rotateLeft hmkMeta
        have hbal : (rotateLeft (mkNode k pm nm l
            (.node rk rpm rnm rh rs rps rns rl rr))).Balanced := by
          simp only [mkNode, rotateLeft, Balanced, height_node]
          refine ⟨⟨hl.2.2, hbrl, by omega, by omega⟩, hbrr, by omega, by omega⟩
        refine ⟨⟨hord, hmeta, hbal⟩, ?_, ?_,
          fun _ hB => by simp only [height_node] at hB; omega⟩ <;>
          simp only [mkNode, rotateLeft, height_node] <;> omega
  · exact ⟨⟨hmkOrd, hmkMeta, ⟨hl.2.2, hr.2.2, by omega, by omega⟩⟩,
      by simp, by simp, fun _ _ => by simp⟩

/-! ### Lookup, multiplicity semantics, and vector-sum invariants -/

/-- Positive and negative multiplicity stored at key `k` in `t`, or `(0, 0)` if absent. -/
@[expose] def lookup (k : LineDir) : AugAVL → ℕ × ℕ
  | .nil => (0, 0)
  | .node tk pm nm _ _ _ _ l r =>
    if k < tk then lookup k l
    else if tk < k then lookup k r
    else (pm, nm)

/-- Looking up any key in `.nil` returns `(0, 0)`. -/
@[simp] theorem lookup_nil (k : LineDir) : lookup k .nil = (0, 0) := rfl

/-- Total positive-side vector sum over `toList`. -/
@[expose] def listPosSum : List (LineDir × ℕ × ℕ) → GridPos
  | [] => (0, 0)
  | (k, pm, _) :: rest => vecAdd (nodePosVec k pm) (listPosSum rest)

/-- `listPosSum` of the empty list is `(0, 0)`. -/
@[simp] theorem listPosSum_nil : listPosSum [] = (0, 0) := rfl
/-- `listPosSum` on a cons list. -/
@[simp] theorem listPosSum_cons (k : LineDir) (pm nm : ℕ) (rest : List (LineDir × ℕ × ℕ)) :
    listPosSum ((k, pm, nm) :: rest) = vecAdd (nodePosVec k pm) (listPosSum rest) := rfl

/-- Total negative-side vector sum over `toList`. -/
@[expose] def listNegSum : List (LineDir × ℕ × ℕ) → GridPos
  | [] => (0, 0)
  | (k, _, nm) :: rest => vecAdd (nodeNegVec k nm) (listNegSum rest)

/-- `listNegSum` of the empty list is `(0, 0)`. -/
@[simp] theorem listNegSum_nil : listNegSum [] = (0, 0) := rfl
/-- `listNegSum` on a cons list. -/
@[simp] theorem listNegSum_cons (k : LineDir) (pm nm : ℕ) (rest : List (LineDir × ℕ × ℕ)) :
    listNegSum ((k, pm, nm) :: rest) = vecAdd (nodeNegVec k nm) (listNegSum rest) := rfl

/-- `listPosSum` distributes over list append. -/
theorem listPosSum_append (a b : List (LineDir × ℕ × ℕ)) :
    listPosSum (a ++ b) = vecAdd (listPosSum a) (listPosSum b) := by
  induction a with
  | nil => simp [listPosSum]
  | cons x xs ih =>
    rcases x with ⟨k, pm, nm⟩
    simp only [List.cons_append, listPosSum, ih, vecAdd_assoc]

/-- `listNegSum` distributes over list append. -/
theorem listNegSum_append (a b : List (LineDir × ℕ × ℕ)) :
    listNegSum (a ++ b) = vecAdd (listNegSum a) (listNegSum b) := by
  induction a with
  | nil => simp [listNegSum]
  | cons x xs ih =>
    rcases x with ⟨k, pm, nm⟩
    simp only [List.cons_append, listNegSum, ih, vecAdd_assoc]

/-- Under `MetaOk`, cached `posSum` and `negSum` equal `listPosSum t.toList` and
`listNegSum t.toList`. -/
theorem metaOk_sums {t : AugAVL} (h : t.MetaOk) :
    t.posSum = listPosSum t.toList ∧ t.negSum = listNegSum t.toList := by
  induction t with
  | nil => simp
  | node k pm nm ht sz ps ns l r ihl ihr =>
    rcases h with ⟨hl, hr, _, _, hps, hns⟩
    have hl' := ihl hl
    have hr' := ihr hr
    refine ⟨?_, ?_⟩
    · rw [posSum_node, hps, hl'.1, hr'.1, toList_node, listPosSum_append, listPosSum, vecAdd_assoc]
    · rw [negSum_node, hns, hl'.2, hr'.2, toList_node, listNegSum_append, listNegSum, vecAdd_assoc]

/-- Characterization of `lookup` on an ordered `AugAVL` tree. -/
theorem lookup_char {t : AugAVL} (ht : t.Ordered) (k : LineDir) :
    (lookup k t = (0, 0) ∧ ∀ pm nm, (k, pm, nm) ∉ t.toList) ∨
    (∃ pm nm, lookup k t = (pm, nm) ∧ (k, pm, nm) ∈ t.toList) := by
  induction t with
  | nil => left; simp [lookup]
  | node tk pm nm _ _ _ _ l r ihl ihr =>
    rcases ht with ⟨hlo, hro, hkl, hkr⟩
    by_cases hlt : k < tk
    · simp only [lookup, hlt, ↓reduceIte]
      rcases ihl hlo with ⟨hl0, hlnot⟩ | ⟨p, n, hlp, hlmem⟩
      · left
        refine ⟨hl0, fun a b hm => ?_⟩
        simp only [toList_node, List.mem_append, List.mem_cons] at hm
        rcases hm with hm | hm | hm
        · exact hlnot a b hm
        · exact (ne_of_lt hlt) (congrArg Prod.fst hm)
        · exact (not_lt.mpr (le_of_lt hlt)) (hkr (k, a, b) hm)
      · right; exact ⟨p, n, hlp, by simp [hlmem]⟩
    · by_cases hgt : tk < k
      · simp only [lookup, hlt, hgt, ↓reduceIte]
        rcases ihr hro with ⟨hr0, hrnot⟩ | ⟨p, n, hrp, hrmem⟩
        · left
          refine ⟨hr0, fun a b hm => ?_⟩
          simp only [toList_node, List.mem_append, List.mem_cons] at hm
          rcases hm with hm | hm | hm
          · exact (not_lt.mpr (le_of_lt hgt)) (hkl (k, a, b) hm)
          · exact (ne_of_gt hgt) (congrArg Prod.fst hm)
          · exact hrnot a b hm
        · right; exact ⟨p, n, hrp, by simp [hrmem]⟩
      · have heqk : k = tk := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst heqk
        simp only [lookup, hlt, ↓reduceIte]
        right; exact ⟨pm, nm, rfl, by simp⟩

private theorem ordered_mem_unique {t : AugAVL} (ht : t.Ordered) (k : LineDir)
    {p₁ n₁ p₂ n₂ : ℕ} (hm₁ : (k, p₁, n₁) ∈ t.toList) (hm₂ : (k, p₂, n₂) ∈ t.toList) :
    p₁ = p₂ ∧ n₁ = n₂ := by
  induction t with
  | nil => simp at hm₁
  | node tk pm nm _ _ _ _ l r ihl ihr =>
    rcases ht with ⟨hlo, hro, hkl, hkr⟩
    simp only [toList_node, List.mem_append, List.mem_cons] at hm₁ hm₂
    rcases hm₁ with hm₁ | hm₁ | hm₁ <;> rcases hm₂ with hm₂ | hm₂ | hm₂
    · exact ihl hlo hm₁ hm₂
    · exfalso; exact (ne_of_lt (hkl (k, p₁, n₁) hm₁)) (congrArg Prod.fst hm₂)
    · exfalso; exact lt_asymm (hkl (k, p₁, n₁) hm₁) (hkr (k, p₂, n₂) hm₂)
    · exfalso; exact (ne_of_lt (hkl (k, p₂, n₂) hm₂)) (congrArg Prod.fst hm₁)
    · rcases Prod.mk.inj hm₁ with ⟨_, h1⟩
      rcases Prod.mk.inj hm₂ with ⟨_, h2⟩
      exact Prod.mk.inj (h1.trans h2.symm)
    · exfalso; exact (ne_of_gt (hkr (k, p₂, n₂) hm₂)) (congrArg Prod.fst hm₁)
    · exfalso; exact lt_asymm (hkl (k, p₂, n₂) hm₂) (hkr (k, p₁, n₁) hm₁)
    · exfalso; exact (ne_of_gt (hkr (k, p₁, n₁) hm₁)) (congrArg Prod.fst hm₂)
    · exact ihr hro hm₁ hm₂

/-- Lookup in an ordered tree depends only on membership of key `k` in `toList`. -/
theorem lookup_eq_of_mem_iff {t₁ t₂ : AugAVL} (h₁ : t₁.Ordered) (h₂ : t₂.Ordered) (k : LineDir)
    (hiff : ∀ pm nm, (k, pm, nm) ∈ t₁.toList ↔ (k, pm, nm) ∈ t₂.toList) :
    lookup k t₁ = lookup k t₂ := by
  rcases lookup_char h₁ k with ⟨h10, h1not⟩ | ⟨p₁, n₁, h1p, h1m⟩ <;>
    rcases lookup_char h₂ k with ⟨h20, h2not⟩ | ⟨p₂, n₂, h2p, h2m⟩
  · rw [h10, h20]
  · exfalso; exact h1not p₂ n₂ ((hiff p₂ n₂).mpr h2m)
  · exfalso; exact h2not p₁ n₁ ((hiff p₁ n₁).mp h1m)
  · rcases ordered_mem_unique h₂ k ((hiff p₁ n₁).mp h1m) h2m with ⟨rfl, rfl⟩
    rw [h1p, h2p]

/-- Lookup in an ordered tree depends only on `toList`. -/
theorem lookup_eq_of_toList_eq {t₁ t₂ : AugAVL} (h₁ : t₁.Ordered) (h₂ : t₂.Ordered)
    (heq : t₁.toList = t₂.toList) (k : LineDir) : lookup k t₁ = lookup k t₂ :=
  lookup_eq_of_mem_iff h₁ h₂ k fun pm nm => by rw [heq]

private theorem pairwise_toList_of_ordered {t : AugAVL} (h : t.Ordered) :
    t.toList.Pairwise (fun a b => a.1 < b.1) := by
  induction t with
  | nil => simp
  | node k _ _ _ _ _ _ l r ihl ihr =>
    rcases h with ⟨hlo, hro, hkl, hkr⟩
    simp only [toList_node, List.pairwise_append, List.pairwise_cons]
    refine ⟨ihl hlo, ⟨fun b hb => hkr b hb, ihr hro⟩, fun a ha b hb => ?_⟩
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hkl a ha
    · exact lt_trans (hkl a ha) (hkr b hb)

/-! ### Step-counted insertion, update, and deletion (`O(log |t|)`) -/

/-- Step-counted insertion or multiplicity increment along `+k` (`pos = true`) or `-k`
(`pos = false`) by `m`, rebalancing on the return path. -/
@[expose] def addKey (k : LineDir) (pos : Bool) (m : ℕ) : AugAVL → Timed AugAVL
  | .nil =>
    Timed.tick 1 (mkNode k (if pos then m else 0) (if pos then 0 else m) .nil .nil)
  | .node tk pm nm _ _ _ _ l r =>
    if k < tk then
      Timed.charge 1 ((addKey k pos m l).map fun l' => balance tk pm nm l' r)
    else if tk < k then
      Timed.charge 1 ((addKey k pos m r).map fun r' => balance tk pm nm l r')
    else
      Timed.tick 1 (mkNode tk (if pos then pm + m else pm) (if pos then nm else nm + m) l r)

private theorem mem_toList_addKey_cases (k : LineDir) (pos : Bool) (m : ℕ) (t : AugAVL)
    (e : LineDir × ℕ × ℕ) (he : e ∈ (addKey k pos m t).val.toList) :
    e ∈ t.toList ∨ (e.1 = k ∧ m ≤ e.2.1 + e.2.2) := by
  induction t with
  | nil =>
    simp only [addKey, Timed.val_tick, toList_mkNode, toList_nil, List.nil_append,
      List.mem_singleton] at he
    subst he; right; cases pos <;> simp
  | node tk pm nm _ _ _ _ l r ihl ihr =>
    unfold addKey at he
    by_cases h1 : k < tk
    · simp only [h1, ↓reduceIte, Timed.val_charge, Timed.val_map, toList_balance,
        List.mem_append, List.mem_cons] at he
      rcases he with he | rfl | he
      · rcases ihl he with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr h
      · exact Or.inl (by simp)
      · exact Or.inl (by simp [he])
    · by_cases h2 : tk < k
      · simp only [h1, h2, ↓reduceIte, Timed.val_charge, Timed.val_map, toList_balance,
          List.mem_append, List.mem_cons] at he
        rcases he with he | rfl | he
        · exact Or.inl (by simp [he])
        · exact Or.inl (by simp)
        · rcases ihr he with h | h
          · exact Or.inl (by simp [h])
          · exact Or.inr h
      · have hkeq : tk = k := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        simp only [h1, h2, ↓reduceIte, Timed.val_tick, toList_mkNode, List.mem_append,
          List.mem_cons] at he
        rcases he with he | rfl | he
        · exact Or.inl (by simp [he])
        · right; refine ⟨hkeq, ?_⟩; cases pos <;> simp <;> omega
        · exact Or.inl (by simp [he])

/-- Keys in `(addKey k pos m t).val` are `k` plus the keys of `t`. -/
theorem mem_toList_addKey (k : LineDir) (pos : Bool) (m : ℕ) (t : AugAVL) (e : LineDir × ℕ × ℕ)
    (he : e ∈ (addKey k pos m t).val.toList) :
    e.1 = k ∨ ∃ e' ∈ t.toList, e'.1 = e.1 := by
  rcases mem_toList_addKey_cases k pos m t e he with h | ⟨h, _⟩
  · exact Or.inr ⟨e, h, rfl⟩
  · exact Or.inl h

/-- `addKey` with `m > 0` preserves positive total multiplicity at all nodes. -/
theorem forall_pos_addKey {k : LineDir} {pos : Bool} {m : ℕ} (hm : 0 < m)
    {t : AugAVL} (hp : ∀ e ∈ t.toList, 0 < e.2.1 + e.2.2) :
    ∀ e ∈ (addKey k pos m t).val.toList, 0 < e.2.1 + e.2.2 := by
  intro e he
  rcases mem_toList_addKey_cases k pos m t e he with h | ⟨_, h⟩
  · exact hp e h
  · omega

/-- `addKey` preserves `Valid`, increases height by at most `1`, and uses at most `t.height + 1`
steps. -/
theorem addKey_spec (k : LineDir) (pos : Bool) (m : ℕ) {t : AugAVL} (hv : t.Valid) :
    (addKey k pos m t).val.Valid ∧
      t.height ≤ (addKey k pos m t).val.height ∧
      (addKey k pos m t).val.height ≤ t.height + 1 ∧
      (addKey k pos m t).steps ≤ t.height + 1 := by
  induction t with
  | nil =>
    refine ⟨⟨⟨trivial, trivial, by simp, by simp⟩,
      metaOk_mkNode trivial trivial, ⟨trivial, trivial, by simp, by simp⟩⟩,
      by simp [addKey], by simp [addKey], by simp [addKey]⟩
  | node tk pm nm ht sz ps ns l r ihl ihr =>
    rcases hv with ⟨⟨hlo, hro, hkl, hkr⟩, ⟨hml, hmr, hht, _, _, _⟩, ⟨hbl, hbr, hlr, hrl⟩⟩
    have hvl : l.Valid := ⟨hlo, hml, hbl⟩
    have hvr : r.Valid := ⟨hro, hmr, hbr⟩
    unfold addKey
    by_cases h1 : k < tk
    · simp only [h1, ↓reduceIte, Timed.val_charge, Timed.val_map, Timed.steps_charge,
        Timed.steps_map, height_node]
      rcases ihl hvl with ⟨hvl', hhl1, hhl2, hsl⟩
      have hkl' : ∀ e ∈ (addKey k pos m l).val.toList, e.1 < tk := fun e he => by
        rcases mem_toList_addKey k pos m l e he with h | ⟨e', he', h⟩
        · rw [h]; exact h1
        · rw [← h]; exact hkl e' he'
      rcases valid_and_height_balance tk pm nm hvl' hvr hkl' hkr (by omega) (by omega) with
        ⟨hvb, hhb1, hhb2, hhb3⟩
      refine ⟨hvb, ?_, by omega, by omega⟩
      by_cases hbal' : (addKey k pos m l).val.height ≤ r.height + 1
      · have := hhb3 hbal' (by omega); omega
      · omega
    · by_cases h2 : tk < k
      · simp only [h1, h2, ↓reduceIte, Timed.val_charge, Timed.val_map, Timed.steps_charge,
          Timed.steps_map, height_node]
        rcases ihr hvr with ⟨hvr', hhr1, hhr2, hsr⟩
        have hkr' : ∀ e ∈ (addKey k pos m r).val.toList, tk < e.1 := fun e he => by
          rcases mem_toList_addKey k pos m r e he with h | ⟨e', he', h⟩
          · rw [h]; exact h2
          · rw [← h]; exact hkr e' he'
        rcases valid_and_height_balance tk pm nm hvl hvr' hkl hkr' (by omega) (by omega) with
          ⟨hvb, hhb1, hhb2, hhb3⟩
        refine ⟨hvb, ?_, by omega, by omega⟩
        by_cases hbal' : (addKey k pos m r).val.height ≤ l.height + 1
        · have := hhb3 (by omega) hbal'; omega
        · omega
      · simp only [h1, h2, ↓reduceIte, Timed.val_tick, Timed.steps_tick, height_node, height_mkNode]
        exact ⟨⟨⟨hlo, hro, hkl, hkr⟩, metaOk_mkNode hml hmr, ⟨hbl, hbr, hlr, hrl⟩⟩,
          by omega, by omega, by omega⟩

/-- Lookup semantics of `addKey`. -/
theorem lookup_addKey (k : LineDir) (pos : Bool) (m : ℕ) {t : AugAVL} (hv : t.Valid)
    (q : LineDir) :
    lookup q (addKey k pos m t).val =
      if q = k then
        let old := lookup k t
        (if pos then old.1 + m else old.1, if pos then old.2 else old.2 + m)
      else lookup q t := by
  induction t with
  | nil =>
    simp only [addKey, Timed.val_tick, mkNode, lookup]
    by_cases hqk : q = k
    · subst hqk; simp
    · simp only [hqk, ↓reduceIte]
      rcases lt_or_gt_of_ne hqk with h | h
      · simp [h]
      · simp [not_lt.mpr (le_of_lt h), h]
  | node tk pm nm ht sz ps ns l r ihl ihr =>
    rcases hv with ⟨⟨hlo, hro, hkl, hkr⟩, ⟨hml, hmr, _, _, _, _⟩, ⟨hbl, hbr, hlr, hrl⟩⟩
    have hvl : l.Valid := ⟨hlo, hml, hbl⟩
    have hvr : r.Valid := ⟨hro, hmr, hbr⟩
    unfold addKey
    by_cases h1 : k < tk
    · simp only [h1, ↓reduceIte, Timed.val_charge, Timed.val_map]
      rcases addKey_spec k pos m hvl with ⟨hvl', hhl1, hhl2, _⟩
      have hkl' : ∀ e ∈ (addKey k pos m l).val.toList, e.1 < tk := fun e he => by
        rcases mem_toList_addKey k pos m l e he with h | ⟨e', he', h⟩
        · rw [h]; exact h1
        · rw [← h]; exact hkl e' he'
      have hbal_v := (valid_and_height_balance tk pm nm hvl' hvr hkl' hkr
        (by omega) (by omega)).1
      have hmk_o : (mkNode tk pm nm (addKey k pos m l).val r).Ordered :=
        ordered_mkNode hvl'.1 hro hkl' hkr
      rw [lookup_eq_of_toList_eq hbal_v.1 hmk_o (toList_balance _ _ _ _ _) q]
      simp only [mkNode, lookup]
      by_cases hqlt : q < tk
      · simp only [hqlt, ↓reduceIte, ihl hvl, h1]
      · have hqne : q ≠ k := fun h => hqlt (h ▸ h1)
        simp only [hqlt, hqne, ↓reduceIte]
    · by_cases h2 : tk < k
      · simp only [h1, h2, ↓reduceIte, Timed.val_charge, Timed.val_map]
        rcases addKey_spec k pos m hvr with ⟨hvr', hhr1, hhr2, _⟩
        have hkr' : ∀ e ∈ (addKey k pos m r).val.toList, tk < e.1 := fun e he => by
          rcases mem_toList_addKey k pos m r e he with h | ⟨e', he', h⟩
          · rw [h]; exact h2
          · rw [← h]; exact hkr e' he'
        have hbal_v := (valid_and_height_balance tk pm nm hvl hvr' hkl hkr'
          (by omega) (by omega)).1
        have hmk_o : (mkNode tk pm nm l (addKey k pos m r).val).Ordered :=
          ordered_mkNode hlo hvr'.1 hkl hkr'
        rw [lookup_eq_of_toList_eq hbal_v.1 hmk_o (toList_balance _ _ _ _ _) q]
        simp only [mkNode, lookup]
        by_cases hqlt : q < tk
        · have hqne : q ≠ k := fun h => (lt_asymm h2) (h ▸ hqlt)
          simp only [hqlt, hqne, ↓reduceIte]
        · by_cases hqgt : tk < q
          · simp only [hqlt, hqgt, ↓reduceIte, ihr hvr, h1, h2]
          · have hqeq : q = tk := le_antisymm (not_lt.mp hqgt) (not_lt.mp hqlt)
            have hqne : q ≠ k := fun h => (ne_of_lt h2) (hqeq.symm.trans h)
            simp only [hqlt, hqgt, hqne, ↓reduceIte]
      · have hkeq : k = tk := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst hkeq
        simp only [h1, ↓reduceIte, Timed.val_tick, mkNode, lookup]
        by_cases hqlt : q < k
        · simp [hqlt, ne_of_lt hqlt]
        · by_cases hqgt : k < q
          · simp [hqlt, hqgt, ne_of_gt hqgt]
          · have hqeq : q = k := le_antisymm (not_lt.mp hqgt) (not_lt.mp hqlt)
            subst hqeq
            simp

/-- Step-counted extraction of the minimum-key entry from a nonempty AVL tree. -/
@[expose] def extractMin : AugAVL → Timed (Option ((LineDir × ℕ × ℕ) × AugAVL))
  | .nil => Timed.tick 1 none
  | .node k pm nm _ _ _ _ .nil r => Timed.tick 1 (some ((k, pm, nm), r))
  | .node k pm nm _ _ _ _ l@(.node _ _ _ _ _ _ _ _ _) r =>
    Timed.charge 1 ((extractMin l).map fun res =>
      match res with
      | none => some ((k, pm, nm), r)
      | some (entry, l') => some (entry, balance k pm nm l' r))

/-- Specification of `extractMin` on any nonempty valid AVL tree. -/
theorem extractMin_spec {t : AugAVL} (hv : t.Valid) (hne : t ≠ .nil) :
    ∃ entry t',
      (extractMin t).val = some (entry, t') ∧
      t.toList = entry :: t'.toList ∧
      t'.Valid ∧
      t.height ≤ t'.height + 1 ∧
      t'.height ≤ t.height ∧
      (extractMin t).steps ≤ t.height + 1 := by
  induction t with
  | nil => exact absurd rfl hne
  | node k pm nm ht sz ps ns l r ihl _ =>
    rcases hv with ⟨⟨hlo, hro, hkl, hkr⟩, ⟨hml, hmr, hht, _, _, _⟩, ⟨hbl, hbr, hlr, hrl⟩⟩
    cases l with
    | nil =>
      simp only [height_nil] at hht hlr hrl
      refine ⟨(k, pm, nm), r, by simp [extractMin], by simp, ⟨hro, hmr, hbr⟩,
        by simp only [height_node]; omega, by simp only [height_node]; omega,
        by simp [extractMin, hht]⟩
    | node lk lpm lnm lh ls lps lns ll lr =>
      have hvl : (AugAVL.node lk lpm lnm lh ls lps lns ll lr).Valid := ⟨hlo, hml, hbl⟩
      rcases ihl hvl (by simp) with ⟨entry, l', hval, hlist, hvl', hhl1, hhl2, hsl⟩
      have hkl' : ∀ e ∈ l'.toList, e.1 < k := fun e he =>
        hkl e (by rw [hlist]; exact List.mem_cons_of_mem _ he)
      have hvr : r.Valid := ⟨hro, hmr, hbr⟩
      rcases valid_and_height_balance k pm nm hvl' hvr hkl' hkr (by omega) (by omega) with
        ⟨hvb, hhb1, hhb2, hhb3⟩
      refine ⟨entry, balance k pm nm l' r, ?_, ?_, hvb, ?_, ?_, ?_⟩
      · simp [extractMin, hval]
      · rw [toList_node, hlist, toList_balance]; rfl
      · simp only [height_node] at hht hhl1 hhl2 hhb1 hhb2 hhb3 hlr hrl ⊢
        by_cases hbal' : r.height ≤ l'.height + 1
        · have := hhb3 (by omega) hbal'; omega
        · omega
      · simp only [height_node] at hht hhl1 hhl2 hhb1 hhb2 ⊢; omega
      · simp only [extractMin, Timed.steps_charge, Timed.steps_map, height_node] at hsl hht ⊢; omega

/-- Helper deleting the root node of `mkNode _ _ _ l r` via `extractMin r`. -/
@[expose] def mergeChildren (l r : AugAVL) : Timed AugAVL :=
  match r with
  | .nil => Timed.tick 1 l
  | .node _ _ _ _ _ _ _ _ _ =>
    Timed.charge 1 ((extractMin r).map fun res =>
      match res with
      | none => l
      | some ((rk, rpm, rnm), r') => balance rk rpm rnm l r')

private theorem mergeChildren_spec {k : LineDir} {l r : AugAVL}
    (hl : l.Valid) (hr : r.Valid)
    (hkl : ∀ e ∈ l.toList, e.1 < k) (hkr : ∀ e ∈ r.toList, k < e.1)
    (hlr : l.height ≤ r.height + 1) (hrl : r.height ≤ l.height + 1) :
    (mergeChildren l r).val.Valid ∧
      (mergeChildren l r).val.toList = l.toList ++ r.toList ∧
      max l.height r.height ≤ (mergeChildren l r).val.height ∧
      (mergeChildren l r).val.height ≤ max l.height r.height + 1 ∧
      (mergeChildren l r).steps ≤ r.height + 2 := by
  cases r with
  | nil =>
    simp only [mergeChildren, Timed.val_tick, Timed.steps_tick, toList_nil, List.append_nil,
      height_nil] at hlr hrl ⊢
    exact ⟨hl, trivial, by omega, by omega, by omega⟩
  | node rk rpm rnm rh rs rps rns rl rr =>
    rcases extractMin_spec hr (by simp) with
      ⟨⟨mk, mpm, mnm⟩, r', hval, hlist, hvr', hhr1, hhr2, hsr⟩
    have htk_lt_mk : k < mk := hkr (mk, mpm, mnm) (by rw [hlist]; simp)
    have hkl' : ∀ e ∈ l.toList, e.1 < mk := fun e he => lt_trans (hkl e he) htk_lt_mk
    have hkr' : ∀ e ∈ r'.toList, mk < e.1 := by
      have hp := pairwise_toList_of_ordered hr.1
      rw [hlist, List.pairwise_cons] at hp
      exact hp.1
    rcases valid_and_height_balance mk mpm mnm hl hvr' hkl' hkr' (by omega) (by omega) with
      ⟨hvb, hhb1, hhb2, hhb3⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [mergeChildren, hval] using hvb
    · simp only [mergeChildren, Timed.val_charge, Timed.val_map, hval, toList_balance, hlist]
    · simp only [mergeChildren, Timed.val_charge, Timed.val_map, hval, height_node]
        at hhr1 hhr2 hhb1 hhb2 hhb3 hlr hrl ⊢
      by_cases hbal' : l.height ≤ r'.height + 1
      · have := hhb3 hbal' (by omega); omega
      · omega
    · simp only [mergeChildren, Timed.val_charge, Timed.val_map, hval, height_node]
        at hhr1 hhr2 hhb1 hhb2 hlr hrl ⊢
      omega
    · simp only [mergeChildren, Timed.steps_charge, Timed.steps_map, height_node] at hsr ⊢
      omega

/-- Step-counted decrement/deletion of multiplicity `m` at `(k, pos)`: removes the node when both
multiplicities reach `0` and rebalances in `O(log |t|)` steps. -/
@[expose] def subKey (k : LineDir) (pos : Bool) (m : ℕ) : AugAVL → Timed AugAVL
  | .nil => Timed.tick 1 .nil
  | .node tk pm nm _ _ _ _ l r =>
    if k < tk then
      Timed.charge 1 ((subKey k pos m l).map fun l' => balance tk pm nm l' r)
    else if tk < k then
      Timed.charge 1 ((subKey k pos m r).map fun r' => balance tk pm nm l r')
    else
      let pm' := if pos then pm - m else pm
      let nm' := if pos then nm else nm - m
      if pm' = 0 ∧ nm' = 0 then
        mergeChildren l r
      else
        Timed.tick 1 (mkNode tk pm' nm' l r)

private theorem mem_toList_subKey_cases (k : LineDir) (pos : Bool) (m : ℕ) {t : AugAVL}
    (hv : t.Valid) (e : LineDir × ℕ × ℕ) (he : e ∈ (subKey k pos m t).val.toList) :
    e ∈ t.toList ∨ (0 < e.2.1 + e.2.2 ∧ ∃ e' ∈ t.toList, e'.1 = e.1) := by
  induction t with
  | nil => simp [subKey] at he
  | node tk pm nm _ _ _ _ l r ihl ihr =>
    rcases hv with ⟨⟨hlo, hro, hkl, hkr⟩, ⟨hml, hmr, _, _, _, _⟩, ⟨hbl, hbr, hlr, hrl⟩⟩
    have hvl : l.Valid := ⟨hlo, hml, hbl⟩
    have hvr : r.Valid := ⟨hro, hmr, hbr⟩
    unfold subKey at he
    by_cases h1 : k < tk
    · simp only [h1, ↓reduceIte, Timed.val_charge, Timed.val_map, toList_balance,
        List.mem_append, List.mem_cons] at he
      rcases he with he | rfl | he
      · rcases ihl hvl he with h | ⟨hpos, e', he', h⟩
        · exact Or.inl (by simp [h])
        · exact Or.inr ⟨hpos, e', by simp [he'], h⟩
      · exact Or.inl (by simp)
      · exact Or.inl (by simp [he])
    · by_cases h2 : tk < k
      · simp only [h1, h2, ↓reduceIte, Timed.val_charge, Timed.val_map, toList_balance,
          List.mem_append, List.mem_cons] at he
        rcases he with he | rfl | he
        · exact Or.inl (by simp [he])
        · exact Or.inl (by simp)
        · rcases ihr hvr he with h | ⟨hpos, e', he', h⟩
          · exact Or.inl (by simp [h])
          · exact Or.inr ⟨hpos, e', by simp [he'], h⟩
      · simp only [h1, h2, ↓reduceIte] at he
        by_cases h3 : (if pos then pm - m else pm) = 0 ∧ (if pos then nm else nm - m) = 0
        · simp only [h3, and_self, ↓reduceIte] at he
          rw [(mergeChildren_spec hvl hvr hkl hkr hlr hrl).2.1, List.mem_append] at he
          rcases he with he | he
          · exact Or.inl (by simp [he])
          · exact Or.inl (by simp [he])
        · simp only [h3, ↓reduceIte, Timed.val_tick, toList_mkNode, List.mem_append,
            List.mem_cons] at he
          rcases he with he | rfl | he
          · exact Or.inl (by simp [he])
          · exact Or.inr ⟨by dsimp only; omega, (tk, pm, nm), by simp, rfl⟩
          · exact Or.inl (by simp [he])

/-- Every key remaining after `subKey` was already present in `t`. -/
theorem mem_toList_subKey (k : LineDir) (pos : Bool) (m : ℕ) {t : AugAVL} (hv : t.Valid)
    (e : LineDir × ℕ × ℕ) (he : e ∈ (subKey k pos m t).val.toList) :
    ∃ e' ∈ t.toList, e'.1 = e.1 := by
  rcases mem_toList_subKey_cases k pos m hv e he with h | ⟨_, h⟩
  · exact ⟨e, h, rfl⟩
  · exact h

/-- `subKey` preserves positive total multiplicity on valid trees (zeroed nodes are removed). -/
theorem forall_pos_subKey {k : LineDir} {pos : Bool} {m : ℕ}
    {t : AugAVL} (hv : t.Valid) (hp : ∀ e ∈ t.toList, 0 < e.2.1 + e.2.2) :
    ∀ e ∈ (subKey k pos m t).val.toList, 0 < e.2.1 + e.2.2 := by
  intro e he
  rcases mem_toList_subKey_cases k pos m hv e he with h | ⟨h, _⟩
  · exact hp e h
  · exact h

/-- `subKey` preserves `Valid`, decreases height by at most `1`, and uses at most `t.height + 2`
steps. -/
theorem subKey_spec (k : LineDir) (pos : Bool) (m : ℕ) {t : AugAVL} (hv : t.Valid) :
    (subKey k pos m t).val.Valid ∧
      t.height ≤ (subKey k pos m t).val.height + 1 ∧
      (subKey k pos m t).val.height ≤ t.height ∧
      (subKey k pos m t).steps ≤ t.height + 2 := by
  induction t with
  | nil =>
    refine ⟨⟨trivial, trivial, trivial⟩, by simp [subKey], by simp [subKey], by simp [subKey]⟩
  | node tk pm nm ht sz ps ns l r ihl ihr =>
    rcases hv with ⟨⟨hlo, hro, hkl, hkr⟩, ⟨hml, hmr, hht, _, _, _⟩, ⟨hbl, hbr, hlr, hrl⟩⟩
    have hvl : l.Valid := ⟨hlo, hml, hbl⟩
    have hvr : r.Valid := ⟨hro, hmr, hbr⟩
    unfold subKey
    by_cases h1 : k < tk
    · simp only [h1, ↓reduceIte, Timed.val_charge, Timed.val_map, Timed.steps_charge,
        Timed.steps_map, height_node]
      rcases ihl hvl with ⟨hvl', hhl1, hhl2, hsl⟩
      have hkl' : ∀ e ∈ (subKey k pos m l).val.toList, e.1 < tk := fun e he => by
        rcases mem_toList_subKey k pos m hvl e he with ⟨e', he', h⟩
        rw [← h]; exact hkl e' he'
      rcases valid_and_height_balance tk pm nm hvl' hvr hkl' hkr (by omega) (by omega) with
        ⟨hvb, hhb1, hhb2, hhb3⟩
      refine ⟨hvb, ?_, by omega, by omega⟩
      by_cases hbal' : r.height ≤ (subKey k pos m l).val.height + 1
      · have := hhb3 (by omega) hbal'; omega
      · omega
    · by_cases h2 : tk < k
      · simp only [h1, h2, ↓reduceIte, Timed.val_charge, Timed.val_map, Timed.steps_charge,
          Timed.steps_map, height_node]
        rcases ihr hvr with ⟨hvr', hhr1, hhr2, hsr⟩
        have hkr' : ∀ e ∈ (subKey k pos m r).val.toList, tk < e.1 := fun e he => by
          rcases mem_toList_subKey k pos m hvr e he with ⟨e', he', h⟩
          rw [← h]; exact hkr e' he'
        rcases valid_and_height_balance tk pm nm hvl hvr' hkl hkr' (by omega) (by omega) with
          ⟨hvb, hhb1, hhb2, hhb3⟩
        refine ⟨hvb, ?_, by omega, by omega⟩
        by_cases hbal' : l.height ≤ (subKey k pos m r).val.height + 1
        · have := hhb3 hbal' (by omega); omega
        · omega
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : (if pos then pm - m else pm) = 0 ∧ (if pos then nm else nm - m) = 0
        · simp only [h3, and_self, ↓reduceIte, height_node]
          rcases mergeChildren_spec hvl hvr hkl hkr hlr hrl with ⟨hvm, _, hhm1, hhm2, hsm⟩
          exact ⟨hvm, by omega, by omega, by omega⟩
        · simp only [h3, ↓reduceIte, Timed.val_tick, Timed.steps_tick, height_node, height_mkNode]
          exact ⟨⟨⟨hlo, hro, hkl, hkr⟩, metaOk_mkNode hml hmr, ⟨hbl, hbr, hlr, hrl⟩⟩,
            by omega, by omega, by omega⟩

/-- Lookup semantics of `subKey`. -/
theorem lookup_subKey (k : LineDir) (pos : Bool) (m : ℕ) {t : AugAVL} (hv : t.Valid)
    (q : LineDir) :
    lookup q (subKey k pos m t).val =
      if q = k then
        let old := lookup k t
        (if pos then old.1 - m else old.1, if pos then old.2 else old.2 - m)
      else lookup q t := by
  induction t with
  | nil =>
    simp only [subKey, Timed.val_tick, lookup]
    split_ifs <;> simp
  | node tk pm nm ht sz ps ns l r ihl ihr =>
    rcases hv with ⟨⟨hlo, hro, hkl, hkr⟩, ⟨hml, hmr, _, _, _, _⟩, ⟨hbl, hbr, hlr, hrl⟩⟩
    have hvl : l.Valid := ⟨hlo, hml, hbl⟩
    have hvr : r.Valid := ⟨hro, hmr, hbr⟩
    unfold subKey
    by_cases h1 : k < tk
    · simp only [h1, ↓reduceIte, Timed.val_charge, Timed.val_map]
      rcases subKey_spec k pos m hvl with ⟨hvl', hhl1, hhl2, _⟩
      have hkl' : ∀ e ∈ (subKey k pos m l).val.toList, e.1 < tk := fun e he => by
        rcases mem_toList_subKey k pos m hvl e he with ⟨e', he', h⟩
        rw [← h]; exact hkl e' he'
      have hbal_v := (valid_and_height_balance tk pm nm hvl' hvr hkl' hkr
        (by omega) (by omega)).1
      have hmk_o : (mkNode tk pm nm (subKey k pos m l).val r).Ordered :=
        ordered_mkNode hvl'.1 hro hkl' hkr
      rw [lookup_eq_of_toList_eq hbal_v.1 hmk_o (toList_balance _ _ _ _ _) q]
      simp only [mkNode, lookup]
      by_cases hqlt : q < tk
      · simp only [hqlt, ↓reduceIte, ihl hvl, h1]
      · have hqne : q ≠ k := fun h => hqlt (h ▸ h1)
        simp only [hqlt, hqne, ↓reduceIte]
    · by_cases h2 : tk < k
      · simp only [h1, h2, ↓reduceIte, Timed.val_charge, Timed.val_map]
        rcases subKey_spec k pos m hvr with ⟨hvr', hhr1, hhr2, _⟩
        have hkr' : ∀ e ∈ (subKey k pos m r).val.toList, tk < e.1 := fun e he => by
          rcases mem_toList_subKey k pos m hvr e he with ⟨e', he', h⟩
          rw [← h]; exact hkr e' he'
        have hbal_v := (valid_and_height_balance tk pm nm hvl hvr' hkl hkr'
          (by omega) (by omega)).1
        have hmk_o : (mkNode tk pm nm l (subKey k pos m r).val).Ordered :=
          ordered_mkNode hlo hvr'.1 hkl hkr'
        rw [lookup_eq_of_toList_eq hbal_v.1 hmk_o (toList_balance _ _ _ _ _) q]
        simp only [mkNode, lookup]
        by_cases hqlt : q < tk
        · have hqne : q ≠ k := fun h => (lt_asymm h2) (h ▸ hqlt)
          simp only [hqlt, hqne, ↓reduceIte]
        · by_cases hqgt : tk < q
          · simp only [hqlt, hqgt, ↓reduceIte, ihr hvr, h1, h2]
          · have hqeq : q = tk := le_antisymm (not_lt.mp hqgt) (not_lt.mp hqlt)
            have hqne : q ≠ k := fun h => (ne_of_lt h2) (hqeq.symm.trans h)
            simp only [hqlt, hqgt, hqne, ↓reduceIte]
      · have hkeq : k = tk := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst hkeq
        simp only [h1, ↓reduceIte]
        by_cases h3 : (if pos then pm - m else pm) = 0 ∧ (if pos then nm else nm - m) = 0
        · simp only [h3, and_self, ↓reduceIte]
          rcases h3 with ⟨hpm0, hnm0⟩
          rcases mergeChildren_spec hvl hvr hkl hkr hlr hrl with ⟨hvm, hlist, _, _, _⟩
          by_cases hqeq : q = k
          · subst hqeq
            have hnot : ∀ a b, (q, a, b) ∉ (mergeChildren l r).val.toList := by
              intro a b hm
              rw [hlist, List.mem_append] at hm
              rcases hm with hm | hm
              · exact lt_irrefl q (hkl _ hm)
              · exact lt_irrefl q (hkr _ hm)
            have hzero : lookup q (mergeChildren l r).val = (0, 0) := by
              rcases lookup_char hvm.1 q with ⟨h0, _⟩ | ⟨a, b, _, hm⟩
              · exact h0
              · exact absurd hm (hnot a b)
            simp [hzero, lookup, hpm0, hnm0]
          · simp only [hqeq, ↓reduceIte]
            have hnodeOrd : (AugAVL.node k pm nm ht sz ps ns l r).Ordered := ⟨hlo, hro, hkl, hkr⟩
            refine lookup_eq_of_mem_iff hvm.1 hnodeOrd q fun a b => ?_
            rw [hlist, toList_node]
            simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, hqeq, false_and, false_or]
        · simp only [h3, ↓reduceIte, Timed.val_tick, mkNode, lookup]
          by_cases hqlt : q < k
          · simp [hqlt, ne_of_lt hqlt]
          · by_cases hqgt : k < q
            · simp [hqlt, hqgt, ne_of_gt hqgt]
            · have hqeq : q = k := le_antisymm (not_lt.mp hqgt) (not_lt.mp hqlt)
              subst hqeq
              simp

/-! ### Step-counted `k`-th key lookup and single-descent `splitAt` query (`O(log |t|)`) -/

/-- Order-statistic lookup: retrieve the `idx`-th key (0-indexed) in `O(log |t|)` steps. -/
@[expose] def kthKey (idx : ℕ) : AugAVL → Timed (Option LineDir)
  | .nil => Timed.tick 1 none
  | .node k _ _ _ _ _ _ l r =>
    if idx < l.size then
      Timed.charge 1 (kthKey idx l)
    else if idx = l.size then
      Timed.tick 1 (some k)
    else
      Timed.charge 1 (kthKey (idx - l.size - 1) r)

/-- Exactness and `O(t.height)` step bound of `kthKey`. -/
theorem kthKey_spec {t : AugAVL} (hm : t.MetaOk) (idx : ℕ) :
    (kthKey idx t).val = (t.toList[idx]?).map Prod.fst ∧
      (kthKey idx t).steps ≤ t.height + 1 := by
  induction t generalizing idx with
  | nil => simp [kthKey]
  | node k pm nm ht sz ps ns l r ihl ihr =>
    rcases hm with ⟨hml, hmr, hht, _, _, _⟩
    have hlenl : l.toList.length = l.size := length_toList_eq_size hml
    unfold kthKey
    split_ifs with h1 h2
    · rcases ihl hml idx with ⟨hv, hs⟩
      refine ⟨?_, ?_⟩
      · simp only [Timed.val_charge, hv, toList_node,
          List.getElem?_append_left (by omega : idx < l.toList.length)]
      · simp only [Timed.steps_charge, height_node]; omega
    · subst h2
      refine ⟨?_, ?_⟩
      · simp only [Timed.val_tick, toList_node]
        rw [List.getElem?_append_right (by omega : l.toList.length ≤ l.size)]
        simp [hlenl]
      · simp [hht]
    · rcases ihr hmr (idx - l.size - 1) with ⟨hv, hs⟩
      refine ⟨?_, ?_⟩
      · simp only [Timed.val_charge, hv, toList_node]
        rw [List.getElem?_append_right (by omega : l.toList.length ≤ idx)]
        have hpos : idx - l.toList.length = (idx - l.size - 1) + 1 := by omega
        rw [hpos, List.getElem?_cons_succ]
      · simp only [Timed.steps_charge, height_node]; omega

/-- Result of a single-descent `splitAt d t` query:
sums of positive- and negative-direction vectors strictly left of `d`, at `d`, and strictly
right of `d`. -/
@[ext]
structure SplitSum where
  /-- Sum of `+key` vectors over `key < d`. -/
  ltPos : GridPos
  /-- Sum of `-key` vectors over `key < d`. -/
  ltNeg : GridPos
  /-- `+d` vector at key `d` (or `(0, 0)` if absent). -/
  eqPos : GridPos
  /-- `-d` vector at key `d` (or `(0, 0)` if absent). -/
  eqNeg : GridPos
  /-- Sum of `+key` vectors over `d < key`. -/
  gtPos : GridPos
  /-- Sum of `-key` vectors over `d < key`. -/
  gtNeg : GridPos

/-- Single-descent half-space vector-sum query in `O(t.height)` steps (`main.tex:241-245`). -/
@[expose] def splitAt (d : LineDir) : AugAVL → Timed SplitSum
  | .nil => Timed.tick 1 ⟨(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)⟩
  | .node k pm nm _ _ _ _ l r =>
    if d < k then
      Timed.charge 1 ((splitAt d l).map fun s =>
        ⟨s.ltPos, s.ltNeg, s.eqPos, s.eqNeg,
          vecAdd s.gtPos (vecAdd (nodePosVec k pm) r.posSum),
          vecAdd s.gtNeg (vecAdd (nodeNegVec k nm) r.negSum)⟩)
    else if k < d then
      Timed.charge 1 ((splitAt d r).map fun s =>
        ⟨vecAdd (vecAdd l.posSum (nodePosVec k pm)) s.ltPos,
          vecAdd (vecAdd l.negSum (nodeNegVec k nm)) s.ltNeg,
          s.eqPos, s.eqNeg, s.gtPos, s.gtNeg⟩)
    else
      Timed.tick 1 ⟨l.posSum, l.negSum, nodePosVec k pm, nodeNegVec k nm, r.posSum, r.negSum⟩

/-- Filtered list positive sum over entries satisfying `p`. -/
@[expose] def listPosSumFilter (p : LineDir → Bool) (xs : List (LineDir × ℕ × ℕ)) : GridPos :=
  listPosSum (xs.filter fun e => p e.1)

/-- Expansion of `listPosSumFilter` via `List.filter`. -/
theorem listPosSumFilter_eq (p : LineDir → Bool) (xs : List (LineDir × ℕ × ℕ)) :
    listPosSumFilter p xs = listPosSum (xs.filter fun e => p e.1) := rfl

/-- Filtered list negative sum over entries satisfying `p`. -/
@[expose] def listNegSumFilter (p : LineDir → Bool) (xs : List (LineDir × ℕ × ℕ)) : GridPos :=
  listNegSum (xs.filter fun e => p e.1)

/-- Expansion of `listNegSumFilter` via `List.filter`. -/
theorem listNegSumFilter_eq (p : LineDir → Bool) (xs : List (LineDir × ℕ × ℕ)) :
    listNegSumFilter p xs = listNegSum (xs.filter fun e => p e.1) := rfl

private theorem filter_eq_nil_of_all_false {α : Type*} {p : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = false) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem filter_eq_self_of_all_true {α : Type*} {p : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Exactness and `O(t.height)` step bound for `splitAt`. -/
theorem splitAt_spec (d : LineDir) {t : AugAVL} (ho : t.Ordered) (hm : t.MetaOk) :
    let res := (splitAt d t).val
    res.ltPos = listPosSumFilter (fun k => decide (k < d)) t.toList ∧
    res.ltNeg = listNegSumFilter (fun k => decide (k < d)) t.toList ∧
    res.eqPos = listPosSumFilter (fun k => decide (k = d)) t.toList ∧
    res.eqNeg = listNegSumFilter (fun k => decide (k = d)) t.toList ∧
    res.gtPos = listPosSumFilter (fun k => decide (d < k)) t.toList ∧
    res.gtNeg = listNegSumFilter (fun k => decide (d < k)) t.toList ∧
    (splitAt d t).steps ≤ t.height + 1 := by
  induction t with
  | nil =>
    simp [splitAt, listPosSumFilter, listNegSumFilter]
  | node k pm nm ht sz ps ns l r ihl ihr =>
    rcases ho with ⟨hlo, hro, hkl, hkr⟩
    rcases hm with ⟨hml, hmr, hht, _, _, _⟩
    have hlS := metaOk_sums hml
    have hrS := metaOk_sums hmr
    unfold splitAt
    by_cases h1 : d < k
    · simp only [h1, ↓reduceIte, Timed.val_charge, Timed.val_map, Timed.steps_charge,
        Timed.steps_map, height_node]
      rcases ihl hlo hml with ⟨hltp, hltn, heqp, heqn, hgtp, hgtn, hsl⟩
      have hr_lt : r.toList.filter (fun e => decide (e.1 < d)) = [] :=
        filter_eq_nil_of_all_false fun e he =>
          decide_eq_false (not_lt.mpr (le_of_lt (lt_trans h1 (hkr e he))))
      have hr_eq : r.toList.filter (fun e => decide (e.1 = d)) = [] :=
        filter_eq_nil_of_all_false fun e he =>
          decide_eq_false (ne_of_gt (lt_trans h1 (hkr e he)))
      have hr_gt : r.toList.filter (fun e => decide (d < e.1)) = r.toList :=
        filter_eq_self_of_all_true fun e he =>
          decide_eq_true (lt_trans h1 (hkr e he))
      have hk_lt : decide (k < d) = false := decide_eq_false (not_lt.mpr (le_of_lt h1))
      have hk_eq : decide (k = d) = false := decide_eq_false (ne_of_gt h1)
      have hk_gt : decide (d < k) = true := decide_eq_true h1
      simp only [listPosSumFilter, listNegSumFilter, toList_node, List.filter_append,
        List.filter_cons, hk_lt, hk_eq, hk_gt, hr_lt, hr_eq, hr_gt, Bool.false_eq_true, ↓reduceIte,
        listPosSum_append, listNegSum_append, listPosSum, listNegSum,
        hltp, hltn, heqp, heqn, hgtp, hgtn, hrS.1, hrS.2, vecAdd_zero_right]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, by omega⟩
    · by_cases h2 : k < d
      · simp only [h1, h2, ↓reduceIte, Timed.val_charge, Timed.val_map, Timed.steps_charge,
          Timed.steps_map, height_node]
        rcases ihr hro hmr with ⟨hltp, hltn, heqp, heqn, hgtp, hgtn, hsr⟩
        have hl_lt : l.toList.filter (fun e => decide (e.1 < d)) = l.toList :=
          filter_eq_self_of_all_true fun e he =>
            decide_eq_true (lt_trans (hkl e he) h2)
        have hl_eq : l.toList.filter (fun e => decide (e.1 = d)) = [] :=
          filter_eq_nil_of_all_false fun e he =>
            decide_eq_false (ne_of_lt (lt_trans (hkl e he) h2))
        have hl_gt : l.toList.filter (fun e => decide (d < e.1)) = [] :=
          filter_eq_nil_of_all_false fun e he =>
            decide_eq_false (not_lt.mpr (le_of_lt (lt_trans (hkl e he) h2)))
        have hk_lt : decide (k < d) = true := decide_eq_true h2
        have hk_eq : decide (k = d) = false := decide_eq_false (ne_of_lt h2)
        have hk_gt : decide (d < k) = false := decide_eq_false (not_lt.mpr (le_of_lt h2))
        simp only [listPosSumFilter, listNegSumFilter, toList_node, List.filter_append,
          List.filter_cons, hk_lt, hk_eq, hk_gt, hl_lt, hl_eq, hl_gt, Bool.false_eq_true,
          ↓reduceIte, listPosSum_append, listNegSum_append, listPosSum, listNegSum,
          hltp, hltn, heqp, heqn, hgtp, hgtn, hlS.1, hlS.2, vecAdd_assoc, vecAdd_zero_left]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, by omega⟩
      · have hkeq : k = d := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        subst hkeq
        simp only [h1, ↓reduceIte, Timed.val_tick, Timed.steps_tick, height_node]
        have hl_lt : l.toList.filter (fun e => decide (e.1 < k)) = l.toList :=
          filter_eq_self_of_all_true fun e he => decide_eq_true (hkl e he)
        have hl_eq : l.toList.filter (fun e => decide (e.1 = k)) = [] :=
          filter_eq_nil_of_all_false fun e he => decide_eq_false (ne_of_lt (hkl e he))
        have hl_gt : l.toList.filter (fun e => decide (k < e.1)) = [] :=
          filter_eq_nil_of_all_false fun e he => decide_eq_false (not_lt.mpr (le_of_lt (hkl e he)))
        have hr_lt : r.toList.filter (fun e => decide (e.1 < k)) = [] :=
          filter_eq_nil_of_all_false fun e he => decide_eq_false (not_lt.mpr (le_of_lt (hkr e he)))
        have hr_eq : r.toList.filter (fun e => decide (e.1 = k)) = [] :=
          filter_eq_nil_of_all_false fun e he => decide_eq_false (ne_of_gt (hkr e he))
        have hr_gt : r.toList.filter (fun e => decide (k < e.1)) = r.toList :=
          filter_eq_self_of_all_true fun e he => decide_eq_true (hkr e he)
        simp only [listPosSumFilter, listNegSumFilter, toList_node, List.filter_append,
          List.filter_cons, lt_irrefl, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          hl_lt, hl_eq, hl_gt, hr_lt, hr_eq, hr_gt, listPosSum_append, listNegSum_append,
          listPosSum, listNegSum, hlS.1, hlS.2, hrS.1, hrS.2, vecAdd_zero_right, vecAdd_zero_left]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, by omega⟩

end AugAVL

end Papers.arxiv_2305_01015
