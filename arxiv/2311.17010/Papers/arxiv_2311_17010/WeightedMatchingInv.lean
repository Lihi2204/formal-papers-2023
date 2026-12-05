module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2311_17010.WeightedMatchingDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' Weighted Matching: Structural Invariants and Blossom Properties

Core structural invariants (`BlossomValid`, `TopInv`, `EdmondsBaseInv`, `EdmondsPhaseInv`),
near-perfect internal matching characterization (`blossom_near_perfect`), active blossom count
bound (`two_mul_activeBlossomCount_le`), and initialization lemmas for the flat primal-dual
Edmonds algorithm in `WeightedMatchingDefs.lean`.

## Main definitions

* `Papers.arxiv_2311_17010.IsActiveBlossom`: predicate that blossom ID `b` is active (`b < n`
  or `n ≤ b < n + blossoms.length` with `blossoms[b - n].active = true`).
* `Papers.arxiv_2311_17010.BlossomValid`, `TopInv`, `EdmondsBaseInv`, `EdmondsPhaseInv`:
  laminar blossom, dual feasibility, complementary slackness, parity, and alternating-forest
  invariants.

## Main results

* `Papers.arxiv_2311_17010.blossomDualSum_eq_zero_of_top_ne`: vertices in distinct top-level
  blossoms share no active blossom.
* `Papers.arxiv_2311_17010.blossom_near_perfect`: every active blossom has a unique base vertex
  and `|B| - 1` internal matched endpoints.
* `Papers.arxiv_2311_17010.two_mul_activeBlossomCount_le`: laminar bound
  `2 * activeBlossomCount s ≤ n`.
* `getD_eq_getElem_of_lt`, `getD_set_eq`, `getD_set_ne`, `getD_append_left`, `getD_append_right`,
  `getD_replicate`, `getD_range`, `getD_map_range`: indexed `List.getD` rewrite lemmas shared
  across the matching and polynomial-time correspondence modules.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Basic List / `getD` / `set` / `rotateLeft` Helpers -/

lemma getD_eq_getElem_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

lemma getD_set_eq {α : Type*} (l : List α) (i : ℕ) (a d : α) (hi : i < l.length) :
    (l.set i a).getD i d = a := by
  rw [getD_eq_getElem_of_lt _ i d (by simpa using hi), List.getElem_set_self]

lemma getD_set_ne {α : Type*} (l : List α) {i j : ℕ} (a d : α) (hne : i ≠ j) :
    (l.set i a).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_right {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma getD_replicate {α : Type*} (n i : ℕ) (a d : α) (hi : i < n) :
    (List.replicate n a).getD i d = a := by
  rw [getD_eq_getElem_of_lt _ i d (by simpa using hi), List.getElem_replicate]

lemma getD_range {n i : ℕ} (d : ℕ) (hi : i < n) :
    (List.range n).getD i d = i := by
  rw [getD_eq_getElem_of_lt _ i d (by simpa using hi), List.getElem_range]

lemma getD_map_range {α : Type*} (n i : ℕ) (f : ℕ → α) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [getD_eq_getElem_of_lt _ i d (by simpa using hi), List.getElem_map, List.getElem_range]

lemma length_rotateLeft {α : Type*} (l : List α) (j : ℕ) :
    (rotateLeft l j).length = l.length := by
  simp only [rotateLeft_eq, List.length_append, List.length_drop, List.length_take]
  omega

lemma perm_rotateLeft {α : Type*} (l : List α) (j : ℕ) :
    (rotateLeft l j).Perm l := by
  rw [rotateLeft_eq]
  exact List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop j l))

lemma nodup_rotateLeft {α : Type*} {l : List α} (h : l.Nodup) (j : ℕ) :
    (rotateLeft l j).Nodup :=
  (perm_rotateLeft l j).nodup_iff.mpr h

lemma getD_rotateLeft {α : Type*} (l : List α) (j m : ℕ) (d : α)
    (hj : j < l.length) (hm : m < l.length) :
    (rotateLeft l j).getD m d = l.getD ((j + m) % l.length) d := by
  have hlen : (rotateLeft l j).length = l.length := length_rotateLeft l j
  rw [getD_eq_getElem_of_lt _ m d (by omega)]
  rw [getD_eq_getElem_of_lt l ((j + m) % l.length) d (Nat.mod_lt _ (by omega))]
  simp only [rotateLeft_eq]
  by_cases hlt : m < (l.drop j).length
  · rw [List.getElem_append_left hlt, List.getElem_drop]
    have hsum : j + m < l.length := by simp only [List.length_drop] at hlt; omega
    congr 1
    exact (Nat.mod_eq_of_lt hsum).symm
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_take]
    simp only [List.length_drop] at hlt
    have hmod : (j + m) % l.length = m - (l.length - j) := by
      have h1 : j + m = l.length + (m - (l.length - j)) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    congr 1
    simp only [List.length_drop]
    exact hmod.symm

/-! ### Active Blossoms, Sub-Blossom Hierarchy, and Core Invariants -/

/-- Blossom ID `b` is active: either a singleton `b < n` or an active non-trivial blossom
`n ≤ b < n + blossoms.length`. -/
@[expose] def IsActiveBlossom (n : ℕ) (blossoms : List Blossom) (b : ℕ) : Prop :=
  b < n ∨ (n ≤ b ∧ b < n + blossoms.length ∧
    (blossoms.getD (b - n) defaultBlossom).active = true)

theorem isActiveBlossom_iff (n : ℕ) (blossoms : List Blossom) (b : ℕ) :
    IsActiveBlossom n blossoms b ↔
      b < n ∨ (n ≤ b ∧ b < n + blossoms.length ∧
        (blossoms.getD (b - n) defaultBlossom).active = true) :=
  Iff.rfl

/-- Number of active non-trivial blossoms in `s.blossoms`. -/
@[expose] def activeBlossomCount (s : EdmondsState) : ℕ :=
  (s.blossoms.filter fun B => B.active).length

theorem activeBlossomCount_eq (s : EdmondsState) :
    activeBlossomCount s = (s.blossoms.filter fun B => B.active).length :=
  rfl

/-- Number of vertices `< n` currently in `S`-blossoms (`label = 1`). -/
@[expose] def sVertCount (n : ℕ) (s : EdmondsState) : ℕ :=
  ((List.range n).filter fun v => s.label.getD (s.top.getD v v) 0 == 1).length

theorem sVertCount_eq (n : ℕ) (s : EdmondsState) :
    sVertCount n s =
      ((List.range n).filter fun v => s.label.getD (s.top.getD v v) 0 == 1).length :=
  rfl

/-- Number of unmatched vertices `< n` in `s.mate`. -/
@[expose] def unmatchedCount (n : ℕ) (s : EdmondsState) : ℕ :=
  ((List.range n).filter fun v => (s.mate.getD v none).isNone).length

theorem unmatchedCount_eq (n : ℕ) (s : EdmondsState) :
    unmatchedCount n s =
      ((List.range n).filter fun v => (s.mate.getD v none).isNone).length :=
  rfl

/-- Validity of a single active non-trivial blossom `B = s.blossoms[i]` (with ID `n + i`). -/
@[expose] def BlossomValid (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState) (i : ℕ) : Prop :=
  let B := s.blossoms.getD i defaultBlossom
  3 ≤ B.subs.length ∧ Odd B.subs.length ∧ B.edges.length = B.subs.length ∧
  B.subs.Nodup ∧
  (∀ b ∈ B.subs, b < n + i ∧ IsActiveBlossom n s.blossoms b) ∧
  (B.subs.Pairwise fun b₁ b₂ =>
    ∀ x, x ∈ vertsOf n s.blossoms b₁ → x ∉ vertsOf n s.blossoms b₂) ∧
  B.verts.Nodup ∧
  (∀ x, x ∈ B.verts ↔ ∃ b ∈ B.subs, x ∈ vertsOf n s.blossoms b) ∧
  (∀ m < B.subs.length,
    let (u, v) := B.edges.getD m (0, 0)
    u ∈ vertsOf n s.blossoms (B.subs.getD m 0) ∧
    v ∈ vertsOf n s.blossoms (B.subs.getD ((m + 1) % B.subs.length) 0) ∧
    reducedCost c s.y s.blossoms u v = 0) ∧
  (∀ t < B.subs.length / 2,
    let (u, v) := B.edges.getD (2 * t + 1) (0, 0)
    s.mate.getD u none = some v ∧ s.mate.getD v none = some u) ∧
  0 ≤ B.dual ∧ Even B.dual

theorem blossomValid_iff (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState) (i : ℕ) :
    BlossomValid n c s i ↔
      let B := s.blossoms.getD i defaultBlossom
      3 ≤ B.subs.length ∧ Odd B.subs.length ∧ B.edges.length = B.subs.length ∧
      B.subs.Nodup ∧
      (∀ b ∈ B.subs, b < n + i ∧ IsActiveBlossom n s.blossoms b) ∧
      (B.subs.Pairwise fun b₁ b₂ =>
        ∀ x, x ∈ vertsOf n s.blossoms b₁ → x ∉ vertsOf n s.blossoms b₂) ∧
      B.verts.Nodup ∧
      (∀ x, x ∈ B.verts ↔ ∃ b ∈ B.subs, x ∈ vertsOf n s.blossoms b) ∧
      (∀ m < B.subs.length,
        let (u, v) := B.edges.getD m (0, 0)
        u ∈ vertsOf n s.blossoms (B.subs.getD m 0) ∧
        v ∈ vertsOf n s.blossoms (B.subs.getD ((m + 1) % B.subs.length) 0) ∧
        reducedCost c s.y s.blossoms u v = 0) ∧
      (∀ t < B.subs.length / 2,
        let (u, v) := B.edges.getD (2 * t + 1) (0, 0)
        s.mate.getD u none = some v ∧ s.mate.getD v none = some u) ∧
      0 ≤ B.dual ∧ Even B.dual :=
  Iff.rfl

/-- Laminar top-level blossom partition invariant. -/
@[expose] def TopInv (n : ℕ) (s : EdmondsState) : Prop :=
  s.top.length = n ∧
  (∀ v < n, IsActiveBlossom n s.blossoms (s.top.getD v v) ∧
    v ∈ vertsOf n s.blossoms (s.top.getD v v)) ∧
  (∀ v < n, ∀ b, isTopBlossom n s b = true →
    v ∈ vertsOf n s.blossoms b → s.top.getD v v = b) ∧
  (∀ b, IsActiveBlossom n s.blossoms b →
    (isTopBlossom n s b = true ∧
      ∀ j < s.blossoms.length, (s.blossoms.getD j defaultBlossom).active = true →
        b ∉ (s.blossoms.getD j defaultBlossom).subs) ∨
    (isTopBlossom n s b = false ∧
      ∃! j, j < s.blossoms.length ∧ (s.blossoms.getD j defaultBlossom).active = true ∧
        b ∈ (s.blossoms.getD j defaultBlossom).subs))

theorem topInv_iff (n : ℕ) (s : EdmondsState) :
    TopInv n s ↔
      s.top.length = n ∧
      (∀ v < n, IsActiveBlossom n s.blossoms (s.top.getD v v) ∧
        v ∈ vertsOf n s.blossoms (s.top.getD v v)) ∧
      (∀ v < n, ∀ b, isTopBlossom n s b = true →
        v ∈ vertsOf n s.blossoms b → s.top.getD v v = b) ∧
      (∀ b, IsActiveBlossom n s.blossoms b →
        (isTopBlossom n s b = true ∧
          ∀ j < s.blossoms.length, (s.blossoms.getD j defaultBlossom).active = true →
            b ∉ (s.blossoms.getD j defaultBlossom).subs) ∨
        (isTopBlossom n s b = false ∧
          ∃! j, j < s.blossoms.length ∧ (s.blossoms.getD j defaultBlossom).active = true ∧
            b ∈ (s.blossoms.getD j defaultBlossom).subs)) :=
  Iff.rfl

/-- Base primal-dual invariant holding at initialization, between phases, and after every step
inside a phase (for symmetric nonnegative even cost matrix `c`). -/
structure EdmondsBaseInv (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState) : Prop where
  /-- Current `mate` is a valid matching on `0, …, n - 1`. -/
  mate_ok : IsMatching n s.mate
  /-- Length of `y` equals `n`. -/
  y_len : s.y.length = n
  /-- Length of `label` equals `n + blossoms.length`. -/
  lbl_len : s.label.length = n + s.blossoms.length
  /-- Length of `treeEdge` equals `n + blossoms.length`. -/
  te_len : s.treeEdge.length = n + s.blossoms.length
  /-- Every active non-trivial blossom satisfies `BlossomValid`. -/
  bloss_valid : ∀ i < s.blossoms.length,
    (s.blossoms.getD i defaultBlossom).active = true → BlossomValid n c s i
  /-- Active blossoms form a laminar hierarchy with top-level partition `s.top`. -/
  top_inv : TopInv n s
  /-- Dual feasibility on all distinct pairs `u ≠ v`. -/
  dual_feas : ∀ u < n, ∀ v < n, u ≠ v → 0 ≤ reducedCost c s.y s.blossoms u v
  /-- Complementary slackness: every matched edge is tight (`reducedCost = 0`). -/
  mate_tight : ∀ u < n, ∀ v, s.mate.getD u none = some v →
    reducedCost c s.y s.blossoms u v = 0
  /-- Every unmatched vertex has nonnegative dual `y[u] ≥ 0`. -/
  unmatched_y_nonneg : ∀ u < n, s.mate.getD u none = none → 0 ≤ s.y.getD u 0
  /-- All unmatched vertices share the same `y`-parity. -/
  unmatched_parity : ∀ u < n, ∀ v < n,
    s.mate.getD u none = none → s.mate.getD v none = none →
    Even (s.y.getD u 0 - s.y.getD v 0)

/-! ### Fundamental Consequences of `EdmondsBaseInv` -/

/-- Every vertex in `vertsOf n s.blossoms b` for an active blossom `b` is `< n`, and `vertsOf`
is duplicate-free, nonempty, and of odd length. -/
theorem active_verts_props {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsBaseInv n c s) :
    ∀ b, IsActiveBlossom n s.blossoms b →
      (vertsOf n s.blossoms b).Nodup ∧
      (∀ x ∈ vertsOf n s.blossoms b, x < n) ∧
      Odd (vertsOf n s.blossoms b).length := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro hb
    rcases hb with hlt | ⟨hge, hlt, hact⟩
    · rw [vertsOf_lt hlt]
      exact ⟨by simp, by intro x hx; simp at hx; omega, ⟨0, rfl⟩⟩
    · have hi : b - n < s.blossoms.length := by omega
      have hbv := h.bloss_valid (b - n) hi hact
      rw [vertsOf_ge hge]
      refine ⟨hbv.2.2.2.2.2.2.1, ?_, ?_⟩
      · intro x hx
        obtain ⟨sub, hsub_mem, hxsub⟩ := (hbv.2.2.2.2.2.2.2.1 x).mp hx
        have hsub := hbv.2.2.2.2.1 sub hsub_mem
        exact (ih sub (by omega) hsub.2).2.1 x hxsub
      · -- Sum of odd number of odd lengths is odd.
        set B := s.blossoms.getD (b - n) defaultBlossom
        have hlen_eq : B.verts.length =
            (B.subs.map fun sub => (vertsOf n s.blossoms sub).length).sum := by
          have hnodup_flat : (B.subs.flatMap (vertsOf n s.blossoms)).Nodup := by
            rw [List.nodup_flatMap]
            refine ⟨fun sub hsub => (ih sub (by have := (hbv.2.2.2.2.1 sub hsub).1; omega)
              (hbv.2.2.2.2.1 sub hsub).2).1, ?_⟩
            exact hbv.2.2.2.2.2.1.imp fun hdisj x hx1 hx2 => hdisj x hx1 hx2
          have hperm : B.verts.Perm (B.subs.flatMap (vertsOf n s.blossoms)) := by
            rw [List.perm_ext_iff_of_nodup hbv.2.2.2.2.2.2.1 hnodup_flat]
            intro x
            rw [hbv.2.2.2.2.2.2.2.1 x, List.mem_flatMap]
          rw [hperm.length_eq, List.length_flatMap]
        rw [hlen_eq]
        have hodd_each : ∀ sub ∈ B.subs, Odd (vertsOf n s.blossoms sub).length := by
          intro sub hsub
          have hs := hbv.2.2.2.2.1 sub hsub
          exact (ih sub (by omega) hs.2).2.2
        have haux : ∀ L : List ℕ, Odd L.length →
            (∀ sub ∈ L, Odd (vertsOf n s.blossoms sub).length) →
            Odd (L.map fun sub => (vertsOf n s.blossoms sub).length).sum := by
          intro L
          induction L using List.twoStepInduction with
          | nil => intro h0; cases h0 with | intro k hk => simp at hk
          | singleton a =>
            intro _ hall
            simpa using hall a List.mem_cons_self
          | cons_cons a₁ a₂ rest ihL =>
            intro hodd hall
            have hodd_r : Odd rest.length := by
              rcases hodd with ⟨k, hk⟩
              simp only [List.length_cons] at hk
              exact ⟨k - 1, by omega⟩
            obtain ⟨k₁, hk₁⟩ := hall a₁ List.mem_cons_self
            obtain ⟨k₂, hk₂⟩ := hall a₂ (List.mem_cons_of_mem _ List.mem_cons_self)
            obtain ⟨kr, hkr⟩ := ihL hodd_r fun s hs =>
              hall s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
            simp only [List.map_cons, List.sum_cons]
            refine ⟨k₁ + k₂ + kr + 1, ?_⟩
            omega
        exact haux B.subs hbv.2.1 hodd_each

/-- `EdmondsBaseInv` implies LP dual feasibility `IsDualFeasible`. -/
theorem EdmondsBaseInv.isDualFeasible {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsBaseInv n c s) :
    IsDualFeasible n c s.y s.blossoms := by
  refine ⟨h.y_len, h.dual_feas, ?_⟩
  intro B hB hact
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
  have hget : s.blossoms.getD i defaultBlossom = s.blossoms[i]'hi :=
    getD_eq_getElem_of_lt _ i _ hi
  have hact' : (s.blossoms.getD i defaultBlossom).active = true := by rwa [hget]
  have hprops := active_verts_props h (n + i) (Or.inr ⟨by omega, by omega, by simpa using hact'⟩)
  rw [vertsOf_ge (by omega), show n + i - n = i by omega, hget] at hprops
  have hbv := h.bloss_valid i hi hact'
  dsimp only [BlossomValid] at hbv
  rw [hget] at hbv
  exact ⟨hprops.1, hprops.2.1, hprops.2.2, hbv.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Every active blossom `b` is contained in a unique top-level blossom `T` (so `s.top[x] = T`
for all `x ∈ vertsOf n s.blossoms b`). -/
theorem active_contained_in_unique_top {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsBaseInv n c s) :
    ∀ b, IsActiveBlossom n s.blossoms b →
      ∃ T, isTopBlossom n s T = true ∧
        ∀ x ∈ vertsOf n s.blossoms b, s.top.getD x x = T := by
  intro b hb
  -- Downward induction on `(n + s.blossoms.length) - b`.
  have hbound : b < n + s.blossoms.length := by
    rcases hb with hlt | ⟨_, hlt, _⟩ <;> omega
  suffices ∀ d b, n + s.blossoms.length - b = d → IsActiveBlossom n s.blossoms b →
      ∃ T, isTopBlossom n s T = true ∧
        ∀ x ∈ vertsOf n s.blossoms b, s.top.getD x x = T from
    this (n + s.blossoms.length - b) b rfl hb
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro b hd hb
    rcases h.top_inv.2.2.2 b hb with ⟨htop, _⟩ | ⟨_, j, ⟨hjlt, hjact, hbsub⟩, _⟩
    · refine ⟨b, htop, fun x hx => ?_⟩
      have hxn := (active_verts_props h b hb).2.1 x hx
      exact h.top_inv.2.2.1 x hxn b htop hx
    · have hbv := h.bloss_valid j hjlt hjact
      have hblt : b < n + j := (hbv.2.2.2.2.1 b hbsub).1
      have hj_act : IsActiveBlossom n s.blossoms (n + j) :=
        Or.inr ⟨by omega, by omega, by simpa using hjact⟩
      obtain ⟨T, hTtop, hTall⟩ := ih (n + s.blossoms.length - (n + j)) (by omega) (n + j) rfl hj_act
      refine ⟨T, hTtop, fun x hx => hTall x ?_⟩
      rw [vertsOf_ge (by omega), show n + j - n = j by omega]
      exact (hbv.2.2.2.2.2.2.2.1 x).mpr ⟨b, hbsub, hx⟩

private lemma list_sum_eq_zero_int (L : List ℤ) (h : ∀ x ∈ L, x = 0) : L.sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.sum_cons, h a List.mem_cons_self, zero_add]
    exact ih fun x hx => h x (List.mem_cons_of_mem a hx)

/-- If `u, v < n` lie in distinct top-level blossoms (`s.top[u] ≠ s.top[v]`), then NO active
blossom contains both `u` and `v`, so `blossomDualSum s.blossoms u v = 0`. -/
theorem blossomDualSum_eq_zero_of_top_ne {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsBaseInv n c s) {u v : ℕ} (huv : s.top.getD u u ≠ s.top.getD v v) :
    blossomDualSum s.blossoms u v = 0 := by
  simp only [blossomDualSum_eq_sum]
  apply list_sum_eq_zero_int
  intro x hx
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
  split_ifs with hcond
  · exfalso
    simp only [Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hcond
    obtain ⟨⟨hact, huB⟩, hvB⟩ := hcond
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
    have hget : s.blossoms.getD i defaultBlossom = s.blossoms[i]'hi :=
      getD_eq_getElem_of_lt _ i _ hi
    have hact' : (s.blossoms.getD i defaultBlossom).active = true := by rwa [hget]
    obtain ⟨T, _, hTall⟩ := active_contained_in_unique_top h (n + i)
      (Or.inr ⟨by omega, by omega, by simpa using hact'⟩)
    have hveq : vertsOf n s.blossoms (n + i) = (s.blossoms[i]'hi).verts := by
      rw [vertsOf_ge (by omega), show n + i - n = i by omega, hget]
    have huT := hTall u (hveq ▸ huB)
    have hvT := hTall v (hveq ▸ hvB)
    exact huv (huT.trans hvT.symm)
  · rfl

/-- For vertices in distinct top-level blossoms, `reducedCost` equals `c u v - y[u] - y[v]`. -/
theorem reducedCost_of_top_ne {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsBaseInv n c s) {u v : ℕ} (huv : s.top.getD u u ≠ s.top.getD v v) :
    reducedCost c s.y s.blossoms u v = c u v - s.y.getD u 0 - s.y.getD v 0 := by
  rw [reducedCost_eq, blossomDualSum_eq_zero_of_top_ne h huv, add_zero]

/-- **Near-Perfect Internal Matching Theorem**: every active blossom `b` has a unique base vertex
`base ∈ vertsOf n s.blossoms b` such that:
1. `base` is either unmatched or matched outside `vertsOf n s.blossoms b`;
2. every other vertex `x ∈ vertsOf n s.blossoms b` (`x ≠ base`) is matched to a vertex inside
   `vertsOf n s.blossoms b`. -/
theorem blossom_near_perfect {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsBaseInv n c s) :
    ∀ b, IsActiveBlossom n s.blossoms b →
      ∃ base ∈ vertsOf n s.blossoms b,
        (∀ w, s.mate.getD base none = some w → w ∉ vertsOf n s.blossoms b) ∧
        (∀ x ∈ vertsOf n s.blossoms b, x ≠ base →
          ∃ w ∈ vertsOf n s.blossoms b, s.mate.getD x none = some w) := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro hb
    rcases hb with hlt | ⟨hge, hlt, hact⟩
    · refine ⟨b, by rw [vertsOf_lt hlt]; simp, ?_, ?_⟩
      · intro w hmw hw
        rw [vertsOf_lt hlt, List.mem_singleton] at hw
        exact (h.mate_ok.2 b hlt w hmw).2.1 hw
      · intro x hx hne
        rw [vertsOf_lt hlt, List.mem_singleton] at hx
        exact absurd hx hne
    · have hi : b - n < s.blossoms.length := by omega
      set B := s.blossoms.getD (b - n) defaultBlossom with hBdef
      have hbv := h.bloss_valid (b - n) hi hact
      dsimp only [BlossomValid] at hbv
      rw [← hBdef] at hbv
      have hsub_len : 3 ≤ B.subs.length := hbv.1
      have hsub_odd : Odd B.subs.length := hbv.2.1
      have hdisj : ∀ m₁ < B.subs.length, ∀ m₂ < B.subs.length, m₁ ≠ m₂ →
          ∀ x, x ∈ vertsOf n s.blossoms (B.subs.getD m₁ 0) →
            x ∉ vertsOf n s.blossoms (B.subs.getD m₂ 0) := by
        intro m₁ hm₁ m₂ hm₂ hne x hx1 hx2
        rw [getD_eq_getElem_of_lt _ m₁ _ hm₁] at hx1
        rw [getD_eq_getElem_of_lt _ m₂ _ hm₂] at hx2
        rcases lt_or_gt_of_ne hne with hlt12 | hlt21
        · exact (List.pairwise_iff_getElem.mp hbv.2.2.2.2.2.1 m₁ m₂ hm₁ hm₂ hlt12) x hx1 hx2
        · exact (List.pairwise_iff_getElem.mp hbv.2.2.2.2.2.1 m₂ m₁ hm₂ hm₁ hlt21) x hx2 hx1
      have hsub_mem : ∀ m (hm : m < B.subs.length), B.subs.getD m 0 ∈ B.subs := by
        intro m hm
        rw [getD_eq_getElem_of_lt _ m _ hm]
        exact List.getElem_mem hm
      have hs0_info := hbv.2.2.2.2.1 (B.subs.getD 0 0) (hsub_mem 0 (by omega))
      obtain ⟨base0, hbase0_mem, hbase0_out, hbase0_in⟩ :=
        ih (B.subs.getD 0 0) (by omega) hs0_info.2
      have hverts_eq : ∀ x, x ∈ vertsOf n s.blossoms b ↔
          ∃ m < B.subs.length, x ∈ vertsOf n s.blossoms (B.subs.getD m 0) := by
        intro x
        rw [vertsOf_ge hge, hbv.2.2.2.2.2.2.2.1 x]
        constructor
        · rintro ⟨sub, hsub, hx⟩
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hsub
          exact ⟨m, hm, by rwa [getD_eq_getElem_of_lt _ m _ hm]⟩
        · rintro ⟨m, hm, hx⟩
          exact ⟨B.subs.getD m 0, hsub_mem m hm, hx⟩
      -- Helper: for `m ≥ 1`, every vertex in `subs[m]` is matched inside `subs[1..2k]`.
      have hpair_matched : ∀ m (hm : m < B.subs.length), 1 ≤ m →
          ∀ x ∈ vertsOf n s.blossoms (B.subs.getD m 0),
            ∃ m' < B.subs.length, 1 ≤ m' ∧
              ∃ w ∈ vertsOf n s.blossoms (B.subs.getD m' 0), s.mate.getD x none = some w := by
        intro m hm hm1 x hx
        have hsm := hbv.2.2.2.2.1 (B.subs.getD m 0) (hsub_mem m hm)
        obtain ⟨bm, hbm_mem, hbm_out, hbm_in⟩ := ih (B.subs.getD m 0) (by omega) hsm.2
        by_cases hxb : x = bm
        · subst hxb
          -- `m` is paired with either `m + 1` (if odd) or `m - 1` (if even).
          rcases hsub_odd with ⟨k, hk⟩
          by_cases hm_odd : m % 2 = 1
          · let t := m / 2
            have ht : t < B.subs.length / 2 := by omega
            have hm_eq : 2 * t + 1 = m := by omega
            have hedge := hbv.2.2.2.2.2.2.2.2.1 (2 * t + 1) (by omega)
            have hmat := hbv.2.2.2.2.2.2.2.2.2.1 t ht
            generalize he : B.edges.getD (2 * t + 1) (0, 0) = uv at hedge hmat
            rcases uv with ⟨u, v⟩
            rw [hm_eq] at hedge
            rw [show (m + 1) % B.subs.length = m + 1 from Nat.mod_eq_of_lt (by omega)] at hedge
            have hu_eq : u = x := by
              by_contra hne
              obtain ⟨w, hw_in, hmu⟩ := hbm_in u hedge.1 hne
              have hw_eq : w = v := Option.some.inj (hmu.symm.trans hmat.1)
              exact hdisj m hm (m + 1) (by omega) (by omega) v (hw_eq ▸ hw_in) hedge.2.1
            exact ⟨m + 1, by omega, by omega, v, hedge.2.1, hu_eq ▸ hmat.1⟩
          · let t := (m - 1) / 2
            have ht : t < B.subs.length / 2 := by omega
            have hm_eq : 2 * t + 1 = m - 1 := by omega
            have hedge := hbv.2.2.2.2.2.2.2.2.1 (2 * t + 1) (by omega)
            have hmat := hbv.2.2.2.2.2.2.2.2.2.1 t ht
            generalize he : B.edges.getD (2 * t + 1) (0, 0) = uv at hedge hmat
            rcases uv with ⟨u, v⟩
            rw [hm_eq, show (m - 1 + 1) % B.subs.length = m by
              rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt hm]] at hedge
            have hv_eq : v = x := by
              by_contra hne
              obtain ⟨w, hw_in, hmv⟩ := hbm_in v hedge.2.1 hne
              have hw_eq : w = u := Option.some.inj (hmv.symm.trans hmat.2)
              exact hdisj (m - 1) (by omega) m hm (by omega) u hedge.1 (hw_eq ▸ hw_in)
            exact ⟨m - 1, by omega, by omega, u, hedge.1, hv_eq ▸ hmat.2⟩
        · obtain ⟨w, hw, hmw⟩ := hbm_in x hx hxb
          exact ⟨m, hm, hm1, w, hw, hmw⟩
      refine ⟨base0, (hverts_eq base0).mpr ⟨0, by omega, hbase0_mem⟩, ?_, ?_⟩
      · intro w hmw hwB
        obtain ⟨m, hm, hwm⟩ := (hverts_eq w).mp hwB
        by_cases hm0 : m = 0
        · subst hm0
          exact hbase0_out w hmw hwm
        · obtain ⟨m', hm', hm'1, z, hzm', hmz⟩ := hpair_matched m hm (by omega) w hwm
          have hbase0_lt : base0 < n := (active_verts_props h (B.subs.getD 0 0) hs0_info.2).2.1
            base0 hbase0_mem
          have hw_eq := (h.mate_ok.2 base0 hbase0_lt w hmw).2.2
          have hz_eq : z = base0 := Option.some.inj (hmz.symm.trans hw_eq)
          exact hdisj 0 (by omega) m' hm' (by omega) base0 hbase0_mem (hz_eq ▸ hzm')
      · intro x hxB hne
        obtain ⟨m, hm, hxm⟩ := (hverts_eq x).mp hxB
        by_cases hm0 : m = 0
        · subst hm0
          obtain ⟨w, hw0, hmw⟩ := hbase0_in x hxm hne
          exact ⟨w, (hverts_eq w).mpr ⟨0, by omega, hw0⟩, hmw⟩
        · obtain ⟨m', hm', _, w, hwm', hmw⟩ := hpair_matched m hm (by omega) x hxm
          exact ⟨w, (hverts_eq w).mpr ⟨m', hm', hwm'⟩, hmw⟩

/-- Complementary slackness for every active non-trivial blossom `B`: `mate` has exactly
`B.verts.length - 1` internal matched endpoints in `B`. -/
theorem active_blossom_full {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsBaseInv n c s) {B : Blossom} (hB : B ∈ s.blossoms) (hact : B.active = true) :
    ((List.range n).filter fun u =>
      match s.mate.getD u none with
      | some v => B.verts.contains u && B.verts.contains v
      | none => false).length = B.verts.length - 1 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
  have hget : s.blossoms.getD i defaultBlossom = s.blossoms[i]'hi :=
    getD_eq_getElem_of_lt _ i _ hi
  have hact' : (s.blossoms.getD i defaultBlossom).active = true := by rwa [hget]
  have hb_act : IsActiveBlossom n s.blossoms (n + i) :=
    Or.inr ⟨by omega, by omega, by simpa using hact'⟩
  have hverts : vertsOf n s.blossoms (n + i) = (s.blossoms[i]'hi).verts := by
    rw [vertsOf_ge (by omega), show n + i - n = i by omega, hget]
  have hprops := active_verts_props h (n + i) hb_act
  rw [hverts] at hprops
  obtain ⟨base, hbase_mem, hbase_out, hbase_in⟩ := blossom_near_perfect h (n + i) hb_act
  rw [hverts] at hbase_mem hbase_out hbase_in
  -- The filtered list has the exact same elements as `B.verts.erase base`, both `Nodup`.
  have hnd1 : ((List.range n).filter fun u =>
      match s.mate.getD u none with
      | some v => (s.blossoms[i]'hi).verts.contains u && (s.blossoms[i]'hi).verts.contains v
      | none => false).Nodup := List.nodup_range.filter _
  have hnd2 : ((s.blossoms[i]'hi).verts.erase base).Nodup := hprops.1.erase base
  have hperm : ((List.range n).filter fun u =>
      match s.mate.getD u none with
      | some v => (s.blossoms[i]'hi).verts.contains u && (s.blossoms[i]'hi).verts.contains v
      | none => false).Perm ((s.blossoms[i]'hi).verts.erase base) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro u
    rw [List.mem_filter, List.mem_range, hprops.1.mem_erase_iff]
    constructor
    · rintro ⟨_, hm⟩
      cases hmu : s.mate.getD u none with
      | none => rw [hmu] at hm; simp at hm
      | some v =>
        rw [hmu] at hm
        simp only [Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hm
        refine ⟨fun heq => hbase_out v (heq ▸ hmu) hm.2, hm.1⟩
    · rintro ⟨hne, huB⟩
      refine ⟨hprops.2.1 u huB, ?_⟩
      obtain ⟨w, hwB, hmu⟩ := hbase_in u huB hne
      rw [hmu]
      simp [huB, hwB]
  rw [hperm.length_eq, List.length_erase_of_mem hbase_mem]

/-- Specification of `findOutMatchedBase` for a top-level active blossom `b`. -/
theorem findOutMatchedBase_spec {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsBaseInv n c s) {b : ℕ} (htop : isTopBlossom n s b = true) :
    (∀ x w, findOutMatchedBase n s b = some (x, w) →
      x ∈ vertsOf n s.blossoms b ∧ s.mate.getD x none = some w ∧ s.top.getD w w ≠ b) ∧
    (findOutMatchedBase n s b = none →
      ∃ base ∈ vertsOf n s.blossoms b, s.mate.getD base none = none) := by
  obtain ⟨v₀, hv₀n, hv₀b⟩ := isTopBlossom_eq_true_iff.mp htop
  have hb_act : IsActiveBlossom n s.blossoms b := hv₀b ▸ (h.top_inv.2.1 v₀ hv₀n).1
  obtain ⟨base, hbase_mem, hbase_out, hbase_in⟩ := blossom_near_perfect h b hb_act
  constructor
  · intro x w hres
    simp only [findOutMatchedBase_eq] at hres
    obtain ⟨x₀, hfind, hmap⟩ := Option.bind_eq_some_iff.mp hres
    have hx₀_mem := List.mem_of_find?_eq_some hfind
    have hx₀_pred := List.find?_some hfind
    cases hmx : s.mate.getD x₀ none with
    | none => rw [hmx] at hmap; cases hmap
    | some w₀ =>
      rw [hmx] at hmap hx₀_pred
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      rcases hmap with ⟨rfl, rfl⟩
      exact ⟨hx₀_mem, hmx, of_decide_eq_true hx₀_pred⟩
  · intro hnone
    refine ⟨base, hbase_mem, ?_⟩
    cases hmb : s.mate.getD base none with
    | none => rfl
    | some w =>
      exfalso
      have hbase_lt := (active_verts_props h b hb_act).2.1 base hbase_mem
      have hw_lt := (h.mate_ok.2 base hbase_lt w hmb).1
      have hw_ne_top : s.top.getD w w ≠ b := by
        intro hEq
        have hw_in := (h.top_inv.2.1 w hw_lt).2
        rw [hEq] at hw_in
        exact hbase_out w hmb hw_in
      simp only [findOutMatchedBase_eq] at hnone
      have hbind := Option.bind_eq_none_iff.mp hnone
      cases hfind : (vertsOf n s.blossoms b).find? (fun x =>
          match s.mate.getD x none with
          | some w => decide (s.top.getD w w ≠ b)
          | none => false) with
      | none =>
        have hall := List.find?_eq_none.mp hfind base hbase_mem
        rw [hmb] at hall
        exact hall (decide_eq_true hw_ne_top)
      | some x₀ =>
        have hmap := hbind x₀ hfind
        have hx₀_pred := List.find?_some hfind
        cases hmx : s.mate.getD x₀ none with
        | none => rw [hmx] at hx₀_pred; simp at hx₀_pred
        | some w₀ => rw [hmx] at hmap; cases hmap

/-- **Laminar Active-Blossom Bound**: `2 * activeBlossomCount s ≤ n`. -/
theorem two_mul_activeBlossomCount_le {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsBaseInv n c s) :
    2 * activeBlossomCount s ≤ n := by
  classical
  let actSet : Finset ℕ :=
    (Finset.range s.blossoms.length).filter fun i =>
      (s.blossoms.getD i defaultBlossom).active = true
  have hcnt_eq : activeBlossomCount s = actSet.card := by
    unfold activeBlossomCount
    have hmap : s.blossoms.filter (fun B => B.active) =
        ((List.range s.blossoms.length).filter fun i =>
          (s.blossoms.getD i defaultBlossom).active).map fun i =>
          s.blossoms.getD i defaultBlossom := by
      have haux : ∀ k ≤ s.blossoms.length,
          ((s.blossoms.take k).filter fun B => B.active) =
          ((List.range k).filter fun i =>
            (s.blossoms.getD i defaultBlossom).active).map fun i =>
            s.blossoms.getD i defaultBlossom := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.take_succ_eq_append_getElem (by omega), List.filter_append,
            List.range_succ, List.filter_append, List.map_append, ih (by omega)]
          congr 1
          rw [List.filter_cons, List.filter_nil, List.filter_cons, List.filter_nil,
            getD_eq_getElem_of_lt s.blossoms k defaultBlossom (by omega)]
          cases (s.blossoms[k]'(by omega)).active
          · simp
          · simp only [↓reduceIte, List.map_cons, List.map_nil,
              getD_eq_getElem_of_lt s.blossoms k defaultBlossom (by omega)]
      simpa using haux s.blossoms.length le_rfl
    rw [hmap, List.length_map, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext i
    simp [actSet]
  rw [hcnt_eq]
  let children (i : ℕ) : Finset ℕ := (s.blossoms.getD i defaultBlossom).subs.toFinset
  have hcard3 : ∀ i ∈ actSet, 3 ≤ (children i).card := by
    intro i hi
    simp only [actSet, Finset.mem_filter, Finset.mem_range] at hi
    have hbv := h.bloss_valid i hi.1 hi.2
    rw [List.toFinset_card_of_nodup hbv.2.2.2.1]
    exact hbv.1
  have hdisj : (actSet : Set ℕ).PairwiseDisjoint children := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb₁ hb₂
    simp only [Finset.mem_coe, actSet, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    simp only [children, List.mem_toFinset] at hb₁ hb₂
    have hb_act := ((h.bloss_valid i₁ hi₁.1 hi₁.2).2.2.2.2.1 b hb₁).2
    rcases h.top_inv.2.2.2 b hb_act with ⟨_, hnot⟩ | ⟨_, j, _, hjuniq⟩
    · exact hnot i₁ hi₁.1 hi₁.2 hb₁
    · exact hne ((hjuniq i₁ ⟨hi₁.1, hi₁.2, hb₁⟩).trans (hjuniq i₂ ⟨hi₂.1, hi₂.2, hb₂⟩).symm)
  have hsub : actSet.biUnion children ⊆ Finset.range n ∪ actSet.image (n + ·) := by
    intro b hb
    obtain ⟨i, hi, hbi⟩ := Finset.mem_biUnion.mp hb
    simp only [actSet, Finset.mem_filter, Finset.mem_range] at hi
    simp only [children, List.mem_toFinset] at hbi
    have hb_act := ((h.bloss_valid i hi.1 hi.2).2.2.2.2.1 b hbi).2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, actSet, Finset.mem_filter]
    rcases hb_act with hlt | ⟨hge, hlt, hact⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨b - n, ⟨by omega, hact⟩, by omega⟩
  have h1 : 3 * actSet.card ≤ ∑ i ∈ actSet, (children i).card := by
    calc 3 * actSet.card = ∑ _i ∈ actSet, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ actSet, (children i).card := Finset.sum_le_sum hcard3
  have h2 : ∑ i ∈ actSet, (children i).card = (actSet.biUnion children).card :=
    (Finset.card_biUnion hdisj).symm
  have h3 : (actSet.biUnion children).card ≤ (Finset.range n ∪ actSet.image (n + ·)).card :=
    Finset.card_le_card hsub
  have h4 : (Finset.range n ∪ actSet.image (n + ·)).card ≤ n + actSet.card := by
    calc (Finset.range n ∪ actSet.image (n + ·)).card
        ≤ (Finset.range n).card + (actSet.image (n + ·)).card := Finset.card_union_le _ _
      _ ≤ n + actSet.card := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left Finset.card_image_le n
  omega

/-! ### Alternating-Forest Phase Invariant & Parity Invariant -/

/-- Phase invariant holding during an Edmonds phase while `s.augmented = false` (for symmetric
nonnegative even cost matrix `c`). -/
structure EdmondsPhaseInv (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState) : Prop where
  /-- Underlying primal-dual and laminar blossom invariant. -/
  base : EdmondsBaseInv n c s
  /-- Phase has not yet augmented. -/
  not_aug : s.augmented = false
  /-- All `S ∪ T` vertices share the same `y`-parity. -/
  st_parity : ∀ u < n, ∀ v < n,
    (s.label.getD (s.top.getD u u) 0 = 1 ∨ s.label.getD (s.top.getD u u) 0 = 2) →
    (s.label.getD (s.top.getD v v) 0 = 1 ∨ s.label.getD (s.top.getD v v) 0 = 2) →
    Even (s.y.getD u 0 - s.y.getD v 0)
  /-- Acyclic alternating forest structure witnessed by a strict depth function on top-level
  blossoms. -/
  forest : ∃ depth : ℕ → ℕ,
    (∀ b, isTopBlossom n s b = true →
      let lb := s.label.getD b 0
      (lb = 0 ∨ lb = 1 ∨ lb = 2) ∧
      (lb = 0 → s.treeEdge.getD b none = none ∧
        ∃ x w, x ∈ vertsOf n s.blossoms b ∧ s.mate.getD x none = some w ∧
          s.top.getD w w ≠ b ∧ s.label.getD (s.top.getD w w) 0 = 0) ∧
      (lb = 1 →
        (s.treeEdge.getD b none = none ∧
          ∃ base ∈ vertsOf n s.blossoms b, s.mate.getD base none = none) ∨
        (∃ p q, s.treeEdge.getD b none = some (p, q) ∧
          p < n ∧ q ∈ vertsOf n s.blossoms b ∧
          s.top.getD p p ≠ b ∧ s.label.getD (s.top.getD p p) 0 = 2 ∧
          depth (s.top.getD p p) < depth b ∧
          s.mate.getD p none = some q)) ∧
      (lb = 2 →
        (∃ p q, s.treeEdge.getD b none = some (p, q) ∧
          p < n ∧ q ∈ vertsOf n s.blossoms b ∧
          s.top.getD p p ≠ b ∧ s.label.getD (s.top.getD p p) 0 = 1 ∧
          depth (s.top.getD p p) < depth b ∧
          reducedCost c s.y s.blossoms p q = 0) ∧
        (∃ x w, x ∈ vertsOf n s.blossoms b ∧ s.mate.getD x none = some w ∧
          s.top.getD w w ≠ b ∧ s.label.getD (s.top.getD w w) 0 = 1 ∧
          s.treeEdge.getD (s.top.getD w w) none = some (x, w))))

/-- Every active blossom's vertices all have the same `y`-parity (since cycle edges are tight and
blossom duals and edge costs `c` are even). -/
theorem active_blossom_same_parity {n : ℕ} {c : ℕ → ℕ → ℤ}
    (hceven : ∀ u < n, ∀ v < n, Even (c u v))
    {s : EdmondsState} (h : EdmondsBaseInv n c s) :
    ∀ b, IsActiveBlossom n s.blossoms b →
      ∀ u ∈ vertsOf n s.blossoms b, ∀ v ∈ vertsOf n s.blossoms b,
        Even (s.y.getD u 0 - s.y.getD v 0) := by
  have htight_par : ∀ x < n, ∀ z < n, reducedCost c s.y s.blossoms x z = 0 →
      Even (s.y.getD x 0 - s.y.getD z 0) := by
    intro x hx z hz hrc
    have hbd_even : Even (blossomDualSum s.blossoms x z) := by
      simp only [blossomDualSum_eq_sum]
      have haux : ∀ L : List Blossom, (∀ B ∈ L, B.active = true → Even B.dual) →
          Even (L.map fun B =>
            if B.active && B.verts.contains x && B.verts.contains z then B.dual else 0).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons B L ih =>
          rw [List.map_cons, List.sum_cons]
          have ih' := ih fun B' hB' => hL B' (List.mem_cons_of_mem B hB')
          split_ifs with hc
          · simp only [Bool.and_eq_true] at hc
            exact (hL B List.mem_cons_self hc.1.1).add ih'
          · simpa using ih'
      refine haux s.blossoms fun B hB hact => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
      have hget := getD_eq_getElem_of_lt s.blossoms i defaultBlossom hi
      have hact' : (s.blossoms.getD i defaultBlossom).active = true := by rwa [hget]
      have hbv := h.bloss_valid i hi hact'
      dsimp only [BlossomValid] at hbv
      rw [hget] at hbv
      exact hbv.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨k₁, hk₁⟩ := hceven x hx z hz
    obtain ⟨k₂, hk₂⟩ := hbd_even
    rw [reducedCost_eq] at hrc
    refine ⟨k₁ + k₂ - s.y.getD z 0, ?_⟩
    linarith
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro hb u hu v hv
    rcases hb with hlt | ⟨hge, hlt, hact⟩
    · rw [vertsOf_lt hlt, List.mem_singleton] at hu hv
      subst hu; subst hv; simp
    · have hi : b - n < s.blossoms.length := by omega
      set B := s.blossoms.getD (b - n) defaultBlossom with hBdef
      have hbv := h.bloss_valid (b - n) hi hact
      dsimp only [BlossomValid] at hbv
      rw [← hBdef] at hbv
      rw [vertsOf_ge hge] at hu hv
      obtain ⟨su, hsu, husu⟩ := (hbv.2.2.2.2.2.2.2.1 u).mp hu
      obtain ⟨sv, hsv, hvsv⟩ := (hbv.2.2.2.2.2.2.2.1 v).mp hv
      obtain ⟨mu, hmu, rfl⟩ := List.getElem_of_mem hsu
      obtain ⟨mv, hmv, rfl⟩ := List.getElem_of_mem hsv
      -- Connect every index `m < B.subs.length` by parity to index `0` along `B.edges`.
      have hchain : ∀ m (hm : m < B.subs.length),
          ∀ x ∈ vertsOf n s.blossoms (B.subs.getD m 0),
          ∀ x₀ ∈ vertsOf n s.blossoms (B.subs.getD 0 0),
          Even (s.y.getD x 0 - s.y.getD x₀ 0) := by
        intro m
        induction m with
        | zero =>
          intro hm x hx x₀ hx₀
          have hs0 := hbv.2.2.2.2.1 (B.subs.getD 0 0) (by
            rw [getD_eq_getElem_of_lt _ 0 _ hm]; exact List.getElem_mem hm)
          exact ih (B.subs.getD 0 0) (by omega) hs0.2 x hx x₀ hx₀
        | succ m ihm =>
          intro hm x hx x₀ hx₀
          have hlenB : 3 ≤ B.subs.length := hbv.1
          have hedge := hbv.2.2.2.2.2.2.2.2.1 m (by omega)
          generalize he : B.edges.getD m (0, 0) = pq at hedge
          rcases pq with ⟨p, q⟩
          rw [Nat.mod_eq_of_lt hm] at hedge
          have hsm := hbv.2.2.2.2.1 (B.subs.getD m 0) (by
            rw [getD_eq_getElem_of_lt _ m _ (by omega)]; exact List.getElem_mem _)
          have hsm1 := hbv.2.2.2.2.1 (B.subs.getD (m + 1) 0) (by
            rw [getD_eq_getElem_of_lt _ (m + 1) _ hm]; exact List.getElem_mem _)
          have hpx₀ := ihm (by omega) p hedge.1 x₀ hx₀
          have hxq := ih (B.subs.getD (m + 1) 0) (by omega) hsm1.2 x hx q hedge.2.1
          have hpn := (active_verts_props h _ hsm.2).2.1 p hedge.1
          have hqn := (active_verts_props h _ hsm1.2).2.1 q hedge.2.1
          have hpq := htight_par p hpn q hqn hedge.2.2
          obtain ⟨a, ha⟩ := hxq
          obtain ⟨d, hd⟩ := hpq
          obtain ⟨e, he'⟩ := hpx₀
          refine ⟨a - d + e, ?_⟩
          linarith
      -- Pick any `x₀ ∈ vertsOf (B.subs.getD 0 0)`.
      have hlenB : 3 ≤ B.subs.length := hbv.1
      have hs0 := hbv.2.2.2.2.1 (B.subs.getD 0 0) (by
        rw [getD_eq_getElem_of_lt _ 0 _ (by omega)]; exact List.getElem_mem _)
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ vertsOf n s.blossoms (B.subs.getD 0 0) := by
        cases hvs : vertsOf n s.blossoms (B.subs.getD 0 0) with
        | nil =>
          obtain ⟨k, hk⟩ := (active_verts_props h _ hs0.2).2.2
          rw [hvs] at hk; simp at hk
        | cons a _ => exact ⟨a, List.mem_cons_self⟩
      have h1 := hchain mu hmu u (by rwa [getD_eq_getElem_of_lt _ mu _ hmu]) x₀ hx₀
      have h2 := hchain mv hmv v (by rwa [getD_eq_getElem_of_lt _ mv _ hmv]) x₀ hx₀
      obtain ⟨a, ha⟩ := h1
      obtain ⟨d, hd⟩ := h2
      exact ⟨a - d, by linarith⟩

/-! ### Initialization Invariants -/

/-- `initEdmondsState n` satisfies `EdmondsBaseInv` for any nonnegative even cost matrix `c`. -/
theorem edmondsBaseInv_initEdmondsState {n : ℕ} {c : ℕ → ℕ → ℤ}
    (hcnonneg : ∀ u < n, ∀ v < n, 0 ≤ c u v) :
    EdmondsBaseInv n c (initEdmondsState n) where
  mate_ok := ⟨by simp [initEdmondsState_eq], fun u hu _ hm => by
    rw [initEdmondsState_eq, getD_replicate _ _ _ _ hu] at hm; cases hm⟩
  y_len := by simp [initEdmondsState_eq]
  lbl_len := by simp [initEdmondsState_eq]
  te_len := by simp [initEdmondsState_eq]
  bloss_valid := fun i hi => by simp [initEdmondsState_eq] at hi
  top_inv := by
    refine ⟨by simp [initEdmondsState_eq], ?_, ?_, ?_⟩
    · intro v hv
      simp only [initEdmondsState_eq, getD_range _ hv]
      exact ⟨Or.inl hv, by rw [vertsOf_lt hv]; simp⟩
    · intro v hv b htop hvb
      simp only [initEdmondsState_eq] at htop hvb ⊢
      obtain ⟨w, hw, hwb⟩ := isTopBlossom_eq_true_iff.mp htop
      rw [getD_range _ hw] at hwb
      subst hwb
      rw [vertsOf_lt hw, List.mem_singleton] at hvb
      rw [getD_range _ hv, hvb]
    · intro b hb
      rcases hb with hlt | ⟨_, hlt, _⟩
      · left
        refine ⟨isTopBlossom_eq_true_iff.mpr ⟨b, hlt, by
            simp only [initEdmondsState_eq]; exact getD_range b hlt⟩,
          fun j hj => by simp [initEdmondsState_eq] at hj⟩
      · simp [initEdmondsState_eq] at hlt; omega
  dual_feas := fun u hu v hv _ => by
    simp only [initEdmondsState_eq, reducedCost_eq, blossomDualSum_eq_sum, List.map_nil,
      List.sum_nil,
      getD_replicate _ _ _ _ hu, getD_replicate _ _ _ _ hv, sub_zero, add_zero]
    exact hcnonneg u hu v hv
  mate_tight := fun u hu _ hm => by
    rw [initEdmondsState_eq, getD_replicate _ _ _ _ hu] at hm; cases hm
  unmatched_y_nonneg := fun u hu _ => by
    simp only [initEdmondsState_eq]
    rw [getD_replicate _ _ _ _ hu]
  unmatched_parity := fun u hu v hv _ _ => by
    simp only [initEdmondsState_eq]
    rw [getD_replicate _ _ _ _ hu, getD_replicate _ _ _ _ hv]
    simp

/-- Helper describing the label table built by `initPhase`. -/
private lemma initPhase_label_getD {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsBaseInv n c s) :
    (initPhase n s).label.length = n + s.blossoms.length ∧
    ∀ b < n + s.blossoms.length,
      (initPhase n s).label.getD b 0 =
        if (List.range n).any fun v =>
          (s.mate.getD v none).isNone && decide (s.top.getD v v = b) then 1 else 0 := by
  have haux : ∀ k ≤ n,
      let lbl := (List.range k).foldl
        (fun l v => match s.mate.getD v none with
          | none => l.set (s.top.getD v v) 1
          | some _ => l)
        (List.replicate (n + s.blossoms.length) 0)
      lbl.length = n + s.blossoms.length ∧
      ∀ b < n + s.blossoms.length,
        lbl.getD b 0 =
          if (List.range k).any fun v =>
            (s.mate.getD v none).isNone && decide (s.top.getD v v = b) then 1 else 0 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp, fun b hb => ?_⟩
      dsimp only [List.range_zero, List.foldl_nil, List.any_nil]
      rw [getD_replicate _ _ _ _ hb]
      rfl
    | succ k ih =>
      obtain ⟨hlen, hget⟩ := ih (by omega)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases hmk : s.mate.getD k none with
      | some w =>
        refine ⟨hlen, fun b hb => ?_⟩
        rw [hget b hb, List.any_append]
        simp only [List.any_cons, List.any_nil, hmk, Option.isNone_some, Bool.false_and,
          Bool.or_false]
      | none =>
        have htk_lt : s.top.getD k k < n + s.blossoms.length := by
          rcases (h.top_inv.2.1 k (by omega)).1 with hlt | ⟨_, hlt, _⟩ <;> omega
        refine ⟨by rw [List.length_set, hlen], fun b hb => ?_⟩
        rw [List.any_append]
        by_cases hbeq : s.top.getD k k = b
        · rw [hbeq, getD_set_eq _ _ _ _ (by omega)]
          simp only [List.any_cons, List.any_nil, hmk, hbeq, Option.isNone_none, decide_true,
            Bool.true_and, Bool.true_or, Bool.or_true, ↓reduceIte]
        · rw [getD_set_ne _ _ _ hbeq, hget b hb]
          simp only [List.any_cons, List.any_nil, hmk, hbeq, Option.isNone_none, decide_false,
            Bool.true_and, Bool.or_false]
  exact haux n le_rfl

/-- `initPhase n s` establishes `EdmondsPhaseInv` from `EdmondsBaseInv`. -/
theorem edmondsPhaseInv_initPhase {n : ℕ} {c : ℕ → ℕ → ℤ}
    (hceven : ∀ u < n, ∀ v < n, Even (c u v))
    {s : EdmondsState} (h : EdmondsBaseInv n c s) :
    EdmondsPhaseInv n c (initPhase n s) := by
  obtain ⟨hlen, hlbl⟩ := initPhase_label_getD h
  have hlbl_iff : ∀ b < n + s.blossoms.length,
      ((initPhase n s).label.getD b 0 = 1 ↔
        ∃ v < n, s.mate.getD v none = none ∧ s.top.getD v v = b) ∧
      ((initPhase n s).label.getD b 0 = 0 ↔
        ¬ ∃ v < n, s.mate.getD v none = none ∧ s.top.getD v v = b) := by
    intro b hb
    rw [hlbl b hb]
    have hany : ((List.range n).any fun v =>
        (s.mate.getD v none).isNone && decide (s.top.getD v v = b)) = true ↔
        ∃ v < n, s.mate.getD v none = none ∧ s.top.getD v v = b := by
      simp [List.any_eq_true, Option.isNone_iff_eq_none]
    by_cases hc : ((List.range n).any fun v =>
        (s.mate.getD v none).isNone && decide (s.top.getD v v = b)) = true
    · simp only [hc, ↓reduceIte]
      exact ⟨⟨fun _ => hany.mp hc, fun _ => trivial⟩,
        ⟨fun h0 => by omega, fun hno => absurd (hany.mp hc) hno⟩⟩
    · have hcf : ((List.range n).any fun v =>
          (s.mate.getD v none).isNone && decide (s.top.getD v v = b)) = false :=
        Bool.eq_false_iff.mpr hc
      rw [hcf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hno : ¬ ∃ v < n, s.mate.getD v none = none ∧ s.top.getD v v = b :=
        fun h' => hc (hany.mpr h')
      exact ⟨⟨fun h1 => by omega, fun hex => absurd hex hno⟩,
        ⟨fun _ => hno, fun _ => trivial⟩⟩
  have hbase : EdmondsBaseInv n c (initPhase n s) :=
    { mate_ok := h.mate_ok
      y_len := h.y_len
      lbl_len := hlen
      te_len := by simp [initPhase_eq]
      bloss_valid := h.bloss_valid
      top_inv := h.top_inv
      dual_feas := h.dual_feas
      mate_tight := h.mate_tight
      unmatched_y_nonneg := h.unmatched_y_nonneg
      unmatched_parity := h.unmatched_parity }
  refine ⟨hbase, rfl, ?_, ⟨fun _ => 0, ?_⟩⟩
  · intro u hu v hv hlu hlv
    have htu_lt : s.top.getD u u < n + s.blossoms.length := by
      rcases (h.top_inv.2.1 u hu).1 with hlt | ⟨_, hlt, _⟩ <;> omega
    have htv_lt : s.top.getD v v < n + s.blossoms.length := by
      rcases (h.top_inv.2.1 v hv).1 with hlt | ⟨_, hlt, _⟩ <;> omega
    have hlu1 : (initPhase n s).label.getD (s.top.getD u u) 0 = 1 := by
      rcases hlu with h1 | h2
      · exact h1
      · change (initPhase n s).label.getD (s.top.getD u u) 0 = 2 at h2
        rw [hlbl _ htu_lt] at h2; split_ifs at h2; omega
    have hlv1 : (initPhase n s).label.getD (s.top.getD v v) 0 = 1 := by
      rcases hlv with h1 | h2
      · exact h1
      · change (initPhase n s).label.getD (s.top.getD v v) 0 = 2 at h2
        rw [hlbl _ htv_lt] at h2; split_ifs at h2; omega
    obtain ⟨u₀, hu₀n, hmu₀, htu₀⟩ := (hlbl_iff _ htu_lt).1.mp hlu1
    obtain ⟨v₀, hv₀n, hmv₀, htv₀⟩ := (hlbl_iff _ htv_lt).1.mp hlv1
    have hpu : Even (s.y.getD u 0 - s.y.getD u₀ 0) :=
      active_blossom_same_parity hceven h (s.top.getD u u) (h.top_inv.2.1 u hu).1
        u (h.top_inv.2.1 u hu).2 u₀ (htu₀ ▸ (h.top_inv.2.1 u₀ hu₀n).2)
    have hpv : Even (s.y.getD v 0 - s.y.getD v₀ 0) :=
      active_blossom_same_parity hceven h (s.top.getD v v) (h.top_inv.2.1 v hv).1
        v (h.top_inv.2.1 v hv).2 v₀ (htv₀ ▸ (h.top_inv.2.1 v₀ hv₀n).2)
    have hpu0v0 := h.unmatched_parity u₀ hu₀n v₀ hv₀n hmu₀ hmv₀
    obtain ⟨a, ha⟩ := hpu
    obtain ⟨b, hb⟩ := hpv
    obtain ⟨d, hd⟩ := hpu0v0
    exact ⟨a + d - b, by change s.y.getD u 0 - s.y.getD v 0 = _; linarith⟩
  · intro b htop
    obtain ⟨v₀, hv₀n, hv₀b⟩ := isTopBlossom_eq_true_iff.mp htop
    have hb_act : IsActiveBlossom n s.blossoms b := hv₀b ▸ (h.top_inv.2.1 v₀ hv₀n).1
    have hblt : b < n + s.blossoms.length := by
      rcases hb_act with hlt | ⟨_, hlt, _⟩ <;> omega
    have hte_none : (initPhase n s).treeEdge.getD b none = none := by
      simp only [initPhase_eq]
      exact getD_replicate _ _ _ _ hblt
    have hlb_eq := hlbl b hblt
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hlb_eq]; split_ifs <;> simp
    · intro hl0
      have hno := (hlbl_iff b hblt).2.mp hl0
      refine ⟨hte_none, ?_⟩
      obtain ⟨base, hbase_mem, hbase_out, _⟩ := blossom_near_perfect h b hb_act
      have hbase_lt := (active_verts_props h b hb_act).2.1 base hbase_mem
      have hbase_top : s.top.getD base base = b := h.top_inv.2.2.1 base hbase_lt b htop hbase_mem
      cases hmb : s.mate.getD base none with
      | none => exact absurd ⟨base, hbase_lt, hmb, hbase_top⟩ hno
      | some w =>
        have hw_lt := (h.mate_ok.2 base hbase_lt w hmb).1
        have hw_ne_b : s.top.getD w w ≠ b := by
          intro hEq
          have hwin := (h.top_inv.2.1 w hw_lt).2
          rw [hEq] at hwin
          exact hbase_out w hmb hwin
        have hw_top_lt : s.top.getD w w < n + s.blossoms.length := by
          rcases (h.top_inv.2.1 w hw_lt).1 with hlt | ⟨_, hlt, _⟩ <;> omega
        refine ⟨base, w, hbase_mem, hmb, hw_ne_b, (hlbl_iff _ hw_top_lt).2.mpr ?_⟩
        rintro ⟨z, hzn, hmz, htz⟩
        have hbw_act := (h.top_inv.2.1 w hw_lt).1
        obtain ⟨bw_base, _, _, hbw_in⟩ := blossom_near_perfect h (s.top.getD w w) hbw_act
        have hz_in : z ∈ vertsOf n s.blossoms (s.top.getD w w) := by
          rw [← htz]; exact (h.top_inv.2.1 z hzn).2
        have hw_in : w ∈ vertsOf n s.blossoms (s.top.getD w w) := (h.top_inv.2.1 w hw_lt).2
        have hz_eq : z = bw_base := by
          by_contra hne
          obtain ⟨_, _, hmz'⟩ := hbw_in z hz_in hne
          rw [hmz] at hmz'; cases hmz'
        have hw_eq : w = bw_base := by
          by_contra hne
          obtain ⟨u', hu'in, hmw'⟩ := hbw_in w hw_in hne
          have hwb := (h.mate_ok.2 base hbase_lt w hmb).2.2
          have hu'eq : u' = base := Option.some.inj (hmw'.symm.trans hwb)
          have hu'top := h.top_inv.2.2.1 base hbase_lt (s.top.getD w w)
            (isTopBlossom_eq_true_iff.mpr ⟨w, hw_lt, rfl⟩) (hu'eq ▸ hu'in)
          exact hw_ne_b (hu'top.symm.trans hbase_top)
        rw [← hz_eq] at hw_eq
        rw [← hw_eq] at hmz
        have hwb := (h.mate_ok.2 base hbase_lt w hmb).2.2
        rw [hmz] at hwb; cases hwb
    · intro hl1
      obtain ⟨v, hvn, hmv, htv⟩ := (hlbl_iff b hblt).1.mp hl1
      exact Or.inl ⟨hte_none, v, htv ▸ (h.top_inv.2.1 v hvn).2, hmv⟩
    · intro hl2
      rw [hlb_eq] at hl2
      split_ifs at hl2; omega

end Papers.arxiv_2311_17010

