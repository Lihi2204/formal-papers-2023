module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Anari, Moses Charikar, Prasanna
   Ramakrishnan, "Distortion in metric matching with ordinal preferences", arXiv:2305.12119,
   https://arxiv.org/abs/2305.12119, DOI: https://doi.org/10.1145/3580507.3597740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12119.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Tree and Star-of-Clusters Metrics for the `Ω(log n)` Lower Bound

Constructs the preference-defining binary tree (`fig:def-metric`), proves Claim `claim:crucial-lb`
(`main.tex:345-347`), and constructs the family of consistent hard star-of-clusters metrics
(`fig:hard-metric`, `main.tex:353-364`) with `optCost = 1` for Section 4 (`sec:LBs`) of
`arXiv:2305.12119`.

## Main definitions

- `rootPath`, `treeDist`, `treeMetric`, `lbProfile`: the binary-tree metric and induced profile
  on `2^k` agents and `2^k` items.
- `subtreeAgents`, `subtreeItems`: agents and items inside a non-root subtree.
- `treeLca`, `hardCluster`, `hardDist`, `hardMetric`: the `2^k` consistent hard metrics.

## Main results

- `crucial_lb_claim`: Claim `claim:crucial-lb` (`main.tex:345-347`).
- `consistentMetric_lbProfile_hardMetric`: consistency of `hardMetric k i` with `lbProfile k`.
- `optCost_hardMetric`: `optCost (hardMetric k i) = 1`.

## References

- N. Anari, M. Charikar, P. Ramakrishnan, *Distortion in metric matching with ordinal preferences*,
  EC 2023 / `arXiv:2305.12119`, Section 4 (`sec:LBs`).
-/

public section

namespace Papers.arxiv_2305_12119

open Finset
open Cslib.GameTheory.RandomAssignment (Profile)
open Cslib.Algorithms.Lean.StableMatching (Matching)

/-- Set of non-root vertices along the path from `x` up to the root `0` in the binary heap tree
(where `parent v = v / 2`). For `v ≥ 1`, `v ∈ rootPath x` means `x` lies in the subtree rooted
at `v`. -/
def rootPath : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
    have hhalf : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
    insert (n + 1) (rootPath ((n + 1) / 2))

theorem rootPath_zero : rootPath 0 = ∅ := by
  rw [rootPath]

theorem rootPath_pos {x : ℕ} (hx : 0 < x) :
    rootPath x = insert x (rootPath (x / 2)) := by
  cases x with
  | zero => exact absurd hx (lt_irrefl 0)
  | succ n => rw [rootPath]

theorem mem_rootPath_bounds {x v : ℕ} (hv : v ∈ rootPath x) :
    1 ≤ v ∧ v ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => simp [rootPath_zero] at hv
    | succ n =>
      rw [rootPath_pos (Nat.succ_pos n), Finset.mem_insert] at hv
      rcases hv with rfl | hv'
      · exact ⟨Nat.succ_pos n, le_rfl⟩
      · have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
        have ⟨h1, h2⟩ := ih ((n + 1) / 2) hlt hv'
        exact ⟨h1, le_trans h2 (le_of_lt hlt)⟩

theorem self_mem_rootPath {x : ℕ} (hx : 0 < x) : x ∈ rootPath x := by
  rw [rootPath_pos hx]
  exact Finset.mem_insert_self _ _

theorem one_mem_rootPath {x : ℕ} (hx : 0 < x) : 1 ∈ rootPath x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h1 : x = 1
    · subst h1; exact self_mem_rootPath (by norm_num)
    · have h2 : 2 ≤ x := by omega
      rw [rootPath_pos hx]
      exact Finset.mem_insert_of_mem (ih (x / 2) (Nat.div_lt_self hx (by norm_num)) (by omega))

theorem rootPath_subset_of_mem {v x : ℕ} (hv : v ∈ rootPath x) :
    rootPath v ⊆ rootPath x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => simp [rootPath_zero] at hv
    | succ n =>
      rw [rootPath_pos (Nat.succ_pos n), Finset.mem_insert] at hv
      rcases hv with rfl | hv'
      · exact Finset.Subset.refl _
      · have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
        refine Finset.Subset.trans (ih ((n + 1) / 2) hlt hv') ?_
        rw [rootPath_pos (Nat.succ_pos n)]
        exact Finset.subset_insert _ _

theorem mem_rootPath_iff_exists_div {v x : ℕ} (hv : 0 < v) :
    v ∈ rootPath x ↔ ∃ r : ℕ, x / 2 ^ r = v := by
  constructor
  · intro h
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      cases x with
      | zero => simp [rootPath_zero] at h
      | succ n =>
        rw [rootPath_pos (Nat.succ_pos n), Finset.mem_insert] at h
        rcases h with rfl | h'
        · exact ⟨0, by simp⟩
        · have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
          obtain ⟨r, hr⟩ := ih ((n + 1) / 2) hlt h'
          refine ⟨r + 1, ?_⟩
          rw [pow_succ', ← Nat.div_div_eq_div_mul, hr]
  · rintro ⟨r, rfl⟩
    induction r generalizing x with
    | zero =>
      simp only [pow_zero, Nat.div_one] at hv ⊢
      exact self_mem_rootPath hv
    | succ r ih =>
      have hx : 0 < x := by
        by_contra h0
        have hx0 : x = 0 := by omega
        subst hx0
        simp at hv
      rw [rootPath_pos hx]
      refine Finset.mem_insert_of_mem ?_
      have hdiv : x / 2 ^ (r + 1) = (x / 2) / 2 ^ r := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hdiv] at hv ⊢
      exact ih hv

theorem log_two_pow_add {k a : ℕ} (ha : a < 2 ^ k) :
    Nat.log 2 (2 ^ k + a) = k := by
  have hlo : 2 ^ k ≤ 2 ^ k + a := Nat.le_add_right _ _
  have hhi : 2 ^ k + a < 2 ^ (k + 1) := by rw [pow_succ, mul_two]; omega
  exact le_antisymm (Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) hhi))
    (Nat.le_log_of_pow_le (by norm_num) hlo)

theorem log_two_mul {v : ℕ} (hv : 1 ≤ v) :
    Nat.log 2 (2 * v) = Nat.log 2 v + 1 := by
  rw [mul_comm]
  exact Nat.log_mul_base (by norm_num) (by omega)

theorem log_two_mul_add_one {v : ℕ} (hv : 1 ≤ v) :
    Nat.log 2 (2 * v + 1) = Nat.log 2 v + 1 := by
  have ha : 2 ^ (Nat.log 2 v + 1) ≤ 2 * v + 1 := by
    rw [pow_succ, mul_comm]
    have := Nat.pow_log_le_self 2 (by omega : v ≠ 0)
    omega
  have hb : 2 * v + 1 < 2 ^ (Nat.log 2 v + 2) := by
    rw [pow_succ, mul_comm]
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) v
    omega
  exact le_antisymm (Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) hb))
    (Nat.le_log_of_pow_le (by norm_num) ha)

private theorem log_div_pow_two_add {a r : ℕ} (hpos : 0 < a / 2 ^ r) :
    Nat.log 2 (a / 2 ^ r) + r = Nat.log 2 a := by
  induction r generalizing a with
  | zero => simp
  | succ r ihr =>
    have hdiv : a / 2 ^ (r + 1) = (a / 2) / 2 ^ r := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hdiv] at hpos ⊢
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have : a / 2 = 0 := by omega
      rw [this, Nat.zero_div] at hpos
      exact lt_irrefl 0 hpos
    have h1 := ihr hpos
    have h2 : Nat.log 2 (a / 2) + 1 = Nat.log 2 a := by
      have := Nat.log_div_base 2 a
      have hl : 1 ≤ Nat.log 2 a := Nat.log_pos (by norm_num) ha2
      omega
    omega

private theorem log_lt_of_mem_rootPath_div {x w : ℕ} (hx : 0 < x)
    (hw : w ∈ rootPath (x / 2)) :
    Nat.log 2 w < Nat.log 2 x := by
  have ⟨hw1, hwle⟩ := mem_rootPath_bounds hw
  have h2le : 2 ≤ x := by omega
  have hlog_div : Nat.log 2 (x / 2) + 1 = Nat.log 2 x := by
    have := Nat.log_div_base 2 x
    have h1 : 1 ≤ Nat.log 2 x := Nat.log_pos (by norm_num) h2le
    omega
  have hmono : Nat.log 2 w ≤ Nat.log 2 (x / 2) := Nat.log_mono_right hwle
  omega

theorem log_injOn_rootPath (x : ℕ) :
    Set.InjOn (Nat.log 2) (rootPath x : Set ℕ) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro w₁ hw₁ w₂ hw₂ hlog
    cases x with
    | zero => simp [rootPath_zero] at hw₁
    | succ n =>
      rw [Finset.mem_coe, rootPath_pos (Nat.succ_pos n), Finset.mem_insert] at hw₁ hw₂
      rcases hw₁ with rfl | hw₁' <;> rcases hw₂ with rfl | hw₂'
      · rfl
      · exact absurd hlog.symm (ne_of_lt (log_lt_of_mem_rootPath_div (Nat.succ_pos n) hw₂'))
      · exact absurd hlog (ne_of_lt (log_lt_of_mem_rootPath_div (Nat.succ_pos n) hw₁'))
      · have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
        exact ih ((n + 1) / 2) hlt hw₁' hw₂' hlog

private theorem log_lt_of_mem_sdiff_rootPath {v x w : ℕ}
    (hv : v ∈ rootPath x) (hw : w ∈ rootPath x \ rootPath v) :
    Nat.log 2 v < Nat.log 2 w := by
  rw [Finset.mem_sdiff] at hw
  rcases hw with ⟨hwx, hwnv⟩
  have ⟨hv1, _⟩ := mem_rootPath_bounds hv
  have ⟨hw1, _⟩ := mem_rootPath_bounds hwx
  by_contra hle
  push Not at hle
  obtain ⟨r₁, hr₁⟩ := (mem_rootPath_iff_exists_div hv1).1 hv
  obtain ⟨r₂, hr₂⟩ := (mem_rootPath_iff_exists_div hw1).1 hwx
  have hl1 : Nat.log 2 v + r₁ = Nat.log 2 x := by
    rw [← hr₁]; exact log_div_pow_two_add (by rwa [hr₁])
  have hl2 : Nat.log 2 w + r₂ = Nat.log 2 x := by
    rw [← hr₂]; exact log_div_pow_two_add (by rwa [hr₂])
  have hr : r₁ ≤ r₂ := by omega
  have hw_eq : v / 2 ^ (r₂ - r₁) = w := by
    rw [← hr₁, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hr, hr₂]
  exact hwnv ((mem_rootPath_iff_exists_div hw1).2 ⟨r₂ - r₁, hw_eq⟩)

theorem mem_rootPath_of_mem_both {v w x : ℕ}
    (hv : v ∈ rootPath x) (hw : w ∈ rootPath x) :
    v ∈ rootPath w ∨ w ∈ rootPath v := by
  by_cases hvw : v ∈ rootPath w
  · exact Or.inl hvw
  · right
    by_contra hwv
    have h1 := log_lt_of_mem_sdiff_rootPath hv (Finset.mem_sdiff.2 ⟨hw, hwv⟩)
    have h2 := log_lt_of_mem_sdiff_rootPath hw (Finset.mem_sdiff.2 ⟨hv, hvw⟩)
    omega

theorem child_mem_rootPath_of_lt {u x : ℕ} (hu : 1 ≤ u) (hux : u ∈ rootPath x)
    (hlt : u < x) :
    2 * u ∈ rootPath x ∨ 2 * u + 1 ∈ rootPath x := by
  obtain ⟨r, hr⟩ := (mem_rootPath_iff_exists_div hu).1 hux
  have hr_pos : 0 < r := by
    by_contra hr0
    have : r = 0 := by omega
    subst this
    simp at hr
    omega
  let c := x / 2 ^ (r - 1)
  have hc_div : c / 2 = u := by
    dsimp only [c]
    rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel hr_pos]
    exact hr
  have hc_mem : c ∈ rootPath x := (mem_rootPath_iff_exists_div (by omega)).2 ⟨r - 1, rfl⟩
  have hcases : c = 2 * u ∨ c = 2 * u + 1 := by omega
  rcases hcases with h | h <;> rw [← h]
  · exact Or.inl hc_mem
  · exact Or.inr hc_mem

theorem children_disjoint_rootPath {u x : ℕ} (h1 : 2 * u ∈ rootPath x)
    (h2 : 2 * u + 1 ∈ rootPath x) : False := by
  have hu : 1 ≤ u := by
    have ⟨hpos, _⟩ := mem_rootPath_bounds h1
    omega
  have hl1 := log_two_mul hu
  have hl2 := log_two_mul_add_one hu
  have heq := log_injOn_rootPath x h1 h2 (by omega)
  omega

/-- Edge weight `2^(k - t)` of the edge from `v / 2` (at depth `t = Nat.log 2 v`) to `v`. -/
def treeEdgeWeight (k v : ℕ) : ℝ :=
  (2 : ℝ) ^ (k - Nat.log 2 v)

private theorem treeEdgeWeight_pos (k v : ℕ) : 0 < treeEdgeWeight k v := by
  unfold treeEdgeWeight
  positivity

/-- Tree distance between vertices `x` and `y` in the `2^k`-leaf preference tree. -/
def treeDist (k x y : ℕ) : ℝ :=
  ∑ v ∈ symmDiff (rootPath x) (rootPath y), treeEdgeWeight k v

private theorem treeDist_self (k x : ℕ) : treeDist k x x = 0 := by
  simp [treeDist]

private theorem treeDist_comm (k x y : ℕ) : treeDist k x y = treeDist k y x := by
  simp [treeDist, symmDiff_comm]

private theorem sum_union_le_add {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnonneg : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

private theorem treeDist_triangle (k x y z : ℕ) :
    treeDist k x z ≤ treeDist k x y + treeDist k y z := by
  unfold treeDist
  have hsub : symmDiff (rootPath x) (rootPath z) ⊆
      symmDiff (rootPath x) (rootPath y) ∪ symmDiff (rootPath y) (rootPath z) := by
    intro v hv
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hv ⊢
    by_cases hy : v ∈ rootPath y <;> tauto
  calc
    ∑ v ∈ symmDiff (rootPath x) (rootPath z), treeEdgeWeight k v
        ≤ ∑ v ∈ symmDiff (rootPath x) (rootPath y) ∪ symmDiff (rootPath y) (rootPath z),
            treeEdgeWeight k v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ le_of_lt (treeEdgeWeight_pos k v)
    _ ≤ ∑ v ∈ symmDiff (rootPath x) (rootPath y), treeEdgeWeight k v +
          ∑ v ∈ symmDiff (rootPath y) (rootPath z), treeEdgeWeight k v :=
          sum_union_le_add _ _ _ fun v ↦ le_of_lt (treeEdgeWeight_pos k v)

/-- Vertex index in `0 .. 2^(k+1) - 1` associated to an agent (leaf `2^k + a`) or item
(internal node `b`). -/
def treeVertex (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℕ
  | .inl a => 2 ^ k + a.val
  | .inr b => b.val

/-- The preference-defining tree pseudometric (`fig:def-metric`, `main.tex:335-341`). -/
@[instance_reducible]
noncomputable def treeMetric (k : ℕ) : PseudoMetricSpace (Fin (2 ^ k) ⊕ Fin (2 ^ k)) where
  dist x y := treeDist k (treeVertex k x) (treeVertex k y)
  dist_self x := treeDist_self k (treeVertex k x)
  dist_comm x y := treeDist_comm k (treeVertex k x) (treeVertex k y)
  dist_triangle x y z := treeDist_triangle k (treeVertex k x) (treeVertex k y) (treeVertex k z)

/-- The ordinal preference profile induced by `treeMetric k` via sorting item distances. -/
noncomputable def lbProfile (k : ℕ) : Profile (2 ^ k) :=
  fun a ↦ Tuple.sort fun b : Fin (2 ^ k) ↦ treeDist k (2 ^ k + a.val) b.val

theorem consistentMetric_lbProfile_treeMetric (k : ℕ) :
    ConsistentMetric (lbProfile k) (treeMetric k) := by
  rw [consistentMetric_iff_rank_le]
  intro a b₁ b₂ hrank
  have hmono : treeDist k (2 ^ k + a.val) (lbProfile k a (prefRank (lbProfile k) a b₁)).val ≤
      treeDist k (2 ^ k + a.val) (lbProfile k a (prefRank (lbProfile k) a b₂)).val :=
    Tuple.monotone_sort (fun b : Fin (2 ^ k) ↦ treeDist k (2 ^ k + a.val) b.val) hrank
  rw [abDist_eq, abDist_eq]
  change treeDist k (2 ^ k + a.val) b₁.val ≤ treeDist k (2 ^ k + a.val) b₂.val
  simpa only [prefRank_eq, Equiv.apply_symm_apply] using hmono

private theorem strictlyPrefers_of_treeDist_lt {k : ℕ} {a b₁ b₂ : Fin (2 ^ k)}
    (hlt : treeDist k (2 ^ k + a.val) b₁.val < treeDist k (2 ^ k + a.val) b₂.val) :
    StrictlyPrefers (lbProfile k) a b₁ b₂ := by
  rw [strictlyPrefers_iff]
  by_contra hle
  push Not at hle
  have hdist := (consistentMetric_iff_rank_le _ _).1
    (consistentMetric_lbProfile_treeMetric k) a b₂ b₁ hle
  rw [abDist_eq, abDist_eq] at hdist
  change treeDist k (2 ^ k + a.val) b₂.val ≤ treeDist k (2 ^ k + a.val) b₁.val at hdist
  exact not_le_of_gt hlt hdist

private theorem sum_pow_two_range (m : ℕ) :
    ∑ j ∈ Finset.range m, (2 : ℝ) ^ j = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private theorem treeDist_descendant_lt_edge {k v b : ℕ}
    (hvb : v ∈ rootPath b) (hb : b < 2 ^ (k + 1)) :
    treeDist k v b < treeEdgeWeight k v := by
  unfold treeDist
  have hsub : rootPath v ⊆ rootPath b := rootPath_subset_of_mem hvb
  have hsd : symmDiff (rootPath v) (rootPath b) = rootPath b \ rootPath v := by
    ext w
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    constructor
    · rintro (⟨hwv, hwnb⟩ | ⟨hwb, hwnv⟩)
      · exact absurd (hsub hwv) hwnb
      · exact ⟨hwb, hwnv⟩
    · exact Or.inr
  rw [hsd]
  let f : ℕ → ℕ := fun w ↦ k - Nat.log 2 w
  have hlog_le : ∀ w ∈ rootPath b \ rootPath v, Nat.log 2 w ≤ k := by
    intro w hw
    have ⟨_, hwb⟩ := mem_rootPath_bounds (Finset.mem_sdiff.1 hw).1
    exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hwb hb))
  have hmaps : ∀ w ∈ rootPath b \ rootPath v, f w ∈ Finset.range (k - Nat.log 2 v) := by
    intro w hw
    have hlt := log_lt_of_mem_sdiff_rootPath hvb hw
    have hwk := hlog_le w hw
    rw [Finset.mem_range]
    dsimp only [f]
    omega
  have hinj : ∀ w₁ ∈ rootPath b \ rootPath v, ∀ w₂ ∈ rootPath b \ rootPath v,
      f w₁ = f w₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 := hlog_le w₁ hw₁
    have h2 := hlog_le w₂ hw₂
    have hlog_eq : Nat.log 2 w₁ = Nat.log 2 w₂ := by
      dsimp only [f] at heq
      omega
    exact log_injOn_rootPath b (Finset.mem_sdiff.1 hw₁).1 (Finset.mem_sdiff.1 hw₂).1 hlog_eq
  calc
    ∑ w ∈ rootPath b \ rootPath v, treeEdgeWeight k w
        = ∑ w ∈ rootPath b \ rootPath v, (2 : ℝ) ^ (f w) := rfl
    _ = ∑ j ∈ (rootPath b \ rootPath v).image f, (2 : ℝ) ^ j :=
          (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ Finset.range (k - Nat.log 2 v), (2 : ℝ) ^ j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          intro j hj
          rcases Finset.mem_image.1 hj with ⟨w, hw, rfl⟩
          exact hmaps w hw
    _ = (2 : ℝ) ^ (k - Nat.log 2 v) - 1 := sum_pow_two_range (k - Nat.log 2 v)
    _ < treeEdgeWeight k v := by
          unfold treeEdgeWeight
          linarith

private theorem treeDist_parent_eq {k v a : ℕ} (hv : 1 ≤ v) (hva : v ∈ rootPath a) :
    treeDist k a (v / 2) = treeDist k a v + treeEdgeWeight k v := by
  unfold treeDist
  have hsubv : rootPath v ⊆ rootPath a := rootPath_subset_of_mem hva
  have hsubu : rootPath (v / 2) ⊆ rootPath v := by
    rw [rootPath_pos hv]
    exact Finset.subset_insert _ _
  have hsubua : rootPath (v / 2) ⊆ rootPath a := Finset.Subset.trans hsubu hsubv
  have hsd_av : symmDiff (rootPath a) (rootPath v) = rootPath a \ rootPath v := by
    ext w
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    constructor
    · rintro (⟨hwa, hwnv⟩ | ⟨hwv, hwna⟩)
      · exact ⟨hwa, hwnv⟩
      · exact absurd (hsubv hwv) hwna
    · exact Or.inl
  have hsd_au : symmDiff (rootPath a) (rootPath (v / 2)) =
      insert v (rootPath a \ rootPath v) := by
    ext w
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · rintro (⟨hwa, hwnu⟩ | ⟨hwu, hwna⟩)
      · by_cases hwv : w = v
        · exact Or.inl hwv
        · refine Or.inr ⟨hwa, fun hw_in_v ↦ ?_⟩
          rw [rootPath_pos hv, Finset.mem_insert] at hw_in_v
          exact hwnu (hw_in_v.resolve_left hwv)
      · exact absurd (hsubua hwu) hwna
    · rintro (rfl | ⟨hwa, hwnv⟩)
      · refine Or.inl ⟨hva, fun hv_in_u ↦ ?_⟩
        have ⟨_, hle⟩ := mem_rootPath_bounds hv_in_u
        omega
      · exact Or.inl ⟨hwa, fun hwu ↦ hwnv (hsubu hwu)⟩
  have hv_notin : v ∉ rootPath a \ rootPath v := by
    simp [self_mem_rootPath hv]
  rw [hsd_av, hsd_au, Finset.sum_insert hv_notin, add_comm]

private theorem treeDist_outside_gt {k v a b : ℕ}
    (hv : 1 ≤ v) (hva : v ∈ rootPath a) (hvb : v ∉ rootPath b) (hbu : b ≠ v / 2) :
    treeDist k a (v / 2) < treeDist k a b := by
  unfold treeDist
  have hsubv : rootPath v ⊆ rootPath a := rootPath_subset_of_mem hva
  have hsubu : rootPath (v / 2) ⊆ rootPath v := by
    rw [rootPath_pos hv]
    exact Finset.subset_insert _ _
  have hsubua : rootPath (v / 2) ⊆ rootPath a := Finset.Subset.trans hsubu hsubv
  have hsd_au : symmDiff (rootPath a) (rootPath (v / 2)) = rootPath a \ rootPath (v / 2) := by
    ext w
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    constructor
    · rintro (⟨hwa, hwnu⟩ | ⟨hwu, hwna⟩)
      · exact ⟨hwa, hwnu⟩
      · exact absurd (hsubua hwu) hwna
    · exact Or.inl
  have hdisj : Disjoint (rootPath a \ rootPath (v / 2))
      (symmDiff (rootPath (v / 2)) (rootPath b)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_sdiff] at hw1
    rw [Finset.mem_symmDiff] at hw2
    rcases hw2 with ⟨hwu, _⟩ | ⟨hwb, hwnu⟩
    · exact hw1.2 hwu
    · rcases mem_rootPath_of_mem_both hva hw1.1 with hvw | hwv
      · exact hvb (rootPath_subset_of_mem hwb hvw)
      · rw [rootPath_pos hv, Finset.mem_insert] at hwv
        rcases hwv with rfl | hwu
        · exact hvb hwb
        · exact hw1.2 hwu
  have hunion : symmDiff (rootPath a) (rootPath b) =
      (rootPath a \ rootPath (v / 2)) ∪ symmDiff (rootPath (v / 2)) (rootPath b) := by
    ext w
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hwa, hwnb⟩ | ⟨hwb, hwna⟩)
      · by_cases hwu : w ∈ rootPath (v / 2)
        · exact Or.inr (Or.inl ⟨hwu, hwnb⟩)
        · exact Or.inl ⟨hwa, hwu⟩
      · refine Or.inr (Or.inr ⟨hwb, fun hwu ↦ hwna (hsubua hwu)⟩)
    · rintro (⟨hwa, hwnu⟩ | (⟨hwu, hwnb⟩ | ⟨hwb, hwnu⟩))
      · refine Or.inl ⟨hwa, fun hwb ↦ ?_⟩
        exact Finset.disjoint_left.1 hdisj (Finset.mem_sdiff.2 ⟨hwa, hwnu⟩)
          (Finset.mem_symmDiff.2 (Or.inr ⟨hwb, hwnu⟩))
      · exact Or.inl ⟨hsubua hwu, hwnb⟩
      · refine Or.inr ⟨hwb, fun hwa ↦ ?_⟩
        exact Finset.disjoint_left.1 hdisj (Finset.mem_sdiff.2 ⟨hwa, hwnu⟩)
          (Finset.mem_symmDiff.2 (Or.inr ⟨hwb, hwnu⟩))
  have hne_sd : (symmDiff (rootPath (v / 2)) (rootPath b)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have heq : rootPath (v / 2) = rootPath b := symmDiff_eq_bot.1 hemp
    rcases lt_trichotomy (v / 2) b with hlt | hEq | hgt
    · have hb_mem : b ∈ rootPath b := self_mem_rootPath (by omega)
      rw [← heq] at hb_mem
      have ⟨_, hle⟩ := mem_rootPath_bounds hb_mem
      omega
    · exact hbu hEq.symm
    · have hu_mem : v / 2 ∈ rootPath (v / 2) := self_mem_rootPath (by omega)
      rw [heq] at hu_mem
      have ⟨_, hle⟩ := mem_rootPath_bounds hu_mem
      omega
  obtain ⟨w₀, hw₀⟩ := hne_sd
  have hpos : 0 < ∑ w ∈ symmDiff (rootPath (v / 2)) (rootPath b), treeEdgeWeight k w := by
    calc
      0 < treeEdgeWeight k w₀ := treeEdgeWeight_pos k w₀
      _ ≤ ∑ w ∈ symmDiff (rootPath (v / 2)) (rootPath b), treeEdgeWeight k w :=
            Finset.single_le_sum (fun w _ ↦ le_of_lt (treeEdgeWeight_pos k w)) hw₀
  rw [hunion, Finset.sum_union hdisj, hsd_au]
  linarith

/-- Claim `claim:crucial-lb` (`main.tex:345-347`): for any non-root vertex `v` with parent
`u = v / 2`, every agent `a` in the subtree rooted at `v` strictly prefers every item in that
subtree over `u`, and strictly prefers `u` over all other items. -/
theorem crucial_lb_claim (k : ℕ) {v : ℕ} (hv1 : 1 ≤ v) (hvk : v < 2 ^ k)
    {a : Fin (2 ^ k)} (ha : v ∈ rootPath (2 ^ k + a.val)) :
    let u : Fin (2 ^ k) := ⟨v / 2, by omega⟩
    (∀ b : Fin (2 ^ k), v ∈ rootPath b.val → StrictlyPrefers (lbProfile k) a b u) ∧
    (∀ b : Fin (2 ^ k), v ∉ rootPath b.val → b ≠ u → StrictlyPrefers (lbProfile k) a u b) := by
  intro u
  constructor
  · intro b hvb
    apply strictlyPrefers_of_treeDist_lt
    have htri := treeDist_triangle k (2 ^ k + a.val) v b.val
    have hlt := treeDist_descendant_lt_edge (k := k) hvb (by omega)
    have heq := treeDist_parent_eq (k := k) hv1 ha
    change treeDist k (2 ^ k + a.val) b.val < treeDist k (2 ^ k + a.val) (v / 2)
    linarith
  · intro b hvb hne
    apply strictlyPrefers_of_treeDist_lt
    exact treeDist_outside_gt hv1 ha hvb (fun h ↦ hne (Fin.ext h))

/-! ### Subtree cardinalities -/

/-- Agents in the subtree rooted at `v` (for `1 ≤ v < 2^(k+1)`). -/
def subtreeAgents (k v : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun a : Fin (2 ^ k) ↦ v ∈ rootPath (2 ^ k + a.val)

/-- Items in the subtree rooted at `v` (for `1 ≤ v < 2^(k+1)`). -/
def subtreeItems (k v : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun b : Fin (2 ^ k) ↦ v ∈ rootPath b.val

theorem mem_subtreeAgents_iff (k v : ℕ) (a : Fin (2 ^ k)) :
    a ∈ subtreeAgents k v ↔ v ∈ rootPath (2 ^ k + a.val) := by
  simp [subtreeAgents]

theorem mem_subtreeItems_iff (k v : ℕ) (b : Fin (2 ^ k)) :
    b ∈ subtreeItems k v ↔ v ∈ rootPath b.val := by
  simp [subtreeItems]

private theorem mem_rootPath_leaf_iff {k v : ℕ} (hv1 : 1 ≤ v) (hvk : v < 2 ^ (k + 1))
    (a : Fin (2 ^ k)) :
    v ∈ rootPath (2 ^ k + a.val) ↔ (2 ^ k + a.val) / 2 ^ (k - Nat.log 2 v) = v := by
  have hlogv : Nat.log 2 v ≤ k :=
    Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) hvk)
  have hloga : Nat.log 2 (2 ^ k + a.val) = k := log_two_pow_add a.isLt
  rw [mem_rootPath_iff_exists_div hv1]
  constructor
  · rintro ⟨r, hr⟩
    have hsum := log_div_pow_two_add (a := 2 ^ k + a.val) (r := r) (by omega)
    rw [hr, hloga] at hsum
    have hr_eq : r = k - Nat.log 2 v := by omega
    rwa [← hr_eq]
  · intro h
    exact ⟨k - Nat.log 2 v, h⟩

theorem card_subtreeAgents (k : ℕ) {v : ℕ} (hv1 : 1 ≤ v) (hvk : v < 2 ^ (k + 1)) :
    (subtreeAgents k v).card = 2 ^ (k - Nat.log 2 v) := by
  have hlogv : Nat.log 2 v ≤ k :=
    Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) hvk)
  let h := k - Nat.log 2 v
  have hpow_lo : 2 ^ k ≤ v * 2 ^ h := by
    have h1 := Nat.pow_log_le_self 2 (by omega : v ≠ 0)
    have h2 : 2 ^ (Nat.log 2 v) * 2 ^ h = 2 ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hlogv]
    calc 2 ^ k = 2 ^ (Nat.log 2 v) * 2 ^ h := h2.symm
      _ ≤ v * 2 ^ h := Nat.mul_le_mul_right _ h1
  have hpow_hi : (v + 1) * 2 ^ h ≤ 2 ^ (k + 1) := by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) v
    have h2 : 2 ^ (Nat.log 2 v + 1) * 2 ^ h = 2 ^ (k + 1) := by
      rw [← pow_add]; congr 1; omega
    calc (v + 1) * 2 ^ h ≤ 2 ^ (Nat.log 2 v + 1) * 2 ^ h := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (k + 1) := h2
  have hbij : (subtreeAgents k v).card = (Finset.range (2 ^ h)).card := by
    refine Finset.card_bij (fun a _ ↦ 2 ^ k + a.val - v * 2 ^ h) ?_ ?_ ?_
    · intro a ha
      rw [mem_subtreeAgents_iff, mem_rootPath_leaf_iff hv1 hvk] at ha
      rw [Finset.mem_range]
      have hpos : 0 < 2 ^ h := Nat.two_pow_pos h
      have h1 : v * 2 ^ h ≤ 2 ^ k + a.val := by
        have := Nat.mul_div_le (2 ^ k + a.val) (2 ^ h)
        rw [ha, mul_comm] at this; exact this
      have h2 : 2 ^ k + a.val < (v + 1) * 2 ^ h := by
        have := Nat.lt_mul_div_succ (2 ^ k + a.val) hpos
        rw [ha, mul_comm] at this; exact this
      have hmul : (v + 1) * 2 ^ h = v * 2 ^ h + 2 ^ h := by ring
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [mem_subtreeAgents_iff, mem_rootPath_leaf_iff hv1 hvk] at ha₁ ha₂
      have h1 : v * 2 ^ h ≤ 2 ^ k + a₁.val := by
        have := Nat.mul_div_le (2 ^ k + a₁.val) (2 ^ h)
        rw [ha₁, mul_comm] at this; exact this
      have h2 : v * 2 ^ h ≤ 2 ^ k + a₂.val := by
        have := Nat.mul_div_le (2 ^ k + a₂.val) (2 ^ h)
        rw [ha₂, mul_comm] at this; exact this
      exact Fin.ext (by omega)
    · intro r hr
      rw [Finset.mem_range] at hr
      have ha_lt : v * 2 ^ h + r - 2 ^ k < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
        have hmul : (v + 1) * 2 ^ h = v * 2 ^ h + 2 ^ h := by ring
        omega
      refine ⟨⟨v * 2 ^ h + r - 2 ^ k, ha_lt⟩, ?_, ?_⟩
      · rw [mem_subtreeAgents_iff, mem_rootPath_leaf_iff hv1 hvk]
        have hsum : 2 ^ k + (v * 2 ^ h + r - 2 ^ k) = 2 ^ h * v + r := by
          have : v * 2 ^ h = 2 ^ h * v := mul_comm _ _
          omega
        change (2 ^ k + (v * 2 ^ h + r - 2 ^ k)) / 2 ^ h = v
        rw [hsum, Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt hr, add_zero]
      · dsimp only; omega
  rw [hbij, Finset.card_range]

theorem card_subtreeItems (k : ℕ) {v : ℕ} (hv1 : 1 ≤ v) (hvk : v < 2 ^ (k + 1)) :
    (subtreeItems k v).card = 2 ^ (k - Nat.log 2 v) - 1 := by
  have hlogv : Nat.log 2 v ≤ k :=
    Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) hvk)
  let h := k - Nat.log 2 v
  have hbij : (subtreeItems k v).card =
      ((Finset.range h).biUnion fun r ↦
        (Finset.range (2 ^ r)).image fun j ↦ v * 2 ^ r + j).card := by
    refine Finset.card_bij (fun b _ ↦ b.val) ?_ (fun _ _ _ _ heq ↦ Fin.ext heq) ?_
    · intro b hb
      rw [mem_subtreeItems_iff] at hb
      obtain ⟨r, hr⟩ := (mem_rootPath_iff_exists_div hv1).1 hb
      have hb_pos : 0 < b.val := by have := mem_rootPath_bounds hb; omega
      have hlogb : Nat.log 2 b.val < k := Nat.log_lt_of_lt_pow (by omega) b.isLt
      have hsum := log_div_pow_two_add (a := b.val) (r := r) (by omega)
      rw [hr] at hsum
      have hr_lt : r < h := by omega
      rw [Finset.mem_biUnion]
      refine ⟨r, Finset.mem_range.2 hr_lt, Finset.mem_image.2 ?_⟩
      refine ⟨b.val % 2 ^ r, Finset.mem_range.2 (Nat.mod_lt _ (Nat.two_pow_pos r)), ?_⟩
      have := Nat.div_add_mod b.val (2 ^ r)
      rw [hr, mul_comm] at this
      exact this
    · intro m hm
      rw [Finset.mem_biUnion] at hm
      rcases hm with ⟨r, hr, hmj⟩
      rw [Finset.mem_range] at hr
      rcases Finset.mem_image.1 hmj with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      have hlt : v * 2 ^ r + j < 2 ^ k := by
        have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) v
        have h2 : (v + 1) * 2 ^ r ≤ 2 ^ k := by
          calc (v + 1) * 2 ^ r ≤ 2 ^ (Nat.log 2 v + 1) * 2 ^ r := Nat.mul_le_mul_right _ h1
            _ = 2 ^ (Nat.log 2 v + 1 + r) := (pow_add 2 _ _).symm
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : (v + 1) * 2 ^ r = v * 2 ^ r + 2 ^ r := by ring
        omega
      refine ⟨⟨v * 2 ^ r + j, hlt⟩, ?_, rfl⟩
      rw [mem_subtreeItems_iff, mem_rootPath_iff_exists_div hv1]
      refine ⟨r, ?_⟩
      change (v * 2 ^ r + j) / 2 ^ r = v
      rw [mul_comm v (2 ^ r), Nat.mul_add_div (Nat.two_pow_pos r), Nat.div_eq_of_lt hj, add_zero]
  rw [hbij]
  have hdisj : Set.PairwiseDisjoint ((Finset.range h : Finset ℕ) : Set ℕ)
      (fun r ↦ (Finset.range (2 ^ r)).image fun j ↦ v * 2 ^ r + j) := by
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.1 hx₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.1 hx₂ with ⟨j₂, hj₂, heq⟩
    rw [Finset.mem_range] at hj₁ hj₂
    have hlog1 : Nat.log 2 (v * 2 ^ r₁ + j₁) = Nat.log 2 v + r₁ := by
      have hd : (v * 2 ^ r₁ + j₁) / 2 ^ r₁ = v := by
        rw [mul_comm v, Nat.mul_add_div (Nat.two_pow_pos r₁), Nat.div_eq_of_lt hj₁, add_zero]
      have h1 := log_div_pow_two_add (a := v * 2 ^ r₁ + j₁) (r := r₁) (by omega)
      rw [hd] at h1
      omega
    have hlog2 : Nat.log 2 (v * 2 ^ r₂ + j₂) = Nat.log 2 v + r₂ := by
      have hd : (v * 2 ^ r₂ + j₂) / 2 ^ r₂ = v := by
        rw [mul_comm v, Nat.mul_add_div (Nat.two_pow_pos r₂), Nat.div_eq_of_lt hj₂, add_zero]
      have h2 := log_div_pow_two_add (a := v * 2 ^ r₂ + j₂) (r := r₂) (by omega)
      rw [hd] at h2
      omega
    have := congrArg (Nat.log 2) heq
    omega
  rw [Finset.card_biUnion hdisj]
  have hcard_r : ∀ r ∈ Finset.range h,
      ((Finset.range (2 ^ r)).image fun j ↦ v * 2 ^ r + j).card = 2 ^ r := by
    intro r _
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ heq ↦ by omega), Finset.card_range]
  rw [Finset.sum_congr rfl hcard_r]
  have hsum_nat : ∀ m : ℕ, ∑ r ∈ Finset.range m, 2 ^ r = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ, mul_two]
      omega
  exact hsum_nat h

theorem subtreeAgents_split (k : ℕ) {v : ℕ} (hv1 : 1 ≤ v) (hvk : v < 2 ^ k) :
    subtreeAgents k v = subtreeAgents k (2 * v) ∪ subtreeAgents k (2 * v + 1) ∧
      Disjoint (subtreeAgents k (2 * v)) (subtreeAgents k (2 * v + 1)) := by
  constructor
  · ext a
    simp only [mem_subtreeAgents_iff, Finset.mem_union]
    constructor
    · intro hv
      exact child_mem_rootPath_of_lt hv1 hv (by omega)
    · rintro (h | h)
      · exact rootPath_subset_of_mem h (by
          rw [rootPath_pos (by omega : 0 < 2 * v)]
          exact Finset.mem_insert_of_mem (by
            have : (2 * v) / 2 = v := by omega
            rw [this]; exact self_mem_rootPath hv1))
      · exact rootPath_subset_of_mem h (by
          rw [rootPath_pos (by omega : 0 < 2 * v + 1)]
          exact Finset.mem_insert_of_mem (by
            have : (2 * v + 1) / 2 = v := by omega
            rw [this]; exact self_mem_rootPath hv1))
  · rw [Finset.disjoint_left]
    intro a h1 h2
    rw [mem_subtreeAgents_iff] at h1 h2
    exact children_disjoint_rootPath h1 h2

/-! ### Hard star-of-clusters metrics (`fig:hard-metric`) -/

/-- Lowest common ancestor of two vertices `x` and `y` in the binary heap tree (with root `0`). -/
def treeLca (x y : ℕ) : ℕ :=
  (insert 0 (rootPath x) ∩ insert 0 (rootPath y)).max'
    ⟨0, Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩

theorem treeLca_mem_left (x y : ℕ) : treeLca x y ∈ insert 0 (rootPath x) :=
  (Finset.mem_inter.1 (Finset.max'_mem _ _)).1

theorem treeLca_mem_right (x y : ℕ) : treeLca x y ∈ insert 0 (rootPath y) :=
  (Finset.mem_inter.1 (Finset.max'_mem _ _)).2

private theorem le_treeLca_of_mem {x y w : ℕ}
    (hx : w ∈ insert 0 (rootPath x)) (hy : w ∈ insert 0 (rootPath y)) :
    w ≤ treeLca x y :=
  Finset.le_max' _ w (Finset.mem_inter.2 ⟨hx, hy⟩)

private theorem treeLca_pos_of_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    1 ≤ treeLca x y :=
  le_treeLca_of_mem (Finset.mem_insert_of_mem (one_mem_rootPath hx))
    (Finset.mem_insert_of_mem (one_mem_rootPath hy))

private theorem treeLca_eq_zero_iff {x y : ℕ} (hx : 0 < x) :
    treeLca x y = 0 ↔ y = 0 := by
  constructor
  · intro h
    by_contra hy
    have h1 := treeLca_pos_of_pos hx (Nat.pos_of_ne_zero hy)
    omega
  · rintro rfl
    have hmem := treeLca_mem_right x 0
    simpa only [rootPath_zero, Finset.mem_insert, Finset.notMem_empty, or_false] using hmem

private theorem treeLca_eq_right_of_mem {x y : ℕ} (hy : y ∈ insert 0 (rootPath x)) :
    treeLca x y = y := by
  apply le_antisymm
  · have hm := treeLca_mem_right x y
    rw [Finset.mem_insert] at hm
    rcases hm with h0 | hpos
    · omega
    · exact (mem_rootPath_bounds hpos).2
  · refine le_treeLca_of_mem hy ?_
    cases y with
    | zero => exact Finset.mem_insert_self _ _
    | succ n => exact Finset.mem_insert_of_mem (self_mem_rootPath (Nat.succ_pos n))

private theorem leaf_not_mem_rootPath_leaf {k : ℕ} {i a : Fin (2 ^ k)} (hai : a ≠ i) :
    2 ^ k + a.val ∉ rootPath (2 ^ k + i.val) := by
  intro hmem
  have h1 := log_two_pow_add a.isLt
  have h2 := log_two_pow_add i.isLt
  have heq := log_injOn_rootPath (2 ^ k + i.val) hmem (self_mem_rootPath (by positivity)) (by omega)
  exact hai (Fin.ext (by omega))

private theorem treeLca_leaf_lt {k : ℕ} {i a : Fin (2 ^ k)} (hai : a ≠ i) :
    treeLca (2 ^ k + i.val) (2 ^ k + a.val) < 2 ^ k := by
  set u := treeLca (2 ^ k + i.val) (2 ^ k + a.val)
  have hu1 : 1 ≤ u := treeLca_pos_of_pos (by positivity) (by positivity)
  have hux : u ∈ rootPath (2 ^ k + i.val) :=
    (Finset.mem_insert.1 (treeLca_mem_left _ _)).resolve_left (by omega)
  have huy : u ∈ rootPath (2 ^ k + a.val) :=
    (Finset.mem_insert.1 (treeLca_mem_right _ _)).resolve_left (by omega)
  have hne : u ≠ 2 ^ k + i.val := fun hEq ↦
    leaf_not_mem_rootPath_leaf hai.symm (hEq ▸ huy)
  have hlog_u : Nat.log 2 u < k := by
    by_contra hge
    push Not at hge
    have hlog_x : Nat.log 2 (2 ^ k + i.val) = k := log_two_pow_add i.isLt
    have hle_k : Nat.log 2 u ≤ k := by
      rw [← hlog_x]
      exact Nat.log_mono_right (mem_rootPath_bounds hux).2
    exact hne (log_injOn_rootPath (2 ^ k + i.val) hux
      (self_mem_rootPath (by positivity)) (by omega))
  exact Nat.lt_pow_of_log_lt (by norm_num) hlog_u

/-- Connected-component cluster assignment in the hard metric for agent `i`:
agent `i` itself maps to `none`, and every other vertex maps to `some (treeLca (2^k + i) x)`. -/
def hardCluster (k : ℕ) (i : Fin (2 ^ k)) (x : ℕ) : Option ℕ :=
  if x = 2 ^ k + i.val then none else some (treeLca (2 ^ k + i.val) x)

theorem hardCluster_eq (k : ℕ) (i : Fin (2 ^ k)) (x : ℕ) :
    hardCluster k i x = if x = 2 ^ k + i.val then none else some (treeLca (2 ^ k + i.val) x) := by
  rfl

/-- Star-of-clusters distance for agent `i`: `0` within a cluster, `1` from `a_i` to every other
cluster, and `2` between distinct non-`a_i` clusters. -/
def hardDist (k : ℕ) (i : Fin (2 ^ k)) (x y : ℕ) : ℝ :=
  if hardCluster k i x = hardCluster k i y then 0
  else if hardCluster k i x = none ∨ hardCluster k i y = none then 1
  else 2

theorem hardDist_eq (k : ℕ) (i : Fin (2 ^ k)) (x y : ℕ) :
    hardDist k i x y =
      if hardCluster k i x = hardCluster k i y then 0
      else if hardCluster k i x = none ∨ hardCluster k i y = none then 1
      else 2 := by
  rfl

/-- Triangle inequality for a star-of-clusters distance on `Option α` (`0` if equal, `1` if one
endpoint is `none`, `2` if distinct `some` values). -/
theorem starCluster_triangle {α : Type*} [DecidableEq α] (cx cy cz : Option α) :
    (if cx = cz then (0 : ℝ) else if cx = none ∨ cz = none then 1 else 2) ≤
      (if cx = cy then (0 : ℝ) else if cx = none ∨ cy = none then 1 else 2) +
      (if cy = cz then (0 : ℝ) else if cy = none ∨ cz = none then 1 else 2) := by
  by_cases hxz : cx = cz
  · simp only [hxz, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [hxz, ↓reduceIte]
    by_cases hxy : cx = cy
    · subst hxy; simp only [↓reduceIte, hxz, zero_add, le_refl]
    · by_cases hyz : cy = cz
      · subst hyz; simp only [↓reduceIte, hxz, add_zero, le_refl]
      · simp only [hxy, hyz, ↓reduceIte]
        cases cx <;> cases cy <;> cases cz <;> simp_all; norm_num

/-- The consistent hard pseudometric corresponding to agent `a_i` (`fig:hard-metric`,
`main.tex:353-364`). -/
@[instance_reducible]
noncomputable def hardMetric (k : ℕ) (i : Fin (2 ^ k)) :
    PseudoMetricSpace (Fin (2 ^ k) ⊕ Fin (2 ^ k)) where
  dist x y := hardDist k i (treeVertex k x) (treeVertex k y)
  dist_self x := by simp [hardDist]
  dist_comm x y := by
    unfold hardDist
    by_cases h : hardCluster k i (treeVertex k x) = hardCluster k i (treeVertex k y)
    · simp only [h, ↓reduceIte]
    · have h' : hardCluster k i (treeVertex k y) ≠ hardCluster k i (treeVertex k x) := Ne.symm h
      simp only [h, h', ↓reduceIte, or_comm]
  dist_triangle x y z :=
    starCluster_triangle (hardCluster k i (treeVertex k x))
      (hardCluster k i (treeVertex k y)) (hardCluster k i (treeVertex k z))

theorem hardMetric_abDist (k : ℕ) (i a b : Fin (2 ^ k)) :
    abDist (hardMetric k i) a b = hardDist k i (2 ^ k + a.val) b.val := by
  rw [abDist_eq]
  rfl

theorem hardCluster_ne_extra (k : ℕ) (i : Fin (2 ^ k)) {x : ℕ} (hx : x < 2 ^ (k + 1)) :
    hardCluster k i x ≠ some (2 ^ (k + 1)) := by
  unfold hardCluster
  split_ifs with h
  · simp
  · intro heq
    have hu : treeLca (2 ^ k + i.val) x = 2 ^ (k + 1) := Option.some.inj heq
    have hm := treeLca_mem_right (2 ^ k + i.val) x
    rw [hu, Finset.mem_insert] at hm
    rcases hm with h0 | hpos
    · have := Nat.two_pow_pos (k + 1); omega
    · have ⟨_, hle⟩ := mem_rootPath_bounds hpos
      omega

private theorem child_of_treeLca {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hnot : y ∉ rootPath x) :
    ∃ v : ℕ, 1 ≤ v ∧ v / 2 = treeLca x y ∧ v ∈ rootPath y ∧ v ∉ rootPath x := by
  let u := treeLca x y
  have hu1 : 1 ≤ u := treeLca_pos_of_pos hx hy
  have huy : u ∈ rootPath y :=
    (Finset.mem_insert.1 (treeLca_mem_right x y)).resolve_left (by omega)
  have hux : u ∈ rootPath x :=
    (Finset.mem_insert.1 (treeLca_mem_left x y)).resolve_left (by omega)
  obtain ⟨r, hr⟩ := (mem_rootPath_iff_exists_div hu1).1 huy
  have hr_pos : 0 < r := by
    by_contra hr0
    have : r = 0 := by omega
    subst this
    simp only [pow_zero, Nat.div_one] at hr
    rw [← hr] at hux
    exact hnot hux
  let v := y / 2 ^ (r - 1)
  have hv_div : v / 2 = u := by
    dsimp only [v]
    rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel hr_pos]
    exact hr
  have hv1 : 1 ≤ v := by omega
  have hvy : v ∈ rootPath y := (mem_rootPath_iff_exists_div hv1).2 ⟨r - 1, rfl⟩
  have hvx : v ∉ rootPath x := by
    intro hmem
    have hle := le_treeLca_of_mem (Finset.mem_insert_of_mem hmem) (Finset.mem_insert_of_mem hvy)
    change v ≤ u at hle
    omega
  exact ⟨v, hv1, hv_div, hvy, hvx⟩

theorem treeLca_eq_u_iff {x u v b : ℕ}
    (hx : 0 < x) (hu1 : 1 ≤ u) (hux : u ∈ rootPath x) (hult : u < x)
    (hv1 : 1 ≤ v) (hvu : v / 2 = u) (hvx : v ∉ rootPath x) :
    treeLca x b = u ↔ b = u ∨ v ∈ rootPath b := by
  constructor
  · intro heq
    by_cases hbu : b = u
    · exact Or.inl hbu
    · right
      have hb_pos : 0 < b := by
        by_contra hb0
        have hb0' : b = 0 := by omega
        subst hb0'
        have := (treeLca_eq_zero_iff hx).2 rfl
        omega
      have hb_not_x : b ∉ rootPath x := by
        intro hbx
        have := treeLca_eq_right_of_mem (Finset.mem_insert_of_mem hbx)
        omega
      obtain ⟨w, _, hwu, hwb, hwx⟩ := child_of_treeLca hx hb_pos hb_not_x
      rw [heq] at hwu
      have hvw : w = v := by
        rcases child_mem_rootPath_of_lt hu1 hux hult with h2u | h2u1
        · have hv_eq : v = 2 * u + 1 :=
            (show v = 2 * u ∨ v = 2 * u + 1 by omega).resolve_left (fun h ↦ hvx (h ▸ h2u))
          have hw_eq : w = 2 * u + 1 :=
            (show w = 2 * u ∨ w = 2 * u + 1 by omega).resolve_left (fun h ↦ hwx (h ▸ h2u))
          omega
        · have hv_eq : v = 2 * u :=
            (show v = 2 * u ∨ v = 2 * u + 1 by omega).resolve_right (fun h ↦ hvx (h ▸ h2u1))
          have hw_eq : w = 2 * u :=
            (show w = 2 * u ∨ w = 2 * u + 1 by omega).resolve_right (fun h ↦ hwx (h ▸ h2u1))
          omega
      rwa [← hvw]
  · rintro (rfl | hvb)
    · exact treeLca_eq_right_of_mem (Finset.mem_insert_of_mem hux)
    · have hub : u ∈ rootPath b := by
        apply rootPath_subset_of_mem hvb
        rw [rootPath_pos hv1, hvu]
        exact Finset.mem_insert_of_mem (self_mem_rootPath hu1)
      apply le_antisymm
      · have hw_l := treeLca_mem_left x b
        have hw_r := treeLca_mem_right x b
        rw [Finset.mem_insert] at hw_l hw_r
        rcases hw_l with h0 | hwx
        · omega
        · rcases hw_r with h0 | hwb
          · omega
          · rcases mem_rootPath_of_mem_both hvb hwb with hvw | hwv
            · exact absurd (rootPath_subset_of_mem hwx hvw) hvx
            · rw [rootPath_pos hv1, hvu, Finset.mem_insert] at hwv
              rcases hwv with hEq | hwu
              · exact absurd (hEq ▸ hwx) hvx
              · exact (mem_rootPath_bounds hwu).2
      · exact le_treeLca_of_mem (Finset.mem_insert_of_mem hux) (Finset.mem_insert_of_mem hub)

theorem hardDist_escaping_eq_two {k v w : ℕ} {i a b : Fin (2 ^ k)}
    (hv1 : 1 ≤ v) (hvk : v < 2 ^ k)
    (hw_child : w = 2 * v ∨ w = 2 * v + 1)
    (hwi : w ∉ rootPath (2 ^ k + i.val))
    (hvi : v ∈ rootPath (2 ^ k + i.val))
    (ha : w ∈ rootPath (2 ^ k + a.val))
    (hb : v ∉ rootPath b.val) :
    abDist (hardMetric k i) a b = 2 := by
  have hw_div : w / 2 = v := by omega
  have hw1 : 1 ≤ w := by omega
  have hne_a : 2 ^ k + a.val ≠ 2 ^ k + i.val := fun h ↦ hwi (h ▸ ha)
  have hne_b : b.val ≠ 2 ^ k + i.val := by omega
  have hlca_a : treeLca (2 ^ k + i.val) (2 ^ k + a.val) = v :=
    (treeLca_eq_u_iff (by positivity) hv1 hvi (by omega) hw1 hw_div hwi).2 (Or.inr ha)
  have hlca_b : treeLca (2 ^ k + i.val) b.val ≠ v := by
    intro heq
    rcases (treeLca_eq_u_iff (by positivity) hv1 hvi (by omega) hw1 hw_div hwi).1 heq with
      rfl | hwb
    · exact hb (self_mem_rootPath hv1)
    · have hv_in_w : v ∈ rootPath w := by
        rw [rootPath_pos hw1, hw_div]
        exact Finset.mem_insert_of_mem (self_mem_rootPath hv1)
      exact hb (rootPath_subset_of_mem hwb hv_in_w)
  rw [hardMetric_abDist]
  simp only [hardDist, hardCluster, hne_a, hne_b, ↓reduceIte, Option.some.injEq, hlca_a,
    Ne.symm hlca_b, reduceCtorEq, or_self]

/-- Every hard metric `hardMetric k i` is consistent with `lbProfile k` (`main.tex:361`). -/
theorem consistentMetric_lbProfile_hardMetric (k : ℕ) (i : Fin (2 ^ k)) :
    ConsistentMetric (lbProfile k) (hardMetric k i) := by
  rw [consistentMetric_iff_rank_le]
  intro a b₁ b₂ hrank
  by_cases hai : a = i
  · subst hai
    have h1 : abDist (hardMetric k a) a b₁ = 1 := by
      rw [hardMetric_abDist]
      have hne : b₁.val ≠ 2 ^ k + a.val := by omega
      simp [hardDist, hardCluster, hne]
    have h2 : abDist (hardMetric k a) a b₂ = 1 := by
      rw [hardMetric_abDist]
      have hne : b₂.val ≠ 2 ^ k + a.val := by omega
      simp [hardDist, hardCluster, hne]
    rw [h1, h2]
  · have ha_ne : 2 ^ k + a.val ≠ 2 ^ k + i.val := fun h ↦ hai (Fin.ext (by omega))
    have ha_not : 2 ^ k + a.val ∉ rootPath (2 ^ k + i.val) := leaf_not_mem_rootPath_leaf hai
    obtain ⟨v, hv1, hvu, hva, hvi⟩ :=
      child_of_treeLca (by positivity : 0 < 2 ^ k + i.val)
        (by positivity : 0 < 2 ^ k + a.val) ha_not
    set u := treeLca (2 ^ k + i.val) (2 ^ k + a.val)
    have hu1 : 1 ≤ u := treeLca_pos_of_pos (by positivity) (by positivity)
    have hux : u ∈ rootPath (2 ^ k + i.val) :=
      (Finset.mem_insert.1 (treeLca_mem_left _ _)).resolve_left (by omega)
    have hult : u < 2 ^ k := treeLca_leaf_lt hai
    have hvk : v < 2 ^ (k + 1) := by rw [pow_succ, mul_two]; omega
    have hdist_val : ∀ b : Fin (2 ^ k),
        abDist (hardMetric k i) a b = if b.val = u ∨ v ∈ rootPath b.val then 0 else 2 := by
      intro b
      rw [hardMetric_abDist]
      have hb_ne : b.val ≠ 2 ^ k + i.val := by omega
      simp only [hardDist, hardCluster, ha_ne, hb_ne, ↓reduceIte, Option.some.injEq,
        reduceCtorEq, or_self]
      have hiff := treeLca_eq_u_iff (by positivity : 0 < 2 ^ k + i.val) hu1 hux (by omega)
        hv1 hvu hvi (b := b.val)
      change (if u = treeLca (2 ^ k + i.val) b.val then (0 : ℝ) else 2) =
        if b.val = u ∨ v ∈ rootPath b.val then 0 else 2
      by_cases h : b.val = u ∨ v ∈ rootPath b.val
      · have hEq : u = treeLca (2 ^ k + i.val) b.val := (hiff.2 h).symm
        simp only [h, ↓reduceIte]
        simp only [hEq, ↓reduceIte]
      · have hNe : u ≠ treeLca (2 ^ k + i.val) b.val := fun heq ↦ h (hiff.1 heq.symm)
        simp only [h, ↓reduceIte]
        simp only [hNe, ↓reduceIte]
    rw [hdist_val b₁, hdist_val b₂]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · norm_num
    · exfalso
      have hvk' : v < 2 ^ k ∨ v = 2 ^ k + a.val := by
        by_cases hltv : v < 2 ^ k
        · exact Or.inl hltv
        · right
          have hlog1 : Nat.log 2 v = k := by
            exact le_antisymm (Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) hvk))
              (Nat.le_log_of_pow_le (by norm_num) (by omega))
          have hlog2 := log_two_pow_add a.isLt
          exact log_injOn_rootPath (2 ^ k + a.val) hva (self_mem_rootPath (by positivity))
            (by omega)
      have h1_not_u : b₁.val ≠ u := fun h ↦ h1 (Or.inl h)
      have h1_not_v : v ∉ rootPath b₁.val := fun h ↦ h1 (Or.inr h)
      rcases hvk' with hvk_lt | hv_eq_a
      · have hclaim := crucial_lb_claim k hv1 hvk_lt hva
        let uFin : Fin (2 ^ k) := ⟨u, hult⟩
        have huFin_eq : (⟨v / 2, by omega⟩ : Fin (2 ^ k)) = uFin := Fin.ext hvu
        have hlt_u_b1 : prefRank (lbProfile k) a uFin < prefRank (lbProfile k) a b₁ := by
          have := hclaim.2 b₁ h1_not_v (fun h ↦ h1_not_u (by rw [← hvu]; exact congrArg Fin.val h))
          rw [strictlyPrefers_iff, huFin_eq] at this
          exact this
        rcases h2 with h2u | h2v
        · have hb2_eq : b₂ = uFin := Fin.ext h2u
          rw [hb2_eq] at hrank
          exact not_le_of_gt hlt_u_b1 hrank
        · have hlt_b2_u : prefRank (lbProfile k) a b₂ < prefRank (lbProfile k) a uFin := by
            have := hclaim.1 b₂ h2v
            rw [strictlyPrefers_iff, huFin_eq] at this
            exact this
          exact not_le_of_gt (lt_trans hlt_b2_u hlt_u_b1) hrank
      · rcases h2 with h2u | h2v
        · have hlt_dist : treeDist k (2 ^ k + a.val) b₂.val <
              treeDist k (2 ^ k + a.val) b₁.val := by
            rw [h2u, ← hvu]
            exact treeDist_outside_gt hv1 hva h1_not_v (by rwa [hvu])
          have hsp := strictlyPrefers_of_treeDist_lt hlt_dist
          rw [strictlyPrefers_iff] at hsp
          exact not_le_of_gt hsp hrank
        · have ⟨_, hle⟩ := mem_rootPath_bounds h2v
          omega
    · exact le_rfl

/-- Every hard metric `hardMetric k i` has optimal perfect matching cost equal to `1`
(`main.tex:363`). -/
theorem optCost_hardMetric (k : ℕ) (i : Fin (2 ^ k)) :
    optCost (hardMetric k i) = 1 := by
  apply le_antisymm
  · let clA : Fin (2 ^ k) → ℕ := fun a ↦
      if a = i then 0 else treeLca (2 ^ k + i.val) (2 ^ k + a.val)
    let clB : Fin (2 ^ k) → ℕ := fun b ↦ treeLca (2 ^ k + i.val) b.val
    have hcard_eq : ∀ u : ℕ,
        (Finset.univ.filter fun a : Fin (2 ^ k) ↦ clA a = u).card =
          (Finset.univ.filter fun b : Fin (2 ^ k) ↦ clB b = u).card := by
      intro u
      by_cases hu0 : u = 0
      · subst hu0
        have hA : (Finset.univ.filter fun a : Fin (2 ^ k) ↦ clA a = 0) = {i} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, clA]
          by_cases hai : a = i
          · simp [hai]
          · simp only [hai, ↓reduceIte, iff_false]
            have := treeLca_pos_of_pos (by positivity : 0 < 2 ^ k + i.val)
              (by positivity : 0 < 2 ^ k + a.val)
            omega
        have hB : (Finset.univ.filter fun b : Fin (2 ^ k) ↦ clB b = 0) =
            {⟨0, Nat.two_pow_pos k⟩} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, clB,
            Fin.ext_iff]
          exact treeLca_eq_zero_iff (by positivity)
        rw [hA, hB, Finset.card_singleton, Finset.card_singleton]
      · by_cases hux : u ∈ rootPath (2 ^ k + i.val) ∧ u < 2 ^ k
        · rcases hux with ⟨hux, hult⟩
          have hu1 : 1 ≤ u := (mem_rootPath_bounds hux).1
          have hchild := child_mem_rootPath_of_lt hu1 hux (by omega : u < 2 ^ k + i.val)
          obtain ⟨v, hv1, hvu, hvi⟩ : ∃ v : ℕ, 1 ≤ v ∧ v / 2 = u ∧
              v ∉ rootPath (2 ^ k + i.val) := by
            rcases hchild with h2u | h2u1
            · exact ⟨2 * u + 1, by omega, by omega, fun h ↦ children_disjoint_rootPath h2u h⟩
            · exact ⟨2 * u, by omega, by omega, fun h ↦ children_disjoint_rootPath h h2u1⟩
          have hvk : v < 2 ^ (k + 1) := by rw [pow_succ, mul_two]; omega
          have hA : (Finset.univ.filter fun a : Fin (2 ^ k) ↦ clA a = u) = subtreeAgents k v := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, clA, mem_subtreeAgents_iff]
            by_cases hai : a = i
            · subst hai
              simp [Ne.symm hu0, hvi]
            · simp only [hai, ↓reduceIte]
              rw [treeLca_eq_u_iff (by positivity) hu1 hux (by omega) hv1 hvu hvi]
              constructor
              · rintro (h | h)
                · omega
                · exact h
              · exact Or.inr
          have hB : (Finset.univ.filter fun b : Fin (2 ^ k) ↦ clB b = u) =
              insert ⟨u, hult⟩ (subtreeItems k v) := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, clB, Finset.mem_insert,
              mem_subtreeItems_iff, Fin.ext_iff]
            exact treeLca_eq_u_iff (by positivity) hu1 hux (by omega) hv1 hvu hvi
          have hu_notin : (⟨u, hult⟩ : Fin (2 ^ k)) ∉ subtreeItems k v := by
            rw [mem_subtreeItems_iff]
            intro hmem
            have ⟨_, hle⟩ := mem_rootPath_bounds hmem
            change v ≤ u at hle
            omega
          rw [hA, hB, Finset.card_insert_of_notMem hu_notin,
            card_subtreeAgents k hv1 hvk, card_subtreeItems k hv1 hvk]
          have hpos : 1 ≤ 2 ^ (k - Nat.log 2 v) := Nat.one_le_two_pow
          omega
        · have hA : (Finset.univ.filter fun a : Fin (2 ^ k) ↦ clA a = u) = ∅ := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, clA]
            by_cases hai : a = i
            · simp [hai, Ne.symm hu0]
            · simp only [hai, ↓reduceIte]
              intro heq
              apply hux
              have hm := treeLca_mem_left (2 ^ k + i.val) (2 ^ k + a.val)
              rw [heq, Finset.mem_insert] at hm
              exact ⟨hm.resolve_left hu0, heq ▸ treeLca_leaf_lt hai⟩
          have hB : (Finset.univ.filter fun b : Fin (2 ^ k) ↦ clB b = u) = ∅ := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, clB]
            intro heq
            apply hux
            have hml := treeLca_mem_left (2 ^ k + i.val) b.val
            have hmr := treeLca_mem_right (2 ^ k + i.val) b.val
            rw [heq, Finset.mem_insert] at hml hmr
            exact ⟨hml.resolve_left hu0,
              lt_of_le_of_lt (mem_rootPath_bounds (hmr.resolve_left hu0)).2 b.isLt⟩
          rw [hA, hB]
    have hfiber : ∀ u : ℕ, Nonempty ({a : Fin (2 ^ k) // clA a = u} ≃
        {b : Fin (2 ^ k) // clB b = u}) := by
      intro u
      refine ⟨Fintype.equivOfCardEq ?_⟩
      simp only [Fintype.card_subtype]
      exact hcard_eq u
    let eqv : Fin (2 ^ k) ≃ Fin (2 ^ k) :=
      (Equiv.sigmaFiberEquiv clA).symm.trans <|
        (Equiv.sigmaCongrRight fun u ↦ (hfiber u).some).trans <|
          Equiv.sigmaFiberEquiv clB
    have hcl_eq : ∀ a : Fin (2 ^ k), clB (eqv a) = clA a := by
      intro a
      change clB ((hfiber (clA a)).some ⟨a, rfl⟩).val = clA a
      exact ((hfiber (clA a)).some ⟨a, rfl⟩).property
    refine le_trans (optCost_le (hardMetric k i) eqv) ?_
    rw [matchingCost_eq, Finset.sum_eq_single i]
    · rw [hardMetric_abDist]
      have hne : (eqv i).val ≠ 2 ^ k + i.val := by omega
      simp [hardDist, hardCluster, hne]
    · intro a _ hai
      have hne_a : 2 ^ k + a.val ≠ 2 ^ k + i.val := fun h ↦ hai (Fin.ext (by omega))
      have hne_b : (eqv a).val ≠ 2 ^ k + i.val := by omega
      have hlca := hcl_eq a
      simp only [clA, clB, hai, ↓reduceIte] at hlca
      rw [hardMetric_abDist]
      simp only [hardDist, hardCluster, hne_a, hne_b, ↓reduceIte, hlca]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · refine le_optCost (hardMetric k i) fun M ↦ ?_
    rw [matchingCost_eq]
    have hi_term : abDist (hardMetric k i) i (M i) = 1 := by
      rw [hardMetric_abDist]
      have hne : (M i).val ≠ 2 ^ k + i.val := by omega
      simp [hardDist, hardCluster, hne]
    calc
      (1 : ℝ) = abDist (hardMetric k i) i (M i) := hi_term.symm
      _ ≤ ∑ a : Fin (2 ^ k), abDist (hardMetric k i) a (M a) :=
            Finset.single_le_sum (f := fun a ↦ abDist (hardMetric k i) a (M a))
              (fun a _ ↦ abDist_nonneg _ a (M a)) (Finset.mem_univ i)

end Papers.arxiv_2305_12119

end
